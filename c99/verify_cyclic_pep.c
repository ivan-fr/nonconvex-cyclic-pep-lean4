/*
 * Independent Strict ISO C99 Zero-Float Exact-Rational Verifier (Chain 2)
 * for NonconvexCyclicPEP v1.1.0.
 *
 * Zero external libraries, zero floating-point types or operations (no float,
 * no double, no <math.h>). Uses arbitrary-precision base-2^30 BigInt / BigRat
 * with exact binary GCD reduction.
 *
 * Verifies:
 *   1. All 22 discrete SOS certificates (6 Periodic GD + 5 Multi-Block Constant HB
 *      + 11 Periodic HB): f-balance, matrix assembly (S, P, S_step, S_init),
 *      exact rational pivoted LDL^T + exact reconstruction, strict zero-weight-slack,
 *      exact cubic-SOS GD dominance, and exact crossover N0 for all 14 direct-init certs.
 *   2. All 97 continuum polynomials (13 Period-2 GD on q in [-0.050176, 0) +
 *      84 Heavy-Ball across 4 abutting patches on q in [-1, 0) with zero gap):
 *      algebraic identities, 100 exact Bernstein leaves, and both order-2 Regime-1 blow-ups.
 *   3. Exact genus-0 curve and cubic number-field separation at q = -1/20.
 *
 * Compile:
 *   cc -std=c99 -O2 -Wall -Wextra -Werror c99/verify_cyclic_pep.c -o /tmp/verify_cyclic_pep
 */

#include <ctype.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

/* =========================================================================
 * 1. Arbitrary-Precision Signed Integer (Base 2^30)
 * ========================================================================= */

#define BI_BITS 30U
#define BI_BASE (1ULL << BI_BITS)
#define BI_MASK ((uint32_t)(BI_BASE - 1ULL))

typedef struct {
    int sign;        /* 0 for zero, +1 or -1 */
    size_t len;
    size_t cap;
    uint32_t *d;     /* little-endian base 2^30 limbs */
} BigInt;

static void die(const char *msg) {
    fprintf(stderr, "FAIL [C99]: %s\n", msg);
    exit(1);
}

static void *xmalloc(size_t n) {
    void *p = malloc(n ? n : 1);
    if (!p) die("out of memory");
    return p;
}

static void *xcalloc(size_t n, size_t sz) {
    void *p = calloc(n ? n : 1, sz ? sz : 1);
    if (!p) die("out of memory");
    return p;
}

static void *xrealloc(void *p, size_t n) {
    void *q = realloc(p, n ? n : 1);
    if (!q) die("out of memory");
    return q;
}

static void bi_init(BigInt *a) {
    a->sign = 0;
    a->len = 0;
    a->cap = 0;
    a->d = NULL;
}

static void bi_free(BigInt *a) {
    free(a->d);
    a->d = NULL;
    a->len = 0;
    a->cap = 0;
    a->sign = 0;
}

static void bi_reserve(BigInt *a, size_t need) {
    if (need > a->cap) {
        size_t ncap = a->cap ? a->cap : 4;
        while (ncap < need) ncap *= 2;
        a->d = (uint32_t *)xrealloc(a->d, ncap * sizeof(uint32_t));
        a->cap = ncap;
    }
}

static void bi_trim(BigInt *a) {
    while (a->len > 0 && a->d[a->len - 1] == 0) a->len--;
    if (a->len == 0) a->sign = 0;
}

static void bi_set_zero(BigInt *a) {
    a->sign = 0;
    a->len = 0;
}

static void bi_set_i64(BigInt *a, int64_t v) {
    if (v == 0) {
        bi_set_zero(a);
        return;
    }
    uint64_t u;
    if (v < 0) {
        a->sign = -1;
        u = (uint64_t)(-(v + 1)) + 1ULL;
    } else {
        a->sign = 1;
        u = (uint64_t)v;
    }
    bi_reserve(a, 3);
    a->len = 0;
    while (u > 0) {
        a->d[a->len++] = (uint32_t)(u & BI_MASK);
        u >>= BI_BITS;
    }
}

static void bi_copy(BigInt *dst, const BigInt *src) {
    if (dst == src) return;
    bi_reserve(dst, src->len);
    if (src->len) memcpy(dst->d, src->d, src->len * sizeof(uint32_t));
    dst->len = src->len;
    dst->sign = src->sign;
}

static void bi_swap(BigInt *a, BigInt *b) {
    BigInt t = *a;
    *a = *b;
    *b = t;
}

static int bi_cmp_abs(const BigInt *a, const BigInt *b) {
    if (a->len != b->len) return (a->len < b->len) ? -1 : 1;
    for (size_t i = a->len; i-- > 0;) {
        if (a->d[i] != b->d[i]) return (a->d[i] < b->d[i]) ? -1 : 1;
    }
    return 0;
}

static int bi_cmp(const BigInt *a, const BigInt *b) {
    if (a->sign != b->sign) return (a->sign < b->sign) ? -1 : 1;
    if (a->sign == 0) return 0;
    return a->sign * bi_cmp_abs(a, b);
}

static void bi_add_abs(BigInt *out, const BigInt *a, const BigInt *b) {
    size_t n = (a->len > b->len) ? a->len : b->len;
    BigInt res;
    bi_init(&res);
    bi_reserve(&res, n + 1);
    uint64_t carry = 0;
    for (size_t i = 0; i < n; i++) {
        uint64_t av = (i < a->len) ? a->d[i] : 0;
        uint64_t bv = (i < b->len) ? b->d[i] : 0;
        uint64_t s = av + bv + carry;
        res.d[i] = (uint32_t)(s & BI_MASK);
        carry = s >> BI_BITS;
    }
    res.len = n;
    if (carry) res.d[res.len++] = (uint32_t)carry;
    res.sign = (res.len > 0) ? 1 : 0;
    bi_free(out);
    *out = res;
}

/* Assumes |a| >= |b| */
static void bi_sub_abs(BigInt *out, const BigInt *a, const BigInt *b) {
    BigInt res;
    bi_init(&res);
    bi_reserve(&res, a->len);
    int64_t borrow = 0;
    for (size_t i = 0; i < a->len; i++) {
        int64_t av = (int64_t)a->d[i];
        int64_t bv = (i < b->len) ? (int64_t)b->d[i] : 0;
        int64_t diff = av - bv - borrow;
        if (diff < 0) {
            diff += (int64_t)BI_BASE;
            borrow = 1;
        } else {
            borrow = 0;
        }
        res.d[i] = (uint32_t)diff;
    }
    res.len = a->len;
    res.sign = 1;
    bi_trim(&res);
    bi_free(out);
    *out = res;
}

static void bi_add(BigInt *out, const BigInt *a, const BigInt *b) {
    if (a->sign == 0) { bi_copy(out, b); return; }
    if (b->sign == 0) { bi_copy(out, a); return; }
    if (a->sign == b->sign) {
        int s = a->sign;
        bi_add_abs(out, a, b);
        if (out->sign != 0) out->sign = s;
    } else {
        int c = bi_cmp_abs(a, b);
        if (c == 0) {
            bi_set_zero(out);
        } else if (c > 0) {
            int s = a->sign;
            bi_sub_abs(out, a, b);
            if (out->sign != 0) out->sign = s;
        } else {
            int s = b->sign;
            bi_sub_abs(out, b, a);
            if (out->sign != 0) out->sign = s;
        }
    }
}

static void bi_mul(BigInt *out, const BigInt *a, const BigInt *b) {
    if (a->sign == 0 || b->sign == 0) {
        bi_set_zero(out);
        return;
    }
    size_t n = a->len + b->len;
    BigInt res;
    bi_init(&res);
    res.d = (uint32_t *)xcalloc(n, sizeof(uint32_t));
    res.cap = n;
    res.len = n;
    for (size_t i = 0; i < a->len; i++) {
        uint64_t carry = 0;
        uint64_t ai = a->d[i];
        for (size_t j = 0; j < b->len; j++) {
            uint64_t cur = res.d[i + j] + ai * (uint64_t)b->d[j] + carry;
            res.d[i + j] = (uint32_t)(cur & BI_MASK);
            carry = cur >> BI_BITS;
        }
        size_t idx = i + b->len;
        while (carry) {
            uint64_t cur = res.d[idx] + carry;
            res.d[idx] = (uint32_t)(cur & BI_MASK);
            carry = cur >> BI_BITS;
            idx++;
        }
    }
    res.sign = a->sign * b->sign;
    bi_trim(&res);
    bi_free(out);
    *out = res;
}

static void bi_mul_u32_add(BigInt *a, uint32_t m, uint32_t add) {
    if (a->sign == 0) {
        if (add != 0) bi_set_i64(a, (int64_t)add);
        return;
    }
    uint64_t carry = add;
    for (size_t i = 0; i < a->len; i++) {
        uint64_t cur = (uint64_t)a->d[i] * (uint64_t)m + carry;
        a->d[i] = (uint32_t)(cur & BI_MASK);
        carry = cur >> BI_BITS;
    }
    if (carry) {
        bi_reserve(a, a->len + 1);
        a->d[a->len++] = (uint32_t)carry;
    }
}

static void bi_from_str(BigInt *out, const char *s, size_t n) {
    bi_set_zero(out);
    size_t i = 0;
    int neg = 0;
    while (i < n && isspace((unsigned char)s[i])) i++;
    if (i < n && s[i] == '-') { neg = 1; i++; }
    else if (i < n && s[i] == '+') { i++; }
    if (i >= n || !isdigit((unsigned char)s[i])) die("invalid integer string");
    while (i < n && isdigit((unsigned char)s[i])) {
        uint32_t chunk = 0, mult = 1;
        for (int k = 0; k < 9 && i < n && isdigit((unsigned char)s[i]); k++, i++) {
            chunk = chunk * 10U + (uint32_t)(s[i] - '0');
            mult *= 10U;
        }
        bi_mul_u32_add(out, mult, chunk);
    }
    while (i < n && isspace((unsigned char)s[i])) i++;
    if (i != n) die("trailing garbage or floating-point character in integer");
    if (out->sign != 0 && neg) out->sign = -1;
}

/* Shift right by k bits (in-place, k >= 0) */
static void bi_rshift_bits(BigInt *a, size_t k) {
    if (a->sign == 0 || k == 0) return;
    size_t limb_shift = k / BI_BITS;
    unsigned bit_shift = (unsigned)(k % BI_BITS);
    if (limb_shift >= a->len) {
        bi_set_zero(a);
        return;
    }
    size_t nlen = a->len - limb_shift;
    for (size_t i = 0; i < nlen; i++) {
        uint32_t lo = a->d[i + limb_shift] >> bit_shift;
        uint32_t hi = (bit_shift && (i + limb_shift + 1 < a->len))
                          ? ((a->d[i + limb_shift + 1] << (BI_BITS - bit_shift)) & BI_MASK)
                          : 0U;
        a->d[i] = lo | hi;
    }
    a->len = nlen;
    bi_trim(a);
}

static void bi_lshift_bits(BigInt *a, size_t k) {
    if (a->sign == 0 || k == 0) return;
    size_t limb_shift = k / BI_BITS;
    unsigned bit_shift = (unsigned)(k % BI_BITS);
    size_t nlen = a->len + limb_shift + (bit_shift ? 1 : 0);
    bi_reserve(a, nlen);
    if (bit_shift) {
        uint32_t carry = 0;
        for (size_t i = a->len; i-- > 0;) {
            uint32_t cur = a->d[i];
            if (i + 1 == a->len) {
                a->d[i + limb_shift + 1] = cur >> (BI_BITS - bit_shift);
            } else {
                a->d[i + limb_shift + 1] |= cur >> (BI_BITS - bit_shift);
            }
            a->d[i + limb_shift] = (cur << bit_shift) & BI_MASK;
            carry = 1;
        }
        (void)carry;
    } else {
        for (size_t i = a->len; i-- > 0;) {
            a->d[i + limb_shift] = a->d[i];
        }
    }
    for (size_t i = 0; i < limb_shift; i++) a->d[i] = 0;
    a->len = nlen;
    bi_trim(a);
}

static size_t bi_ctz(const BigInt *a) {
    if (a->sign == 0) return 0;
    size_t tz = 0;
    for (size_t i = 0; i < a->len; i++) {
        if (a->d[i] == 0) {
            tz += BI_BITS;
        } else {
            uint32_t x = a->d[i];
            while ((x & 1U) == 0U) { x >>= 1; tz++; }
            break;
        }
    }
    return tz;
}

static size_t bi_bitlen(const BigInt *a) {
    if (a->sign == 0) return 0;
    uint32_t top = a->d[a->len - 1];
    size_t bits = (a->len - 1) * BI_BITS;
    while (top) { top >>= 1; bits++; }
    return bits;
}

static int bi_get_bit(const BigInt *a, size_t idx) {
    size_t l = idx / BI_BITS;
    unsigned b = (unsigned)(idx % BI_BITS);
    if (l >= a->len) return 0;
    return (int)((a->d[l] >> b) & 1U);
}

static void bi_set_bit(BigInt *a, size_t idx) {
    size_t l = idx / BI_BITS;
    unsigned b = (unsigned)(idx % BI_BITS);
    if (l >= a->len) {
        bi_reserve(a, l + 1);
        for (size_t i = a->len; i <= l; i++) a->d[i] = 0;
        a->len = l + 1;
    }
    a->d[l] |= (1U << b);
    a->sign = 1;
}

/* Exact unsigned division: a = q * b + r (assumes a >= 0, b > 0) */
static void bi_divmod_abs(BigInt *q_out, BigInt *r_out, const BigInt *a, const BigInt *b) {
    if (b->sign == 0) die("BigInt division by zero");
    BigInt q, r, ba;
    bi_init(&q); bi_init(&r); bi_init(&ba);
    bi_copy(&ba, b); ba.sign = 1;

    if (a->sign == 0 || bi_cmp_abs(a, &ba) < 0) {
        bi_copy(&r, a);
        if (r.sign < 0) r.sign = 1;
        if (q_out) { bi_free(q_out); *q_out = q; } else bi_free(&q);
        if (r_out) { bi_free(r_out); *r_out = r; } else bi_free(&r);
        bi_free(&ba);
        return;
    }
    size_t bits = bi_bitlen(a);
    for (size_t i = bits; i-- > 0;) {
        bi_lshift_bits(&r, 1);
        if (bi_get_bit(a, i)) {
            if (r.sign == 0) bi_set_i64(&r, 1);
            else r.d[0] |= 1U;
        }
        if (bi_cmp_abs(&r, &ba) >= 0) {
            bi_sub_abs(&r, &r, &ba);
            bi_set_bit(&q, i);
        }
    }
    if (q_out) { bi_free(q_out); *q_out = q; } else bi_free(&q);
    if (r_out) { bi_free(r_out); *r_out = r; } else bi_free(&r);
    bi_free(&ba);
}

static void bi_div_exact(BigInt *out, const BigInt *a, const BigInt *b) {
    BigInt q, r;
    bi_init(&q); bi_init(&r);
    int s = a->sign * b->sign;
    bi_divmod_abs(&q, &r, a, b);
    if (r.sign != 0) die("bi_div_exact remainder != 0");
    if (q.sign != 0) q.sign = s;
    bi_free(&r);
    bi_free(out);
    *out = q;
}

static void bi_gcd(BigInt *out, const BigInt *a, const BigInt *b) {
    if (a->sign == 0) { bi_copy(out, b); if (out->sign < 0) out->sign = 1; return; }
    if (b->sign == 0) { bi_copy(out, a); if (out->sign < 0) out->sign = 1; return; }
    BigInt u, v;
    bi_init(&u); bi_init(&v);
    bi_copy(&u, a); u.sign = 1;
    bi_copy(&v, b); v.sign = 1;
    size_t tu = bi_ctz(&u);
    size_t tv = bi_ctz(&v);
    size_t shift = (tu < tv) ? tu : tv;
    bi_rshift_bits(&u, tu);
    bi_rshift_bits(&v, tv);
    while (v.sign != 0) {
        bi_rshift_bits(&v, bi_ctz(&v));
        if (bi_cmp_abs(&u, &v) > 0) bi_swap(&u, &v);
        bi_sub_abs(&v, &v, &u);
    }
    bi_lshift_bits(&u, shift);
    bi_free(&v);
    bi_free(out);
    *out = u;
}

/* =========================================================================
 * 2. Exact Arbitrary-Precision Rational (BigRat)
 * ========================================================================= */

typedef struct {
    BigInt num;
    BigInt den; /* always > 0 */
} BigRat;

static void bq_init(BigRat *q) {
    bi_init(&q->num);
    bi_init(&q->den);
    bi_set_i64(&q->den, 1);
}

static void bq_free(BigRat *q) {
    bi_free(&q->num);
    bi_free(&q->den);
}

static void bq_norm(BigRat *q) {
    if (q->den.sign == 0) die("rational zero denominator");
    if (q->den.sign < 0) {
        q->num.sign = -q->num.sign;
        q->den.sign = 1;
    }
    if (q->num.sign == 0) {
        bi_set_i64(&q->den, 1);
        return;
    }
    if (q->den.len == 1 && q->den.d[0] == 1) return;
    BigInt g;
    bi_init(&g);
    bi_gcd(&g, &q->num, &q->den);
    if (!(g.len == 1 && g.d[0] == 1)) {
        bi_div_exact(&q->num, &q->num, &g);
        bi_div_exact(&q->den, &q->den, &g);
    }
    bi_free(&g);
}

static void bq_set_i64(BigRat *q, int64_t n, int64_t d) {
    bi_set_i64(&q->num, n);
    bi_set_i64(&q->den, d);
    bq_norm(q);
}

static void bq_copy(BigRat *dst, const BigRat *src) {
    if (dst == src) return;
    bi_copy(&dst->num, &src->num);
    bi_copy(&dst->den, &src->den);
}

static void bq_neg(BigRat *out, const BigRat *a) {
    bq_copy(out, a);
    out->num.sign = -out->num.sign;
}

static void bq_abs(BigRat *out, const BigRat *a) {
    bq_copy(out, a);
    if (out->num.sign < 0) out->num.sign = 1;
}

static void bq_from_str(BigRat *q, const char *s) {
    const char *slash = strchr(s, '/');
    if (!slash) {
        bi_from_str(&q->num, s, strlen(s));
        bi_set_i64(&q->den, 1);
    } else {
        bi_from_str(&q->num, s, (size_t)(slash - s));
        bi_from_str(&q->den, slash + 1, strlen(slash + 1));
        if (q->den.sign <= 0) die("non-positive rational denominator");
    }
    bq_norm(q);
}

static int bq_cmp(const BigRat *a, const BigRat *b) {
    if (a->num.sign != b->num.sign) return (a->num.sign < b->num.sign) ? -1 : 1;
    if (a->num.sign == 0) return 0;
    BigInt lhs, rhs;
    bi_init(&lhs); bi_init(&rhs);
    bi_mul(&lhs, &a->num, &b->den);
    bi_mul(&rhs, &b->num, &a->den);
    int c = bi_cmp(&lhs, &rhs);
    bi_free(&lhs); bi_free(&rhs);
    return c;
}

static int bq_eq(const BigRat *a, const BigRat *b) {
    return bq_cmp(a, b) == 0;
}

static void bq_add(BigRat *out, const BigRat *a, const BigRat *b) {
    if (a->num.sign == 0) { bq_copy(out, b); return; }
    if (b->num.sign == 0) { bq_copy(out, a); return; }
    BigInt t1, t2, num, den;
    bi_init(&t1); bi_init(&t2); bi_init(&num); bi_init(&den);
    bi_mul(&t1, &a->num, &b->den);
    bi_mul(&t2, &b->num, &a->den);
    bi_add(&num, &t1, &t2);
    bi_mul(&den, &a->den, &b->den);
    bi_free(&t1); bi_free(&t2);
    bi_free(&out->num); bi_free(&out->den);
    out->num = num;
    out->den = den;
    bq_norm(out);
}

static void bq_sub(BigRat *out, const BigRat *a, const BigRat *b) {
    BigRat nb;
    bq_init(&nb);
    bq_neg(&nb, b);
    bq_add(out, a, &nb);
    bq_free(&nb);
}

static void bq_mul(BigRat *out, const BigRat *a, const BigRat *b) {
    if (a->num.sign == 0 || b->num.sign == 0) {
        bq_set_i64(out, 0, 1);
        return;
    }
    BigInt num, den;
    bi_init(&num); bi_init(&den);
    bi_mul(&num, &a->num, &b->num);
    bi_mul(&den, &a->den, &b->den);
    bi_free(&out->num); bi_free(&out->den);
    out->num = num;
    out->den = den;
    bq_norm(out);
}

static void bq_div(BigRat *out, const BigRat *a, const BigRat *b) {
    if (b->num.sign == 0) die("BigRat division by zero");
    if (a->num.sign == 0) {
        bq_set_i64(out, 0, 1);
        return;
    }
    BigInt num, den;
    bi_init(&num); bi_init(&den);
    bi_mul(&num, &a->num, &b->den);
    bi_mul(&den, &a->den, &b->num);
    bi_free(&out->num); bi_free(&out->den);
    out->num = num;
    out->den = den;
    bq_norm(out);
}

/* =========================================================================
 * 3. Minimal Zero-Float JSON Parser
 * ========================================================================= */

typedef enum { J_NULL, J_BOOL, J_INT, J_STR, J_ARR, J_OBJ } JType;

typedef struct JVal JVal;

typedef struct {
    char *key;
    JVal *val;
} JKV;

struct JVal {
    JType type;
    int bval;
    int64_t ival;
    char *sval;
    JVal **items;
    size_t len;
    JKV *kvs;
};

typedef struct {
    const char *s;
    size_t i;
    size_t n;
} JParse;

static void j_free(JVal *v) {
    if (!v) return;
    if (v->type == J_STR) free(v->sval);
    else if (v->type == J_ARR) {
        for (size_t i = 0; i < v->len; i++) j_free(v->items[i]);
        free(v->items);
    } else if (v->type == J_OBJ) {
        for (size_t i = 0; i < v->len; i++) {
            free(v->kvs[i].key);
            j_free(v->kvs[i].val);
        }
        free(v->kvs);
    }
    free(v);
}

static void j_ws(JParse *p) {
    while (p->i < p->n && isspace((unsigned char)p->s[p->i])) p->i++;
}

static char *j_parse_raw_str(JParse *p) {
    if (p->i >= p->n || p->s[p->i] != '"') die("expected JSON string");
    p->i++;
    size_t cap = 64, len = 0;
    char *buf = (char *)xmalloc(cap);
    while (p->i < p->n) {
        char c = p->s[p->i++];
        if (c == '"') {
            buf[len] = '\0';
            return buf;
        }
        if (c == '\\') {
            if (p->i >= p->n) die("unterminated JSON escape");
            char e = p->s[p->i++];
            if (e == 'n') c = '\n';
            else if (e == 't') c = '\t';
            else if (e == 'r') c = '\r';
            else c = e;
        }
        if (len + 2 > cap) {
            cap *= 2;
            buf = (char *)xrealloc(buf, cap);
        }
        buf[len++] = c;
    }
    die("unterminated JSON string");
    return NULL;
}

static JVal *j_parse_val(JParse *p);

static JVal *j_parse_val(JParse *p) {
    j_ws(p);
    if (p->i >= p->n) die("unexpected EOF in JSON");
    char c = p->s[p->i];
    JVal *v = (JVal *)xcalloc(1, sizeof(JVal));
    if (c == '"') {
        v->type = J_STR;
        v->sval = j_parse_raw_str(p);
        return v;
    }
    if (c == '[') {
        v->type = J_ARR;
        p->i++;
        j_ws(p);
        if (p->i < p->n && p->s[p->i] == ']') { p->i++; return v; }
        size_t cap = 8;
        v->items = (JVal **)xmalloc(cap * sizeof(JVal *));
        while (1) {
            if (v->len == cap) {
                cap *= 2;
                v->items = (JVal **)xrealloc(v->items, cap * sizeof(JVal *));
            }
            v->items[v->len++] = j_parse_val(p);
            j_ws(p);
            if (p->i < p->n && p->s[p->i] == ',') { p->i++; continue; }
            if (p->i < p->n && p->s[p->i] == ']') { p->i++; return v; }
            die("expected ',' or ']' in JSON array");
        }
    }
    if (c == '{') {
        v->type = J_OBJ;
        p->i++;
        j_ws(p);
        if (p->i < p->n && p->s[p->i] == '}') { p->i++; return v; }
        size_t cap = 8;
        v->kvs = (JKV *)xmalloc(cap * sizeof(JKV));
        while (1) {
            j_ws(p);
            char *k = j_parse_raw_str(p);
            j_ws(p);
            if (p->i >= p->n || p->s[p->i] != ':') die("expected ':' in JSON object");
            p->i++;
            JVal *val = j_parse_val(p);
            if (v->len == cap) {
                cap *= 2;
                v->kvs = (JKV *)xrealloc(v->kvs, cap * sizeof(JKV));
            }
            v->kvs[v->len].key = k;
            v->kvs[v->len].val = val;
            v->len++;
            j_ws(p);
            if (p->i < p->n && p->s[p->i] == ',') { p->i++; continue; }
            if (p->i < p->n && p->s[p->i] == '}') { p->i++; return v; }
            die("expected ',' or '}' in JSON object");
        }
    }
    if (c == 't' && p->i + 4 <= p->n && memcmp(p->s + p->i, "true", 4) == 0) {
        v->type = J_BOOL; v->bval = 1; p->i += 4; return v;
    }
    if (c == 'f' && p->i + 5 <= p->n && memcmp(p->s + p->i, "false", 5) == 0) {
        v->type = J_BOOL; v->bval = 0; p->i += 5; return v;
    }
    if (c == 'n' && p->i + 4 <= p->n && memcmp(p->s + p->i, "null", 4) == 0) {
        v->type = J_NULL; p->i += 4; return v;
    }
    /* Integer literal (reject floats!) */
    v->type = J_INT;
    int neg = 0;
    if (c == '-') { neg = 1; p->i++; }
    if (p->i >= p->n || !isdigit((unsigned char)p->s[p->i])) die("invalid JSON token");
    int64_t acc = 0;
    while (p->i < p->n && isdigit((unsigned char)p->s[p->i])) {
        acc = acc * 10 + (int64_t)(p->s[p->i] - '0');
        p->i++;
    }
    if (p->i < p->n && (p->s[p->i] == '.' || p->s[p->i] == 'e' || p->s[p->i] == 'E')) {
        die("forbidden floating-point literal in JSON");
    }
    v->ival = neg ? -acc : acc;
    return v;
}

static JVal *j_load_file(const char *path) {
    FILE *fp = fopen(path, "rb");
    if (!fp) {
        fprintf(stderr, "Cannot open file: %s\n", path);
        die("file open failed");
    }
    fseek(fp, 0, SEEK_END);
    long sz = ftell(fp);
    if (sz < 0) die("ftell failed");
    fseek(fp, 0, SEEK_SET);
    char *buf = (char *)xmalloc((size_t)sz + 1);
    if (fread(buf, 1, (size_t)sz, fp) != (size_t)sz) die("fread failed");
    buf[sz] = '\0';
    fclose(fp);
    JParse p;
    p.s = buf;
    p.i = 0;
    p.n = (size_t)sz;
    JVal *root = j_parse_val(&p);
    free(buf);
    return root;
}

static JVal *j_get(const JVal *obj, const char *key) {
    if (!obj || obj->type != J_OBJ) die("expected JSON object");
    for (size_t i = 0; i < obj->len; i++) {
        if (strcmp(obj->kvs[i].key, key) == 0) return obj->kvs[i].val;
    }
    return NULL;
}

static JVal *j_req(const JVal *obj, const char *key) {
    JVal *v = j_get(obj, key);
    if (!v) {
        fprintf(stderr, "Missing JSON key: %s\n", key);
        die("missing JSON key");
    }
    return v;
}

static void j_to_bq(BigRat *out, const JVal *v) {
    if (v->type == J_STR) bq_from_str(out, v->sval);
    else if (v->type == J_INT) bq_set_i64(out, v->ival, 1);
    else die("expected rational string or int");
}

/* =========================================================================
 * 4. Exact Rational Matrix & Pivoted LDL^T
 * ========================================================================= */

static BigRat *mat_alloc(size_t n) {
    BigRat *m = (BigRat *)xmalloc(n * n * sizeof(BigRat));
    for (size_t i = 0; i < n * n; i++) bq_init(&m[i]);
    return m;
}

static void mat_free(BigRat *m, size_t n) {
    for (size_t i = 0; i < n * n; i++) bq_free(&m[i]);
    free(m);
}

static void verify_psd_ldlt(const BigRat *M, size_t n, const char *label) {
    for (size_t i = 0; i < n; i++) {
        for (size_t j = i + 1; j < n; j++) {
            if (!bq_eq(&M[i * n + j], &M[j * n + i])) {
                fprintf(stderr, "%s: asymmetric at (%zu,%zu)\n", label, i, j);
                die("asymmetric matrix");
            }
        }
    }
    BigRat *A = mat_alloc(n);
    BigRat *L = mat_alloc(n);
    BigRat *D = (BigRat *)xmalloc(n * sizeof(BigRat));
    BigRat *rowk = (BigRat *)xmalloc(n * sizeof(BigRat));
    size_t *perm = (size_t *)xmalloc(n * sizeof(size_t));
    for (size_t i = 0; i < n; i++) {
        perm[i] = i;
        bq_init(&D[i]);
        bq_init(&rowk[i]);
        for (size_t j = 0; j < n; j++) {
            bq_copy(&A[i * n + j], &M[i * n + j]);
            if (i == j) bq_set_i64(&L[i * n + j], 1, 1);
        }
    }

    BigRat zero; bq_init(&zero);
    for (size_t k = 0; k < n; k++) {
        size_t best = k;
        for (size_t i = k; i < n; i++) {
            if (bq_cmp(&A[i * n + i], &A[best * n + best]) > 0) best = i;
        }
        if (bq_cmp(&A[best * n + best], &zero) < 0) {
            fprintf(stderr, "%s: negative diagonal pivot at step %zu\n", label, k);
            die("matrix not PSD (negative pivot)");
        }
        if (best != k) {
            for (size_t j = 0; j < n; j++) {
                BigRat tmp = A[k * n + j];
                A[k * n + j] = A[best * n + j];
                A[best * n + j] = tmp;
            }
            for (size_t i = 0; i < n; i++) {
                BigRat tmp = A[i * n + k];
                A[i * n + k] = A[i * n + best];
                A[i * n + best] = tmp;
            }
            for (size_t j = 0; j < k; j++) {
                BigRat tmp = L[k * n + j];
                L[k * n + j] = L[best * n + j];
                L[best * n + j] = tmp;
            }
            size_t tp = perm[k]; perm[k] = perm[best]; perm[best] = tp;
        }
        if (A[k * n + k].num.sign == 0) {
            for (size_t i = k; i < n; i++) {
                for (size_t j = k; j < n; j++) {
                    if (A[i * n + j].num.sign != 0) {
                        fprintf(stderr, "%s: zero pivot with nonzero entry (%zu,%zu)\n", label, i, j);
                        die("matrix not PSD (indefinite zero pivot)");
                    }
                }
            }
            break;
        }
        bq_copy(&D[k], &A[k * n + k]);
        for (size_t j = 0; j < n; j++) bq_copy(&rowk[j], &A[k * n + j]);
        BigRat lik, prod;
        bq_init(&lik); bq_init(&prod);
        for (size_t i = k + 1; i < n; i++) {
            bq_div(&lik, &rowk[i], &D[k]);
            bq_copy(&L[i * n + k], &lik);
            bq_set_i64(&A[i * n + k], 0, 1);
            bq_set_i64(&A[k * n + i], 0, 1);
            for (size_t j = k + 1; j < n; j++) {
                bq_mul(&prod, &lik, &rowk[j]);
                bq_sub(&A[i * n + j], &A[i * n + j], &prod);
            }
        }
        bq_free(&lik); bq_free(&prod);
    }

    /* Exact reconstruction check: L D L^T == P M P^T */
    BigRat acc, t1, t2;
    bq_init(&acc); bq_init(&t1); bq_init(&t2);
    for (size_t i = 0; i < n; i++) {
        for (size_t j = 0; j < n; j++) {
            bq_set_i64(&acc, 0, 1);
            for (size_t k = 0; k < n; k++) {
                if (D[k].num.sign != 0) {
                    bq_mul(&t1, &L[i * n + k], &D[k]);
                    bq_mul(&t2, &t1, &L[j * n + k]);
                    bq_add(&acc, &acc, &t2);
                }
            }
            if (!bq_eq(&acc, &M[perm[i] * n + perm[j]])) {
                fprintf(stderr, "%s: LDL^T reconstruction mismatch at (%zu,%zu)\n", label, i, j);
                die("LDL^T reconstruction failed");
            }
        }
    }
    bq_free(&acc); bq_free(&t1); bq_free(&t2); bq_free(&zero);
    for (size_t i = 0; i < n; i++) { bq_free(&D[i]); bq_free(&rowk[i]); }
    free(D); free(rowk); free(perm);
    mat_free(A, n); mat_free(L, n);
}

static void add_scaled_interp(BigRat *S, size_t d, const BigRat *q, const BigRat *lam,
                              const BigRat *xi, const BigRat *xj,
                              const BigRat *gi, const BigRat *gj) {
    if (lam->num.sign == 0) return;
    BigRat one, half, onemq, c, cq, neg_half, neg_c, neg_cq;
    bq_init(&one); bq_init(&half); bq_init(&onemq);
    bq_init(&c); bq_init(&cq); bq_init(&neg_half); bq_init(&neg_c); bq_init(&neg_cq);
    bq_set_i64(&one, 1, 1);
    bq_set_i64(&half, 1, 2);
    bq_sub(&onemq, &one, q);
    bq_div(&c, &half, &onemq);
    bq_mul(&cq, &c, q);
    bq_neg(&neg_half, &half);
    bq_neg(&neg_c, &c);
    bq_neg(&neg_cq, &cq);

    BigRat *dx = (BigRat *)xmalloc(d * sizeof(BigRat));
    BigRat *dg = (BigRat *)xmalloc(d * sizeof(BigRat));
    for (size_t a = 0; a < d; a++) {
        bq_init(&dx[a]); bq_init(&dg[a]);
        bq_sub(&dx[a], &xi[a], &xj[a]);
        bq_sub(&dg[a], &gi[a], &gj[a]);
    }
    BigRat p1, p2, s1, t1, t2, t3, t4, sum, scaled;
    bq_init(&p1); bq_init(&p2); bq_init(&s1);
    bq_init(&t1); bq_init(&t2); bq_init(&t3); bq_init(&t4);
    bq_init(&sum); bq_init(&scaled);

    for (size_t a = 0; a < d; a++) {
        for (size_t b = 0; b < d; b++) {
            bq_mul(&p1, &gj[a], &dx[b]);
            bq_mul(&p2, &dx[a], &gj[b]);
            bq_add(&s1, &p1, &p2);
            bq_mul(&t1, &neg_half, &s1);

            bq_mul(&p1, &dg[a], &dg[b]);
            bq_mul(&t2, &neg_c, &p1);

            bq_mul(&p1, &dx[a], &dx[b]);
            bq_mul(&t3, &neg_cq, &p1);

            bq_mul(&p1, &dg[a], &dx[b]);
            bq_mul(&p2, &dx[a], &dg[b]);
            bq_add(&s1, &p1, &p2);
            bq_mul(&t4, &cq, &s1);

            bq_add(&sum, &t1, &t2);
            bq_add(&sum, &sum, &t3);
            bq_add(&sum, &sum, &t4);
            bq_mul(&scaled, lam, &sum);
            bq_sub(&S[a * d + b], &S[a * d + b], &scaled);
        }
    }
    for (size_t a = 0; a < d; a++) { bq_free(&dx[a]); bq_free(&dg[a]); }
    free(dx); free(dg);
    bq_free(&p1); bq_free(&p2); bq_free(&s1);
    bq_free(&t1); bq_free(&t2); bq_free(&t3); bq_free(&t4);
    bq_free(&sum); bq_free(&scaled);
    bq_free(&one); bq_free(&half); bq_free(&onemq);
    bq_free(&c); bq_free(&cq); bq_free(&neg_half); bq_free(&neg_c); bq_free(&neg_cq);
}

static void verify_gd_sos(const BigRat *q, const BigRat *c1, const JVal *sos, const char *label) {
    BigRat zero, one, two, four, h0, r, sig, tau, nq, onemq, onepq, lhs, rhs, t1, t2, t3;
    bq_init(&zero); bq_init(&one); bq_init(&two); bq_init(&four);
    bq_init(&h0); bq_init(&r); bq_init(&sig); bq_init(&tau);
    bq_init(&nq); bq_init(&onemq); bq_init(&onepq);
    bq_init(&lhs); bq_init(&rhs); bq_init(&t1); bq_init(&t2); bq_init(&t3);
    bq_set_i64(&one, 1, 1);
    bq_set_i64(&two, 2, 1);
    bq_set_i64(&four, 4, 1);

    if (bq_cmp(q, &zero) > 0) die("GD SOS: q > 0");
    bq_sub(&onemq, &one, q);
    bq_add(&onepq, &one, q);
    bq_neg(&nq, q);
    bq_sub(&lhs, &two, q);
    bq_mul(&rhs, &onemq, c1);
    if (bq_cmp(&lhs, &rhs) >= 0) {
        fprintf(stderr, "%s: Branch 1 dominance failed\n", label);
        die("GD Branch 1 failed");
    }

    j_to_bq(&h0, j_req(sos, "h0"));
    j_to_bq(&r, j_req(sos, "r"));
    j_to_bq(&sig, j_req(sos, "sig"));
    j_to_bq(&tau, j_req(sos, "tau"));
    if (r.num.sign <= 0 || sig.num.sign <= 0 || tau.num.sign <= 0) {
        fprintf(stderr, "%s: GD SOS witnesses not strictly positive\n", label);
        die("GD SOS witness non-positive");
    }

    /* r == 2*(1+q) + 2*(-q)*h0 */
    bq_mul(&t1, &two, &onepq);
    bq_mul(&t2, &two, &nq);
    bq_mul(&t2, &t2, &h0);
    bq_add(&rhs, &t1, &t2);
    if (!bq_eq(&r, &rhs)) die("GD SOS r identity mismatch");

    /* sig == -(4 + c1*(1+q)) - (-q)*h0^2 + 2*r*h0 */
    bq_mul(&t1, c1, &onepq);
    bq_add(&t1, &four, &t1);
    bq_neg(&t1, &t1);
    bq_mul(&t2, &h0, &h0);
    bq_mul(&t2, &nq, &t2);
    bq_sub(&rhs, &t1, &t2);
    bq_mul(&t3, &two, &r);
    bq_mul(&t3, &t3, &h0);
    bq_add(&rhs, &rhs, &t3);
    if (!bq_eq(&sig, &rhs)) die("GD SOS sig identity mismatch");

    /* tau == 2*c1 - r*h0^2 */
    bq_mul(&t1, &two, c1);
    bq_mul(&t2, &h0, &h0);
    bq_mul(&t2, &r, &t2);
    bq_sub(&rhs, &t1, &t2);
    if (!bq_eq(&tau, &rhs)) die("GD SOS tau identity mismatch");

    bq_free(&zero); bq_free(&one); bq_free(&two); bq_free(&four);
    bq_free(&h0); bq_free(&r); bq_free(&sig); bq_free(&tau);
    bq_free(&nq); bq_free(&onemq); bq_free(&onepq);
    bq_free(&lhs); bq_free(&rhs); bq_free(&t1); bq_free(&t2); bq_free(&t3);
}

/* =========================================================================
 * 5. Discrete Certificate Verifiers (GD & HB)
 * ========================================================================= */

static void verify_discrete_gd(const JVal *cert) {
    const char *name = j_req(cert, "name")->sval;
    size_t T = (size_t)j_req(cert, "period_T")->ival;
    size_t d = T + 1;
    BigRat q, c1, p, zero, one, two, sumv, c1_calc, T_q;
    bq_init(&q); bq_init(&c1); bq_init(&p); bq_init(&zero);
    bq_init(&one); bq_init(&two); bq_init(&sumv); bq_init(&c1_calc); bq_init(&T_q);
    bq_set_i64(&one, 1, 1); bq_set_i64(&two, 2, 1); bq_set_i64(&T_q, (int64_t)T, 1);

    j_to_bq(&q, j_req(cert, "q"));
    j_to_bq(&c1, j_req(cert, "c1_exact"));
    j_to_bq(&p, j_req(cert, "p_exact"));
    if (p.num.sign < 0) die("GD cert: p < 0");

    JVal *jsteps = j_req(cert, "steps");
    JVal *jv = j_req(cert, "v");
    JVal *jpairs = j_req(cert, "pairs");
    JVal *jlam = j_req(cert, "lam");
    if (jsteps->len != T || jv->len != d || jpairs->len != jlam->len) die("GD cert: dimension mismatch");

    BigRat *steps = (BigRat *)xmalloc(T * sizeof(BigRat));
    BigRat *v = (BigRat *)xmalloc(d * sizeof(BigRat));
    BigRat *bal = (BigRat *)xmalloc(d * sizeof(BigRat));
    for (size_t k = 0; k < T; k++) { bq_init(&steps[k]); j_to_bq(&steps[k], jsteps->items[k]); }
    for (size_t k = 0; k < d; k++) {
        bq_init(&v[k]); j_to_bq(&v[k], jv->items[k]);
        if (v[k].num.sign < 0) die("GD cert: negative v");
        bq_add(&sumv, &sumv, &v[k]);
        bq_init(&bal[k]);
    }
    bq_mul(&c1_calc, &two, &sumv);
    bq_div(&c1_calc, &c1_calc, &T_q);
    if (!bq_eq(&c1, &c1_calc)) die("GD cert: c1 != (2/T)*sum(v)");

    BigRat *lam = (BigRat *)xmalloc(jlam->len * sizeof(BigRat));
    for (size_t r = 0; r < jlam->len; r++) {
        bq_init(&lam[r]);
        j_to_bq(&lam[r], jlam->items[r]);
        if (lam[r].num.sign < 0) die("GD cert: negative lambda");
        size_t i = (size_t)jpairs->items[r]->items[0]->ival;
        size_t j = (size_t)jpairs->items[r]->items[1]->ival;
        bq_add(&bal[i], &bal[i], &lam[r]);
        bq_sub(&bal[j], &bal[j], &lam[r]);
    }
    for (size_t k = 0; k < d; k++) {
        BigRat expected; bq_init(&expected);
        if (k == 0) bq_set_i64(&expected, 1, 1);
        else if (k == T) bq_set_i64(&expected, -1, 1);
        if (!bq_eq(&bal[k], &expected)) die("GD cert: f-flow balance mismatch");
        bq_free(&expected);
    }

    BigRat *X = mat_alloc(d);
    BigRat *G = mat_alloc(d);
    for (size_t k = 0; k < T; k++) {
        for (size_t j = 0; j < d; j++) bq_copy(&X[(k + 1) * d + j], &X[k * d + j]);
        bq_sub(&X[(k + 1) * d + k], &X[(k + 1) * d + k], &steps[k]);
    }
    for (size_t k = 0; k < d; k++) bq_set_i64(&G[k * d + k], 1, 1);

    BigRat *S = mat_alloc(d);
    bq_add(&S[0], &S[0], &p);
    bq_sub(&S[T * d + T], &S[T * d + T], &p);
    for (size_t k = 0; k < d; k++) bq_sub(&S[k * d + k], &S[k * d + k], &v[k]);
    for (size_t r = 0; r < jlam->len; r++) {
        size_t i = (size_t)jpairs->items[r]->items[0]->ival;
        size_t j = (size_t)jpairs->items[r]->items[1]->ival;
        add_scaled_interp(S, d, &q, &lam[r], &X[i * d], &X[j * d], &G[i * d], &G[j * d]);
    }

    verify_psd_ldlt(S, d, name);
    verify_gd_sos(&q, &c1, j_req(cert, "gd_sos"), name);

    mat_free(X, d); mat_free(G, d); mat_free(S, d);
    for (size_t k = 0; k < T; k++) bq_free(&steps[k]);
    for (size_t k = 0; k < d; k++) { bq_free(&v[k]); bq_free(&bal[k]); }
    for (size_t r = 0; r < jlam->len; r++) bq_free(&lam[r]);
    free(steps); free(v); free(bal); free(lam);
    bq_free(&q); bq_free(&c1); bq_free(&p); bq_free(&zero);
    bq_free(&one); bq_free(&two); bq_free(&sumv); bq_free(&c1_calc); bq_free(&T_q);
}

static int verify_discrete_hb(const JVal *cert) {
    const char *name = j_req(cert, "name")->sval;
    size_t T = (size_t)j_req(cert, "period_T")->ival;
    size_t n_nodes = T + 2;
    size_t d = T + 3;
    BigRat q, c1, cf, one, two, omcf, sumv, c1_calc, T_q;
    bq_init(&q); bq_init(&c1); bq_init(&cf); bq_init(&one);
    bq_init(&two); bq_init(&omcf); bq_init(&sumv); bq_init(&c1_calc); bq_init(&T_q);
    bq_set_i64(&one, 1, 1); bq_set_i64(&two, 2, 1); bq_set_i64(&T_q, (int64_t)T, 1);

    j_to_bq(&q, j_req(cert, "q"));
    j_to_bq(&c1, j_req(cert, "c1_exact"));
    j_to_bq(&cf, j_req(cert, "cf"));
    bq_sub(&omcf, &one, &cf);
    if (cf.num.sign < 0 || omcf.num.sign < 0) die("HB cert: cf out of [0, 1]");

    JVal *jalphas = j_req(cert, "alphas");
    JVal *jbetas = j_req(cert, "betas");
    JVal *jv = j_req(cert, "v");
    JVal *jPup = j_req(cert, "P_upper");
    JVal *jpairs = j_req(cert, "pairs");
    JVal *jlam = j_req(cert, "lam");
    if (jalphas->len != T || jbetas->len != T || jv->len != n_nodes ||
        jPup->len != 6 || jpairs->len != jlam->len) die("HB cert: dimension mismatch");

    BigRat *alphas = (BigRat *)xmalloc(T * sizeof(BigRat));
    BigRat *betas = (BigRat *)xmalloc(T * sizeof(BigRat));
    for (size_t k = 0; k < T; k++) {
        bq_init(&alphas[k]); bq_init(&betas[k]);
        j_to_bq(&alphas[k], jalphas->items[k]);
        j_to_bq(&betas[k], jbetas->items[k]);
    }
    BigRat *v = (BigRat *)xmalloc(n_nodes * sizeof(BigRat));
    BigRat *bal = (BigRat *)xmalloc(n_nodes * sizeof(BigRat));
    BigRat *rhs = (BigRat *)xmalloc(n_nodes * sizeof(BigRat));
    for (size_t k = 0; k < n_nodes; k++) {
        bq_init(&v[k]); j_to_bq(&v[k], jv->items[k]);
        if (v[k].num.sign < 0) die("HB cert: negative v");
        bq_add(&sumv, &sumv, &v[k]);
        bq_init(&bal[k]); bq_init(&rhs[k]);
    }
    bq_add(&rhs[0], &rhs[0], &cf);
    bq_add(&rhs[1], &rhs[1], &omcf);
    bq_sub(&rhs[T], &rhs[T], &cf);
    bq_sub(&rhs[T + 1], &rhs[T + 1], &omcf);

    bq_mul(&c1_calc, &two, &sumv);
    bq_div(&c1_calc, &c1_calc, &T_q);
    if (!bq_eq(&c1, &c1_calc)) die("HB cert: c1 mismatch");

    BigRat *lam = (BigRat *)xmalloc(jlam->len * sizeof(BigRat));
    for (size_t r = 0; r < jlam->len; r++) {
        bq_init(&lam[r]); j_to_bq(&lam[r], jlam->items[r]);
        if (lam[r].num.sign < 0) die("HB cert: negative lambda");
        size_t i = (size_t)jpairs->items[r]->items[0]->ival;
        size_t j = (size_t)jpairs->items[r]->items[1]->ival;
        bq_add(&bal[i], &bal[i], &lam[r]);
        bq_sub(&bal[j], &bal[j], &lam[r]);
    }
    for (size_t k = 0; k < n_nodes; k++) {
        if (!bq_eq(&bal[k], &rhs[k])) die("HB cert: f-flow balance mismatch");
    }

    BigRat *P = mat_alloc(3);
    j_to_bq(&P[0], jPup->items[0]);
    j_to_bq(&P[1], jPup->items[1]); bq_copy(&P[3], &P[1]);
    j_to_bq(&P[2], jPup->items[2]); bq_copy(&P[6], &P[2]);
    j_to_bq(&P[4], jPup->items[3]);
    j_to_bq(&P[5], jPup->items[4]); bq_copy(&P[7], &P[5]);
    j_to_bq(&P[8], jPup->items[5]);
    verify_psd_ldlt(P, 3, name);

    BigRat *X = (BigRat *)xmalloc(n_nodes * d * sizeof(BigRat));
    BigRat *G = (BigRat *)xmalloc(n_nodes * d * sizeof(BigRat));
    BigRat *dprev = (BigRat *)xmalloc(d * sizeof(BigRat));
    BigRat *dnext = (BigRat *)xmalloc(d * sizeof(BigRat));
    for (size_t i = 0; i < n_nodes * d; i++) { bq_init(&X[i]); bq_init(&G[i]); }
    for (size_t j = 0; j < d; j++) { bq_init(&dprev[j]); bq_init(&dnext[j]); }
    bq_set_i64(&X[0], -1, 1); /* X[0] = -e_0; X[1] = 0 */
    bq_set_i64(&dprev[0], 1, 1);
    for (size_t k = 0; k < n_nodes; k++) bq_set_i64(&G[k * d + k + 1], 1, 1);

    BigRat t1, t2; bq_init(&t1); bq_init(&t2);
    for (size_t k = 0; k < T; k++) {
        for (size_t j = 0; j < d; j++) {
            bq_mul(&dnext[j], &betas[k], &dprev[j]);
        }
        bq_sub(&dnext[k + 2], &dnext[k + 2], &alphas[k]);
        for (size_t j = 0; j < d; j++) {
            bq_add(&X[(k + 2) * d + j], &X[(k + 1) * d + j], &dnext[j]);
            bq_copy(&dprev[j], &dnext[j]);
        }
    }

    BigRat *U0 = (BigRat *)xmalloc(3 * d * sizeof(BigRat));
    BigRat *UT = (BigRat *)xmalloc(3 * d * sizeof(BigRat));
    for (size_t i = 0; i < 3 * d; i++) { bq_init(&U0[i]); bq_init(&UT[i]); }
    bq_set_i64(&U0[0], 1, 1);
    for (size_t j = 0; j < d; j++) {
        bq_copy(&U0[1 * d + j], &G[0 * d + j]);
        bq_copy(&U0[2 * d + j], &G[1 * d + j]);
        bq_copy(&UT[0 * d + j], &dprev[j]);
        bq_copy(&UT[1 * d + j], &G[T * d + j]);
        bq_copy(&UT[2 * d + j], &G[(T + 1) * d + j]);
    }

    BigRat *S = mat_alloc(d);
    for (size_t a = 0; a < d; a++) {
        for (size_t b = 0; b < d; b++) {
            for (size_t i = 0; i < 3; i++) {
                for (size_t j = 0; j < 3; j++) {
                    if (U0[i * d + a].num.sign != 0 && U0[j * d + b].num.sign != 0) {
                        bq_mul(&t1, &U0[i * d + a], &P[i * 3 + j]);
                        bq_mul(&t2, &t1, &U0[j * d + b]);
                        bq_add(&S[a * d + b], &S[a * d + b], &t2);
                    }
                    if (UT[i * d + a].num.sign != 0 && UT[j * d + b].num.sign != 0) {
                        bq_mul(&t1, &UT[i * d + a], &P[i * 3 + j]);
                        bq_mul(&t2, &t1, &UT[j * d + b]);
                        bq_sub(&S[a * d + b], &S[a * d + b], &t2);
                    }
                }
            }
        }
    }
    for (size_t k = 0; k < n_nodes; k++) {
        bq_sub(&S[(k + 1) * d + (k + 1)], &S[(k + 1) * d + (k + 1)], &v[k]);
    }
    for (size_t r = 0; r < jlam->len; r++) {
        size_t i = (size_t)jpairs->items[r]->items[0]->ival;
        size_t j = (size_t)jpairs->items[r]->items[1]->ival;
        add_scaled_interp(S, d, &q, &lam[r], &X[i * d], &X[j * d], &G[i * d], &G[j * d]);
    }
    verify_psd_ldlt(S, d, name);
    verify_gd_sos(&q, &c1, j_req(cert, "gd_sos"), name);

    int direct_init = 0;
    JVal *jmode = j_get(cert, "init_mode");
    if (jmode && jmode->type == J_STR && strcmp(jmode->sval, "direct_Sinit") == 0) {
        direct_init = 1;
        BigRat cg0, cg1, w0, w1, w0_calc, w1_calc, c0_no, c0_lb, c0_no_calc, c0_lb_calc, n0_q, c1_eff;
        bq_init(&cg0); bq_init(&cg1); bq_init(&w0); bq_init(&w1);
        bq_init(&w0_calc); bq_init(&w1_calc); bq_init(&c0_no); bq_init(&c0_lb);
        bq_init(&c0_no_calc); bq_init(&c0_lb_calc); bq_init(&n0_q); bq_init(&c1_eff);
        j_to_bq(&cg0, j_req(cert, "c_g0"));
        j_to_bq(&cg1, j_req(cert, "c_g1"));
        j_to_bq(&w0, j_req(cert, "w0_eff"));
        j_to_bq(&w1, j_req(cert, "w1_eff"));
        bq_sub(&w0_calc, &v[0], &cg0);
        bq_sub(&w1_calc, &v[1], &cg1);
        if (!bq_eq(&w0, &w0_calc) || !bq_eq(&w1, &w1_calc)) die("HB init: w0_eff/w1_eff mismatch");
        if (w0.num.sign < 0 || w1.num.sign < 0) die("HB init: negative effective weight slack");

        j_to_bq(&c0_no, j_req(cert, "c0_no_lb_exact"));
        j_to_bq(&c0_lb, j_req(cert, "c0_with_lb_exact"));
        bq_add(&t1, &cg0, &cg1);
        bq_mul(&t1, &two, &t1);
        bq_neg(&c0_no_calc, &c1);
        bq_sub(&c0_no_calc, &c0_no_calc, &t1);
        bq_add(&c0_lb_calc, &c0_no_calc, &one);
        if (!bq_eq(&c0_no, &c0_no_calc) || !bq_eq(&c0_lb, &c0_lb_calc)) die("HB init: c0 mismatch");

        BigRat *S_init = mat_alloc(2);
        bq_copy(&S_init[0], &cg0);
        bq_copy(&S_init[3], &cg1);
        BigRat x0[2], x1[2], g0[2], g1[2], U1[6];
        for (int i = 0; i < 2; i++) { bq_init(&x0[i]); bq_init(&x1[i]); bq_init(&g0[i]); bq_init(&g1[i]); }
        for (int i = 0; i < 6; i++) bq_init(&U1[i]);
        bq_neg(&x1[0], &alphas[0]);
        bq_set_i64(&g0[0], 1, 1);
        bq_set_i64(&g1[1], 1, 1);
        bq_neg(&U1[0], &alphas[0]);
        bq_set_i64(&U1[2], 1, 1);
        bq_set_i64(&U1[5], 1, 1);
        add_scaled_interp(S_init, 2, &q, &omcf, x0, x1, g0, g1);
        for (size_t a = 0; a < 2; a++) {
            for (size_t b = 0; b < 2; b++) {
                for (size_t i = 0; i < 3; i++) {
                    for (size_t j = 0; j < 3; j++) {
                        bq_mul(&t1, &U1[i * 2 + a], &P[i * 3 + j]);
                        bq_mul(&t2, &t1, &U1[j * 2 + b]);
                        bq_sub(&S_init[a * 2 + b], &S_init[a * 2 + b], &t2);
                    }
                }
            }
        }
        verify_psd_ldlt(S_init, 2, name);
        int64_t N0 = j_req(cert, "N0_crossover")->ival;
        if (N0 <= 0) die("HB init: non-positive N0");
        bq_set_i64(&n0_q, N0, 1);
        bq_sub(&t1, &c0_lb, &one);
        bq_div(&t1, &t1, &n0_q);
        bq_add(&c1_eff, &c1, &t1);
        verify_gd_sos(&q, &c1_eff, j_req(cert, "crossover_gd_sos"), name);

        /* Verify aligned N0_aligned (N == 1 mod T) and unconditional all-integer N0_all_crossover */
        int64_t N0_al = j_req(cert, "N0_aligned")->ival;
        if (N0_al < N0 || (N0_al % (int64_t)T) != 1 || N0_al < (int64_t)T + 1) {
            die("HB init: invalid N0_aligned");
        }
        bq_set_i64(&n0_q, N0_al, 1);
        bq_sub(&t1, &c0_lb, &one);
        bq_div(&t1, &t1, &n0_q);
        bq_add(&c1_eff, &c1, &t1);
        verify_gd_sos(&q, &c1_eff, j_req(cert, "crossover_aligned_gd_sos"), name);

        BigRat c0_all_no, c0_all_lb, c0_all_no_calc, c0_all_lb_calc, tm1_q;
        bq_init(&c0_all_no); bq_init(&c0_all_lb);
        bq_init(&c0_all_no_calc); bq_init(&c0_all_lb_calc); bq_init(&tm1_q);
        j_to_bq(&c0_all_no, j_req(cert, "c0_all_no_lb_exact"));
        j_to_bq(&c0_all_lb, j_req(cert, "c0_all_with_lb_exact"));
        bq_set_i64(&tm1_q, (int64_t)(T - 1), 1);
        bq_mul(&t1, &tm1_q, &c1);
        bq_sub(&c0_all_no_calc, &c0_no, &t1);
        bq_sub(&c0_all_lb_calc, &c0_lb, &t1);
        if (!bq_eq(&c0_all_no, &c0_all_no_calc) || !bq_eq(&c0_all_lb, &c0_all_lb_calc)) {
            die("HB init: c0_all_exact mismatch");
        }
        int64_t N0_all = j_req(cert, "N0_all_crossover")->ival;
        if (N0_all < (int64_t)T + 1) die("HB init: invalid N0_all_crossover");
        bq_set_i64(&n0_q, N0_all, 1);
        bq_sub(&t1, &c0_all_lb, &one);
        bq_div(&t1, &t1, &n0_q);
        bq_add(&c1_eff, &c1, &t1);
        verify_gd_sos(&q, &c1_eff, j_req(cert, "crossover_all_gd_sos"), name);

        bq_free(&c0_all_no); bq_free(&c0_all_lb);
        bq_free(&c0_all_no_calc); bq_free(&c0_all_lb_calc); bq_free(&tm1_q);
        mat_free(S_init, 2);
        for (int i = 0; i < 2; i++) { bq_free(&x0[i]); bq_free(&x1[i]); bq_free(&g0[i]); bq_free(&g1[i]); }
        for (int i = 0; i < 6; i++) bq_free(&U1[i]);
        bq_free(&cg0); bq_free(&cg1); bq_free(&w0); bq_free(&w1);
        bq_free(&w0_calc); bq_free(&w1_calc); bq_free(&c0_no); bq_free(&c0_lb);
        bq_free(&c0_no_calc); bq_free(&c0_lb_calc); bq_free(&n0_q); bq_free(&c1_eff);
    }

    bq_free(&t1); bq_free(&t2);
    for (size_t i = 0; i < 3 * d; i++) { bq_free(&U0[i]); bq_free(&UT[i]); }
    free(U0); free(UT);
    for (size_t i = 0; i < n_nodes * d; i++) { bq_free(&X[i]); bq_free(&G[i]); }
    free(X); free(G);
    for (size_t j = 0; j < d; j++) { bq_free(&dprev[j]); bq_free(&dnext[j]); }
    free(dprev); free(dnext);
    mat_free(P, 3); mat_free(S, d);
    for (size_t k = 0; k < T; k++) { bq_free(&alphas[k]); bq_free(&betas[k]); }
    free(alphas); free(betas);
    for (size_t k = 0; k < n_nodes; k++) { bq_free(&v[k]); bq_free(&bal[k]); bq_free(&rhs[k]); }
    free(v); free(bal); free(rhs);
    for (size_t r = 0; r < jlam->len; r++) bq_free(&lam[r]);
    free(lam);
    bq_free(&q); bq_free(&c1); bq_free(&cf); bq_free(&one);
    bq_free(&two); bq_free(&omcf); bq_free(&sumv); bq_free(&c1_calc); bq_free(&T_q);
    return direct_init;
}

/* =========================================================================
 * 6. Exact Univariate Polynomials & Bernstein / Vanishing-Margin Verifier
 * ========================================================================= */

typedef struct {
    size_t len;
    BigRat *c;
} Poly;

static void poly_init(Poly *p, size_t len) {
    p->len = len;
    p->c = (BigRat *)xmalloc((len ? len : 1) * sizeof(BigRat));
    for (size_t i = 0; i < len; i++) bq_init(&p->c[i]);
}

static void poly_free(Poly *p) {
    for (size_t i = 0; i < p->len; i++) bq_free(&p->c[i]);
    free(p->c);
    p->c = NULL;
    p->len = 0;
}

static void poly_trim(Poly *p) {
    while (p->len > 1 && p->c[p->len - 1].num.sign == 0) {
        bq_free(&p->c[p->len - 1]);
        p->len--;
    }
}

static void poly_from_jarr(Poly *p, const JVal *arr) {
    poly_init(p, arr->len);
    for (size_t i = 0; i < arr->len; i++) j_to_bq(&p->c[i], arr->items[i]);
}

static int poly_eq(const Poly *a, const Poly *b) {
    size_t la = a->len, lb = b->len;
    while (la > 1 && a->c[la - 1].num.sign == 0) la--;
    while (lb > 1 && b->c[lb - 1].num.sign == 0) lb--;
    if (la != lb) return 0;
    for (size_t i = 0; i < la; i++) if (!bq_eq(&a->c[i], &b->c[i])) return 0;
    return 1;
}

static Poly poly_add(const Poly *a, const Poly *b) {
    size_t n = (a->len > b->len) ? a->len : b->len;
    Poly r; poly_init(&r, n);
    for (size_t i = 0; i < n; i++) {
        if (i < a->len && i < b->len) bq_add(&r.c[i], &a->c[i], &b->c[i]);
        else if (i < a->len) bq_copy(&r.c[i], &a->c[i]);
        else bq_copy(&r.c[i], &b->c[i]);
    }
    poly_trim(&r);
    return r;
}

static Poly poly_sub(const Poly *a, const Poly *b) {
    size_t n = (a->len > b->len) ? a->len : b->len;
    Poly r; poly_init(&r, n);
    for (size_t i = 0; i < n; i++) {
        if (i < a->len && i < b->len) bq_sub(&r.c[i], &a->c[i], &b->c[i]);
        else if (i < a->len) bq_copy(&r.c[i], &a->c[i]);
        else bq_neg(&r.c[i], &b->c[i]);
    }
    poly_trim(&r);
    return r;
}

static Poly poly_mul(const Poly *a, const Poly *b) {
    Poly r; poly_init(&r, a->len + b->len - 1);
    BigRat prod; bq_init(&prod);
    for (size_t i = 0; i < a->len; i++) {
        if (a->c[i].num.sign == 0) continue;
        for (size_t j = 0; j < b->len; j++) {
            if (b->c[j].num.sign == 0) continue;
            bq_mul(&prod, &a->c[i], &b->c[j]);
            bq_add(&r.c[i + j], &r.c[i + j], &prod);
        }
    }
    bq_free(&prod);
    poly_trim(&r);
    return r;
}

static void poly_eval(BigRat *out, const Poly *p, const BigRat *x) {
    bq_set_i64(out, 0, 1);
    for (size_t i = p->len; i-- > 0;) {
        bq_mul(out, out, x);
        bq_add(out, out, &p->c[i]);
    }
}

static void bi_comb(BigInt *out, size_t n, size_t k) {
    if (k > n) { bi_set_zero(out); return; }
    if (k > n - k) k = n - k;
    bi_set_i64(out, 1);
    BigInt num, den; bi_init(&num); bi_init(&den);
    for (size_t i = 1; i <= k; i++) {
        bi_set_i64(&num, (int64_t)(n - k + i));
        bi_set_i64(&den, (int64_t)i);
        bi_mul(out, out, &num);
        bi_div_exact(out, out, &den);
    }
    bi_free(&num); bi_free(&den);
}

static void verify_bernstein_leaf(const Poly *p, const BigRat *lo, const BigRat *hi, const JVal *jbern) {
    size_t d = p->len - 1;
    if (jbern->len != d + 1) die("Bernstein leaf length mismatch");
    BigRat h; bq_init(&h); bq_sub(&h, hi, lo);
    if (h.num.sign <= 0) die("Bernstein leaf lo >= hi");

    /* Shift x = lo + h * u into power basis of u */
    Poly u_poly; poly_init(&u_poly, d + 1);
    Poly lin; poly_init(&lin, 2);
    bq_copy(&lin.c[0], lo);
    bq_copy(&lin.c[1], &h);
    Poly pwr; poly_init(&pwr, 1); bq_set_i64(&pwr.c[0], 1, 1);
    BigRat prod; bq_init(&prod);

    for (size_t k = 0; k <= d; k++) {
        if (p->c[k].num.sign != 0) {
            for (size_t j = 0; j < pwr.len; j++) {
                bq_mul(&prod, &p->c[k], &pwr.c[j]);
                bq_add(&u_poly.c[j], &u_poly.c[j], &prod);
            }
        }
        if (k < d) {
            Poly next = poly_mul(&pwr, &lin);
            poly_free(&pwr);
            pwr = next;
        }
    }
    poly_free(&lin);
    poly_free(&pwr);

    BigRat bj, ratio, rec, term;
    bq_init(&bj); bq_init(&ratio); bq_init(&rec); bq_init(&term);
    for (size_t j = 0; j <= d; j++) {
        bq_set_i64(&bj, 0, 1);
        for (size_t k = 0; k <= j; k++) {
            bi_comb(&ratio.num, j, k);
            bi_comb(&ratio.den, d, k);
            bq_norm(&ratio);
            bq_mul(&term, &u_poly.c[k], &ratio);
            bq_add(&bj, &bj, &term);
        }
        j_to_bq(&rec, jbern->items[j]);
        if (!bq_eq(&bj, &rec)) die("Bernstein coefficient mismatch");
        if (bj.num.sign <= 0) die("non-positive Bernstein coefficient");
    }
    bq_free(&bj); bq_free(&ratio); bq_free(&rec); bq_free(&term);
    bq_free(&prod); bq_free(&h);
    poly_free(&u_poly);
}

static int verify_continuum_poly(const JVal *entry, const BigRat *dom_lo, const BigRat *dom_hi, int allow_van) {
    Poly p;
    poly_from_jarr(&p, j_req(entry, "coeffs"));
    int64_t order_m = j_req(entry, "order_m")->ival;
    int64_t deg = j_req(entry, "degree")->ival;
    if ((int64_t)(p.len - 1) != deg) die("continuum poly degree mismatch");
    int leaf_count = 0;

    if (order_m == 0) {
        JVal *leaves = j_req(entry, "leaves");
        if (leaves->len == 0) die("empty Bernstein leaf cover");
        BigRat cur, lo, hi;
        bq_init(&cur); bq_init(&lo); bq_init(&hi);
        bq_copy(&cur, dom_lo);
        for (size_t i = 0; i < leaves->len; i++) {
            j_to_bq(&lo, j_req(leaves->items[i], "lo"));
            j_to_bq(&hi, j_req(leaves->items[i], "hi"));
            if (!bq_eq(&lo, &cur)) die("non-contiguous Bernstein cover");
            verify_bernstein_leaf(&p, &lo, &hi, j_req(leaves->items[i], "bernstein"));
            bq_copy(&cur, &hi);
            leaf_count++;
        }
        if (!bq_eq(&cur, dom_hi)) die("incomplete Bernstein cover");
        bq_free(&cur); bq_free(&lo); bq_free(&hi);
    } else {
        if (!allow_van || order_m != 2) die("unexpected vanishing order");
        JVal *vc = j_req(entry, "vanishing_cert");
        if (j_req(vc, "vanishing_order")->ival != 2) die("vanishing_order != 2");
        if (p.len < 3 || p.c[0].num.sign != 0 || p.c[1].num.sign != 0 || p.c[2].num.sign <= 0) {
            die("order-2 vanishing condition violated");
        }
        JVal *jdes = j_req(vc, "desing_coeffs");
        if (jdes->len != p.len - 2) die("desing_coeffs length mismatch");
        BigRat tmp; bq_init(&tmp);
        for (size_t k = 0; k < jdes->len; k++) {
            j_to_bq(&tmp, jdes->items[k]);
            if (!bq_eq(&tmp, &p.c[k + 2])) die("desing_coeffs mismatch");
        }
        BigRat r, tail, rp, ac, term;
        bq_init(&r); bq_init(&tail); bq_init(&rp); bq_init(&ac); bq_init(&term);
        j_to_bq(&r, j_req(vc, "asym_radius"));
        if (bq_cmp(&r, dom_lo) <= 0 || bq_cmp(&r, dom_hi) > 0) die("invalid asym_radius");
        bq_set_i64(&rp, 1, 1);
        for (size_t k = 3; k < p.len; k++) {
            bq_mul(&rp, &rp, &r);
            bq_abs(&ac, &p.c[k]);
            bq_mul(&term, &ac, &rp);
            bq_add(&tail, &tail, &term);
        }
        if (bq_cmp(&p.c[2], &tail) <= 0) die("Regime 1 order-2 blow-up failed");

        JVal *leaves = j_req(vc, "leaves");
        if (bq_eq(&r, dom_hi)) {
            if (leaves->len != 0) die("unexpected leaves when asym_radius == dom_hi");
        } else {
            if (leaves->len == 0) die("missing Regime 2 leaves");
            BigRat cur, lo, hi;
            bq_init(&cur); bq_init(&lo); bq_init(&hi);
            bq_copy(&cur, &r);
            for (size_t i = 0; i < leaves->len; i++) {
                j_to_bq(&lo, j_req(leaves->items[i], "lo"));
                j_to_bq(&hi, j_req(leaves->items[i], "hi"));
                if (!bq_eq(&lo, &cur)) die("Regime 2 non-contiguous cover");
                verify_bernstein_leaf(&p, &lo, &hi, j_req(leaves->items[i], "bernstein"));
                bq_copy(&cur, &hi);
                leaf_count++;
            }
            if (!bq_eq(&cur, dom_hi)) die("Regime 2 incomplete cover");
            bq_free(&cur); bq_free(&lo); bq_free(&hi);
        }
        bq_free(&tmp); bq_free(&r); bq_free(&tail); bq_free(&rp); bq_free(&ac); bq_free(&term);
    }
    poly_free(&p);
    return leaf_count;
}

typedef struct {
    Poly **items;
    size_t len;
    size_t cap;
} PolyArena;

static void pa_init(PolyArena *pa) {
    pa->len = 0; pa->cap = 64;
    pa->items = (Poly **)xmalloc(pa->cap * sizeof(Poly *));
}

static Poly *pa_push(PolyArena *pa, Poly p) {
    if (pa->len == pa->cap) {
        pa->cap *= 2;
        pa->items = (Poly **)xrealloc(pa->items, pa->cap * sizeof(Poly *));
    }
    Poly *ptr = (Poly *)xmalloc(sizeof(Poly));
    *ptr = p;
    pa->items[pa->len++] = ptr;
    return ptr;
}

static void pa_free(PolyArena *pa) {
    for (size_t i = 0; i < pa->len; i++) {
        poly_free(pa->items[i]);
        free(pa->items[i]);
    }
    free(pa->items);
    pa->items = NULL; pa->len = 0; pa->cap = 0;
}

static Poly *pa_from_jarr(PolyArena *pa, const JVal *arr) {
    Poly p; poly_from_jarr(&p, arr); poly_trim(&p);
    return pa_push(pa, p);
}

static Poly *pa_const(PolyArena *pa, int64_t num, int64_t den) {
    Poly p; poly_init(&p, 1); bq_set_i64(&p.c[0], num, den);
    return pa_push(pa, p);
}

static Poly *pa_add(PolyArena *pa, const Poly *a, const Poly *b) { return pa_push(pa, poly_add(a, b)); }
static Poly *pa_sub(PolyArena *pa, const Poly *a, const Poly *b) { return pa_push(pa, poly_sub(a, b)); }
static Poly *pa_mul(PolyArena *pa, const Poly *a, const Poly *b) { return pa_push(pa, poly_mul(a, b)); }

static Poly *pa_scale_q(PolyArena *pa, const Poly *a, int64_t num, int64_t den) {
    Poly r; poly_init(&r, a->len);
    BigRat sc; bq_init(&sc); bq_set_i64(&sc, num, den);
    for (size_t i = 0; i < a->len; i++) bq_mul(&r.c[i], &sc, &a->c[i]);
    bq_free(&sc);
    poly_trim(&r);
    return pa_push(pa, r);
}

static Poly *pa_det2(PolyArena *pa, const Poly *a00, const Poly *a01, const Poly *a11) {
    return pa_sub(pa, pa_mul(pa, a00, a11), pa_mul(pa, a01, a01));
}

static Poly *pa_det3(PolyArena *pa, const Poly *p00, const Poly *p01, const Poly *p02,
                     const Poly *p11, const Poly *p12, const Poly *p22) {
    Poly *t0 = pa_mul(pa, p00, pa_sub(pa, pa_mul(pa, p11, p22), pa_mul(pa, p12, p12)));
    Poly *t1 = pa_mul(pa, p01, pa_sub(pa, pa_mul(pa, p01, p22), pa_mul(pa, p12, p02)));
    Poly *t2 = pa_mul(pa, p02, pa_sub(pa, pa_mul(pa, p01, p12), pa_mul(pa, p11, p02)));
    return pa_add(pa, pa_sub(pa, t0, t1), t2);
}

static Poly *pa_det4(PolyArena *pa,
                     const Poly *s00, const Poly *s01, const Poly *s02, const Poly *s03,
                     const Poly *s11, const Poly *s12, const Poly *s13,
                     const Poly *s22, const Poly *s23, const Poly *s33) {
    Poly *m22_33 = pa_sub(pa, pa_mul(pa, s22, s33), pa_mul(pa, s23, s23));
    Poly *m12_33 = pa_sub(pa, pa_mul(pa, s12, s33), pa_mul(pa, s23, s13));
    Poly *m12_23 = pa_sub(pa, pa_mul(pa, s12, s23), pa_mul(pa, s22, s13));
    Poly *m02_33 = pa_sub(pa, pa_mul(pa, s02, s33), pa_mul(pa, s23, s03));
    Poly *m02_23 = pa_sub(pa, pa_mul(pa, s02, s23), pa_mul(pa, s22, s03));
    Poly *m02_13 = pa_sub(pa, pa_mul(pa, s02, s13), pa_mul(pa, s12, s03));
    Poly *c0 = pa_add(pa, pa_sub(pa, pa_mul(pa, s11, m22_33), pa_mul(pa, s12, m12_33)), pa_mul(pa, s13, m12_23));
    Poly *c1 = pa_add(pa, pa_sub(pa, pa_mul(pa, s01, m22_33), pa_mul(pa, s12, m02_33)), pa_mul(pa, s13, m02_23));
    Poly *c2 = pa_add(pa, pa_sub(pa, pa_mul(pa, s01, m12_33), pa_mul(pa, s11, m02_33)), pa_mul(pa, s13, m02_13));
    Poly *c3 = pa_add(pa, pa_sub(pa, pa_mul(pa, s01, m12_23), pa_mul(pa, s11, m02_23)), pa_mul(pa, s12, m02_13));
    return pa_sub(pa, pa_add(pa, pa_sub(pa, pa_mul(pa, s00, c0), pa_mul(pa, s01, c1)), pa_mul(pa, s02, c2)), pa_mul(pa, s03, c3));
}

static void pa_check_key(PolyArena *pa, const Poly *calc, const JVal *pp, const char *key, const char *err) {
    Poly *rec = pa_from_jarr(pa, j_req(j_req(pp, key), "coeffs"));
    if (!poly_eq(calc, rec)) {
        fprintf(stderr, "Symbolic reconstruction mismatch: %s (%s)\n", key, err);
        die(err);
    }
}

static void verify_continuum_all(const JVal *cont, int *out_polys, int *out_leaves) {
    int total_polys = 0, total_leaves = 0;
    BigRat zero, one, B, expB;
    bq_init(&zero); bq_init(&one); bq_init(&B); bq_init(&expB);
    bq_set_i64(&one, 1, 1);

    /* Part A: Period-2 Cyclic GD — End-to-End Symbolic Reconstruction of ALL 13/13 Polynomials */
    JVal *t2 = j_req(cont, "t2_cyclic_gd_continuum");
    j_to_bq(&B, j_req(t2, "domain_B"));
    bq_set_i64(&expB, 28, 125);
    if (!bq_eq(&B, &expB)) die("t2 domain_B != 28/125");
    JVal *t2p = j_req(t2, "polynomials");
    if (t2p->len != 13) die("expected 13 Period-2 GD continuum polynomials");

    {
        PolyArena pa; pa_init(&pa);
        Poly *h1 = pa_from_jarr(&pa, j_req(t2, "h1_s"));
        Poly *h0 = pa_from_jarr(&pa, j_req(t2, "h0_s"));
        Poly *t0 = pa_from_jarr(&pa, j_req(t2, "t0_s"));
        Poly s2_raw; poly_init(&s2_raw, 3); bq_set_i64(&s2_raw.c[2], 1, 1);
        Poly *s2 = pa_push(&pa, s2_raw);
        Poly *s4 = pa_mul(&pa, s2, s2);
        Poly *q_p = pa_scale_q(&pa, s2, -1, 1);
        Poly *one_p = pa_const(&pa, 1, 1);
        Poly *two_p = pa_const(&pa, 2, 1);
        Poly *opq = pa_add(&pa, one_p, q_p);
        Poly *omq = pa_sub(&pa, one_p, q_p);
        Poly *h0h1 = pa_mul(&pa, h0, h1);
        Poly *h0sq = pa_mul(&pa, h0, h0);
        Poly *h1sq = pa_mul(&pa, h1, h1);

        Poly *den_h1 = pa_scale_q(&pa, pa_sub(&pa, two_p, pa_mul(&pa, opq, h1)), 16900, 1);
        Poly *D_c = pa_scale_q(&pa,
            pa_add(&pa, pa_add(&pa, pa_sub(&pa, pa_mul(&pa, pa_mul(&pa, q_p, pa_sub(&pa, q_p, one_p)), h0h1),
                pa_mul(&pa, opq, h0)), pa_mul(&pa, omq, h1)), two_p), 169000, 1);
        Poly *facC = pa_scale_q(&pa,
            pa_add(&pa, pa_add(&pa, pa_add(&pa, pa_mul(&pa, s4, h0h1), pa_mul(&pa, s2, h0)), pa_mul(&pa, s2, h1)), two_p),
            169000, 1);
        Poly *facB = pa_scale_q(&pa,
            pa_add(&pa, pa_add(&pa, pa_sub(&pa, pa_sub(&pa, pa_mul(&pa, opq, pa_mul(&pa, h0sq, h1)), pa_scale_q(&pa, h0sq, 2, 1)),
                pa_scale_q(&pa, pa_mul(&pa, opq, h0h1), 2, 1)), pa_scale_q(&pa, h0, 4, 1)), pa_scale_q(&pa, h1, 2, 1)),
            1690000, 1);
        Poly *M_c1 = pa_scale_q(&pa, pa_mul(&pa, den_h1, D_c), 200, 1);
        Poly *N_c1 = pa_mul(&pa, facC, facB);
        Poly *curve = pa_scale_q(&pa,
            pa_add(&pa, pa_sub(&pa, pa_mul(&pa, pa_sub(&pa, q_p, one_p), h1sq), pa_scale_q(&pa, pa_mul(&pa, q_p, h1), 2, 1)), two_p),
            285610000, 1);
        Poly *omqh0 = pa_scale_q(&pa, pa_add(&pa, one_p, pa_mul(&pa, s2, h0)), 10, 1);
        Poly *lam21_fac = pa_scale_q(&pa, pa_sub(&pa, pa_add(&pa, h1, pa_mul(&pa, q_p, h0)), pa_mul(&pa, q_p, h0h1)), 169000, 1);
        Poly *h1_sc = pa_scale_q(&pa, h1, 16900, 1);
        Poly *S11_c = pa_mul(&pa, pa_mul(&pa, omq, h1_sc), pa_mul(&pa, curve, facC));
        Poly *lam01_c = pa_mul(&pa, pa_mul(&pa, h1_sc, omq), omqh0);
        Poly *lam02_c = pa_scale_q(&pa, omqh0, 16900, 1);
        Poly *lam20_c = pa_sub(&pa, pa_add(&pa, lam01_c, lam02_c), D_c);
        Poly *lam21_c = pa_mul(&pa, pa_mul(&pa, h1_sc, omq), lam21_fac);
        Poly *lam12_c = pa_add(&pa, pa_mul(&pa, den_h1, lam01_c), lam21_c);
        Poly *b1_c = pa_sub(&pa, N_c1, pa_scale_q(&pa, M_c1, 2, 1));
        Poly *om2 = pa_mul(&pa, opq, opq);
        Poly *om3 = pa_mul(&pa, om2, opq);
        Poly *t0sq = pa_mul(&pa, t0, t0);
        Poly *gd_a0_c = pa_add(&pa, pa_scale_q(&pa, pa_mul(&pa, om2, M_c1), 8, 1),
                                    pa_scale_q(&pa, pa_mul(&pa, s2, pa_mul(&pa, M_c1, t0)), 16, 1));
        Poly *gd_v_c = pa_sub(&pa, pa_scale_q(&pa, pa_mul(&pa, om3, N_c1), 2, 1), pa_mul(&pa, gd_a0_c, t0sq));
        Poly *gd_u_c = pa_add(&pa,
            pa_sub(&pa, pa_sub(&pa, pa_sub(&pa, gd_v_c, pa_scale_q(&pa, pa_mul(&pa, om2, M_c1), 8, 1)),
                pa_scale_q(&pa, pa_mul(&pa, om3, N_c1), 2, 1)), pa_scale_q(&pa, pa_mul(&pa, s2, pa_mul(&pa, M_c1, t0sq)), 8, 1)),
            pa_scale_q(&pa, pa_mul(&pa, gd_a0_c, t0), 2, 1));

        pa_check_key(&pa, den_h1, t2p, "den_h1_pos", "t2 den_h1_pos reconstruction mismatch");
        pa_check_key(&pa, D_c, t2p, "D_pos", "t2 D_pos reconstruction mismatch");
        pa_check_key(&pa, M_c1, t2p, "M_c1_pos", "t2 M_c1_pos reconstruction mismatch");
        pa_check_key(&pa, S11_c, t2p, "S11_num", "t2 S11_num reconstruction mismatch");
        pa_check_key(&pa, lam01_c, t2p, "lam01_num", "t2 lam01_num reconstruction mismatch");
        pa_check_key(&pa, lam02_c, t2p, "lam02_num", "t2 lam02_num reconstruction mismatch");
        pa_check_key(&pa, lam20_c, t2p, "lam20_num", "t2 lam20_num reconstruction mismatch");
        pa_check_key(&pa, lam21_c, t2p, "lam21_num", "t2 lam21_num reconstruction mismatch");
        pa_check_key(&pa, lam12_c, t2p, "lam12_num", "t2 lam12_num reconstruction mismatch");
        pa_check_key(&pa, b1_c, t2p, "branch1_margin", "t2 branch1_margin reconstruction mismatch");
        pa_check_key(&pa, gd_a0_c, t2p, "gd_a0", "t2 gd_a0 reconstruction mismatch");
        pa_check_key(&pa, gd_u_c, t2p, "gd_u_vanishing_ord2", "t2 gd_u reconstruction mismatch");
        pa_check_key(&pa, gd_v_c, t2p, "gd_v", "t2 gd_v reconstruction mismatch");
        pa_free(&pa);
    }

    for (size_t i = 0; i < t2p->len; i++) {
        int allow_van = (strcmp(t2p->kvs[i].key, "gd_u_vanishing_ord2") == 0);
        total_leaves += verify_continuum_poly(t2p->kvs[i].val, &zero, &B, allow_van);
        total_polys++;
    }

    /* Part B: 4 Abutting Heavy-Ball Patches — End-to-End Reconstruction of ALL 84/84 Polynomials */
    JVal *patches = j_req(cont, "hb_all_q_continuum");
    if (patches->len != 4) die("expected 4 Heavy-Ball continuum patches");
    static const int64_t b_num[5] = {0, 1, 1, 7, 1};
    static const int64_t b_den[5] = {1, 7, 3, 10, 1};

    for (size_t idx = 0; idx < 4; idx++) {
        JVal *patch = patches->items[idx];
        BigRat s_lo, s_hi, u_B, e_lo, e_hi, diff;
        bq_init(&s_lo); bq_init(&s_hi); bq_init(&u_B);
        bq_init(&e_lo); bq_init(&e_hi); bq_init(&diff);
        j_to_bq(&s_lo, j_req(patch, "s_lo"));
        j_to_bq(&s_hi, j_req(patch, "s_hi"));
        j_to_bq(&u_B, j_req(patch, "u_B"));
        bq_set_i64(&e_lo, b_num[idx], b_den[idx]);
        bq_set_i64(&e_hi, b_num[idx + 1], b_den[idx + 1]);
        bq_sub(&diff, &s_hi, &s_lo);
        if (!bq_eq(&s_lo, &e_lo) || !bq_eq(&s_hi, &e_hi) || !bq_eq(&u_B, &diff)) {
            die("HB patch boundary abutment mismatch");
        }
        JVal *pp = j_req(patch, "polynomials");
        if (pp->len != 21) die("expected 21 polynomials per HB patch");

        /* End-to-end exact Q[u] symbolic reconstruction from (alpha_u, beta_u, q_u, P_upper_u, lam, v, gd_pivot_u) */
        {
            PolyArena pa; pa_init(&pa);
            Poly *one_p = pa_const(&pa, 1, 1);
            Poly *two_p = pa_const(&pa, 2, 1);
            Poly *four_p = pa_const(&pa, 4, 1);
            Poly s_raw; poly_init(&s_raw, 2); bq_copy(&s_raw.c[0], &s_lo); bq_set_i64(&s_raw.c[1], 1, 1);
            Poly *s_u = pa_push(&pa, s_raw);
            Poly *s2_u = pa_mul(&pa, s_u, s_u);
            Poly *q_u = pa_scale_q(&pa, s2_u, -1, 1);
            Poly *omq_u = pa_sub(&pa, one_p, q_u);
            Poly *opq_u = pa_add(&pa, one_p, q_u);
            Poly *two_omq = pa_scale_q(&pa, omq_u, 2, 1);

            Poly *a_u = pa_from_jarr(&pa, j_req(patch, "alpha_u"));
            Poly *b_u = pa_from_jarr(&pa, j_req(patch, "beta_u"));
            Poly *piv_u = pa_from_jarr(&pa, j_req(patch, "gd_pivot_u"));
            JVal *jPu = j_req(patch, "P_upper_u");
            if (jPu->len != 6) die("HB patch P_upper_u must have 6 entries");
            Poly *P0 = pa_from_jarr(&pa, jPu->items[0]);
            Poly *P1 = pa_from_jarr(&pa, jPu->items[1]);
            Poly *P2 = pa_from_jarr(&pa, jPu->items[2]);
            Poly *P3 = pa_from_jarr(&pa, jPu->items[3]);
            Poly *P4 = pa_from_jarr(&pa, jPu->items[4]);
            Poly *P5 = pa_from_jarr(&pa, jPu->items[5]);

            Poly *l0 = pa_from_jarr(&pa, j_req(j_req(pp, "lam0"), "coeffs"));
            Poly *l1 = pa_from_jarr(&pa, j_req(j_req(pp, "lam1"), "coeffs"));
            Poly *l2 = pa_from_jarr(&pa, j_req(j_req(pp, "lam2"), "coeffs"));
            Poly *l3 = pa_from_jarr(&pa, j_req(j_req(pp, "lam3"), "coeffs"));
            Poly *l5 = pa_from_jarr(&pa, j_req(j_req(pp, "lam5"), "coeffs"));
            Poly *v0 = pa_from_jarr(&pa, j_req(j_req(pp, "v0"), "coeffs"));
            Poly *v1 = pa_from_jarr(&pa, j_req(j_req(pp, "v1"), "coeffs"));
            Poly *v2 = pa_from_jarr(&pa, j_req(j_req(pp, "v2"), "coeffs"));
            Poly *cf_p = pa_from_jarr(&pa, j_req(j_req(pp, "cf"), "coeffs"));
            Poly *omcf_p = pa_from_jarr(&pa, j_req(j_req(pp, "one_minus_cf"), "coeffs"));

            /* 1. f-flow balance */
            if (!poly_eq(pa_add(&pa, cf_p, omcf_p), one_p)) die("HB patch cf + one_minus_cf != 1");
            if (!poly_eq(pa_sub(&pa, pa_sub(&pa, l0, l1), l5), cf_p)) die("HB patch node-0 f-balance mismatch");
            if (!poly_eq(pa_sub(&pa, pa_sub(&pa, pa_add(&pa, l1, l2), l0), l3), pa_sub(&pa, omcf_p, cf_p))) {
                die("HB patch node-1 f-balance mismatch");
            }
            if (!poly_eq(pa_sub(&pa, pa_add(&pa, l3, l5), l2), pa_scale_q(&pa, omcf_p, -1, 1))) {
                die("HB patch node-2 f-balance mismatch");
            }

            /* 2. P leading minors */
            pa_check_key(&pa, P0, pp, "P_d1", "HB patch P_d1 mismatch");
            pa_check_key(&pa, pa_det2(&pa, P0, P1, P3), pp, "P_d2", "HB patch P_d2 mismatch");
            pa_check_key(&pa, pa_det3(&pa, P0, P1, P2, P3, P4, P5), pp, "P_d3", "HB patch P_d3 mismatch");

            /* 3. Exact 4x4 S_sc matrix & leading minors S_d1..S_d4 from (alpha_u, beta_u, q_u, P, lam, v) */
            Poly *aSq = pa_mul(&pa, a_u, a_u);
            Poly *bSq = pa_mul(&pa, b_u, b_u);
            Poly *bp1 = pa_add(&pa, b_u, one_p);
            Poly *bp1Sq = pa_mul(&pa, bp1, bp1);
            Poly *s00 = pa_scale_q(&pa,
                pa_add(&pa, pa_mul(&pa, two_omq, pa_mul(&pa, pa_sub(&pa, one_p, bSq), P0)),
                    pa_mul(&pa, q_u, pa_add(&pa, pa_add(&pa, pa_add(&pa, l0, l1), pa_mul(&pa, bSq, pa_add(&pa, l2, l3))),
                        pa_mul(&pa, bp1Sq, l5)))), 1, 2);
            Poly *s01 = pa_scale_q(&pa,
                pa_add(&pa, pa_add(&pa, pa_add(&pa, pa_mul(&pa, two_omq, P1), pa_mul(&pa, q_u, l0)), l1),
                    pa_mul(&pa, bp1, l5)), 1, 2);
            Poly *s02 = pa_scale_q(&pa,
                pa_sub(&pa, pa_add(&pa, pa_add(&pa, pa_sub(&pa, pa_sub(&pa,
                    pa_mul(&pa, two_omq, pa_add(&pa, pa_sub(&pa, pa_mul(&pa, pa_mul(&pa, a_u, b_u), P0), pa_mul(&pa, b_u, P1)), P2)),
                    l0), pa_mul(&pa, q_u, l1)),
                    pa_mul(&pa, pa_mul(&pa, q_u, b_u), pa_mul(&pa, pa_sub(&pa, one_p, a_u), l2))),
                    pa_mul(&pa, b_u, pa_mul(&pa, pa_sub(&pa, one_p, pa_mul(&pa, q_u, a_u)), l3))),
                    pa_mul(&pa, pa_mul(&pa, q_u, a_u), pa_mul(&pa, bp1, l5))), 1, 2);
            Poly *s03 = pa_scale_q(&pa,
                pa_sub(&pa, pa_sub(&pa, pa_sub(&pa, pa_scale_q(&pa, pa_mul(&pa, two_omq, pa_mul(&pa, b_u, P2)), -1, 1),
                    pa_mul(&pa, b_u, l2)), pa_mul(&pa, pa_mul(&pa, q_u, b_u), l3)),
                    pa_mul(&pa, q_u, pa_mul(&pa, bp1, l5))), 1, 2);
            Poly *s11 = pa_scale_q(&pa,
                pa_add(&pa, pa_mul(&pa, two_omq, pa_sub(&pa, P3, v0)), pa_add(&pa, pa_add(&pa, l0, l1), l5)), 1, 2);
            Poly *s12 = pa_scale_q(&pa,
                pa_sub(&pa, pa_sub(&pa, pa_mul(&pa, two_omq, P4), pa_mul(&pa, a_u, l5)), pa_add(&pa, l0, l1)), 1, 2);
            Poly *s13 = pa_scale_q(&pa, l5, -1, 2);
            Poly *s22 = pa_scale_q(&pa,
                pa_add(&pa, pa_add(&pa, pa_add(&pa, pa_add(&pa,
                    pa_mul(&pa, two_omq, pa_sub(&pa, pa_add(&pa, pa_sub(&pa, pa_add(&pa,
                        pa_scale_q(&pa, pa_mul(&pa, aSq, P0), -1, 1), pa_scale_q(&pa, pa_mul(&pa, a_u, P1), 2, 1)), P3), P5), v1)),
                    pa_add(&pa, l0, l1)),
                    pa_mul(&pa, pa_add(&pa, pa_sub(&pa, pa_mul(&pa, q_u, aSq), pa_scale_q(&pa, pa_mul(&pa, q_u, a_u), 2, 1)), one_p), l2)),
                    pa_mul(&pa, pa_add(&pa, pa_sub(&pa, pa_mul(&pa, q_u, aSq), pa_scale_q(&pa, a_u, 2, 1)), one_p), l3)),
                    pa_mul(&pa, pa_mul(&pa, q_u, aSq), l5)), 1, 2);
            Poly *s23 = pa_scale_q(&pa,
                pa_add(&pa, pa_add(&pa, pa_add(&pa, pa_mul(&pa, two_omq, pa_sub(&pa, pa_mul(&pa, a_u, P2), P4)),
                    pa_mul(&pa, pa_sub(&pa, a_u, one_p), l2)),
                    pa_mul(&pa, pa_sub(&pa, pa_mul(&pa, q_u, a_u), one_p), l3)),
                    pa_mul(&pa, pa_mul(&pa, q_u, a_u), l5)), 1, 2);
            Poly *s33 = pa_scale_q(&pa,
                pa_add(&pa, pa_mul(&pa, two_omq, pa_sub(&pa, pa_scale_q(&pa, P5, -1, 1), v2)), pa_add(&pa, pa_add(&pa, l2, l3), l5)), 1, 2);

            pa_check_key(&pa, s00, pp, "S_d1", "HB patch S_d1 reconstruction mismatch");
            pa_check_key(&pa, pa_det2(&pa, s00, s01, s11), pp, "S_d2", "HB patch S_d2 reconstruction mismatch");
            pa_check_key(&pa, pa_det3(&pa, s00, s01, s02, s11, s12, s22), pp, "S_d3", "HB patch S_d3 reconstruction mismatch");
            pa_check_key(&pa, pa_det4(&pa, s00, s01, s02, s03, s11, s12, s13, s22, s23, s33), pp, "S_d4", "HB patch S_d4 reconstruction mismatch");

            /* 4. branch1_margin & GD dominance polynomials from c1 = 2*(v0+v1+v2) & gd_pivot_u */
            Poly *c1_u = pa_scale_q(&pa, pa_add(&pa, pa_add(&pa, v0, v1), v2), 2, 1);
            pa_check_key(&pa, pa_sub(&pa, pa_mul(&pa, omq_u, c1_u), pa_sub(&pa, two_p, q_u)), pp,
                         "branch1_margin", "HB patch branch1_margin reconstruction mismatch");
            Poly *piv2 = pa_mul(&pa, piv_u, piv_u);
            const char *gdm = j_req(patch, "gd_mode")->sval;
            if (strcmp(gdm, "t_in_0_1_vanishing_ord2") == 0) {
                Poly *om2_u = pa_mul(&pa, opq_u, opq_u);
                Poly *om3_u = pa_mul(&pa, om2_u, opq_u);
                Poly *a0_h = pa_add(&pa, pa_scale_q(&pa, om2_u, 8, 1), pa_scale_q(&pa, pa_mul(&pa, s2_u, piv_u), 16, 1));
                Poly *v_h = pa_sub(&pa, pa_scale_q(&pa, pa_mul(&pa, om3_u, c1_u), 2, 1), pa_mul(&pa, a0_h, piv2));
                Poly *u_h = pa_add(&pa,
                    pa_sub(&pa, pa_sub(&pa, pa_sub(&pa, v_h, pa_scale_q(&pa, om2_u, 8, 1)),
                        pa_scale_q(&pa, pa_mul(&pa, om3_u, c1_u), 2, 1)), pa_scale_q(&pa, pa_mul(&pa, s2_u, piv2), 8, 1)),
                    pa_scale_q(&pa, pa_mul(&pa, a0_h, piv_u), 2, 1));
                pa_check_key(&pa, a0_h, pp, "gd_a0", "HB patch gd_a0 reconstruction mismatch");
                pa_check_key(&pa, u_h, pp, "gd_u_vanishing_ord2", "HB patch gd_u reconstruction mismatch");
                pa_check_key(&pa, v_h, pp, "gd_v", "HB patch gd_v reconstruction mismatch");
            } else {
                Poly *r_h = pa_sub(&pa, pa_scale_q(&pa, opq_u, 2, 1), pa_scale_q(&pa, pa_mul(&pa, q_u, piv_u), 2, 1));
                Poly *sig_h = pa_add(&pa,
                    pa_add(&pa, pa_scale_q(&pa, pa_add(&pa, four_p, pa_mul(&pa, c1_u, opq_u)), -1, 1), pa_mul(&pa, q_u, piv2)),
                    pa_scale_q(&pa, pa_mul(&pa, r_h, piv_u), 2, 1));
                Poly *tau_h = pa_sub(&pa, pa_scale_q(&pa, c1_u, 2, 1), pa_mul(&pa, r_h, piv2));
                pa_check_key(&pa, r_h, pp, "gd_r", "HB patch gd_r reconstruction mismatch");
                pa_check_key(&pa, sig_h, pp, "gd_sig", "HB patch gd_sig reconstruction mismatch");
                pa_check_key(&pa, tau_h, pp, "gd_tau", "HB patch gd_tau reconstruction mismatch");
            }
            pa_free(&pa);
        }

        for (size_t j = 0; j < pp->len; j++) {
            int allow_van = (idx == 0 && strcmp(pp->kvs[j].key, "gd_u_vanishing_ord2") == 0);
            total_leaves += verify_continuum_poly(pp->kvs[j].val, &zero, &u_B, allow_van);
            total_polys++;
        }

        bq_free(&s_lo); bq_free(&s_hi); bq_free(&u_B);
        bq_free(&e_lo); bq_free(&e_hi); bq_free(&diff);
    }

    bq_free(&zero); bq_free(&one); bq_free(&B); bq_free(&expB);
    *out_polys = total_polys;
    *out_leaves = total_leaves;
}

/* =========================================================================
 * 7. Exact Cubic Number-Field Separation at q = -1/20
 * ========================================================================= */

static void verify_cubic_separation(void) {
    Poly pt2, pgd;
    poly_init(&pt2, 4);
    bq_set_i64(&pt2.c[0], 6736, 1); bq_set_i64(&pt2.c[1], -3960, 1);
    bq_set_i64(&pt2.c[2], 333, 1);  bq_set_i64(&pt2.c[3], 27, 1);
    poly_init(&pgd, 4);
    bq_set_i64(&pgd.c[0], 1600, 1); bq_set_i64(&pgd.c[1], -1520, 1);
    bq_set_i64(&pgd.c[2], 301, 1);  bq_set_i64(&pgd.c[3], 19, 1);

    BigRat x1, x2, y1, y2, sep, t_lo, t_hi, f1, f2, f3, num, den, lb, tmp;
    bq_init(&x1); bq_init(&x2); bq_init(&y1); bq_init(&y2);
    bq_init(&sep); bq_init(&t_lo); bq_init(&t_hi);
    bq_init(&f1); bq_init(&f2); bq_init(&f3); bq_init(&num); bq_init(&den); bq_init(&lb); bq_init(&tmp);

    bq_set_i64(&t_lo, 21638, 10000); bq_set_i64(&t_hi, 21639, 10000);
    poly_eval(&y1, &pt2, &t_lo); poly_eval(&y2, &pt2, &t_hi);
    if (y1.num.sign <= 0 || y2.num.sign >= 0) die("cubic T2 sign change failed");

    bq_set_i64(&x1, 16415, 10000); bq_set_i64(&x2, 16416, 10000);
    poly_eval(&y1, &pgd, &x1); poly_eval(&y2, &pgd, &x2);
    if (y1.num.sign <= 0 || y2.num.sign >= 0) die("cubic GD sign change failed");

    bq_set_i64(&sep, 27825, 10000);
    BigRat c10, c3, c4, c116, c882;
    bq_init(&c10); bq_init(&c3); bq_init(&c4); bq_init(&c116); bq_init(&c882);
    bq_set_i64(&c10, 10, 1); bq_set_i64(&c3, 3, 1); bq_set_i64(&c4, 4, 1);
    bq_set_i64(&c116, 116, 1); bq_set_i64(&c882, 882, 1);

    bq_mul(&tmp, &c3, &t_hi); bq_sub(&f1, &c10, &tmp);
    bq_mul(&tmp, &c3, &t_lo); bq_add(&f2, &tmp, &c4);
    bq_add(&f3, &tmp, &c116);
    bq_mul(&num, &f1, &f2); bq_mul(&num, &num, &f3);
    bq_sub(&tmp, &c4, &t_lo); bq_mul(&den, &c882, &tmp);
    bq_div(&lb, &num, &den);
    if (bq_cmp(&sep, &lb) >= 0) die("cubic separation lower bound failed");

    /* Verify GD SOS at q = -1/20, c1 = 27825/10000 */
    const char *sos_json = "{\"h0\":\"16419/10000\",\"r\":\"206419/100000\","
                           "\"sig\":\"440683/2000000000\",\"tau\":\"2830921941/10000000000000\"}";
    JParse jp = { sos_json, 0, strlen(sos_json) };
    JVal *sos = j_parse_val(&jp);
    BigRat q20; bq_init(&q20); bq_set_i64(&q20, -1, 20);
    verify_gd_sos(&q20, &sep, sos, "cubic_sep_q_m1_20");

    j_free(sos); bq_free(&q20);
    bq_free(&c10); bq_free(&c3); bq_free(&c4); bq_free(&c116); bq_free(&c882);
    bq_free(&x1); bq_free(&x2); bq_free(&y1); bq_free(&y2);
    bq_free(&sep); bq_free(&t_lo); bq_free(&t_hi);
    bq_free(&f1); bq_free(&f2); bq_free(&f3); bq_free(&num); bq_free(&den); bq_free(&lb); bq_free(&tmp);
    poly_free(&pt2); poly_free(&pgd);
}

/* =========================================================================
 * 7b. Exact Algebraic Phase-Transition Crossing Certificate Verification
 * ========================================================================= */

static Poly poly_deriv_fn(const Poly *p) {
    if (p->len <= 1) {
        Poly z; poly_init(&z, 1); return z;
    }
    Poly r; poly_init(&r, p->len - 1);
    BigRat kq; bq_init(&kq);
    for (size_t k = 1; k < p->len; k++) {
        bq_set_i64(&kq, (int64_t)k, 1);
        bq_mul(&r.c[k - 1], &kq, &p->c[k]);
    }
    bq_free(&kq);
    poly_trim(&r);
    return r;
}

static Poly poly_comp_fn(const Poly *p, const Poly *q_poly) {
    Poly acc; poly_init(&acc, 1);
    for (size_t idx = p->len; idx > 0; idx--) {
        Poly prod = poly_mul(&acc, q_poly);
        poly_free(&acc);
        Poly cst; poly_init(&cst, 1); bq_copy(&cst.c[0], &p->c[idx - 1]);
        acc = poly_add(&prod, &cst);
        poly_free(&prod);
        poly_free(&cst);
    }
    return acc;
}

static void genus0_q_eval(BigRat *out, const BigRat *h1) {
    BigRat two, h2, num, hm2, den;
    bq_init(&two); bq_init(&h2); bq_init(&num); bq_init(&hm2); bq_init(&den);
    bq_set_i64(&two, 2, 1);
    bq_mul(&h2, h1, h1);
    bq_sub(&num, &h2, &two);
    bq_sub(&hm2, h1, &two);
    bq_mul(&den, h1, &hm2);
    bq_div(out, &num, &den);
    bq_free(&two); bq_free(&h2); bq_free(&num); bq_free(&hm2); bq_free(&den);
}

static Poly *pa_from_i64s(PolyArena *pa, const int64_t *vals, size_t n) {
    Poly p; poly_init(&p, n);
    for (size_t i = 0; i < n; i++) bq_set_i64(&p.c[i], vals[i], 1);
    poly_trim(&p);
    return pa_push(pa, p);
}

static void verify_phase_transition(const JVal *phase, int *out_deg, int *out_nbs) {
    BigRat q_L, q_R, exp_qL, exp_qR, h_lo, h_hi, lo_m, hi_m;
    BigRat q_m_lo, q_m_hi, q_i_lo, q_i_hi, rec_q_lo, rec_q_hi;
    bq_init(&q_L); bq_init(&q_R); bq_init(&exp_qL); bq_init(&exp_qR);
    bq_init(&h_lo); bq_init(&h_hi); bq_init(&lo_m); bq_init(&hi_m);
    bq_init(&q_m_lo); bq_init(&q_m_hi); bq_init(&q_i_lo); bq_init(&q_i_hi);
    bq_init(&rec_q_lo); bq_init(&rec_q_hi);

    j_to_bq(&q_L, j_req(phase, "q_L"));
    j_to_bq(&q_R, j_req(phase, "q_R"));
    bq_set_i64(&exp_qL, -50701, 1000000);
    bq_set_i64(&exp_qR, -507, 10000);
    if (!bq_eq(&q_L, &exp_qL) || !bq_eq(&q_R, &exp_qR)) die("phase q bracket mismatch");

    int64_t A = j_req(phase, "h1_mono_A")->ival;
    int64_t B = j_req(phase, "h1_mono_B")->ival;
    int64_t L = j_req(phase, "h1_mono_L")->ival;
    if (A != 1000 || B != 1001 || L != 700) die("phase outer monotonicity bracket mismatch");
    bq_set_i64(&lo_m, A, L);
    bq_set_i64(&hi_m, B, L);
    j_to_bq(&h_lo, j_req(phase, "h1_inner_lo"));
    j_to_bq(&h_hi, j_req(phase, "h1_inner_hi"));
    if (bq_cmp(&lo_m, &h_lo) >= 0 || bq_cmp(&h_lo, &h_hi) >= 0 || bq_cmp(&h_hi, &hi_m) >= 0) {
        die("phase inner h1 bracket not strictly inside outer monotonicity interval");
    }

    genus0_q_eval(&q_m_lo, &lo_m);
    genus0_q_eval(&q_m_hi, &hi_m);
    genus0_q_eval(&q_i_lo, &h_lo);
    genus0_q_eval(&q_i_hi, &h_hi);
    if (bq_cmp(&q_m_hi, &q_L) >= 0 || bq_cmp(&q_L, &q_i_hi) >= 0 ||
        bq_cmp(&q_i_hi, &q_i_lo) >= 0 || bq_cmp(&q_i_lo, &q_R) >= 0 ||
        bq_cmp(&q_R, &q_m_lo) >= 0) {
        die("phase genus-0 q enclosure ordering violated");
    }

    JVal *ep = j_req(phase, "endpoint_evals");
    j_to_bq(&rec_q_lo, j_req(ep, "q_at_h1_inner_lo"));
    j_to_bq(&rec_q_hi, j_req(ep, "q_at_h1_inner_hi"));
    if (!bq_eq(&rec_q_lo, &q_i_lo) || !bq_eq(&rec_q_hi, &q_i_hi)) die("phase endpoint q eval mismatch");

    static const int64_t fp2_c3_v[8]  = {864, -3456, 5040, -2560, -1072, 1888, -832, 128};
    static const int64_t fp2_c2_v[10] = {1296, -5328, 9264, -8688, 4204, -76, -1308, 852, -243, 27};
    static const int64_t fp2_c1_v[8]  = {1152, -4224, 7008, -6976, 4528, -1888, 456, -48};
    static const int64_t fp2_c0_v[8]  = {256, -1280, 2688, -3072, 2064, -816, 176, -16};
    static const int64_t fgd_c3_v[9]  = {16, 48, -8, -104, 0, 88, -16, -24, 8};
    static const int64_t fgd_c2_v[9]  = {-16, -160, 256, -64, -28, 16, -56, 52, -13};
    static const int64_t fgd_c1_v[9]  = {0, 128, -64, -192, 224, -160, 144, -80, 16};
    static const int64_t fgd_c0_v[7]  = {0, 0, -256, 768, -832, 384, -64};

    PolyArena pa; pa_init(&pa);
    JVal *jfp2 = j_req(phase, "F_p2_coeffs_in_c");
    JVal *jfgd = j_req(phase, "F_gd_h1_coeffs_in_c");
    Poly *a3 = pa_from_jarr(&pa, j_req(jfp2, "c3"));
    Poly *a2 = pa_from_jarr(&pa, j_req(jfp2, "c2"));
    Poly *a1 = pa_from_jarr(&pa, j_req(jfp2, "c1"));
    Poly *a0 = pa_from_jarr(&pa, j_req(jfp2, "c0"));
    Poly *b3 = pa_from_jarr(&pa, j_req(jfgd, "c3"));
    Poly *b2 = pa_from_jarr(&pa, j_req(jfgd, "c2"));
    Poly *b1 = pa_from_jarr(&pa, j_req(jfgd, "c1"));
    Poly *b0 = pa_from_jarr(&pa, j_req(jfgd, "c0"));

    if (!poly_eq(a3, pa_from_i64s(&pa, fp2_c3_v, 8)) || !poly_eq(a2, pa_from_i64s(&pa, fp2_c2_v, 10)) ||
        !poly_eq(a1, pa_from_i64s(&pa, fp2_c1_v, 8)) || !poly_eq(a0, pa_from_i64s(&pa, fp2_c0_v, 8))) {
        die("phase F_p2 minimal cubic mismatch");
    }
    if (!poly_eq(b3, pa_from_i64s(&pa, fgd_c3_v, 9)) || !poly_eq(b2, pa_from_i64s(&pa, fgd_c2_v, 9)) ||
        !poly_eq(b1, pa_from_i64s(&pa, fgd_c1_v, 9)) || !poly_eq(b0, pa_from_i64s(&pa, fgd_c0_v, 7))) {
        die("phase F_gd_h1 minimal cubic mismatch");
    }

    Poly *P_cross = pa_from_jarr(&pa, j_req(phase, "P_cross_coeffs"));
    Poly *dP_cross = pa_from_jarr(&pa, j_req(phase, "dP_cross_coeffs"));
    if (P_cross->len != 42 || dP_cross->len != 41) die("phase P_cross / dP_cross degree mismatch");

    /* 1. Reconstruct 3x3 Bezout resultant and verify exact factorization */
    Poly *m00 = pa_sub(&pa, pa_mul(&pa, a3, b2), pa_mul(&pa, a2, b3));
    Poly *m01 = pa_sub(&pa, pa_mul(&pa, a3, b1), pa_mul(&pa, a1, b3));
    Poly *m02 = pa_sub(&pa, pa_mul(&pa, a3, b0), pa_mul(&pa, a0, b3));
    Poly *m11 = pa_add(&pa, m02, pa_sub(&pa, pa_mul(&pa, a2, b1), pa_mul(&pa, a1, b2)));
    Poly *m12 = pa_sub(&pa, pa_mul(&pa, a2, b0), pa_mul(&pa, a0, b2));
    Poly *m22 = pa_sub(&pa, pa_mul(&pa, a1, b0), pa_mul(&pa, a0, b1));
    Poly *bez = pa_det3(&pa, m00, m01, m02, m11, m12, m22);

    static const int64_t hm1_v[2] = {-1, 1};
    static const int64_t hm2_v[2] = {-2, 1};
    static const int64_t h2m2_v[3] = {-2, 0, 1};
    Poly *hm1 = pa_from_i64s(&pa, hm1_v, 2);
    Poly *hm2 = pa_from_i64s(&pa, hm2_v, 2);
    Poly *h2m2 = pa_from_i64s(&pa, h2m2_v, 3);
    Poly *fac = pa_const(&pa, -2048, 1);
    fac = pa_mul(&pa, fac, hm1); fac = pa_mul(&pa, fac, hm1);
    fac = pa_mul(&pa, fac, hm2); fac = pa_mul(&pa, fac, hm2);
    fac = pa_mul(&pa, fac, hm2); fac = pa_mul(&pa, fac, hm2);
    fac = pa_mul(&pa, fac, h2m2);
    if (!poly_eq(bez, pa_mul(&pa, fac, P_cross))) die("phase Bezout 3x3 factorization mismatch");

    /* 2. Exact formal derivative */
    Poly *dP_calc = pa_push(&pa, poly_deriv_fn(P_cross));
    if (!poly_eq(dP_cross, dP_calc)) die("phase dP_cross != deriv(P_cross)");

    /* 3. Opposite endpoint signs */
    BigRat val_lo, val_hi;
    bq_init(&val_lo); bq_init(&val_hi);
    poly_eval(&val_lo, P_cross, &h_lo);
    poly_eval(&val_hi, P_cross, &h_hi);
    if (val_lo.num.sign >= 0 || val_hi.num.sign <= 0) die("phase P_cross endpoint sign change failed");
    if (j_req(ep, "P_cross_at_h1_inner_lo_sign")->ival != -1 ||
        j_req(ep, "P_cross_at_h1_inner_hi_sign")->ival != 1) {
        die("phase endpoint sign metadata mismatch");
    }
    bq_free(&val_lo); bq_free(&val_hi);

    /* 4. 1-leaf Bernstein positivity of dP_cross on [1000/700, 1001/700] */
    JVal *lf = j_req(phase, "dP_bernstein_leaf");
    if (j_req(lf, "A")->ival != A || j_req(lf, "B")->ival != B || j_req(lf, "L")->ival != L) {
        die("phase dP_bernstein_leaf interval mismatch");
    }
    BigRat S_b; bq_init(&S_b);
    j_to_bq(&S_b, j_req(lf, "S"));
    if (S_b.num.sign <= 0) die("phase dP_bernstein_leaf S <= 0");
    Poly scaled_dP; poly_init(&scaled_dP, dP_cross->len);
    for (size_t i = 0; i < dP_cross->len; i++) bq_mul(&scaled_dP.c[i], &S_b, &dP_cross->c[i]);
    JVal *jbs = j_req(lf, "bs");
    verify_bernstein_leaf(&scaled_dP, &lo_m, &hi_m, jbs);
    int n_bs = (int)jbs->len;
    poly_free(&scaled_dP);
    bq_free(&S_b);

    /* 5. Shifted Q_shift strict monotonicity certificate */
    BigRat S_mono; bq_init(&S_mono);
    j_to_bq(&S_mono, j_req(phase, "Q_shift_S"));
    if (S_mono.num.sign <= 0) die("phase Q_shift_S <= 0");
    Poly *Q_shift = pa_from_jarr(&pa, j_req(phase, "Q_shift_coeffs"));
    static const int64_t lin_v[2] = {-1000, 700};
    Poly *lin_p = pa_from_i64s(&pa, lin_v, 2);
    Poly *Q_comp = pa_push(&pa, poly_comp_fn(Q_shift, lin_p));
    Poly S_P; poly_init(&S_P, P_cross->len);
    for (size_t i = 0; i < P_cross->len; i++) bq_mul(&S_P.c[i], &S_mono, &P_cross->c[i]);
    poly_trim(&S_P);
    if (!poly_eq(Q_comp, &S_P)) die("phase Q_shift(700*h1 - 1000) != S_mono * P_cross(h1)");
    poly_free(&S_P);
    bq_free(&S_mono);

    if (Q_shift->len < 2) die("phase Q_shift degree too small");
    BigRat tail, ak, kq, term;
    bq_init(&tail); bq_init(&ak); bq_init(&kq); bq_init(&term);
    for (size_t k = 2; k < Q_shift->len; k++) {
        bq_abs(&ak, &Q_shift->c[k]);
        bq_set_i64(&kq, (int64_t)k, 1);
        bq_mul(&term, &kq, &ak);
        bq_add(&tail, &tail, &term);
    }
    if (bq_cmp(&Q_shift->c[1], &tail) <= 0) die("phase Q_shift strict monotonicity failed");
    bq_free(&tail); bq_free(&ak); bq_free(&kq); bq_free(&term);

    /* 6. Converse common-root identity c*(h1) = N_c(h1)/D_c(h1) + D_c > 0 + c* enclosure */
    Poly *Nc = pa_from_jarr(&pa, j_req(phase, "converse_Nc_coeffs"));
    Poly *Dc = pa_from_jarr(&pa, j_req(phase, "converse_Dc_coeffs"));
    Poly *Qp2 = pa_from_jarr(&pa, j_req(phase, "converse_Q_p2_coeffs"));
    Poly *Qgd = pa_from_jarr(&pa, j_req(phase, "converse_Q_gd_coeffs"));
    if (Nc->len != 30 || Dc->len != 32 || Qp2->len != 60 || Qgd->len != 59) {
        die("phase converse polynomial degree mismatch");
    }
    Poly *Nc2 = pa_mul(&pa, Nc, Nc);
    Poly *Nc3 = pa_mul(&pa, Nc2, Nc);
    Poly *Dc2 = pa_mul(&pa, Dc, Dc);
    Poly *Dc3 = pa_mul(&pa, Dc2, Dc);
    Poly *fp2_hom = pa_add(&pa,
        pa_add(&pa, pa_mul(&pa, a3, Nc3), pa_mul(&pa, a2, pa_mul(&pa, Nc2, Dc))),
        pa_add(&pa, pa_mul(&pa, a1, pa_mul(&pa, Nc, Dc2)), pa_mul(&pa, a0, Dc3)));
    if (!poly_eq(fp2_hom, pa_mul(&pa, Qp2, P_cross))) {
        die("phase converse F_p2 homogeneous division identity failed");
    }
    Poly *fgd_hom = pa_add(&pa,
        pa_add(&pa, pa_mul(&pa, b3, Nc3), pa_mul(&pa, b2, pa_mul(&pa, Nc2, Dc))),
        pa_add(&pa, pa_mul(&pa, b1, pa_mul(&pa, Nc, Dc2)), pa_mul(&pa, b0, Dc3)));
    if (!poly_eq(fgd_hom, pa_mul(&pa, Qgd, P_cross))) {
        die("phase converse F_gd homogeneous division identity failed");
    }

    /* 6a. 1-leaf Bernstein positivity of D_c on [1000/700, 1001/700] */
    JVal *lf_dc = j_req(phase, "converse_Dc_bernstein_leaf");
    if (j_req(lf_dc, "A")->ival != A || j_req(lf_dc, "B")->ival != B || j_req(lf_dc, "L")->ival != L) {
        die("phase converse_Dc_bernstein_leaf interval mismatch");
    }
    BigRat S_dc; bq_init(&S_dc);
    j_to_bq(&S_dc, j_req(lf_dc, "S"));
    if (S_dc.num.sign <= 0) die("phase converse_Dc_bernstein_leaf S <= 0");
    Poly scaled_Dc; poly_init(&scaled_Dc, Dc->len);
    for (size_t i = 0; i < Dc->len; i++) bq_mul(&scaled_Dc.c[i], &S_dc, &Dc->c[i]);
    verify_bernstein_leaf(&scaled_Dc, &lo_m, &hi_m, j_req(lf_dc, "bs"));
    poly_free(&scaled_Dc);
    bq_free(&S_dc);

    /* 6b. 1-leaf Bernstein enclosure c* in (27753/10000, 27754/10000) on [1428768/1000000, 1428769/1000000] */
    JVal *cb = j_req(phase, "converse_cstar_bracket");
    int64_t cA = j_req(cb, "A")->ival;
    int64_t cB = j_req(cb, "B")->ival;
    int64_t cL = j_req(cb, "L")->ival;
    if (cA != 1428768 || cB != 1428769 || cL != 1000000) die("phase converse_cstar_bracket interval mismatch");
    BigRat clo_q, chi_q, exp_clo, exp_chi, t_lo, t_hi;
    bq_init(&clo_q); bq_init(&chi_q); bq_init(&exp_clo); bq_init(&exp_chi);
    bq_init(&t_lo); bq_init(&t_hi);
    j_to_bq(&clo_q, j_req(cb, "c_lo"));
    j_to_bq(&chi_q, j_req(cb, "c_hi"));
    bq_set_i64(&exp_clo, 27753, 10000);
    bq_set_i64(&exp_chi, 27754, 10000);
    if (!bq_eq(&clo_q, &exp_clo) || !bq_eq(&chi_q, &exp_chi)) die("phase converse_cstar_bracket bounds mismatch");
    bq_set_i64(&t_lo, cA, cL);
    bq_set_i64(&t_hi, cB, cL);

    Poly *p_clo = pa_sub(&pa, pa_mul(&pa, pa_const(&pa, 10000, 1), Nc), pa_mul(&pa, pa_const(&pa, 27753, 1), Dc));
    JVal *lf_clo = j_req(cb, "c_lo_bernstein_leaf");
    if (j_req(lf_clo, "A")->ival != cA || j_req(lf_clo, "B")->ival != cB || j_req(lf_clo, "L")->ival != cL) {
        die("phase c_lo_bernstein_leaf interval mismatch");
    }
    BigRat S_clo; bq_init(&S_clo);
    j_to_bq(&S_clo, j_req(lf_clo, "S"));
    if (S_clo.num.sign <= 0) die("phase c_lo_bernstein_leaf S <= 0");
    Poly scaled_clo; poly_init(&scaled_clo, p_clo->len);
    for (size_t i = 0; i < p_clo->len; i++) bq_mul(&scaled_clo.c[i], &S_clo, &p_clo->c[i]);
    verify_bernstein_leaf(&scaled_clo, &t_lo, &t_hi, j_req(lf_clo, "bs"));
    poly_free(&scaled_clo);
    bq_free(&S_clo);

    Poly *p_chi = pa_sub(&pa, pa_mul(&pa, pa_const(&pa, 27754, 1), Dc), pa_mul(&pa, pa_const(&pa, 10000, 1), Nc));
    JVal *lf_chi = j_req(cb, "c_hi_bernstein_leaf");
    if (j_req(lf_chi, "A")->ival != cA || j_req(lf_chi, "B")->ival != cB || j_req(lf_chi, "L")->ival != cL) {
        die("phase c_hi_bernstein_leaf interval mismatch");
    }
    BigRat S_chi; bq_init(&S_chi);
    j_to_bq(&S_chi, j_req(lf_chi, "S"));
    if (S_chi.num.sign <= 0) die("phase c_hi_bernstein_leaf S <= 0");
    Poly scaled_chi; poly_init(&scaled_chi, p_chi->len);
    for (size_t i = 0; i < p_chi->len; i++) bq_mul(&scaled_chi.c[i], &S_chi, &p_chi->c[i]);
    verify_bernstein_leaf(&scaled_chi, &t_lo, &t_hi, j_req(lf_chi, "bs"));
    poly_free(&scaled_chi);
    bq_free(&S_chi);

    bq_free(&clo_q); bq_free(&chi_q); bq_free(&exp_clo); bq_free(&exp_chi);
    bq_free(&t_lo); bq_free(&t_hi);

    *out_deg = (int)(P_cross->len - 1);
    *out_nbs = n_bs;
    pa_free(&pa);
    bq_free(&q_L); bq_free(&q_R); bq_free(&exp_qL); bq_free(&exp_qR);
    bq_free(&h_lo); bq_free(&h_hi); bq_free(&lo_m); bq_free(&hi_m);
    bq_free(&q_m_lo); bq_free(&q_m_hi); bq_free(&q_i_lo); bq_free(&q_i_hi);
    bq_free(&rec_q_lo); bq_free(&rec_q_hi);
}

/* =========================================================================
 * 8. Main Driver
 * ========================================================================= */

static const char *DISCRETE_FILES[22] = {
    "cyclic_gd_T2_q_m1_100.json",
    "cyclic_gd_T2_q_m1_20.json",
    "cyclic_gd_T2_q_m1_50.json",
    "cyclic_gd_T3_q_m1_100.json",
    "cyclic_gd_T3_q_m1_50.json",
    "cyclic_gd_T4_q_m1_100.json",
    "const_hb_2block_q_m1.json",
    "const_hb_2block_q_m1_10.json",
    "const_hb_2block_q_m1_2.json",
    "const_hb_2block_q_m1_4.json",
    "const_hb_3block_q_m1.json",
    "periodic_hb_T2_q_m1_10.json",
    "periodic_hb_T2_q_m1_100.json",
    "periodic_hb_T2_q_m1_2.json",
    "periodic_hb_T2_q_m1_20.json",
    "periodic_hb_T2_q_m1_4.json",
    "periodic_hb_T3_q_m1.json",
    "periodic_hb_T3_q_m1_10.json",
    "periodic_hb_T3_q_m1_100.json",
    "periodic_hb_T3_q_m1_2.json",
    "periodic_hb_T3_q_m1_20.json",
    "periodic_hb_T3_q_m1_4.json"
};

int main(int argc, char **argv) {
    if (argc >= 3 && strcmp(argv[1], "--single-cert") == 0) {
        JVal *cert = j_load_file(argv[2]);
        const char *kind = j_req(cert, "kind")->sval;
        if (strncmp(kind, "periodic_gd", 11) == 0) verify_discrete_gd(cert);
        else verify_discrete_hb(cert);
        printf("OK single cert: %s\n", j_req(cert, "name")->sval);
        j_free(cert);
        return 0;
    }
    if (argc >= 3 && strcmp(argv[1], "--single-continuum") == 0) {
        JVal *cont = j_load_file(argv[2]);
        int np = 0, nl = 0;
        verify_continuum_all(cont, &np, &nl);
        printf("OK single continuum: %d polys, %d leaves\n", np, nl);
        j_free(cont);
        return 0;
    }
    if (argc >= 3 && strcmp(argv[1], "--single-phase") == 0) {
        JVal *phase = j_load_file(argv[2]);
        int deg = 0, nbs = 0;
        verify_phase_transition(phase, &deg, &nbs);
        printf("OK single phase-transition: deg=%d, %d Bernstein > 0\n", deg, nbs);
        j_free(phase);
        return 0;
    }

    const char *data_dir = (argc >= 2) ? argv[1] : "data";
    char path[2048];
    int n_gd = 0, n_hb = 0, n_direct = 0;

    for (size_t i = 0; i < 22; i++) {
        snprintf(path, sizeof(path), "%s/%s", data_dir, DISCRETE_FILES[i]);
        JVal *cert = j_load_file(path);
        const char *kind = j_req(cert, "kind")->sval;
        if (strncmp(kind, "periodic_gd", 11) == 0) {
            verify_discrete_gd(cert);
            n_gd++;
        } else {
            if (verify_discrete_hb(cert)) n_direct++;
            n_hb++;
        }
        j_free(cert);
    }

    snprintf(path, sizeof(path), "%s/continuum_certificates.json", data_dir);
    JVal *cont = j_load_file(path);
    int n_polys = 0, n_leaves = 0;
    verify_continuum_all(cont, &n_polys, &n_leaves);
    j_free(cont);

    verify_cubic_separation();

    snprintf(path, sizeof(path), "%s/phase_transition_certificate.json", data_dir);
    JVal *phase = j_load_file(path);
    int deg_p = 0, n_bs = 0;
    verify_phase_transition(phase, &deg_p, &n_bs);
    j_free(phase);

    printf("PASS [Strict C99 Zero-Float Chain 2]: Discrete (%d GD + %d HB = 22/22, %d/14 direct-init) | "
           "Continuum (%d/97 polys, %d/100 Bernstein leaves, 0-gap) | "
           "Phase-transition (deg %d, %d dP + converse Dc/c* Bernstein > 0) | Cubic sep OK\n",
           n_gd, n_hb, n_direct, n_polys, n_leaves, deg_p, n_bs);
    return 0;
}
