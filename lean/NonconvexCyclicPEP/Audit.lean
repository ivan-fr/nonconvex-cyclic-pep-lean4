import NonconvexCyclicPEP

/-!
# Pure-Kernel Axiom Audit (`NonconvexCyclicPEP.Audit`)

Prints `#print axioms` for 161 headline theorems across every module of `NonconvexCyclicPEP`.
All theorems must depend strictly on a subset of `{propext, Classical.choice, Quot.sound}`
(with zero custom axioms, zero `Lean.ofReduceBool`, zero `Lean.trustCompiler`, zero `sorryAx`).
-/

-- 1. Core Exact Field, Bernstein, Vanishing-Margin, & PSD Reflection (8)
#print axioms NonconvexCyclicPEP.bernLeaf_sound
#print axioms NonconvexCyclicPEP.bernCover_sound
#print axioms NonconvexCyclicPEP.regime1Ord2_sound
#print axioms NonconvexCyclicPEP.hybrid_ord2_sound
#print axioms NonconvexCyclicPEP.sylvester2_nonneg
#print axioms NonconvexCyclicPEP.sylvester3_nonneg
#print axioms NonconvexCyclicPEP.sylvester4_schur_nonneg
#print axioms NonconvexCyclicPEP.factored_quadMat_nonneg

-- 2. Smooth Class, Exact Piecewise GD Formula, & Abstract Telescoping (9)
#print axioms NonconvexCyclicPEP.gd_branch1_dom
#print axioms NonconvexCyclicPEP.gd_branch2_cubic_sos_dom
#print axioms NonconvexCyclicPEP.gd_all_h_dom_cubic
#print axioms NonconvexCyclicPEP.gd_branch2_t_sos_dom
#print axioms NonconvexCyclicPEP.gd_all_h_dom_t
#print axioms NonconvexCyclicPEP.periodic_lyapunov_steady
#print axioms NonconvexCyclicPEP.periodic_gd_telescope_no_lb
#print axioms NonconvexCyclicPEP.periodic_hb_direct_no_lb
#print axioms NonconvexCyclicPEP.periodic_hb_direct_with_lb

-- 3. Genus-0 Period-2 Curve & Exact Cubic Number-Field Separation (10)
#print axioms NonconvexCyclicPEP.genus0_curve_iff
#print axioms NonconvexCyclicPEP.period2_rank0_collapse
#print axioms NonconvexCyclicPEP.period2_offdiag_identically_zero
#print axioms NonconvexCyclicPEP.period2_S11_exact_factorization
#print axioms NonconvexCyclicPEP.period2_c1_exact_formula
#print axioms NonconvexCyclicPEP.period2_convex_limit_exact
#print axioms NonconvexCyclicPEP.cubic_T2_sign_change
#print axioms NonconvexCyclicPEP.cubic_T2_strictly_decreasing
#print axioms NonconvexCyclicPEP.cubic_GD_sign_change
#print axioms NonconvexCyclicPEP.cubic_GD_strictly_decreasing
#print axioms NonconvexCyclicPEP.q_m1_20_cubic_field_separation

-- 4. Continuum Theorem I: Period-2 Cyclic GD on q ∈ [-0.050176, 0) (14)
#print axioms NonconvexCyclicPEP.ContinuumPeriod2GD.pos_D_pos
#print axioms NonconvexCyclicPEP.ContinuumPeriod2GD.pos_den_h1_pos
#print axioms NonconvexCyclicPEP.ContinuumPeriod2GD.pos_M_c1_pos
#print axioms NonconvexCyclicPEP.ContinuumPeriod2GD.pos_S11_num
#print axioms NonconvexCyclicPEP.ContinuumPeriod2GD.pos_lam01_num
#print axioms NonconvexCyclicPEP.ContinuumPeriod2GD.pos_lam02_num
#print axioms NonconvexCyclicPEP.ContinuumPeriod2GD.pos_lam12_num
#print axioms NonconvexCyclicPEP.ContinuumPeriod2GD.pos_lam20_num
#print axioms NonconvexCyclicPEP.ContinuumPeriod2GD.pos_lam21_num
#print axioms NonconvexCyclicPEP.ContinuumPeriod2GD.pos_branch1_margin
#print axioms NonconvexCyclicPEP.ContinuumPeriod2GD.pos_gd_a0
#print axioms NonconvexCyclicPEP.ContinuumPeriod2GD.pos_gd_u_vanishing_ord2
#print axioms NonconvexCyclicPEP.ContinuumPeriod2GD.pos_gd_v
#print axioms NonconvexCyclicPEP.ContinuumPeriod2GD.continuum_period2_cyclic_gd_beats_gd

-- 5. Continuum Theorem II: Zero-Gap Heavy-Ball on q ∈ [-1, 0) across 4 Patches (13)
#print axioms NonconvexCyclicPEP.ContinuumHeavyBall.Patch0.pos_P_d3
#print axioms NonconvexCyclicPEP.ContinuumHeavyBall.Patch0.pos_S_d4
#print axioms NonconvexCyclicPEP.ContinuumHeavyBall.Patch0.pos_gd_u_vanishing_ord2
#print axioms NonconvexCyclicPEP.ContinuumHeavyBall.Patch0.patch_beats_gd
#print axioms NonconvexCyclicPEP.ContinuumHeavyBall.Patch1.pos_P_d3
#print axioms NonconvexCyclicPEP.ContinuumHeavyBall.Patch1.pos_S_d4
#print axioms NonconvexCyclicPEP.ContinuumHeavyBall.Patch1.patch_beats_gd
#print axioms NonconvexCyclicPEP.ContinuumHeavyBall.Patch2.pos_P_d3
#print axioms NonconvexCyclicPEP.ContinuumHeavyBall.Patch2.pos_S_d4
#print axioms NonconvexCyclicPEP.ContinuumHeavyBall.Patch2.patch_beats_gd
#print axioms NonconvexCyclicPEP.ContinuumHeavyBall.Patch3.pos_P_d3
#print axioms NonconvexCyclicPEP.ContinuumHeavyBall.Patch3.pos_S_d4
#print axioms NonconvexCyclicPEP.ContinuumHeavyBall.Patch3.patch_beats_gd
#print axioms NonconvexCyclicPEP.ContinuumHeavyBall.continuum_all_q_heavy_ball_beats_gd

-- 6. Discrete Reflection Engine (3)
#print axioms NonconvexCyclicPEP.gdDomRat_sound
#print axioms NonconvexCyclicPEP.crossoverRat_sound
#print axioms NonconvexCyclicPEP.matFactor_sound

-- 7. All 6/6 Discrete Periodic GD Certificates (18)
#print axioms NonconvexCyclicPEP.DiscreteGD.cyclic_gd_T2_q_m1_100.check_assembly
#print axioms NonconvexCyclicPEP.DiscreteGD.cyclic_gd_T2_q_m1_100.S_psd
#print axioms NonconvexCyclicPEP.DiscreteGD.cyclic_gd_T2_q_m1_100.slope_beats_all_gd
#print axioms NonconvexCyclicPEP.DiscreteGD.cyclic_gd_T2_q_m1_20.check_assembly
#print axioms NonconvexCyclicPEP.DiscreteGD.cyclic_gd_T2_q_m1_20.S_psd
#print axioms NonconvexCyclicPEP.DiscreteGD.cyclic_gd_T2_q_m1_20.slope_beats_all_gd
#print axioms NonconvexCyclicPEP.DiscreteGD.cyclic_gd_T2_q_m1_50.check_assembly
#print axioms NonconvexCyclicPEP.DiscreteGD.cyclic_gd_T2_q_m1_50.S_psd
#print axioms NonconvexCyclicPEP.DiscreteGD.cyclic_gd_T2_q_m1_50.slope_beats_all_gd
#print axioms NonconvexCyclicPEP.DiscreteGD.cyclic_gd_T3_q_m1_100.check_assembly
#print axioms NonconvexCyclicPEP.DiscreteGD.cyclic_gd_T3_q_m1_100.S_psd
#print axioms NonconvexCyclicPEP.DiscreteGD.cyclic_gd_T3_q_m1_100.slope_beats_all_gd
#print axioms NonconvexCyclicPEP.DiscreteGD.cyclic_gd_T3_q_m1_50.check_assembly
#print axioms NonconvexCyclicPEP.DiscreteGD.cyclic_gd_T3_q_m1_50.S_psd
#print axioms NonconvexCyclicPEP.DiscreteGD.cyclic_gd_T3_q_m1_50.slope_beats_all_gd
#print axioms NonconvexCyclicPEP.DiscreteGD.cyclic_gd_T4_q_m1_100.check_assembly
#print axioms NonconvexCyclicPEP.DiscreteGD.cyclic_gd_T4_q_m1_100.S_psd
#print axioms NonconvexCyclicPEP.DiscreteGD.cyclic_gd_T4_q_m1_100.slope_beats_all_gd

-- 8. All 16/16 Discrete Heavy-Ball Certificates + 14/14 Direct-Init Crossovers (76)
#print axioms NonconvexCyclicPEP.DiscreteHB.const_hb_2block_q_m1.check_step_assembly
#print axioms NonconvexCyclicPEP.DiscreteHB.const_hb_2block_q_m1.P_psd
#print axioms NonconvexCyclicPEP.DiscreteHB.const_hb_2block_q_m1.S_step_psd
#print axioms NonconvexCyclicPEP.DiscreteHB.const_hb_2block_q_m1.S_init_psd
#print axioms NonconvexCyclicPEP.DiscreteHB.const_hb_2block_q_m1.beats_gd_from_N0
#print axioms NonconvexCyclicPEP.DiscreteHB.const_hb_2block_q_m1_10.check_step_assembly
#print axioms NonconvexCyclicPEP.DiscreteHB.const_hb_2block_q_m1_10.P_psd
#print axioms NonconvexCyclicPEP.DiscreteHB.const_hb_2block_q_m1_10.S_step_psd
#print axioms NonconvexCyclicPEP.DiscreteHB.const_hb_2block_q_m1_10.S_init_psd
#print axioms NonconvexCyclicPEP.DiscreteHB.const_hb_2block_q_m1_10.beats_gd_from_N0
#print axioms NonconvexCyclicPEP.DiscreteHB.const_hb_2block_q_m1_2.check_step_assembly
#print axioms NonconvexCyclicPEP.DiscreteHB.const_hb_2block_q_m1_2.P_psd
#print axioms NonconvexCyclicPEP.DiscreteHB.const_hb_2block_q_m1_2.S_step_psd
#print axioms NonconvexCyclicPEP.DiscreteHB.const_hb_2block_q_m1_2.S_init_psd
#print axioms NonconvexCyclicPEP.DiscreteHB.const_hb_2block_q_m1_2.beats_gd_from_N0
#print axioms NonconvexCyclicPEP.DiscreteHB.const_hb_2block_q_m1_4.check_step_assembly
#print axioms NonconvexCyclicPEP.DiscreteHB.const_hb_2block_q_m1_4.P_psd
#print axioms NonconvexCyclicPEP.DiscreteHB.const_hb_2block_q_m1_4.S_step_psd
#print axioms NonconvexCyclicPEP.DiscreteHB.const_hb_2block_q_m1_4.S_init_psd
#print axioms NonconvexCyclicPEP.DiscreteHB.const_hb_2block_q_m1_4.beats_gd_from_N0
#print axioms NonconvexCyclicPEP.DiscreteHB.const_hb_3block_q_m1.check_step_assembly
#print axioms NonconvexCyclicPEP.DiscreteHB.const_hb_3block_q_m1.P_psd
#print axioms NonconvexCyclicPEP.DiscreteHB.const_hb_3block_q_m1.S_step_psd
#print axioms NonconvexCyclicPEP.DiscreteHB.const_hb_3block_q_m1.S_init_psd
#print axioms NonconvexCyclicPEP.DiscreteHB.const_hb_3block_q_m1.beats_gd_from_N0
#print axioms NonconvexCyclicPEP.DiscreteHB.periodic_hb_T2_q_m1_10.check_step_assembly
#print axioms NonconvexCyclicPEP.DiscreteHB.periodic_hb_T2_q_m1_10.P_psd
#print axioms NonconvexCyclicPEP.DiscreteHB.periodic_hb_T2_q_m1_10.S_step_psd
#print axioms NonconvexCyclicPEP.DiscreteHB.periodic_hb_T2_q_m1_10.S_init_psd
#print axioms NonconvexCyclicPEP.DiscreteHB.periodic_hb_T2_q_m1_10.beats_gd_from_N0
#print axioms NonconvexCyclicPEP.DiscreteHB.periodic_hb_T2_q_m1_100.check_step_assembly
#print axioms NonconvexCyclicPEP.DiscreteHB.periodic_hb_T2_q_m1_100.P_psd
#print axioms NonconvexCyclicPEP.DiscreteHB.periodic_hb_T2_q_m1_100.S_step_psd
#print axioms NonconvexCyclicPEP.DiscreteHB.periodic_hb_T2_q_m1_100.slope_beats_all_gd
#print axioms NonconvexCyclicPEP.DiscreteHB.periodic_hb_T2_q_m1_2.check_step_assembly
#print axioms NonconvexCyclicPEP.DiscreteHB.periodic_hb_T2_q_m1_2.P_psd
#print axioms NonconvexCyclicPEP.DiscreteHB.periodic_hb_T2_q_m1_2.S_step_psd
#print axioms NonconvexCyclicPEP.DiscreteHB.periodic_hb_T2_q_m1_2.S_init_psd
#print axioms NonconvexCyclicPEP.DiscreteHB.periodic_hb_T2_q_m1_2.beats_gd_from_N0
#print axioms NonconvexCyclicPEP.DiscreteHB.periodic_hb_T2_q_m1_20.check_step_assembly
#print axioms NonconvexCyclicPEP.DiscreteHB.periodic_hb_T2_q_m1_20.P_psd
#print axioms NonconvexCyclicPEP.DiscreteHB.periodic_hb_T2_q_m1_20.S_step_psd
#print axioms NonconvexCyclicPEP.DiscreteHB.periodic_hb_T2_q_m1_20.S_init_psd
#print axioms NonconvexCyclicPEP.DiscreteHB.periodic_hb_T2_q_m1_20.beats_gd_from_N0
#print axioms NonconvexCyclicPEP.DiscreteHB.periodic_hb_T2_q_m1_4.check_step_assembly
#print axioms NonconvexCyclicPEP.DiscreteHB.periodic_hb_T2_q_m1_4.P_psd
#print axioms NonconvexCyclicPEP.DiscreteHB.periodic_hb_T2_q_m1_4.S_step_psd
#print axioms NonconvexCyclicPEP.DiscreteHB.periodic_hb_T2_q_m1_4.S_init_psd
#print axioms NonconvexCyclicPEP.DiscreteHB.periodic_hb_T2_q_m1_4.beats_gd_from_N0
#print axioms NonconvexCyclicPEP.DiscreteHB.periodic_hb_T3_q_m1.check_step_assembly
#print axioms NonconvexCyclicPEP.DiscreteHB.periodic_hb_T3_q_m1.P_psd
#print axioms NonconvexCyclicPEP.DiscreteHB.periodic_hb_T3_q_m1.S_step_psd
#print axioms NonconvexCyclicPEP.DiscreteHB.periodic_hb_T3_q_m1.S_init_psd
#print axioms NonconvexCyclicPEP.DiscreteHB.periodic_hb_T3_q_m1.beats_gd_from_N0
#print axioms NonconvexCyclicPEP.DiscreteHB.periodic_hb_T3_q_m1_10.check_step_assembly
#print axioms NonconvexCyclicPEP.DiscreteHB.periodic_hb_T3_q_m1_10.P_psd
#print axioms NonconvexCyclicPEP.DiscreteHB.periodic_hb_T3_q_m1_10.S_step_psd
#print axioms NonconvexCyclicPEP.DiscreteHB.periodic_hb_T3_q_m1_10.S_init_psd
#print axioms NonconvexCyclicPEP.DiscreteHB.periodic_hb_T3_q_m1_10.beats_gd_from_N0
#print axioms NonconvexCyclicPEP.DiscreteHB.periodic_hb_T3_q_m1_100.check_step_assembly
#print axioms NonconvexCyclicPEP.DiscreteHB.periodic_hb_T3_q_m1_100.P_psd
#print axioms NonconvexCyclicPEP.DiscreteHB.periodic_hb_T3_q_m1_100.S_step_psd
#print axioms NonconvexCyclicPEP.DiscreteHB.periodic_hb_T3_q_m1_100.slope_beats_all_gd
#print axioms NonconvexCyclicPEP.DiscreteHB.periodic_hb_T3_q_m1_2.check_step_assembly
#print axioms NonconvexCyclicPEP.DiscreteHB.periodic_hb_T3_q_m1_2.P_psd
#print axioms NonconvexCyclicPEP.DiscreteHB.periodic_hb_T3_q_m1_2.S_step_psd
#print axioms NonconvexCyclicPEP.DiscreteHB.periodic_hb_T3_q_m1_2.S_init_psd
#print axioms NonconvexCyclicPEP.DiscreteHB.periodic_hb_T3_q_m1_2.beats_gd_from_N0
#print axioms NonconvexCyclicPEP.DiscreteHB.periodic_hb_T3_q_m1_20.check_step_assembly
#print axioms NonconvexCyclicPEP.DiscreteHB.periodic_hb_T3_q_m1_20.P_psd
#print axioms NonconvexCyclicPEP.DiscreteHB.periodic_hb_T3_q_m1_20.S_step_psd
#print axioms NonconvexCyclicPEP.DiscreteHB.periodic_hb_T3_q_m1_20.S_init_psd
#print axioms NonconvexCyclicPEP.DiscreteHB.periodic_hb_T3_q_m1_20.beats_gd_from_N0
#print axioms NonconvexCyclicPEP.DiscreteHB.periodic_hb_T3_q_m1_4.check_step_assembly
#print axioms NonconvexCyclicPEP.DiscreteHB.periodic_hb_T3_q_m1_4.P_psd
#print axioms NonconvexCyclicPEP.DiscreteHB.periodic_hb_T3_q_m1_4.S_step_psd
#print axioms NonconvexCyclicPEP.DiscreteHB.periodic_hb_T3_q_m1_4.S_init_psd
#print axioms NonconvexCyclicPEP.DiscreteHB.periodic_hb_T3_q_m1_4.beats_gd_from_N0

-- 9. Master Synthesis Theorems (6)
#print axioms NonconvexCyclicPEP.Main.main_genus0_period2_and_cubic_separation
#print axioms NonconvexCyclicPEP.Main.main_continuum_period2_gd
#print axioms NonconvexCyclicPEP.Main.main_continuum_heavy_ball_zero_gap
#print axioms NonconvexCyclicPEP.Main.main_all_6_periodic_gd_certified
#print axioms NonconvexCyclicPEP.Main.main_all_16_heavy_ball_certified
#print axioms NonconvexCyclicPEP.Main.main_all_14_direct_crossovers_certified
