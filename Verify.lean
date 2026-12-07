import Blotto

/-!
# Verification

Prints the main statements and the axioms their proofs depend on.  Each line should read
`[propext, Classical.choice, Quot.sound]`, the standard axioms of Lean and Mathlib (a few
statements need only `propext`); an unfinished proof (`sorry`) would show up here as `sorryAx`.

Run with `lake env lean Verify.lean` after `lake build`.
-/

-- The discrete Colonel Blotto game
#check @Blotto.IsValue.unique
#check @Blotto.isValue_of_check
#check @Blotto.prop31
#check @Blotto.theorem34
#check @Blotto.six_cases
#check @Blotto.value_12_4
#check @Blotto.range_covered
#print axioms Blotto.IsValue.unique
#print axioms Blotto.isValue_of_check
#print axioms Blotto.prop31
#print axioms Blotto.theorem34
#print axioms Blotto.six_cases
#print axioms Blotto.value_12_4
#print axioms Blotto.range_covered
#check @Blotto.Mixed.gain_shuffle
#check @Blotto.Mixed.loss_shuffle
#check @Blotto.lotto_optimal
#check @Blotto.lotto_form
#check @Blotto.Mixed.lloss_eq
#check @Blotto.Mixed.lgain_eq
#check @Blotto.Mixed.e_anti
#check @Blotto.Mixed.δ_mono
#check @Blotto.value_of_shortfalls
#check @Blotto.merge_a
#check @Blotto.merge_b
#check @Blotto.merge_value
#check @Blotto.Mixed.δ_eq_Phi
#check @Blotto.Mixed.e_eq_y
#check @Blotto.Mixed.y_eq_Phi
#check @Blotto.Mixed.lgain_deficit
#check @Blotto.Mixed.lloss_deficit
#check @Blotto.sum_deficit_ge
#check @Blotto.value_of_deficits
#check @Blotto.Phi_zero
#check @Blotto.Phi_step
#check @Blotto.Phi_parity
#check @Blotto.cert_a
#check @Blotto.cert_b
#check @Blotto.cert_b_Phi
#print axioms Blotto.Mixed.gain_shuffle
#print axioms Blotto.Mixed.loss_shuffle
#print axioms Blotto.lotto_optimal
#print axioms Blotto.lotto_form
#print axioms Blotto.Mixed.lloss_eq
#print axioms Blotto.Mixed.lgain_eq
#print axioms Blotto.Mixed.e_anti
#print axioms Blotto.Mixed.δ_mono
#print axioms Blotto.value_of_shortfalls
#print axioms Blotto.merge_a
#print axioms Blotto.merge_b
#print axioms Blotto.merge_value
#print axioms Blotto.Mixed.δ_eq_Phi
#print axioms Blotto.Mixed.e_eq_y
#print axioms Blotto.Mixed.y_eq_Phi
#print axioms Blotto.Mixed.lgain_deficit
#print axioms Blotto.Mixed.lloss_deficit
#print axioms Blotto.sum_deficit_ge
#print axioms Blotto.value_of_deficits
#print axioms Blotto.Phi_zero
#print axioms Blotto.Phi_step
#print axioms Blotto.Phi_parity
#print axioms Blotto.cert_a
#print axioms Blotto.cert_b
#print axioms Blotto.cert_b_Phi
#check @Blotto.fstep_coord
#check @Blotto.fstep_mono
#check @Blotto.fstep_a
#check @Blotto.fstep_a'
#check @Blotto.fstep_b
#check @Blotto.plateau
#check @Blotto.triangle
#check @Blotto.triangle_K2
#check @Blotto.triangle_prime
#check @Blotto.theorem7
#print axioms Blotto.fstep_coord
#print axioms Blotto.fstep_mono
#print axioms Blotto.fstep_a
#print axioms Blotto.fstep_a'
#print axioms Blotto.fstep_b
#print axioms Blotto.plateau
#print axioms Blotto.triangle
#print axioms Blotto.triangle_K2
#print axioms Blotto.triangle_prime
#print axioms Blotto.theorem7
#check @Blotto.upper_of_deficits
#check @Blotto.prop12_I
#check @Blotto.prop12_II
#check @Blotto.prop12_III
#check @Blotto.prop12_IV
#check @Blotto.prop12_y
#check @Blotto.prop12
#print axioms Blotto.upper_of_deficits
#print axioms Blotto.prop12_I
#print axioms Blotto.prop12_II
#print axioms Blotto.prop12_III
#print axioms Blotto.prop12_IV
#print axioms Blotto.prop12_y
#print axioms Blotto.prop12
#check @Blotto.DStrat.lower_of_lin
#check @Blotto.DStrat.lower_of_sup
#check @Blotto.three_even
#check @Blotto.four_even
#check @Blotto.odd_a
#check @Blotto.odd_b
#check @Blotto.odd_c
#check @Blotto.II_even
#check @Blotto.II_odd_o
#check @Blotto.II_odd_e
#check @Blotto.IV_three
#check @Blotto.IV_four
#check @Blotto.Phi_Mab
#check @Blotto.Phi_Mab_sup
#check @Blotto.III_a
#check @Blotto.III_b
#check @Blotto.Phi_Mlow
#check @Blotto.Phi_Mlow_sup
#check @Blotto.lowerI
#check @Blotto.lowerII_even
#check @Blotto.lowerII_odd
#check @Blotto.lowerIII
#check @Blotto.lowerIV
#check @Blotto.prop21
#check @Blotto.theorem11_partial
#check @Blotto.sup_combL
#check @Blotto.sup_rho
#check @Blotto.Config.lower
#check @Blotto.coreConfig
#check @Blotto.Config.step
#check @Blotto.Seed.seedConfig
#check @Blotto.Seed.seed_sup
#check @Blotto.Seed.keyIneq
#check @Blotto.Seed.u_nonneg_small
#check @Blotto.theorem30
#check @Blotto.lowerIII_big
#check @Blotto.theorem11
#check @Blotto.prop8
#check @Blotto.cor9
#check @Blotto.cor9_fails
#check @Blotto.sec16
#check @Blotto.value_9_3
#print axioms Blotto.DStrat.lower_of_lin
#print axioms Blotto.DStrat.lower_of_sup
#print axioms Blotto.three_even
#print axioms Blotto.four_even
#print axioms Blotto.odd_a
#print axioms Blotto.odd_b
#print axioms Blotto.odd_c
#print axioms Blotto.II_even
#print axioms Blotto.II_odd_o
#print axioms Blotto.II_odd_e
#print axioms Blotto.IV_three
#print axioms Blotto.IV_four
#print axioms Blotto.Phi_Mab
#print axioms Blotto.Phi_Mab_sup
#print axioms Blotto.III_a
#print axioms Blotto.III_b
#print axioms Blotto.Phi_Mlow
#print axioms Blotto.Phi_Mlow_sup
#print axioms Blotto.lowerI
#print axioms Blotto.lowerII_even
#print axioms Blotto.lowerII_odd
#print axioms Blotto.lowerIII
#print axioms Blotto.lowerIV
#print axioms Blotto.prop21
#print axioms Blotto.theorem11_partial
#print axioms Blotto.sup_combL
#print axioms Blotto.sup_rho
#print axioms Blotto.Config.lower
#print axioms Blotto.coreConfig
#print axioms Blotto.Config.step
#print axioms Blotto.Seed.seedConfig
#print axioms Blotto.Seed.seed_sup
#print axioms Blotto.Seed.keyIneq
#print axioms Blotto.Seed.u_nonneg_small
#print axioms Blotto.theorem30
#print axioms Blotto.lowerIII_big
#print axioms Blotto.theorem11
#print axioms Blotto.prop8
#print axioms Blotto.cor9
#print axioms Blotto.cor9_fails
#print axioms Blotto.sec16
#print axioms Blotto.value_9_3
#print axioms Blotto.lemma23
#print axioms Blotto.lemma23_Gam
#print axioms Blotto.lemma23_config
#print axioms Blotto.winB_pi
#print axioms Blotto.prop24_shortfall
#print axioms Blotto.prop24_value
#print axioms Blotto.prop22a
#print axioms Blotto.prop22b
#check @Blotto.prop22a
#print axioms Blotto.theorem32
#print axioms Blotto.theorem32_counts
#print axioms Blotto.mem_cases32
#print axioms Blotto.thm32_K3
#print axioms Blotto.thm32_K4
#print axioms Blotto.thm32_K5
#print axioms Blotto.thm32_K6
#print axioms Blotto.thm32_K7
#print axioms Blotto.thm32_K8
#check @Blotto.theorem32

-- Declarations named in the paper's list of results verified in Lean
#print axioms Blotto.lotto_optimal
#print axioms Blotto.value_of_shortfalls
#print axioms Blotto.merge_value
#print axioms Blotto.value_of_deficits
#print axioms Blotto.Phi_step
#print axioms Blotto.cert_b_Phi
#print axioms Blotto.theorem7
#print axioms Blotto.prop8
#print axioms Blotto.cor9
#print axioms Blotto.fstep_a
#print axioms Blotto.theorem11
#print axioms Blotto.prop12
#print axioms Blotto.three_even
#print axioms Blotto.four_even
#print axioms Blotto.odd_a
#print axioms Blotto.II_even
#print axioms Blotto.II_odd_o
#print axioms Blotto.IV_three
#print axioms Blotto.IV_four
#print axioms Blotto.III_a
#print axioms Blotto.prop21
#print axioms Blotto.prop22b
#print axioms Blotto.lemma23
#print axioms Blotto.prop24_value
#print axioms Blotto.sup_combL
#print axioms Blotto.sup_rho
#print axioms Blotto.newL_good
#print axioms Blotto.Seed.tm_T
#print axioms Blotto.Seed.seed_sup
#print axioms Blotto.theorem30
#print axioms Blotto.prop31
#print axioms Blotto.theorem32
#print axioms Blotto.theorem34
