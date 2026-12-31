module

public import SemialgMoments.Families.AlgCaseGen
public import SemialgMoments.Families.AtomHypR
public import SemialgMoments.Families.BranchAny
public import SemialgMoments.Families.BranchGerm
public import SemialgMoments.Families.ConstantsLit
public import SemialgMoments.Families.ContinuationPath
public import SemialgMoments.Families.ContinuationSing
public import SemialgMoments.Families.CoreMProof
public import SemialgMoments.Families.DiagGen
public import SemialgMoments.Families.DiagPres
public import SemialgMoments.Families.DiffLat
public import SemialgMoments.Families.ExpanTwo
public import SemialgMoments.Families.G1Main
public import SemialgMoments.Families.GapLower
public import SemialgMoments.Families.GapTaylor
public import SemialgMoments.Families.Growth2
public import SemialgMoments.Families.LatticeLit
public import SemialgMoments.Families.LemmaCauchy
public import SemialgMoments.Families.LiftDone
public import SemialgMoments.Families.MGAny
public import SemialgMoments.Families.MGLit
public import SemialgMoments.Families.MellinLit
public import SemialgMoments.Families.MonoAny
public import SemialgMoments.Families.MonoSharp
public import SemialgMoments.Families.MonoUniform
public import SemialgMoments.Families.MonoZero
public import SemialgMoments.Families.Packaging
public import SemialgMoments.Families.PiLevel
public import SemialgMoments.Families.RayDeg
public import SemialgMoments.Families.Rays1
public import SemialgMoments.Families.Rays1Aff
public import SemialgMoments.Families.RaysAff
public import SemialgMoments.Families.RaysH
public import SemialgMoments.Families.RaysInv
public import SemialgMoments.Families.RaysN3
public import SemialgMoments.Families.Sep8
public import SemialgMoments.Families.SingFormX
public import SemialgMoments.Families.SingPairAmb
public import SemialgMoments.Families.SingPairing
public import SemialgMoments.Families.StieltjesLit
public import SemialgMoments.Families.ThmARealise
public import SemialgMoments.Families.ThmAUncond
public import SemialgMoments.Families.ThmBCirc
public import SemialgMoments.Families.ThmCAtom
public import SemialgMoments.Families.ThmCW
public import SemialgMoments.Families.ThmDFull
public import SemialgMoments.Families.Unconditional
public import SemialgMoments.Families.VanishGen
public import SemialgMoments.New.ArithVarVar
public import SemialgMoments.New.BinomDim
public import SemialgMoments.New.HodgeLevel
public import SemialgMoments.New.LevelProducts
public import SemialgMoments.New.LogField
public import SemialgMoments.New.MZVLevel
public import SemialgMoments.New.MassHypCor
public import SemialgMoments.New.PeriodLevel
public import SemialgMoments.New.VolTameIntegral
public import SemialgMoments.PairThms
public import SemialgMoments.Shifts.DilMain
public import SemialgMoments.Shifts.Exist
public import SemialgMoments.Shifts.ShiftMain
public import SemialgMoments.ThmE.Closure
public import SemialgMoments.ThmE.RankLemma
public import SemialgMoments.ThmE.Tangent

/-!
# Index of the results of the paper, with its numbering

Every name `SemialgMoments.Paper.x_i_j` is the result `i.j` of the paper in `paper/` (Theorems A–E
keep their letters; suffixes name parts or variants). The statements and their documentation are at
the original declarations. Every result is unconditional, with the standard axioms only. Appendix B
of the paper lists the places where a formal statement differs in form from the written one.

The headline theorems are restated with self-contained definitions in `Challenge.lean` and proved
in `Solution.lean`.
-/

@[expose] public section

namespace SemialgMoments.Paper

/-! ## Theorem A -/

alias thm_A := SemialgMoments.ArithVar.thmA
alias thm_A_zero := SemialgMoments.ArithVar.thmA_zero
alias thm_A_realise := SemialgMoments.ArithVar.thmA_realise

/-! ## Theorem B -/

alias thm_B := SemialgMoments.ArithVar.thmB_uncond
alias thm_B_diffOp := SemialgMoments.ArithVar.thmB_diffOp_uncond
alias thm_B_converse := SemialgMoments.ArithVar.thmB_converse
alias thm_B_circuit := SemialgMoments.ArithVar.thmB_circuit
alias thm_B_minjump := SemialgMoments.ArithVar.thmB_minjump

/-! ## Theorem C -/

alias thm_C := SemialgMoments.ThmCMero.thmC_complex
alias thm_C_atom := SemialgMoments.ThmCMero.thmC_atom

/-! ## Corollary 2.3 and (2.8) -/

alias cor_2_3 := SemialgMoments.ArithVar.thmC_uncond

/-! ## Corollary 2.4 -/

alias cor_2_4_i_binom := SemialgMoments.binom_mdim_top
alias cor_2_4_i_catalan := SemialgMoments.catalan_mdim_top
alias cor_2_4_ii_binom := SemialgMoments.binom_mdim_eq_uncond
alias cor_2_4_ii_catalan := SemialgMoments.catalan_mdim_eq_uncond

/-! ## Theorem D (in the Nilsson ring, and for germs and loops) -/

alias thm_D := SemialgMoments.ThmE.Analytic.thmD_any
alias thm_D_germ := SemialgMoments.ThmE.Analytic.thmD_germ

/-! ## Corollary 2.5 -/

alias cor_2_5 := SemialgMoments.ThmE.Analytic.cor_reducible_any
alias cor_2_5_algebraic := SemialgMoments.ThmE.Analytic.cor_algebraic_any
alias cor_2_5_germ := SemialgMoments.ThmE.Analytic.cor_reducible_germ

/-! ## Theorem E and Corollary 2.6 -/

alias thm_E := SemialgMoments.ThmE.Analytic.theoremE_uncond
alias cor_2_6_i := SemialgMoments.ThmE.Transc.transc_one_uncond
alias cor_2_6_ii := SemialgMoments.ThmE.Transc.transc_two_uncond
alias cor_2_6_iii := SemialgMoments.ThmE.Transc.transc_three_uncond

/-! ## Section 3: arithmetic inputs (from the OpenAI library) -/

alias thm_3_1 := SemialgMoments.inv_pi_not_mem
alias thm_3_2 := SemialgMoments.period_level_kz
alias hodge_bound_R := SemialgMoments.natDegree_le_of_mem_kzSpan

/-! ## Section 4 -/

alias lem_4_2 := SemialgMoments.VolTame.fibre_integralK
alias lem_4_3_i := SemialgMoments.Growth1Gen.growth_one
alias lem_4_3_ii := SemialgMoments.ArithVar.expCoeff_unique
alias lem_4_3_iii := SemialgMoments.ArithVar.massHyp
alias lem_4_4 := SemialgMoments.ThmCMero.mellin_lit
alias prop_4_5 := SemialgMoments.ArithVar.prop_moving_full

/-! ## Section 5 -/

alias lem_5_1 := SemialgMoments.ArithVar.lemma_cauchy
alias thm_5_2_i_ray := SemialgMoments.ArithVar.rays1_ray_H
alias thm_5_2_i_aff := SemialgMoments.ArithVar.rays1_aff
alias thm_5_2_ii_ray := SemialgMoments.ArithVar.varInclusion_ray
alias thm_5_2_ii_ray_H := SemialgMoments.ArithVar.rays2_ray_H
alias thm_5_2_ii_aff := SemialgMoments.ArithVar.varInclusion_aff
alias cor_5_3_one_ray := SemialgMoments.ArithVar.raycoeff1_ray_H
alias cor_5_3_one_aff := SemialgMoments.ArithVar.raycoeff1_aff'
alias cor_5_3_two_ray := SemialgMoments.ArithVar.raycoeff_ray_H
alias cor_5_3_two_aff := SemialgMoments.ArithVar.raycoeff_aff_all

/-! ## Sections 6 and 7 -/

alias prop_6_1 := SemialgMoments.ArithVar.prop_pilevel
alias prop_6_1_pi_pow := SemialgMoments.ArithVar.ell_pi_pow_all
alias lem_6_2 := SemialgMoments.ThmCMero.stieltjes_lit
alias prop_7_1_R := SemialgMoments.natDegree_le_of_mem_kzSpan
alias prop_7_1_S := SemialgMoments.natDegree_le_of_mem_saSpan
alias prop_7_1 := SemialgMoments.natDegree_le_ell
alias cor_7_2_i_log := SemialgMoments.LevelProducts.ell_log
alias cor_7_2_ii := SemialgMoments.LevelProducts.ell_mzv
alias cor_7_2_iii := SemialgMoments.LevelProducts.ell_pi_pow_mul_logs_mul_mzvs
alias cor_7_2_zeta_three_pow := SemialgMoments.MZV.zeta_three_pow_not_mem_saSpan

/-! ## Sections 8 and 9 -/

alias lem_8_1 := SemialgMoments.ArithVar.VarN.LiftLit.statement
alias lem_8_2 := SemialgMoments.ArithVar.VarN.RayTop.Sing.pairing_path
alias lem_8_2_sing := SemialgMoments.ArithVar.VarN.RayTop.Sing.pairing_sing
alias prop_8_3 := SemialgMoments.ArithVar.VarN.RayTop.Sing.continuation_path
alias prop_8_3_sing := SemialgMoments.ArithVar.VarN.RayTop.Sing.continuation_sing
alias lem_9_1_fibre := SemialgMoments.ArithVar.VarN.RayTop.Sing.transportlemma_fibre_X
alias lem_9_1_comp := SemialgMoments.ArithVar.VarN.RayTop.Sing.transportlemma_comp_X

/-! ## Section 10 -/

alias lem_10_1 := SemialgMoments.ThmE.Analytic.LatticeZ.lattice_lit
alias lem_10_1_any := SemialgMoments.ThmE.Analytic.lattice_any
alias lem_10_2 := SemialgMoments.ThmE.Analytic.LatticeZ.idempotent_lit
alias lem_10_2_any := SemialgMoments.ThmE.Analytic.idempotent_any
alias lem_10_3_i := SemialgMoments.MG.mk_mem_CR_any
alias lem_10_3_i_cond := SemialgMoments.MG.nilsCond_any
alias lem_10_3_ii := SemialgMoments.ThmE.Analytic.mg_two
alias lem_10_3_iii := SemialgMoments.ThmE.Analytic.mg_three
alias lem_10_4_i := SemialgMoments.DiffWr.exists_LU
alias lem_10_4_ii := SemialgMoments.DiffWr.le_iff_dvd
alias lem_10_4_iii := SemialgMoments.DiffWr.factor_LU
alias lem_10_5 := SemialgMoments.ThmE.Analytic.descent_any
alias lem_10_5_full := SemialgMoments.ThmE.Analytic.descent_full
alias lem_10_6 := SemialgMoments.HankelCongr.kronecker

/-- Theorem 10.7 (Theorem D′): Theorem D when `ℚ(M_0, M_1, …) ∩ π𝒫 = {0}`. -/
alias thm_10_7 := SemialgMoments.ThmE.Analytic.thmD_germ_gen
/-- Theorem 10.7 (Theorem D′), the conclusion of Corollary 2.5. -/
alias thm_10_7_reducible := SemialgMoments.ThmE.Analytic.cor_reducible_germ_gen
alias thm_10_7_any := SemialgMoments.ThmE.Analytic.thmD_any_gen
alias thm_10_7_reducible_any := SemialgMoments.ThmE.Analytic.cor_reducible_any_gen
alias lem_10_6_ring := SemialgMoments.HankelCongr.eventualLinRec_of_congr_ring
alias lem_10_5_k := SemialgMoments.ThmE.Analytic.descent_coeff_k

/-- Proposition 10.9: `ℚ̄(log α) ∩ π𝒫 = {0}` for real algebraic `α > 0`, `α ≠ 1`. -/
alias prop_10_9 := SemialgMoments.LogField.logField_inter_piP
/-- Proposition 10.9: sequences in `ℚ̄(log α)` satisfy the hypothesis of Theorem D′. -/
alias prop_10_9_piFree := SemialgMoments.LogField.piFree_of_mem_logField
/-- The example after Proposition 10.9: `M_m = log 2/(m+1)`. -/
alias prop_10_9_log_two := SemialgMoments.LogField.piFree_log_two

/-! ## Section 11 -/

alias lem_11_1 := SemialgMoments.DiagPres.diag_moment_gen
alias lem_11_1_formula := SemialgMoments.DiagPres.diag_formula
alias lem_11_1_pres := SemialgMoments.DiagPres.hasPres_diag
/-- Lemma 11.2 (1): the set `𝔅 = ⋃_k π^{-k} 𝒮_k`, as an additive group. -/
alias lem_11_2_i_set := SemialgMoments.ThmE.Analytic.BV
/-- Lemma 11.2 (1): `𝔅` is stable under multiplication by `ℚ̄`. -/
alias lem_11_2_i_smul := SemialgMoments.ThmE.Analytic.AQ_mul_BV
/-- Lemma 11.2 (1): `𝔅 ∩ π𝒫 = {0}`. -/
alias lem_11_2_i := SemialgMoments.ThmE.Analytic.piV_BV
alias lem_11_2_ii := SemialgMoments.ThmE.Analytic.two2_core
alias lem_11_2_iii := SemialgMoments.ThmE.Analytic.two3_core
alias lem_11_2_iii_D0 := SemialgMoments.ThmE.Analytic.two3_D0
alias lem_11_3 := SemialgMoments.ThmE.Analytic.invariants_two
alias prop_11_4 := SemialgMoments.ThmE.Analytic.algcase_general
alias lem_11_5 := SemialgMoments.ThmE.constants_first
alias lem_11_5_inter := SemialgMoments.ThmE.constants_inter
alias lem_11_5_trdeg := SemialgMoments.ThmE.constants_trdeg
alias lem_11_6_i := SemialgMoments.ThmE.eq_on_Apts
alias lem_11_6_ii_mul := SemialgMoments.ThmE.mulPt_mem
alias lem_11_6_ii_inv := SemialgMoments.ThmE.invPt_mem
alias lem_11_6_iii := SemialgMoments.ThmE.tangent_at
alias lem_11_7 := SemialgMoments.ThmE.liealg_formula
alias lem_11_8_F := SemialgMoments.ThmE.vanish_F
alias lem_11_8_k := SemialgMoments.ThmE.vanish_k
alias lem_11_9 := SemialgMoments.ThmE.rank_lemma_orbit
alias lem_11_10 := SemialgMoments.ThmE.Sep8.complexDataHyp
alias lem_11_10_uniform := SemialgMoments.ThmE.Analytic.complexdata_uniform
alias lem_11_11 := SemialgMoments.ThmE.Sep8.specialHyp

/-! ## Sections 12 and 13 -/

alias thm_12_1_i := SemialgMoments.Shifts.shifts_one
alias thm_12_1_ii := SemialgMoments.Shifts.shifts_two
alias thm_12_1_i_frac := SemialgMoments.Shifts.shifts_one_frac
alias thm_12_1_ii_frac := SemialgMoments.Shifts.shifts_two_frac
alias cor_13_1 := SemialgMoments.MG.cor_mono_any_e
alias cor_13_1_zero := SemialgMoments.MG.cor_mono_zero_any
alias cor_13_1_uniform := SemialgMoments.MG.cor_mono_full
alias cor_13_1_sharp_V := SemialgMoments.MG.sharp_V_inf
alias cor_13_1_sharp_W := SemialgMoments.MG.sharp_W_zero
alias cor_13_1_sharp_W_one := SemialgMoments.MG.sharp_W_zero_one
alias prop_13_2 := SemialgMoments.ArithVar.gap_iff
alias prop_13_2_ell := SemialgMoments.ArithVar.gap_ell
alias prop_13_2_taylor := SemialgMoments.ArithVar.gap_taylor

end SemialgMoments.Paper

end
