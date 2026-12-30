module

public import SemialgMoments.New.AlgGen1

/-!
# Splitting off the atoms of a semialgebraic pair

`Nice.pair` turns a nice pair into a semialgebraic pair.  `contPart` is the continuous part of a
nice pair: the same `f`, with `g` set to `0` on the (finitely many) fibres on which `f` is locally
constant.  It is again a nice pair, it has no atoms, and its moments are
`M_m - Σ_a a^m μ({f = a})`.

`alg_sub_poly_div` is the elementary fact that subtracting a rational power series preserves
algebraicity over `ℂ[t]`; combined with the splitting it reduces Theorem 1 (1) of
`notes/bridges/bridge2_arnold_vassiliev.md` to the case of a pair without atoms
(`alg_general_of_atomfree`).
-/

open MeasureTheory Metric Set Filter Bornology Topology Problem26 Problem26.Thimble
open OAI.NumberTheory.Transcendence

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false

@[expose] public section
noncomputable section

namespace SemialgMoments

variable {N : ℕ} {f g : (Fin N → ℝ) → ℂ} {R : ℝ}

/-! ## A nice pair as a semialgebraic pair -/

/-- A nice pair, viewed as a one-term semialgebraic pair. -/
def Nice.pair (hn : Nice f g R) : SemialgPair where
  r := 1
  N := fun _ => N
  f := fun _ => f
  g := fun _ => g
  semialg_f := fun _ => semialgFun_iff.2 hn.sa_f
  semialg_g := fun _ => semialgFun_iff.2 hn.sa_g
  integrable := fun _ m => integrable_pow_mul hn.meas_f hn.bd hn.int_g m

theorem Nice.pair_moment (hn : Nice f g R) (m : ℕ) : hn.pair.moment m = mom f g m := by
  show ∑ _i : Fin 1, ∫ x, f x ^ m * g x = mom f g m
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, one_smul, mom]

theorem Nice.pair_mass (hn : Nice f g R) (B : Set ℂ) : hn.pair.mass B = ∫ x in f ⁻¹' B, g x := by
  show ∑ _i : Fin 1, ∫ x in f ⁻¹' B, g x = _
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, one_smul]

/-! ## The continuous part -/

/-- The weight of the continuous part of a nice pair: `g`, away from the fibres on which `f` is
locally constant. -/
def contW {N : ℕ} (f g : (Fin N → ℝ) → ℂ) : (Fin N → ℝ) → ℂ :=
  (f ⁻¹' locVal f)ᶜ.indicator g

theorem measurableSet_locVal_preimage (hn : Nice f g R) :
    MeasurableSet (f ⁻¹' locVal f) :=
  ((sa_locVal hn.sa_f).comp hn.sa_f).qf.measurableSet

theorem contW_of_mem {x : Fin N → ℝ} (hx : f x ∈ locVal f) : contW f g x = 0 :=
  indicator_of_notMem (by simpa using hx) _

theorem contW_of_notMem {x : Fin N → ℝ} (hx : f x ∉ locVal f) : contW f g x = g x :=
  indicator_of_mem (by simpa using hx) _

theorem nice_contPart (hn : Nice f g R) : Nice f (contW f g) R where
  sa_f := hn.sa_f
  sa_g := by
    classical
    have h1 := hn.sa_f
    have h2 := hn.sa_g
    have h3 := sa_locVal hn.sa_f
    have he : contW f g = fun x => if f x ∈ locVal f then 0 else g x := by
      funext x
      by_cases hx : f x ∈ locVal f
      · rw [contW_of_mem hx, ite_eq_left hx]
      · rw [contW_of_notMem hx, ite_eq_right hx]
    rw [he]
    sadef
  bd := hn.bd
  int_g := hn.int_g.indicator (measurableSet_locVal_preimage hn).compl

/-- The continuous part has no atoms. -/
theorem contPart_mass (hn : Nice f g R) (a : ℂ) : ∫ x in f ⁻¹' {a}, contW f g x = 0 := by
  have hm := hn.meas_f (measurableSet_singleton a)
  by_cases ha : a ∈ locVal f
  · have h1 : EqOn (contW f g) (fun _ => 0) (f ⁻¹' {a}) := by
      intro x hx
      have hx : f x = a := hx
      exact contW_of_mem (by rw [hx]; exact ha)
    rw [setIntegral_congr_fun hm h1]
    simp
  · have h0 : ∫ x in f ⁻¹' {a}, g x = 0 := by
      by_contra h
      exact ha (mem_locVal_of_mass_ne_zero hn h)
    have h1 : EqOn (contW f g) g (f ⁻¹' {a}) := by
      intro x hx
      have hx : f x = a := hx
      exact contW_of_notMem (by rw [hx]; exact ha)
    rw [setIntegral_congr_fun hm h1, h0]

/-- The moments of the continuous part. -/
theorem contPart_mom (hn : Nice f g R) (m : ℕ) :
    mom f (contW f g) m =
      mom f g m - ∑ a ∈ (locVal_finite hn.sa_f).toFinset, a ^ m * ∫ x in f ⁻¹' {a}, g x := by
  classical
  set L := (locVal_finite hn.sa_f).toFinset with hL
  have hmeas : ∀ a : ℂ, MeasurableSet (f ⁻¹' {a}) := fun a =>
    hn.meas_f (measurableSet_singleton a)
  have hT : f ⁻¹' locVal f = ⋃ a ∈ L, f ⁻¹' {a} := by
    ext x
    simp only [mem_preimage, mem_iUnion, mem_singleton_iff, hL,
      Set.Finite.mem_toFinset, exists_prop, exists_eq_right']
  have hdisj : ∀ a ∈ (↑L : Set ℂ), ∀ b ∈ (↑L : Set ℂ), a ≠ b →
      Disjoint (f ⁻¹' {a}) (f ⁻¹' {b}) := by
    intro a _ b _ hab
    refine Set.disjoint_left.2 fun x hx hx' => hab ?_
    have h1 : f x = a := hx
    have h2 : f x = b := hx'
    rw [← h1, ← h2]
  have hint : Integrable (fun x => f x ^ m * g x) :=
    integrable_pow_mul hn.meas_f hn.bd hn.int_g m
  have hsplit := integral_add_compl (measurableSet_locVal_preimage hn) hint
  have h1 : ∫ x in f ⁻¹' locVal f, f x ^ m * g x =
      ∑ a ∈ L, a ^ m * ∫ x in f ⁻¹' {a}, g x := by
    rw [hT, integral_biUnion_finset _ (fun a _ => hmeas a) hdisj
      (fun a _ => hint.integrableOn)]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← integral_const_mul]
    refine setIntegral_congr_fun (hmeas a) fun x hx => ?_
    have hx : f x = a := hx
    rw [hx]
  have h2 : mom f (contW f g) m = ∫ x in (f ⁻¹' locVal f)ᶜ, f x ^ m * g x := by
    rw [mom, ← integral_indicator (measurableSet_locVal_preimage hn).compl]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    show f x ^ m * contW f g x = (f ⁻¹' locVal f)ᶜ.indicator (fun x => f x ^ m * g x) x
    by_cases hx : f x ∈ locVal f
    · rw [contW_of_mem hx, mul_zero, indicator_of_notMem (by simpa using hx)]
    · rw [contW_of_notMem hx, indicator_of_mem (by simpa using hx)]
  rw [h2, mom, ← hsplit, h1]
  ring

/-! ## Subtracting a rational power series -/

theorem algebraMap_poly_powerSeries (p : Polynomial ℂ) :
    algebraMap (Polynomial ℂ) (PowerSeries ℂ) p = (p : PowerSeries ℂ) := by
  rw [PowerSeries.algebraMap_apply' (A := ℂ)]
  simpa using PowerSeries.map_id (φ := (p : PowerSeries ℂ))

/-- If `φ` is algebraic over `ℂ[t]` and `q ρ = p` with `p, q` polynomials, `q ≠ 0`, then `φ - ρ` is
algebraic over `ℂ[t]`. -/
theorem alg_sub_poly_div {φ ρ : PowerSeries ℂ} {p q : Polynomial ℂ} (hq : q ≠ 0)
    (hpq : (q : PowerSeries ℂ) * ρ = (p : PowerSeries ℂ))
    (h : IsAlgebraic (Polynomial ℂ) φ) : IsAlgebraic (Polynomial ℂ) (φ - ρ) := by
  classical
  obtain ⟨P, hP0, hP⟩ := h
  set d := P.natDegree with hd
  set Y : Polynomial (Polynomial ℂ) := Polynomial.C q * Polynomial.X + Polynomial.C p with hY
  set Q : Polynomial (Polynomial ℂ) :=
    ∑ j ∈ Finset.range (d + 1), Polynomial.C (P.coeff j * q ^ (d - j)) * Y ^ j with hQ
  have hY1 : Y.natDegree = 1 := Polynomial.natDegree_linear hq
  have hYj : ∀ j, (Y ^ j).natDegree = j := fun j => by
    rw [Polynomial.natDegree_pow, hY1, mul_one]
  have hYc : (Y ^ d).coeff d = q ^ d := by
    have h1 : (Y ^ d).coeff ((Y ^ d).natDegree) = (Y ^ d).leadingCoeff := rfl
    rw [hYj d] at h1
    rw [h1, Polynomial.leadingCoeff_pow, Polynomial.leadingCoeff_linear hq]
  have hQd : Q.coeff d = P.coeff d * q ^ d := by
    rw [hQ, Polynomial.finsetSum_coeff, Finset.sum_eq_single d]
    · rw [Polynomial.coeff_C_mul, hYc, Nat.sub_self, pow_zero, mul_one]
    · intro j hj hjd
      have hj' := Finset.mem_range.1 hj
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_eq_zero_of_natDegree_lt (p := Y ^ j)
        (by rw [hYj j]; omega), mul_zero]
    · intro h0
      exact absurd (Finset.self_mem_range_succ d) h0
  refine ⟨Q, fun h0 => ?_, ?_⟩
  · have h1 : P.coeff d * q ^ d = 0 := by rw [← hQd, h0, Polynomial.coeff_zero]
    rcases mul_eq_zero.1 h1 with h2 | h2
    · exact hP0 (Polynomial.leadingCoeff_eq_zero.1 h2)
    · exact hq (pow_eq_zero_iff'.1 h2).1
  · have hev : (Polynomial.aeval (φ - ρ)) Y = (q : PowerSeries ℂ) * φ := by
      simp only [hY, map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X,
        algebraMap_poly_powerSeries]
      rw [mul_sub, hpq]
      ring
    rw [hQ, map_sum]
    have hstep : ∀ j ∈ Finset.range (d + 1),
        (Polynomial.aeval (φ - ρ)) (Polynomial.C (P.coeff j * q ^ (d - j)) * Y ^ j) =
          (q : PowerSeries ℂ) ^ d * ((P.coeff j : PowerSeries ℂ) * φ ^ j) := by
      intro j hj
      have hj' := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
      simp only [map_mul, map_pow, Polynomial.aeval_C, hev, algebraMap_poly_powerSeries]
      have : ((q : PowerSeries ℂ)) ^ d = (q : PowerSeries ℂ) ^ (d - j) * (q : PowerSeries ℂ) ^ j := by
        rw [← pow_add]; congr 1; omega
      rw [this, mul_pow]
      ring
    rw [Finset.sum_congr rfl hstep, ← Finset.mul_sum]
    have hsum : ∑ j ∈ Finset.range (d + 1), (P.coeff j : PowerSeries ℂ) * φ ^ j = 0 := by
      rw [← hP, Polynomial.aeval_eq_sum_range (p := P) φ]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Algebra.smul_def, algebraMap_poly_powerSeries]
    rw [hsum, mul_zero]

end SemialgMoments

end
