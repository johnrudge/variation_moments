module

public import SemialgMoments.Monodromy.Local
public import Mathlib.RingTheory.Localization.Integral
public import Mathlib.FieldTheory.RatFunc.Basic

/-!
# The singular set of an algebraic function is finite

`Regular p` was defined pointwise.  Here we show that if `p(z, w)` is separable as a polynomial
in `w` over the field `ℂ(z)` (e.g. if it is irreducible there), then all but finitely many `z`
are regular (`finite_compl_regular`).  Hence every point of the Riemann sphere has a punctured
neighbourhood inside the regular locus, and the Puiseux data of `Local.lean` can be chosen with
its whole punctured disc regular (`exists_puiseuxData_regular_at`,
`exists_puiseuxData_regular_infty`), which is the hypothesis of
`PuiseuxData.local_monodromy`.
-/

@[expose] public section
noncomputable section

open Polynomial Filter Topology Set
open scoped LaurentSeries

namespace SemialgMoments.Monodromy

variable {p : ℂ[X][X]}

/-- A Bézout relation over `ℂ[z]` between `p` and `∂p/∂w`, with the denominators cleared. -/
theorem exists_bezout (hsep : (p.map (algebraMap ℂ[X] (RatFunc ℂ))).Separable) :
    ∃ (A B : ℂ[X][X]) (D : ℂ[X]), D ≠ 0 ∧ A * p + B * derivative p = C D := by
  obtain ⟨a, b, hab⟩ := hsep
  obtain ⟨da, hda, ha⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℂ[X]) a
  obtain ⟨db, hdb, hb⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℂ[X]) b
  refine ⟨C db * IsLocalization.integerNormalization (nonZeroDivisors ℂ[X]) a,
    C da * IsLocalization.integerNormalization (nonZeroDivisors ℂ[X]) b, da * db,
    mul_ne_zero (nonZeroDivisors.ne_zero hda) (nonZeroDivisors.ne_zero hdb), ?_⟩
  apply Polynomial.map_injective _ (IsFractionRing.injective ℂ[X] (RatFunc ℂ))
  simp only [Polynomial.map_add, Polynomial.map_mul, map_C, ha, hb, ← derivative_map]
  rw [Algebra.smul_def, Algebra.smul_def, Polynomial.algebraMap_apply, Polynomial.algebraMap_apply,
    map_mul, C_mul]
  linear_combination (C (algebraMap ℂ[X] (RatFunc ℂ) da) * C (algebraMap ℂ[X] (RatFunc ℂ) db)) * hab

/-- **The singular set is finite**: if `p` is separable over `ℂ(z)`, all but finitely many
points are regular. -/
theorem finite_compl_regular (hsep : (p.map (algebraMap ℂ[X] (RatFunc ℂ))).Separable) :
    (Regular p)ᶜ.Finite := by
  obtain ⟨A, B, D, hD, hAB⟩ := exists_bezout hsep
  have hp : p ≠ 0 := by
    rintro rfl
    rw [Polynomial.map_zero] at hsep
    exact not_separable_zero hsep
  have hq : p.leadingCoeff * D ≠ 0 := mul_ne_zero (leadingCoeff_ne_zero.mpr hp) hD
  refine ((p.leadingCoeff * D).roots.toFinset.finite_toSet).subset fun z hz => ?_
  rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hq, IsRoot.def, eval_mul]
  by_contra hne
  obtain ⟨h1, h2⟩ := mul_ne_zero_iff.mp hne
  refine hz ⟨h1, ?_⟩
  have h := congrArg (Polynomial.map (evalRingHom z)) hAB
  simp only [Polynomial.map_add, Polynomial.map_mul, map_C, coe_evalRingHom, ← derivative_map] at h
  refine ⟨C (D.eval z)⁻¹ * A.map (evalRingHom z), C (D.eval z)⁻¹ * B.map (evalRingHom z), ?_⟩
  change _ * _ * p.map (evalRingHom z) + _ * _ * derivative (p.map (evalRingHom z)) = 1
  rw [mul_assoc, mul_assoc, ← mul_add, h, ← C_mul, inv_mul_cancel₀ h2, C_1]

/-- A set with finite complement contains a punctured disc around every point. -/
lemma exists_punctured_of_finite_compl {s : Set ℂ} (hs : sᶜ.Finite) (c : ℂ) :
    ∃ r > 0, ∀ t : ℂ, t ≠ 0 → ‖t‖ < r → c + t ∈ s := by
  have hcl : IsClosed (sᶜ \ {c}) := (hs.subset sdiff_subset).isClosed
  have hc : c ∈ (sᶜ \ {c})ᶜ := fun h => h.2 rfl
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hcl.isOpen_compl.mem_nhds hc)
  refine ⟨r, hr, fun t ht htr => ?_⟩
  have hmem : c + t ∈ Metric.ball c r := by simpa using htr
  by_contra hns
  exact hball hmem ⟨hns, by simpa using ht⟩

/-- A set with finite complement contains a punctured neighbourhood of infinity. -/
lemma exists_punctured_infty_of_finite_compl {s : Set ℂ} (hs : sᶜ.Finite) :
    ∃ r > 0, ∀ t : ℂ, t ≠ 0 → ‖t‖ < r → t⁻¹ ∈ s := by
  obtain ⟨R, hR⟩ := hs.isBounded.subset_closedBall 0
  refine ⟨(|R| + 1)⁻¹, by positivity, fun t ht htr => ?_⟩
  by_contra hns
  have h1 : ‖t⁻¹‖ ≤ R := by simpa using hR hns
  have h2 : |R| + 1 < ‖t⁻¹‖ := by
    rw [norm_inv]
    exact (lt_inv_comm₀ (norm_pos_iff.mpr ht) (by positivity)).mp htr
  linarith [le_abs_self R]

variable {ι : ℂ[X] →+* ℂ⸨X⸩} {γ : ℂ → ℂ}

/-- Shrinking the radius of Puiseux data. -/
def PuiseuxData.restrict (D : PuiseuxData p ι γ) {r' : ℝ} (hr' : 0 < r') (h : r' ≤ D.r) :
    PuiseuxData p ι γ where
  e := D.e
  r := r'
  pos := hr'
  card := D.card
  represents s hs := (D.represents s hs).mono h
  factor t ht htr := D.factor t ht (htr.trans_le h)

/-- Puiseux data whose whole punctured disc lies over the regular locus. -/
theorem exists_puiseuxData_regular (D : PuiseuxData p ι γ) {r₁ : ℝ} (hr₁ : 0 < r₁)
    (hreg : ∀ t : ℂ, t ≠ 0 → ‖t‖ < r₁ → γ t ∈ Regular p) :
    ∃ D' : PuiseuxData p ι γ, D'.e = D.e ∧
      ∀ t : ℂ, t ≠ 0 → ‖t‖ < D'.r → γ (t ^ (D'.e : ℕ)) ∈ Regular p := by
  refine ⟨D.restrict (r' := min D.r (min 1 r₁)) (lt_min D.pos (lt_min one_pos hr₁))
    (min_le_left _ _), rfl, fun t ht htr => hreg _ (pow_ne_zero _ ht) ?_⟩
  have h1 : ‖t‖ < 1 := htr.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have h2 : ‖t‖ < r₁ := htr.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  rw [norm_pow]
  calc ‖t‖ ^ ((D.restrict _ _).e : ℕ) ≤ ‖t‖ ^ 1 :=
        pow_le_pow_of_le_one (norm_nonneg _) h1.le (D.restrict _ _).e.pos
    _ = ‖t‖ := pow_one _
    _ < r₁ := h2

/-- At every finite point there are Puiseux data over a regular punctured disc. -/
theorem exists_puiseuxData_regular_at (hfin : (Regular p)ᶜ.Finite) (c : ℂ) :
    ∃ D : PuiseuxData p (taylorHom c) (fun t => c + t),
      ∀ t : ℂ, t ≠ 0 → ‖t‖ < D.r → c + t ^ (D.e : ℕ) ∈ Regular p := by
  obtain ⟨D⟩ := nonempty_puiseuxData_at p c
  obtain ⟨r₁, hr₁, h⟩ := exists_punctured_of_finite_compl hfin c
  obtain ⟨D', -, hD'⟩ := exists_puiseuxData_regular D hr₁ h
  exact ⟨D', hD'⟩

/-- At infinity there are Puiseux data over a regular punctured disc. -/
theorem exists_puiseuxData_regular_infty (hfin : (Regular p)ᶜ.Finite) :
    ∃ D : PuiseuxData p inftyHom (fun t => t⁻¹),
      ∀ t : ℂ, t ≠ 0 → ‖t‖ < D.r → (t ^ (D.e : ℕ))⁻¹ ∈ Regular p := by
  obtain ⟨D⟩ := nonempty_puiseuxData_infty p
  obtain ⟨r₁, hr₁, h⟩ := exists_punctured_infty_of_finite_compl hfin
  obtain ⟨D', -, hD'⟩ := exists_puiseuxData_regular D hr₁ h
  exact ⟨D', hD'⟩

end SemialgMoments.Monodromy
