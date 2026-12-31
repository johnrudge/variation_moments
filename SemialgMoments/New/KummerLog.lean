module

public import SemialgMoments.New.OrbitCriterion
public import SemialgMoments.PairThms

/-!
# Kummer-shaped systems, `(log α)/π ∉ 𝒫`, and the mass consequence

Two parts.

## Part 1 (unconditional)

* `not_piP_of_profileAt`: the orbit criterion of `OrbitCriterion.lean`, transported to the
  predicate `piP` of `SemialgMoments.Defs` (`piP c ↔ c ∈ π·𝒫` with the Mathlib-only period
  ring of `Problem26.KZPeriods`).
* `exists_galC_ne`: a complex number fixed by every field automorphism of `ℂ` is rational.
* `moments_ne_zero_of_not_piP`: **the mass consequence.**  If the total mass `μ(f ≠ 0)` of a
  semialgebraic pair over `ℝ_alg` is not in `π·𝒫`, then infinitely many moments are non-zero
  (and, with `theorem_growth`, the moments grow exponentially).  This is Theorem 1.2 of the
  mass paper read contrapositively, and needs no transcendence input at all.

## Part 2 (conditional on a geometric input that the OAI library does not provide)

`IsKummerShape geo l w c X` records that `X` is a two-dimensional system of the class `geo`
whose inverse comparison matrix has `l` in position `(0,1)` and `w` in position `(1,1)`, and
whose Hodge cocharacter has `1` in position `(0,0)` and `c·(1-t)` in position `(0,1)`.  For
the Kummer motive `H¹(𝔾ₘ, {1, α})` one has `l = log α`, `w = 2πi` and `c = -log α/(2πi)`.

* `IsKummerShape.not_piP`: if `l + σ(c)·w ≠ 0` for some `σ : ℂ ≃+* ℂ`, then `l ∉ π·𝒫`.
* `log_not_piP_of_kummerShape`: for a real `α > 0`, `α ≠ 1`, the existence of a Kummer-shaped
  geometric system for `log α` implies `log α ∉ π·𝒫`, i.e. `(log α)/π ∉ 𝒫`.

**What is assumed and what is not.**  `IsKummerShape HGeometric (log α) (2πi) (-log α/(2πi))`
is *not* proved here: the OAI subset vendored in `cube_moments` constructs geometric systems
only through `archRule`/`CellCapture`, which exhibits period matrix entries abstractly and
never in a prescribed shape, and that subset contains no construction of the Kummer motive.

Since then `OAIExt/KummerInstance.lean` has supplied exactly that missing structure — a
`Cell.Frames` for `𝔾ₘ` relative to `{1, α}` together with its Deligne splitting — for every
non-zero algebraic `α`, and proves `log α ∉ π·𝒫` unconditionally whenever `α` is not a root
of unity (`log_not_piP_alg`; `log_not_piP_rat` and `log_two_not_piP` for the rational case).

The system it produces is indexed by `Option (Fin 1)` rather than `Fin 2`, so `IsKummerShape`
below is stated for **any** two-element index type — the two indices `i ≠ j` and the fact that
they exhaust the type are fields of the structure.  That one generalisation makes the structure
inhabited (`isKummerShape_kummerA`), discharges the hypothesis of `log_not_piP_of_kummerShape`
for every rational `q > 0`, `q ≠ 1` (`kummerShape_exists_rat`), and lets the single profile
computation `IsKummerShape.exhibitsAt` serve both index types instead of being replayed.

No use is made of Hypothesis (O): the orbit input is the OAI comparison theorem, already
proved in the library.
-/

set_option linter.unusedSectionVars false

@[expose] public section
noncomputable section

namespace SemialgMoments

open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.KZ
open OAI.NumberTheory.Transcendence.KZ.Degree
open OAI.NumberTheory.Transcendence.MumfordTate
open OAI.NumberTheory.Transcendence.Groups

/-! ## Part 1: unconditional statements -/

/-- Transport of the orbit criterion to the Mathlib-only predicate `piP`. -/
theorem not_piP_of_profileAt (σ : GalC) {z : ℂ}
    (hc : (profileAt HGeometric σ z).eval 0 ≠ 0) : ¬ piP z := by
  rintro ⟨y, hy, rfl⟩
  exact not_mem_pi_periodRing_of_profileAt σ hc y
    (P26ThmZBridge.periodRing_eq ▸ hy) rfl

/-- A complex number fixed by every field automorphism of `ℂ` is rational. -/
theorem exists_galC_ne {u : ℂ} (hu : ∀ q : ℚ, u ≠ (q : ℂ)) : ∃ σ : GalC, σ u ≠ u := by
  by_contra hcon
  push Not at hcon
  have h : u ∈ (⊥ : IntermediateField ℚ ℂ) := by
    rw [← Groups.isRationalPoint_iff_mem]
    intro σ _
    exact hcon σ
  rw [IntermediateField.mem_bot] at h
  obtain ⟨q, rfl⟩ := h
  exact hu q rfl

/-- **Mass consequence of an excluded mass.**  If the mass of `{f ≠ 0}` is not in `π·𝒫`, then
the moments of the pair do not eventually vanish: there are infinitely many non-zero ones.
(Theorem 1.2 of the mass paper, contrapositive.) -/
theorem moments_ne_zero_of_not_piP (P : SemialgPair) (h : ¬ piP (P.mass {0}ᶜ)) :
    ∀ m₀, ∃ m ≥ m₀, P.moment m ≠ 0 := by
  intro m₀
  by_contra hcon
  push Not at hcon
  exact h (theorem_mass P ⟨m₀, fun m hm => hcon m hm⟩).1

/-! ## Part 2: Kummer-shaped systems -/

/-- `X` is a two-dimensional system in *Kummer shape* for `(l, w, c)`: the inverse comparison
matrix is `!![*, l; *, w]` and the Hodge cocharacter is `!![1, c·(1-t); *, *]`.

For the Kummer motive of an algebraic number `α` one has `l = log α`, `w = 2πi` and
`c = -log α/(2πi)` (the Deligne splitting of the extension
`0 → ℚ(0) → H¹(𝔾ₘ, {1,α}) → ℚ(-1) → 0`).

This is a *geometric input*.  No instance is constructed at this index type; the
corresponding system at index `Option (Fin 1)`, which is the shape the OAI construction
actually produces, is built unconditionally in `OAIExt/KummerInstance.lean`. -/
structure IsKummerShape (geo : HPred) (l w c : ℂ) {n : Type} [DecidableEq n] [Fintype n]
    (i j : n) (X : HSys n) : Prop where
  /-- The two indices are distinct … -/
  ne : i ≠ j
  /-- … and they exhaust the index type, so the system has rank two. -/
  univ : (Finset.univ : Finset n) = {i, j}
  geo : geo X
  period_01 : (X.P⁻¹).val i j = l
  period_11 : (X.P⁻¹).val j j = w
  act_00 : ∀ t : ℂˣ, (X.T (t, 1)).val i i = 1
  act_01 : ∀ t : ℂˣ, (X.T (t, 1)).val i j = c * (1 - (t : ℂ))

/-- The entries of a `σ`-conjugate cocharacter are the `σ`-images of the entries of the
cocharacter at the `σ⁻¹`-twisted parameter. -/
theorem nu_val {n : Type} [DecidableEq n] [Fintype n] (X : HSys n) (σ : GalC) (t : ℂˣ)
    (i j : n) : (nu X σ t).val i j = σ ((X.T (twist σ.symm t, 1)).val i j) := rfl

/-- The `(0,1)` entry of the inverse comparison matrix of a Kummer-shaped system. -/
theorem IsKummerShape.read_one {geo : HPred} {l w c : ℂ} {n : Type} [DecidableEq n] [Fintype n]
    {i j : n} {X : HSys n} (h : IsKummerShape geo l w c i j X) :
    Degree.read X 1 (MvPolynomial.X (false, i, j)) = l := by
  have hr : Degree.read X 1 (MvPolynomial.X (false, i, j))
      = ((1 : GL n ℂ) * X.P⁻¹).val i j := by
    simp [Degree.read]
  rw [hr, one_mul, h.period_01]

section

variable {geo : HPred} [Closed geo] [Comparison geo] [Capture geo]

/-- The `σ`-twisted Hodge profile of the period `l` of a Kummer-shaped system is
`t ↦ l + σ(c)·w·(1-t)`. -/
theorem IsKummerShape.exhibitsAt {l w c : ℂ} {n : Type} [DecidableEq n] [Fintype n]
    {i j : n} {X : HSys n}
    (h : IsKummerShape geo l w c i j X) (σ : GalC) :
    ExhibitsAt geo σ l
      (Polynomial.C (l + σ c * w) - Polynomial.C (σ c * w) * Polynomial.X) := by
  refine ⟨.of n, X, h.geo, MvPolynomial.X (false, i, j), h.read_one, fun t => ?_⟩
  have hread : Degree.read X (nu X σ t) (MvPolynomial.X (false, i, j))
      = (nu X σ t).val i i * (X.P⁻¹).val i j
        + (nu X σ t).val i j * (X.P⁻¹).val j j := by
    have hr : Degree.read X (nu X σ t) (MvPolynomial.X (false, i, j))
        = ((nu X σ t) * X.P⁻¹).val i j := by simp [Degree.read]
    rw [hr, Units.val_mul, Matrix.mul_apply, h.univ, Finset.sum_pair h.ne]
  have h00 : (nu X σ t).val i i = 1 := by
    rw [nu_val, h.act_00, map_one]
  have h01 : (nu X σ t).val i j = σ c * (1 - (t : ℂ)) := by
    rw [nu_val, h.act_01, map_mul, map_sub, map_one]
    congr 2
    exact σ.apply_symm_apply (t : ℂ)
  rw [hread, h00, h01, h.period_01, h.period_11]
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  ring

end

/-- **The Kummer criterion.**  If a Kummer-shaped geometric system exists for `(l, w, c)` and
`l + σ(c)·w ≠ 0` for some automorphism `σ` of `ℂ`, then `l ∉ π·𝒫`. -/
theorem IsKummerShape.not_piP {l w c : ℂ} {n : Type} [DecidableEq n] [Fintype n]
    {i j : n} {X : HSys n}
    (h : IsKummerShape HGeometric l w c i j X) (σ : GalC) (hne : l + σ c * w ≠ 0) :
    ¬ piP l := by
  refine not_piP_of_profileAt σ ?_
  rw [(h.exhibitsAt σ).profileAt_eq]
  simpa using hne

/-- **`(log α)/π ∉ 𝒫` from a Kummer-shaped system.**  For a real `α > 0` with `α ≠ 1`, if
there is a Kummer-shaped geometric system with period `log α`, Tate period `2πi` and Deligne
splitting constant `-log α/(2πi)`, then `log α ∉ π·𝒫`, i.e. `(log α)/π` is not a
Kontsevich–Zagier period. -/
theorem log_not_piP_of_kummerShape {α : ℝ} (hα : 0 < α) (hα1 : α ≠ 1)
    (hK : ∃ (n : Type) (_ : DecidableEq n) (_ : Fintype n) (i j : n) (X : HSys n),
      IsKummerShape HGeometric (Real.log α : ℂ)
      (2 * (Real.pi : ℂ) * Complex.I)
      (-(Real.log α : ℂ) / (2 * (Real.pi : ℂ) * Complex.I)) i j X) :
    ¬ piP (Real.log α : ℂ) := by
  obtain ⟨n, _, _, i, j, X, hX⟩ := hK
  set w : ℂ := 2 * (Real.pi : ℂ) * Complex.I with hw
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hw0 : w ≠ 0 := by
    simp [hw, Complex.I_ne_zero, hpi]
  have hlog : (Real.log α : ℂ) ≠ 0 := by
    simp only [ne_eq, Complex.ofReal_eq_zero]
    exact Real.log_ne_zero_of_pos_of_ne_one hα hα1
  -- `u = log α / (2πi)` is purely imaginary and non-zero, hence irrational
  set u : ℂ := (Real.log α : ℂ) / w with hu
  have hure : u.re = 0 := by
    rw [hu, hw]
    simp [Complex.div_re, Complex.normSq_apply]
  have hla : Real.log α ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hα hα1
  have huim : u.im ≠ 0 := by
    rw [hu, hw]
    simp only [Complex.div_im, Complex.normSq_apply]
    have h1 : (2 * (Real.pi : ℂ) * Complex.I).im = 2 * Real.pi := by simp
    have h2 : (2 * (Real.pi : ℂ) * Complex.I).re = 0 := by simp
    have hr : (Real.log α : ℂ).re = Real.log α := by simp
    have hi : (Real.log α : ℂ).im = 0 := by simp
    rw [h1, h2, hr, hi]
    have hpr : (0 : ℝ) < Real.pi := Real.pi_pos
    intro hzero
    field_simp at hzero
    norm_num at hzero
    rcases hzero with h | h | h
    · exact hα.ne' h
    · exact hα1 h
    · rw [h] at hα; linarith
  have hirr : ∀ q : ℚ, u ≠ (q : ℂ) := by
    intro q hq
    rw [hq] at huim
    simp at huim
  obtain ⟨σ, hσ⟩ := exists_galC_ne hirr
  refine hX.not_piP σ ?_
  have hc : σ (-(Real.log α : ℂ) / w) * w = -(σ u) * w := by
    rw [show -(Real.log α : ℂ) / w = -u by rw [hu]; ring, map_neg]
  rw [hc]
  intro hzero
  apply hσ
  have : (Real.log α : ℂ) = σ u * w := by linear_combination hzero
  rw [hu] at this ⊢
  field_simp at this ⊢
  rw [← this]

end SemialgMoments

end
end

#print axioms SemialgMoments.not_piP_of_profileAt
#print axioms SemialgMoments.exists_galC_ne
#print axioms SemialgMoments.moments_ne_zero_of_not_piP
#print axioms SemialgMoments.IsKummerShape.not_piP
#print axioms SemialgMoments.log_not_piP_of_kummerShape
