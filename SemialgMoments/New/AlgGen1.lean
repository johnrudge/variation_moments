module

public import SemialgMoments.AlgThm
public import Mathlib.Algebra.AlgebraicCard

/-!
# The atoms of a semialgebraic pair form a finite set

`locVal f` is the set of values that a semialgebraic `f` takes on a ball.  It is a semialgebraic
subset of `ℂ` all of whose points are algebraic, hence finite (`locVal_finite`).  Every atom of the
value distribution of a semialgebraic pair lies in `locVal f` (`mem_locVal_of_mass_ne_zero`), so the
set of atoms is finite (`mass_support_finite`).
-/

open MeasureTheory Metric Set Filter Bornology Topology Problem26 Problem26.Thimble
open OAI.NumberTheory.Transcendence

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false

@[expose] public section
noncomputable section

namespace SemialgMoments

/-- The set of values that `f` takes on some ball. -/
def locVal {N : ℕ} (f : (Fin N → ℝ) → ℂ) : Set ℂ :=
  {a | ∃ (x : Fin N → ℝ) (ε : ℝ), 0 < ε ∧ ∀ y, (∀ i, |y i - x i| < ε) → f y = a}

variable {N : ℕ} {f g : (Fin N → ℝ) → ℂ} {R : ℝ}

theorem sa_locVal (hf : Geo.SA ∅ f) : Geo.SA ∅ (fun a : ℂ => a ∈ locVal f) := by
  show Geo.SA ∅ (fun a : ℂ =>
    ∃ (x : Fin N → ℝ) (ε : ℝ), 0 < ε ∧ ∀ y, (∀ i, |y i - x i| < ε) → f y = a)
  sadef

/-- A value taken on a ball is an algebraic number. -/
theorem const_of_mem_locVal (hf : Geo.SA ∅ f) {a : ℂ} (ha : a ∈ locVal f) :
    Geo.SA.Const ∅ a := by
  obtain ⟨x, ε, hε, hx⟩ := ha
  obtain ⟨y, hy, hy'⟩ := (Geo.SA.dense_const ∅ (Fin N → ℝ)).inter_open_nonempty
    (ball x ε) isOpen_ball ⟨x, mem_ball_self hε⟩
  have h1 : f y = a := hx y fun i => by
    have := (dist_pi_lt_iff hε).1 (mem_ball.1 hy) i
    rwa [Real.dist_eq] at this
  rw [← h1]
  exact hf.comp hy'

/-- The values taken on balls form a finite set. -/
theorem locVal_finite (hf : Geo.SA ∅ f) : (locVal f).Finite := by
  have hsa := sa_locVal hf
  have hcount : (locVal f).Countable :=
    (Algebraic.countable ℚ ℂ).mono fun a ha =>
      Geo.SA.const_complex_empty_iff.mp (const_of_mem_locVal hf ha)
  have key : ∀ (φ : ℂ → ℝ), Geo.SA ∅ φ → (φ '' locVal f).Finite := by
    intro φ hφ
    have h1 : Geo.SA ∅ (fun t : ℝ => t ∈ φ '' locVal f) := by
      simp only [Set.mem_image]
      sadef
    rcases h1.finite_or_interior with h | h
    · exact h
    · exfalso
      have h2 : volume (φ '' locVal f) = 0 := (hcount.image φ).measure_zero _
      have h3 : 0 < volume (interior (φ '' locVal f)) := isOpen_interior.measure_pos volume h
      exact absurd (measure_mono interior_subset) (by rw [h2]; exact not_le.2 h3)
  have h1 := key Complex.re (by sadef)
  have h2 := key Complex.im (by sadef)
  refine Set.Finite.of_finite_image (f := fun a : ℂ => (a.re, a.im)) ?_ ?_
  · exact (h1.prod h2).subset (by rintro _ ⟨a, ha, rfl⟩; exact ⟨⟨a, ha, rfl⟩, ⟨a, ha, rfl⟩⟩)
  · intro a _ b _ h
    exact Complex.ext (congrArg Prod.fst h) (congrArg Prod.snd h)

/-- An atom of the value distribution is a value taken on a ball. -/
theorem mem_locVal_of_mass_ne_zero (hn : Nice f g R) {a : ℂ}
    (hne : ∫ x in f ⁻¹' {a}, g x ≠ 0) : a ∈ locVal f := by
  have hvol : volume (f ⁻¹' {a}) ≠ 0 := fun h => hne (setIntegral_measure_zero _ h)
  have hs : Geo.SA {a.re, a.im} (fun x => x ∈ f ⁻¹' {a}) := by
    have h1 := hn.sa_f.mono (empty_subset {a.re, a.im})
    have h2 : Geo.SA {a.re, a.im} (fun _ : Fin N → ℝ => a.re) := Geo.SA.of_mem (by simp)
    have h3 : Geo.SA {a.re, a.im} (fun _ : Fin N → ℝ => a.im) := Geo.SA.of_mem (by simp)
    simp only [mem_preimage, mem_singleton_iff, Complex.ext_iff]
    sadef
  have hint : (interior (f ⁻¹' {a})).Nonempty := by
    by_contra h4
    rw [not_nonempty_iff_eq_empty] at h4
    exact hvol (hs.qf.volume_zero_of_interior_empty (Subring.subtype_injective _) h4)
  obtain ⟨x, hx⟩ := hint
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 isOpen_interior x hx
  refine ⟨x, ε, hε, fun y hy => ?_⟩
  have h5 : y ∈ ball x ε := mem_ball.2 ((dist_pi_lt_iff hε).2 fun i => by
    rw [Real.dist_eq]; exact hy i)
  exact (interior_subset (hball h5) : y ∈ f ⁻¹' {a})

/-- The atoms of a nice pair form a finite set. -/
theorem mass_support_finite_nice (hn : Nice f g R) :
    {a : ℂ | ∫ x in f ⁻¹' {a}, g x ≠ 0}.Finite :=
  (locVal_finite hn.sa_f).subset fun a ha => mem_locVal_of_mass_ne_zero hn ha

/-- **The value distribution of a semialgebraic pair has only finitely many atoms.** -/
theorem mass_support_finite (P : SemialgPair) : {a : ℂ | P.mass {a} ≠ 0}.Finite := by
  obtain ⟨M, f, g, R, hn, hmm, hB⟩ := P.exists_nice
  refine (mass_support_finite_nice hn).subset fun a ha => ?_
  have ha' : P.mass {a} ≠ 0 := ha
  show ∫ x in f ⁻¹' {a}, g x ≠ 0
  rw [hB _ (measurableSet_singleton a)]
  exact ha'

end SemialgMoments

end
