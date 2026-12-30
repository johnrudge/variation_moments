module

public import SemialgMoments.New.AlgGen5

/-!
# Theorem 1 (1) of the bridge note for pairs with a rational Cauchy transform

`piP_moments`: an atom-free nice pair whose Cauchy transform agrees near `∞` with a function
holomorphic off a finite set of algebraic numbers and meromorphic there has all its moments in
`π𝒫`.  `mom_sub_atoms_nice` is the version with atoms, and `theorem_rational_moments` is the
statement for a semialgebraic pair with a rational germ.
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

/-! ## All moments -/

/-- **All moments of an atom-free nice pair with meromorphic Cauchy transform lie in `π𝒫`.** -/
theorem piP_moments (hn : Nice f g R) {r : ℂ → ℂ} {Z : Finset ℂ}
    (hZQ : ∀ a ∈ Z, a ∈ KZ.Qbar) (hr : ∀ s ∉ (Z : Set ℂ), DifferentiableAt ℂ r s)
    (hmero : ∀ a ∈ Z, MeromorphicAt r a) {R₂ : ℝ}
    (hfar : ∀ s, R₂ < ‖s‖ → Phi volume f g s = r s)
    (hatom : ∀ a, ∫ x in f ⁻¹' {a}, g x = 0) : ∀ m, piP (mom f g m) := by
  intro j
  set P : ℂ → ℂ := fun s => ∑ i ∈ Finset.range j, mom f g i * s ^ (j - 1 - i) with hP
  set rj : ℂ → ℂ := fun s => s ^ j * r s - P s with hrj
  have hPd : Differentiable ℂ P := by fun_prop
  have hPa : ∀ a : ℂ, AnalyticAt ℂ P a := fun a =>
    (hPd.differentiableOn.analyticOnNhd isOpen_univ) a (mem_univ a)
  have hrjd : ∀ s ∉ (Z : Set ℂ), DifferentiableAt ℂ rj s := fun s hs =>
    (((differentiableAt_id.pow j).mul (hr s hs)).sub (hPd s))
  have hrjm : ∀ a ∈ Z, MeromorphicAt rj a := fun a ha =>
    (((analyticAt_id.pow j).meromorphicAt).mul (hmero a ha)).sub
      ((hPa a).meromorphicAt)
  have hrjf : ∀ s, max R R₂ < ‖s‖ → Phi volume f (fun x => f x ^ j * g x) s = rj s := by
    intro s hs
    rw [Phi_pow_mul hn j ((le_max_left _ _).trans_lt hs),
      hfar s ((le_max_right _ _).trans_lt hs)]
  have hrja : ∀ a, ∫ x in f ⁻¹' {a}, f x ^ j * g x = 0 := by
    intro a
    have hm := hn.meas_f (measurableSet_singleton a)
    have h1 : EqOn (fun x => f x ^ j * g x) (fun x => a ^ j * g x) (f ⁻¹' {a}) := by
      intro x hx
      have hx : f x = a := hx
      simp only [hx]
    rw [setIntegral_congr_fun hm h1, integral_const_mul, hatom a, mul_zero]
  have hj := piP_mom_zero (hn.pow_mul j) hZQ hrjd hrjm hrjf hrja
  have he : mom f (fun x => f x ^ j * g x) 0 = mom f g j := by
    simp [mom]
  rwa [he] at hj

/-! ## Splitting off the atoms -/

theorem Phi_contPart (hn : Nice f g R) {s : ℂ} (hs : R < ‖s‖) :
    Phi volume f (contW f g) s = Phi volume f g s -
      ∑ a ∈ (locVal_finite hn.sa_f).toFinset, (∫ x in f ⁻¹' {a}, g x) * (s - a)⁻¹ := by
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
  have hint : Integrable (fun x => (s - f x)⁻¹ * g x) :=
    integrable_kernel_far hn.meas_f hn.bd hn.int_g hs
  have hsplit := integral_add_compl (measurableSet_locVal_preimage hn) hint
  have h1 : ∫ x in f ⁻¹' locVal f, (s - f x)⁻¹ * g x =
      ∑ a ∈ L, (∫ x in f ⁻¹' {a}, g x) * (s - a)⁻¹ := by
    rw [hT, integral_biUnion_finset _ (fun a _ => hmeas a) hdisj
      (fun a _ => hint.integrableOn)]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← integral_mul_const]
    refine setIntegral_congr_fun (hmeas a) fun x hx => ?_
    have hx : f x = a := hx
    rw [hx]; ring
  have h2 : Phi volume f (contW f g) s = ∫ x in (f ⁻¹' locVal f)ᶜ, (s - f x)⁻¹ * g x := by
    rw [Phi, ← integral_indicator (measurableSet_locVal_preimage hn).compl]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    show (s - f x)⁻¹ * contW f g x =
      (f ⁻¹' locVal f)ᶜ.indicator (fun x => (s - f x)⁻¹ * g x) x
    by_cases hx : f x ∈ locVal f
    · rw [contW_of_mem hx, mul_zero, indicator_of_notMem (by simpa using hx)]
    · rw [contW_of_notMem hx, indicator_of_mem (by simpa using hx)]
  rw [h2, Phi, ← hsplit, h1]
  ring

theorem locVal_subset_qbar (hf : Geo.SA ∅ f) : ∀ a ∈ locVal f, a ∈ KZ.Qbar := fun a ha =>
  mem_algebraicClosure_iff.mpr (Geo.SA.const_complex_empty_iff.mp (const_of_mem_locVal hf ha))

/-- **Theorem 1 (1) for a nice pair with a meromorphic Cauchy transform.** -/
theorem mom_sub_atoms_nice (hn : Nice f g R) {r : ℂ → ℂ} {Z : Finset ℂ}
    (hZQ : ∀ a ∈ Z, a ∈ KZ.Qbar) (hr : ∀ s ∉ (Z : Set ℂ), DifferentiableAt ℂ r s)
    (hmero : ∀ a ∈ Z, MeromorphicAt r a) {R₂ : ℝ}
    (hfar : ∀ s, R₂ < ‖s‖ → Phi volume f g s = r s) :
    ∀ m, piP (mom f g m -
      ∑ a ∈ (locVal_finite hn.sa_f).toFinset, (∫ x in f ⁻¹' {a}, g x) * a ^ m) := by
  classical
  set L := (locVal_finite hn.sa_f).toFinset with hL
  set r' : ℂ → ℂ := fun s => r s - ∑ a ∈ L, (∫ x in f ⁻¹' {a}, g x) * (s - a)⁻¹ with hr'
  set Z' : Finset ℂ := Z ∪ L with hZ'
  have hLQ : ∀ a ∈ L, a ∈ KZ.Qbar := fun a ha =>
    locVal_subset_qbar hn.sa_f a (by simpa [hL] using ha)
  have hZ'Q : ∀ a ∈ Z', a ∈ KZ.Qbar := by
    intro a ha
    rcases Finset.mem_union.1 ha with h | h
    · exact hZQ a h
    · exact hLQ a h
  have hterm : ∀ (a : ℂ) (b : ℂ), a ≠ b →
      DifferentiableAt ℂ (fun s : ℂ => (∫ x in f ⁻¹' {a}, g x) * (s - a)⁻¹) b := by
    intro a b hab
    have h1 : DifferentiableAt ℂ (fun s : ℂ => s - a) b := by fun_prop
    exact DifferentiableAt.const_mul (h1.inv (sub_ne_zero.2 (Ne.symm hab))) _
  have hr'd : ∀ s ∉ (Z' : Set ℂ), DifferentiableAt ℂ r' s := by
    intro s hs
    have hsZ : s ∉ (Z : Set ℂ) := fun h => hs (by simp [hZ', h])
    refine (hr s hsZ).sub (DifferentiableAt.fun_sum fun a ha => hterm a s fun h => ?_)
    exact hs (by simp [hZ', h ▸ ha])
  have hr'm : ∀ a ∈ Z', MeromorphicAt r' a := by
    intro a ha
    have hrA : ∀ b ∉ (Z : Set ℂ), AnalyticAt ℂ r b := by
      have hd : DifferentiableOn ℂ r ((Z : Set ℂ)ᶜ) := fun s hs => (hr s hs).differentiableWithinAt
      exact fun b hb => (hd.analyticOnNhd Z.finite_toSet.isClosed.isOpen_compl) b hb
    have h1 : MeromorphicAt r a := by
      by_cases h : a ∈ Z
      · exact hmero a h
      · exact (hrA a (by simpa using h)).meromorphicAt
    refine h1.sub ?_
    have h2 : ∀ b ∈ L, MeromorphicAt (fun s : ℂ => (∫ x in f ⁻¹' {b}, g x) * (s - b)⁻¹) a := by
      intro b _
      exact (MeromorphicAt.const _ a).mul (((MeromorphicAt.id a).sub
        (MeromorphicAt.const b a)).inv)
    exact MeromorphicAt.fun_sum h2
  have hr'f : ∀ s, max R R₂ < ‖s‖ → Phi volume f (contW f g) s = r' s := by
    intro s hs
    rw [Phi_contPart hn ((le_max_left _ _).trans_lt hs), hfar s ((le_max_right _ _).trans_lt hs)]
  have hmain := piP_moments (nice_contPart hn) hZ'Q hr'd hr'm hr'f (contPart_mass hn)
  intro m
  have h1 := hmain m
  have h2 : ∑ a ∈ L, a ^ m * ∫ x in f ⁻¹' {a}, g x =
      ∑ a ∈ L, (∫ x in f ⁻¹' {a}, g x) * a ^ m :=
    Finset.sum_congr rfl fun a _ => mul_comm _ _
  rw [contPart_mom hn m, ← hL] at h1
  rwa [h2] at h1

end SemialgMoments

end
