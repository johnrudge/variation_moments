module

public import SemialgMoments.New.AlgGen6

/-!
# Theorem 1 (1) of the bridge note, for a rational germ

`theorem_rational_moments`: for a semialgebraic pair whose germ at `∞` is a rational function, the
set of atoms is finite and `M_m - Σ_a a^m μ({f = a}) ∈ π𝒫` for every `m`.  No hypothesis on the
moments.  `rational_moments_of_atomfree` is the atom-free case, and `not_germIs_of_moment` the
resulting non-rationality criterion.
-/

open MeasureTheory Metric Set Filter Bornology Topology Problem26 Problem26.Thimble
open OAI.NumberTheory.Transcendence

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false

@[expose] public section
noncomputable section

namespace SemialgMoments

/-- **Theorem 1 (1) of `bridge2_arnold_vassiliev.md` for a meromorphic germ.**  If the Cauchy
transform of a semialgebraic pair agrees near `∞` with a function `r` which is holomorphic off a
finite set `Z` of algebraic numbers and meromorphic at each point of `Z`, then the pair has finitely
many atoms and `M_m - Σ_a a^m μ({f = a}) ∈ π𝒫` for every `m`.  There is no hypothesis on the
moments. -/
theorem theorem_mero_moments (P : SemialgPair) {r : ℂ → ℂ} {Z : Finset ℂ}
    (hZQ : ∀ a ∈ Z, a ∈ KZ.Qbar) (hrd : ∀ s ∉ (Z : Set ℂ), DifferentiableAt ℂ r s)
    (hrm : ∀ a ∈ Z, MeromorphicAt r a)
    (hger : ∃ ρ : ℝ, ∀ s : ℂ, ρ < ‖s‖ → HasSum (fun m => P.moment m * s⁻¹ ^ (m + 1)) (r s)) :
    {a : ℂ | P.mass {a} ≠ 0}.Finite ∧
      ∀ m, piP (P.moment m - ∑ᶠ a : ℂ, P.mass {a} * a ^ m) := by
  classical
  obtain ⟨M, f, g, R, hn, hmm, hB⟩ := P.exists_nice
  obtain ⟨ρ, hρ⟩ := hger
  have hmass : ∀ a : ℂ, P.mass {a} = ∫ x in f ⁻¹' {a}, g x := fun a =>
    (hB _ (measurableSet_singleton a)).symm
  have hfar : ∀ s, max R ρ < ‖s‖ → Phi volume f g s = r s := by
    intro s hs
    have h1 := hasSum_Phi hn.meas_f hn.bd hn.int_g ((le_max_left _ _).trans_lt hs)
    have h2 := hρ s ((le_max_right _ _).trans_lt hs)
    simp_rw [← hmm] at h2
    exact h1.unique h2
  have hmain := mom_sub_atoms_nice hn hZQ hrd hrm hfar
  set L := (locVal_finite hn.sa_f).toFinset with hL
  have hsub : {a : ℂ | P.mass {a} ≠ 0} ⊆ (L : Set ℂ) := by
    intro a ha
    have ha' : ∫ x in f ⁻¹' {a}, g x ≠ 0 := by rw [← hmass a]; exact ha
    simpa [hL] using mem_locVal_of_mass_ne_zero hn ha'
  refine ⟨mass_support_finite P, fun m => ?_⟩
  have hsupp : (Function.support fun a : ℂ => P.mass {a} * a ^ m) ⊆ (L : Set ℂ) := by
    intro a ha
    refine hsub ?_
    intro h0
    refine ha ?_
    show P.mass {a} * a ^ m = 0
    rw [h0, zero_mul]
  rw [finsum_eq_sum_of_support_subset _ hsupp]
  have h1 := hmain m
  rw [hmm m] at h1
  have h2 : ∑ a ∈ L, (∫ x in f ⁻¹' {a}, g x) * a ^ m = ∑ a ∈ L, P.mass {a} * a ^ m :=
    Finset.sum_congr rfl fun a _ => by rw [hmass a]
  rwa [h2] at h1

/-- **Theorem 1 (1) of `bridge2_arnold_vassiliev.md` for a rational germ.**  If the generating
function `Σ_m M_m s^{-m-1}` of a semialgebraic pair is a rational function near `∞`, then the pair
has finitely many atoms and `M_m - Σ_a a^m μ({f = a}) ∈ π𝒫` for every `m`.  There is no hypothesis
on the moments. -/
theorem theorem_rational_moments (P : SemialgPair) (r : RatFunc ℂ) (h : P.GermIs r) :
    {a : ℂ | P.mass {a} ≠ 0}.Finite ∧
      ∀ m, piP (P.moment m - ∑ᶠ a : ℂ, P.mass {a} * a ^ m) := by
  classical
  obtain ⟨M, f, g, R, hn, hmm, hB⟩ := P.exists_nice
  obtain ⟨ρ, hρ⟩ := h
  have hfar : ∀ s, max R ρ < ‖s‖ → Phi volume f g s = r.eval (RingHom.id ℂ) s := by
    intro s hs
    have h1 := hasSum_Phi hn.meas_f hn.bd hn.int_g ((le_max_left _ _).trans_lt hs)
    have h2 := hρ s ((le_max_right _ _).trans_lt hs)
    simp_rw [← hmm] at h2
    exact h1.unique h2
  have hd0 : r.denom ≠ 0 := r.denom_ne_zero
  have hZf : {s : ℂ | r.denom.eval s = 0}.Finite := by
    simpa using Polynomial.finite_setOfPred_isRoot hd0
  set Z : Finset ℂ := hZf.toFinset with hZ
  have hev : ∀ s : ℂ, r.eval (RingHom.id ℂ) s = r.num.eval s / r.denom.eval s := fun s => by
    simp [RatFunc.eval, Polynomial.eval₂_id]
  have hZQ : ∀ a ∈ Z, a ∈ KZ.Qbar := by
    intro a ha
    exact (rational_nice hn hfar).1 a (by simpa [hZ] using ha)
  have hrd : ∀ s ∉ (Z : Set ℂ), DifferentiableAt ℂ (fun s => r.eval (RingHom.id ℂ) s) s := by
    intro s hs
    have hs' : r.denom.eval s ≠ 0 := by simpa [hZ] using hs
    simp only [hev]
    exact (r.num.differentiable s).div (r.denom.differentiable s) hs'
  have hrm : ∀ a ∈ Z, MeromorphicAt (fun s => r.eval (RingHom.id ℂ) s) a := by
    intro a ha
    have h1 : MeromorphicAt (fun s => r.num.eval s / r.denom.eval s) a :=
      ((r.num.differentiable.analyticAt a).meromorphicAt).div
        ((r.denom.differentiable.analyticAt a).meromorphicAt)
    have h2 : (fun s => r.num.eval s / r.denom.eval s) = fun s => r.eval (RingHom.id ℂ) s :=
      funext fun s => (hev s).symm
    rwa [h2] at h1
  exact theorem_mero_moments P hZQ hrd hrm ⟨ρ, hρ⟩

/-- The atom-free case: all moments lie in `π𝒫`. -/
theorem rational_moments_of_atomfree (P : SemialgPair) (r : RatFunc ℂ) (h : P.GermIs r)
    (hatom : ∀ a, P.mass {a} = 0) : ∀ m, piP (P.moment m) := by
  intro m
  have h1 := (theorem_rational_moments P r h).2 m
  have h2 : ∑ᶠ a : ℂ, P.mass {a} * a ^ m = 0 := by
    have : (fun a : ℂ => P.mass {a} * a ^ m) = fun _ => 0 := by
      funext a; rw [hatom a, zero_mul]
    rw [this, finsum_zero]
  rwa [h2, sub_zero] at h1

/-- A semialgebraic pair with no atoms and with some moment outside `π𝒫` has no rational germ. -/
theorem not_germIs_of_moment (P : SemialgPair) (hatom : ∀ a, P.mass {a} = 0) {m : ℕ}
    (hm : ¬ piP (P.moment m)) : ∀ r : RatFunc ℂ, ¬ P.GermIs r := fun r h =>
  hm (rational_moments_of_atomfree P r h hatom m)

end SemialgMoments

end
