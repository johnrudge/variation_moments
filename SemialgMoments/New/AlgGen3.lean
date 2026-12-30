module

public import SemialgMoments.New.AlgGen2
public import Mathlib.RingTheory.PowerSeries.WellKnown

/-!
# Reduction of the general algebraic case to pairs without atoms

The generating function `Σ_m (Σ_a c_a a^m) t^m` of an atomic measure with finitely many atoms is a
rational function (`exists_poly_div_atomic`), so subtracting it preserves algebraicity over `ℂ[t]`
(`alg_sub_atomic`).  Together with `contPart_mom` this gives `alg_general_of_atomfree`: Theorem 1 (1)
of `notes/bridges/bridge2_arnold_vassiliev.md` follows from its special case for pairs with no
atoms.
-/

open MeasureTheory Metric Set Filter Bornology Topology Problem26 Problem26.Thimble
open OAI.NumberTheory.Transcendence

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false

@[expose] public section
noncomputable section

namespace SemialgMoments

/-! ## The geometric series -/

theorem rescale_mk_one (a : ℂ) :
    PowerSeries.rescale a (PowerSeries.mk 1) = PowerSeries.mk fun m => a ^ m := by
  ext n
  rw [PowerSeries.coeff_rescale, PowerSeries.coeff_mk, PowerSeries.coeff_mk, Pi.one_apply, mul_one]

theorem geom_mk (a : ℂ) :
    (PowerSeries.mk fun m => a ^ m) * (1 - PowerSeries.C a * PowerSeries.X) = 1 := by
  have h := congrArg (PowerSeries.rescale a) (PowerSeries.mk_one_mul_one_sub_eq_one (S := ℂ))
  rw [map_mul, map_one, map_sub, map_one, PowerSeries.rescale_X, rescale_mk_one] at h
  exact h

/-! ## The generating function of a finite atomic measure is rational -/

theorem exists_poly_div_atomic (S : Finset ℂ) (c : ℂ → ℂ) :
    ∃ p q : Polynomial ℂ, q ≠ 0 ∧
      (q : PowerSeries ℂ) * PowerSeries.mk (fun m => ∑ a ∈ S, c a * a ^ m) = (p : PowerSeries ℂ) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨0, 1, one_ne_zero, ?_⟩
    have h : (PowerSeries.mk fun m : ℕ => ∑ a ∈ (∅ : Finset ℂ), c a * a ^ m) = 0 := by
      ext n; simp
    rw [h]; simp
  | insert b S hb ih =>
    obtain ⟨p, q, hq, hpq⟩ := ih
    refine ⟨Polynomial.C (c b) * q + (1 - Polynomial.C b * Polynomial.X) * p,
      (1 - Polynomial.C b * Polynomial.X) * q, mul_ne_zero ?_ hq, ?_⟩
    · intro h0
      have := congrArg (Polynomial.coeff · 0) h0
      simp at this
    · have hsplit : (PowerSeries.mk fun m => ∑ a ∈ insert b S, c a * a ^ m) =
          PowerSeries.C (c b) * (PowerSeries.mk fun m => b ^ m) +
            PowerSeries.mk (fun m => ∑ a ∈ S, c a * a ^ m) := by
        ext n
        rw [PowerSeries.coeff_mk, Finset.sum_insert hb, map_add, PowerSeries.coeff_C_mul,
          PowerSeries.coeff_mk, PowerSeries.coeff_mk]
      have hcoe : ((1 - Polynomial.C b * Polynomial.X : Polynomial ℂ) : PowerSeries ℂ) =
          1 - PowerSeries.C b * PowerSeries.X := by
        push_cast
        ring
      rw [hsplit, Polynomial.coe_mul, Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_mul,
        Polynomial.coe_C, hcoe]
      have hg := geom_mk b
      calc (1 - PowerSeries.C b * PowerSeries.X) * (q : PowerSeries ℂ) *
            (PowerSeries.C (c b) * (PowerSeries.mk fun m => b ^ m) +
              PowerSeries.mk (fun m => ∑ a ∈ S, c a * a ^ m))
          = PowerSeries.C (c b) * ((PowerSeries.mk fun m => b ^ m) *
              (1 - PowerSeries.C b * PowerSeries.X)) * (q : PowerSeries ℂ) +
            (1 - PowerSeries.C b * PowerSeries.X) *
              ((q : PowerSeries ℂ) * PowerSeries.mk (fun m => ∑ a ∈ S, c a * a ^ m)) := by ring
        _ = PowerSeries.C (c b) * (q : PowerSeries ℂ) +
            (1 - PowerSeries.C b * PowerSeries.X) * (p : PowerSeries ℂ) := by
              rw [hg, hpq, mul_one]
        _ = _ := rfl

/-- Subtracting the generating function of a finite atomic measure preserves algebraicity. -/
theorem alg_sub_atomic {M : ℕ → ℂ} (S : Finset ℂ) (c : ℂ → ℂ)
    (h : IsAlgebraic (Polynomial ℂ) (PowerSeries.mk M)) :
    IsAlgebraic (Polynomial ℂ) (PowerSeries.mk fun m => M m - ∑ a ∈ S, c a * a ^ m) := by
  obtain ⟨p, q, hq, hpq⟩ := exists_poly_div_atomic S c
  have he : (PowerSeries.mk fun m => M m - ∑ a ∈ S, c a * a ^ m) =
      PowerSeries.mk M - PowerSeries.mk (fun m => ∑ a ∈ S, c a * a ^ m) := by
    ext n; simp
  rw [he]
  exact alg_sub_poly_div hq hpq h

/-! ## The reduction -/

/-- **Theorem 1 (1) follows from the case of a pair without atoms.**  If every semialgebraic pair
with no atoms and with algebraic generating function has all its moments in `π𝒫`, then for every
semialgebraic pair with algebraic generating function the atoms form a finite set `S` and
`M_m - Σ_{a ∈ S} a^m μ({f = a}) ∈ π𝒫` for every `m`. -/
theorem alg_general_of_atomfree
    (atomfree : ∀ Q : SemialgPair, (∀ a, Q.mass {a} = 0) →
      IsAlgebraic (Polynomial ℂ) (PowerSeries.mk Q.moment) → ∀ m, piP (Q.moment m))
    (P : SemialgPair) (halg : IsAlgebraic (Polynomial ℂ) (PowerSeries.mk P.moment)) :
    ∃ S : Finset ℂ, {a : ℂ | P.mass {a} ≠ 0} ⊆ (S : Set ℂ) ∧
      ∀ m, piP (P.moment m - ∑ a ∈ S, P.mass {a} * a ^ m) := by
  classical
  obtain ⟨M, f, g, R, hn, hmm, hB⟩ := P.exists_nice
  set S := (locVal_finite hn.sa_f).toFinset with hS
  have hmass : ∀ a : ℂ, P.mass {a} = ∫ x in f ⁻¹' {a}, g x := fun a =>
    (hB _ (measurableSet_singleton a)).symm
  have hsub : {a : ℂ | P.mass {a} ≠ 0} ⊆ (S : Set ℂ) := by
    intro a ha
    have ha' : ∫ x in f ⁻¹' {a}, g x ≠ 0 := by rw [← hmass a]; exact ha
    simpa [hS] using mem_locVal_of_mass_ne_zero hn ha'
  refine ⟨S, hsub, fun m => ?_⟩
  have hQmom : ∀ m, ((nice_contPart hn).pair).moment m =
      P.moment m - ∑ a ∈ S, P.mass {a} * a ^ m := by
    intro m
    rw [Nice.pair_moment, contPart_mom hn m, ← hmm m, ← hS]
    congr 1
    exact Finset.sum_congr rfl fun a _ => by rw [hmass a]; ring
  have hQmass : ∀ a, ((nice_contPart hn).pair).mass {a} = 0 := fun a => by
    rw [Nice.pair_mass]; exact contPart_mass hn a
  have hQalg : IsAlgebraic (Polynomial ℂ) (PowerSeries.mk ((nice_contPart hn).pair).moment) := by
    have he : PowerSeries.mk ((nice_contPart hn).pair).moment =
        PowerSeries.mk fun m => P.moment m - ∑ a ∈ S, P.mass {a} * a ^ m := by
      ext n; rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk, hQmom n]
    rw [he]
    exact alg_sub_atomic S (fun a => P.mass {a}) halg
  have := atomfree _ hQmass hQalg m
  rwa [hQmom m] at this

/-- The same, in the `∑ᶠ` form, together with the finiteness of the set of atoms. -/
theorem alg_general_of_atomfree'
    (atomfree : ∀ Q : SemialgPair, (∀ a, Q.mass {a} = 0) →
      IsAlgebraic (Polynomial ℂ) (PowerSeries.mk Q.moment) → ∀ m, piP (Q.moment m))
    (P : SemialgPair) (halg : IsAlgebraic (Polynomial ℂ) (PowerSeries.mk P.moment)) :
    {a : ℂ | P.mass {a} ≠ 0}.Finite ∧
      ∀ m, piP (P.moment m - ∑ᶠ a : ℂ, P.mass {a} * a ^ m) := by
  obtain ⟨S, hsub, hpi⟩ := alg_general_of_atomfree atomfree P halg
  refine ⟨mass_support_finite P, fun m => ?_⟩
  have hsupp : (Function.support fun a : ℂ => P.mass {a} * a ^ m) ⊆ (S : Set ℂ) := by
    intro a ha
    refine hsub ?_
    intro h0
    refine ha ?_
    show P.mass {a} * a ^ m = 0
    rw [h0, zero_mul]
  rw [finsum_eq_sum_of_support_subset _ hsupp]
  exact hpi m

end SemialgMoments

end
