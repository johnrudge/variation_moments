module

public import SemialgMoments.New.Transform

/-!
# Steps of the analytic path argument (survey, Proposition 7.6)

The survey removes the constant term of the observable `f` before bounding the degrees of a
possible relation, using

  `G_{f+c}(t) = (1 - ct)⁻¹ · G_f(t/(1-ct))`.

Coefficientwise that identity is the binomial theorem under the integral sign, which is proved
here as `integral_add_const_pow`.  The substitution is invertible, which is why the survey may
choose the relation bounds after the change; `integral_add_const_pow_sub` records the inverse.
-/

@[expose] public section
noncomputable section

namespace SemialgMoments

open MeasureTheory

variable {α : Type*} [MeasurableSpace α]

/-- **Shifting the observable by a constant**, coefficientwise.  This is the content of the
survey's substitution `G_{f+c}(t) = (1-ct)⁻¹ G_f(t/(1-ct))`: the `n`-th moment of `f + c` is the
binomial combination of the moments of `f`. -/
theorem integral_add_const_pow {μ : Measure α} {f g : α → ℂ} (c : ℂ) (n : ℕ)
    (hint : ∀ m : ℕ, Integrable (fun x => f x ^ m * g x) μ) :
    ∫ x, (f x + c) ^ n * g x ∂μ
      = ∑ m ∈ Finset.range (n + 1),
          ((n.choose m : ℂ) * c ^ (n - m)) * ∫ x, f x ^ m * g x ∂μ := by
  have hexp : ∀ x : α, (f x + c) ^ n * g x
      = ∑ m ∈ Finset.range (n + 1),
          ((n.choose m : ℂ) * c ^ (n - m)) * (f x ^ m * g x) := by
    intro x
    rw [add_pow, Finset.sum_mul]
    exact Finset.sum_congr rfl fun m _ => by ring
  simp_rw [hexp]
  rw [MeasureTheory.integral_finsetSum _ (fun m _ => (hint m).const_mul _)]
  exact Finset.sum_congr rfl fun m _ => MeasureTheory.integral_const_mul _ _

/-- The substitution is invertible: shifting by `c` and then by `-c` is the identity, so degree
bounds for a relation may be chosen after the change of variable. -/
theorem integral_add_const_pow_sub {μ : Measure α} {f g : α → ℂ} (c : ℂ) (n : ℕ) :
    ∫ x, ((f x + c) + (-c)) ^ n * g x ∂μ = ∫ x, f x ^ n * g x ∂μ := by
  simp

/-! ### The exceptional set is countable

The survey finishes Proposition 7.6 by noting that the certifying determinant is analytic in the
parameter `u` and nonzero at one point, so its zeros are isolated, and the exceptional set for
fixed degree bounds is contained in them; one then takes a countable union over the bounds.

`countable_zeros_of_analytic` is that step.  The proof is the principle of isolated zeros plus
`countable_setOfPred_isolated_right_within`: a subset of a second-countable linear order all of
whose points are isolated from the right within it is countable. -/

open Filter Set Topology

/-- **Zeros of a real-analytic function are countable.**  If `D` is analytic on a preconnected
set `U` and does not vanish identically, its zero set in `U` is countable. -/
theorem countable_zeros_of_analytic {U : Set ℝ} (hconn : IsPreconnected U)
    {D : ℝ → ℝ} (hD : AnalyticOnNhd ℝ D U) {u₀ : ℝ} (hu₀ : u₀ ∈ U) (hne : D u₀ ≠ 0) :
    {u ∈ U | D u = 0}.Countable := by
  set Z := {u ∈ U | D u = 0} with hZdef
  have key : ∀ x ∈ Z, 𝓝[Z ∩ Set.Ioi x] x = ⊥ := by
    intro x hx
    rcases (hD x hx.1).eventually_eq_zero_or_eventually_ne_zero with h | h
    · exact absurd (hD.eqOn_zero_of_preconnected_of_eventuallyEq_zero hconn hx.1 h hu₀) hne
    · have hsub : Z ∩ Set.Ioi x ⊆ {x}ᶜ := fun z hz => ne_of_gt hz.2
      have h1 : {z | D z ≠ 0} ∈ 𝓝[Z ∩ Set.Ioi x] x := nhdsWithin_mono x hsub h
      have h2 : Z ∩ Set.Ioi x ∈ 𝓝[Z ∩ Set.Ioi x] x := self_mem_nhdsWithin
      rw [← Filter.empty_mem_iff_bot]
      refine Filter.mem_of_superset (Filter.inter_mem h1 h2) ?_
      rintro z ⟨hz1, hzZ, -⟩
      exact absurd hzZ.2 hz1
  have hcnt : {x ∈ Z | 𝓝[Z ∩ Set.Ioi x] x = ⊥}.Countable :=
    countable_setOfPred_isolated_right_within
  refine hcnt.mono ?_
  intro x hx
  exact Set.mem_sep hx (key x hx)

/-- **Survey Proposition 7.6, structural form.**  The argument fixes three degree bounds, builds
from them a certifying determinant that is analytic in the parameter and nonzero at the limit,
and concludes that the exceptional parameters for those bounds lie among its zeros; the full
exceptional set is then the union over the (countably many) triples of bounds.

This theorem is that architecture, and it is unconditional.  What it does *not* supply is the
algebraic input: that the certifying determinants exist and are nonzero at the limiting square,
which is where the survey appeals to its Theorem `th:poly` and the homogeneous Nullstellensatz. -/
theorem countable_exceptional_of_analytic_certificates {ι : Type*} [Countable ι] {U : Set ℝ}
    (hconn : IsPreconnected U) {D : ι → ℝ → ℝ} (hD : ∀ k, AnalyticOnNhd ℝ (D k) U)
    {u₀ : ι → ℝ} (hu₀ : ∀ k, u₀ k ∈ U) (hne : ∀ k, D k (u₀ k) ≠ 0) :
    (⋃ k, {u ∈ U | D k u = 0}).Countable :=
  Set.countable_iUnion fun k => countable_zeros_of_analytic hconn (hD k) (hu₀ k) (hne k)

end SemialgMoments

end
end
