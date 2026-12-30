module

public import SemialgMoments.New.AlgGen8
public import SemialgMoments.New.BridgeTwo

/-!
# The fixed-dimension claim: from principal parts to moments

The proof of the fixed-dimension claim ends with the sentence "partial fractions give
`[s^{-m-1}]T ∈ D`": for a function `T` which is meromorphic on `ℂ` with algebraic poles and
vanishes at `∞`, if all the coefficients of its principal parts lie in a `ℚ̄`-subspace `D ⊆ ℂ`,
then so do all its Laurent coefficients at `∞`.  In the proof `D` is `π𝒮_{n-1}` or `π𝒮_{n-2}`,
and `T` is `H_*` itself in the rational case, or the average of its branches in general.

* `coeff_infty_mem_submodule`: that statement, for an arbitrary `ℚ̄`-subspace `D`.  It is the
  filtered form of `piP_coeff_infty` (which is the case `D = π𝒫`), with the same proof.
* `piSA`: the space `π𝒮_d`.
* `momentStar_mem_of_principalParts`: applied to a pair: if `H_*` is single valued and its
  principal coefficients lie in `D`, so do all the `M*_m`.

Nothing here is conditional.  The step that is *not* formalised is the one which
produces the bound on the principal coefficients (a cut near the point).
-/

open MeasureTheory Metric Set Filter Bornology Topology Problem26

@[expose] public section
noncomputable section

namespace SemialgMoments

theorem qbar_mul_mem (D : Submodule KZ.Qbar ℂ) {a c : ℂ} (ha : a ∈ KZ.Qbar) (hc : c ∈ D) :
    a * c ∈ D :=
  D.smul_mem (⟨a, ha⟩ : KZ.Qbar) hc

/-- **Partial fractions preserve any `ℚ̄`-subspace.**  If a function is meromorphic on `ℂ`, has
an expansion `Σ_m N_m s^{-m-1}` near `∞`, its poles are algebraic, and all the coefficients of
its principal parts lie in a `ℚ̄`-subspace `D` of `ℂ`, then every `N_m` lies in `D`. -/
theorem coeff_infty_mem_submodule (D : Submodule KZ.Qbar ℂ) :
    ∀ (m : ℕ) {r : ℂ → ℂ} {Z : Finset ℂ} {n : ℂ → ℕ} {c : ℂ → ℕ → ℂ}
    {hfun : ℂ → ℂ → ℂ} {N : ℕ → ℂ} {ρ : ℝ},
    (∀ a ∈ Z, a ∈ KZ.Qbar) →
    (∀ s ∉ (Z : Set ℂ), DifferentiableAt ℂ r s) →
    (∀ a ∈ Z, AnalyticAt ℂ (hfun a) a) →
    (∀ a ∈ Z, ∀ᶠ s in 𝓝[≠] a,
      r s = (∑ k ∈ Finset.range (n a), c a k * (s - a)⁻¹ ^ (k + 1)) + hfun a s) →
    (∀ a ∈ Z, ∀ k, n a ≤ k → c a k = 0) →
    (∀ a ∈ Z, ∀ k, c a k ∈ D) →
    (∀ s : ℂ, ρ < ‖s‖ → HasSum (fun m => N m * s⁻¹ ^ (m + 1)) (r s)) →
    N m ∈ D := by
  intro m
  induction m with
  | zero =>
    intro r Z n c hfun N ρ hZQ hr han hpp hcz hcP hser
    have hmul := tendsto_mul_of_hasSum hser
    have htend : Tendsto r (cocompact ℂ) (𝓝 0) := by
      rw [← Metric.cobounded_eq_cocompact]
      have h1 : Tendsto (fun s : ℂ => (s * r s) * (s - 0)⁻¹) (cobounded ℂ) (𝓝 (N 0 * 0)) :=
        hmul.mul (tendsto_sub_inv_cobounded 0)
      rw [mul_zero] at h1
      refine h1.congr' ?_
      filter_upwards [tendsto_norm_cobounded_atTop.eventually_gt_atTop 0] with s hs
      have hs0 : s ≠ 0 := norm_pos_iff.1 hs
      rw [sub_zero]
      field_simp
    have hpp1 : ∀ a ∈ Z, ∀ᶠ s in 𝓝[≠] a,
        r s = (∑ k ∈ Finset.range (n a + 1), c a k * (s - a)⁻¹ ^ (k + 1)) + hfun a s := by
      intro a ha
      filter_upwards [hpp a ha] with s hs
      rw [hs, Finset.sum_range_succ, hcz a ha (n a) le_rfl, zero_mul, add_zero]
    have hsum := eq_sum_principal_parts (r := r) (Z := Z) hr (n := fun a => n a + 1) (c := c)
      (hf := hfun) han hpp1 htend
    obtain ⟨C, hC⟩ := Z.finite_toSet.isBounded.exists_norm_le
    have hfarZ : ∀ᶠ s : ℂ in cobounded ℂ, s ∉ (Z : Set ℂ) := by
      filter_upwards [tendsto_norm_cobounded_atTop.eventually_gt_atTop C] with s hs h
      exact absurd (hC s h) (not_le.2 hs)
    have hlim : Tendsto (fun s : ℂ => s * r s) (cobounded ℂ) (𝓝 (∑ a ∈ Z, c a 0)) := by
      have h1 : Tendsto (fun s : ℂ =>
          ∑ a ∈ Z, s * ∑ k ∈ Finset.range (n a + 1), c a k * (s - a)⁻¹ ^ (k + 1))
          (cobounded ℂ) (𝓝 (∑ a ∈ Z, c a 0)) :=
        tendsto_finsetSum _ fun a _ => tendsto_mul_pp a (c a) (n a)
      refine h1.congr' ?_
      filter_upwards [hfarZ] with s h1
      rw [hsum s h1, Finset.mul_sum]
    rw [tendsto_nhds_unique hmul hlim]
    exact D.sum_mem fun a ha => hcP a ha 0
  | succ m ih =>
    intro r Z n c hfun N ρ hZQ hr han hpp hcz hcP hser
    refine ih (r := fun s => s * r s - N 0) (Z := Z) (n := n)
      (c := fun a j => c a (j + 1) + a * c a j)
      (hfun := fun a s => c a 0 + s * hfun a s - N 0) (N := fun j => N (j + 1))
      (ρ := max ρ 0) hZQ ?_ ?_ ?_ ?_ ?_ ?_
    · intro s hs
      exact ((differentiableAt_id.mul (hr s hs)).sub_const _)
    · intro a ha
      exact ((analyticAt_const.add (analyticAt_id.mul (han a ha))).sub analyticAt_const)
    · intro a ha
      filter_upwards [hpp a ha, self_mem_nhdsWithin] with s hs hsa
      have hsa' : s ≠ a := hsa
      show s * r s - N 0 = _
      rw [hs, mul_add, sum_shift a s hsa' (c a) (n a) (hcz a ha (n a) le_rfl)]
      ring
    · intro a ha k hk
      rw [hcz a ha (k + 1) (hk.trans (Nat.le_succ k)), hcz a ha k hk, mul_zero, add_zero]
    · intro a ha k
      exact D.add_mem (hcP a ha (k + 1)) (qbar_mul_mem D (hZQ a ha) (hcP a ha k))
    · intro s hs
      have hs0 : s ≠ 0 := by
        have := le_max_right ρ 0
        exact norm_pos_iff.1 (by linarith)
      have hsρ : ρ < ‖s‖ := lt_of_le_of_lt (le_max_left ρ 0) hs
      have h1 : HasSum (fun m => N m * s⁻¹ ^ m) (s * r s) := by
        refine ((hser s hsρ).mul_left s).congr_fun fun m => ?_
        rw [pow_succ]
        field_simp
      have h2 := (hasSum_nat_add_iff' (f := fun m => N m * s⁻¹ ^ m) 1).2 h1
      simpa using h2

/-- `π𝒮_d`, the coefficient space of the fixed-dimension claim, as a `ℚ̄`-subspace of `ℂ`. -/
def piSA (d : ℕ) : Submodule KZ.Qbar ℂ :=
  (saSpan d).map (LinearMap.mulLeft KZ.Qbar (Real.pi : ℂ))

theorem mem_piSA {d : ℕ} {z : ℂ} : z ∈ piSA d ↔ ∃ y ∈ saSpan d, z = (Real.pi : ℂ) * y := by
  rw [piSA, Submodule.mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y, hy, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y, hy, rfl⟩

/-- `π𝒮_d ⊆ π𝒫`. -/
theorem piP_of_mem_piSA {d : ℕ} {z : ℂ} (hz : z ∈ piSA d) : piP z := by
  obtain ⟨y, hy, rfl⟩ := mem_piSA.1 hz
  exact ⟨y, saSpan_le_periodRing d hy, rfl⟩

/-- **The last step of the proof of the fixed-dimension claim, for a single-valued `H_*`.**  If the
generating function of the `M*_m` continues to a function meromorphic on `ℂ` with algebraic
poles, and the coefficients of its principal parts lie in a `ℚ̄`-subspace `D`, then every
`M*_m` lies in `D`.  With `D = piSA (n - 1)` the conclusion is that of
`FixedDimensionStatement`. -/
theorem momentStar_mem_of_principalParts (D : Submodule KZ.Qbar ℂ) (P : SemialgPair)
    {r : ℂ → ℂ} {Z : Finset ℂ} {n : ℂ → ℕ} {c : ℂ → ℕ → ℂ} {hfun : ℂ → ℂ → ℂ} {ρ : ℝ}
    (hZQ : ∀ a ∈ Z, a ∈ KZ.Qbar) (hr : ∀ s ∉ (Z : Set ℂ), DifferentiableAt ℂ r s)
    (han : ∀ a ∈ Z, AnalyticAt ℂ (hfun a) a)
    (hpp : ∀ a ∈ Z, ∀ᶠ s in 𝓝[≠] a,
      r s = (∑ k ∈ Finset.range (n a), c a k * (s - a)⁻¹ ^ (k + 1)) + hfun a s)
    (hcz : ∀ a ∈ Z, ∀ k, n a ≤ k → c a k = 0) (hcD : ∀ a ∈ Z, ∀ k, c a k ∈ D)
    (hser : ∀ s : ℂ, ρ < ‖s‖ → HasSum (fun m => P.momentStar m * s⁻¹ ^ (m + 1)) (r s))
    (m : ℕ) : P.momentStar m ∈ D :=
  coeff_infty_mem_submodule D m hZQ hr han hpp hcz hcD hser

end SemialgMoments

end
end
