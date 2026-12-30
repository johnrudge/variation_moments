module

public import SemialgMoments.New.AlgGen3

/-!
# Partial fractions from Liouville's theorem

`eq_sum_principal_parts`: a function holomorphic off a finite set, meromorphic at each point of it
and tending to `0` at infinity is the sum of its principal parts.
-/

open MeasureTheory Metric Set Filter Bornology Topology Problem26 Problem26.Thimble
open OAI.NumberTheory.Transcendence

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false

@[expose] public section
noncomputable section

namespace SemialgMoments

/-! ## Elementary limits -/

theorem tendsto_sub_inv_cobounded (a : ℂ) :
    Tendsto (fun s : ℂ => (s - a)⁻¹) (cobounded ℂ) (𝓝 0) := by
  have h1 : Tendsto (fun s : ℂ => s - a) (cobounded ℂ) (cobounded ℂ) := by
    simpa [sub_eq_add_neg] using tendsto_add_const_cobounded (-a)
  exact (tendsto_inv₀_cobounded (α := ℂ)).comp h1

theorem tendsto_pp_term (a : ℂ) (c : ℂ) (k : ℕ) :
    Tendsto (fun s : ℂ => c * (s - a)⁻¹ ^ (k + 1)) (cobounded ℂ) (𝓝 0) := by
  have h := ((tendsto_sub_inv_cobounded a).pow (k + 1)).const_mul c
  simpa using h

theorem tendsto_mul_sub_inv (a : ℂ) :
    Tendsto (fun s : ℂ => s * (s - a)⁻¹) (cobounded ℂ) (𝓝 1) := by
  have h1 : (fun s : ℂ => s * (s - a)⁻¹) =ᶠ[cobounded ℂ] fun s : ℂ => 1 + a * (s - a)⁻¹ := by
    filter_upwards [tendsto_norm_cobounded_atTop.eventually_gt_atTop ‖a‖] with s hs
    have h0 : s - a ≠ 0 := by
      intro h
      rw [sub_eq_zero.1 h] at hs
      exact absurd hs (lt_irrefl _)
    field_simp
    ring
  refine Tendsto.congr' h1.symm ?_
  have h2 := ((tendsto_sub_inv_cobounded a).const_mul a).const_add 1
  simpa using h2

/-! ## The sum of the principal parts -/

/-- **Partial fractions.**  A function `r`, holomorphic off a finite set `Z`, with principal part
`Σ_{k < n a} c a k (s - a)^{-k-1}` at each `a ∈ Z` and tending to `0` at infinity, is the sum of
its principal parts. -/
theorem eq_sum_principal_parts {r : ℂ → ℂ} {Z : Finset ℂ}
    (hr : ∀ s ∉ (Z : Set ℂ), DifferentiableAt ℂ r s)
    {n : ℂ → ℕ} {c : ℂ → ℕ → ℂ} {hf : ℂ → ℂ → ℂ}
    (han : ∀ a ∈ Z, AnalyticAt ℂ (hf a) a)
    (hpp : ∀ a ∈ Z, ∀ᶠ s in 𝓝[≠] a,
      r s = (∑ k ∈ Finset.range (n a), c a k * (s - a)⁻¹ ^ (k + 1)) + hf a s)
    (htend : Tendsto r (cocompact ℂ) (𝓝 0)) :
    ∀ s ∉ (Z : Set ℂ),
      r s = ∑ a ∈ Z, ∑ k ∈ Finset.range (n a), c a k * (s - a)⁻¹ ^ (k + 1) := by
  classical
  set PPa : ℂ → ℂ → ℂ := fun a s => ∑ k ∈ Finset.range (n a), c a k * (s - a)⁻¹ ^ (k + 1)
    with hPPa
  have hPPd : ∀ a b : ℂ, a ≠ b → DifferentiableAt ℂ (PPa a) b := by
    intro a b hab
    have h1 : DifferentiableAt ℂ (fun s : ℂ => s - a) b := by fun_prop
    have h2 : DifferentiableAt ℂ (fun s : ℂ => (s - a)⁻¹) b :=
      h1.inv (sub_ne_zero.2 (Ne.symm hab))
    exact DifferentiableAt.fun_sum fun k _ => DifferentiableAt.const_mul (h2.pow _) _
  have hPPt : ∀ a : ℂ, Tendsto (PPa a) (cobounded ℂ) (𝓝 0) := by
    intro a
    have h : Tendsto (fun s : ℂ => ∑ k ∈ Finset.range (n a), c a k * (s - a)⁻¹ ^ (k + 1))
        (cobounded ℂ) (𝓝 (∑ _k ∈ Finset.range (n a), (0 : ℂ))) :=
      tendsto_finsetSum _ fun k _ => tendsto_pp_term a (c a k) k
    rw [Finset.sum_const_zero] at h
    exact h
  set W : ℂ → ℂ := fun s => if s ∈ Z then hf s s - ∑ b ∈ Z.erase s, PPa b s
    else r s - ∑ b ∈ Z, PPa b s with hW
  have hWd : Differentiable ℂ W := by
    intro a
    by_cases ha : a ∈ Z
    · have h1 : W =ᶠ[𝓝 a] fun s => hf a s - ∑ b ∈ Z.erase a, PPa b s := by
        have h2 : ∀ᶠ s in 𝓝[≠] a, W s = hf a s - ∑ b ∈ Z.erase a, PPa b s := by
          have h3 : ∀ᶠ s in 𝓝[≠] a, s ∉ Z := by
            have h4 : ∀ᶠ s in 𝓝 a, s ∉ (Z : Set ℂ) \ {a} :=
              (Z.finite_toSet.sdiff (t := {a})).isClosed.isOpen_compl.mem_nhds (by simp)
            filter_upwards [h4.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with s h5 h6 h7
            exact h5 ⟨h7, h6⟩
          filter_upwards [hpp a ha, h3] with s h5 h6
          simp only [hW]
          rw [ite_eq_right h6, h5, ← Finset.add_sum_erase _ _ ha]
          ring
        rw [eventually_nhdsWithin_iff] at h2
        filter_upwards [h2] with s hs
        by_cases hsa : s = a
        · subst hsa; simp only [hW]; rw [ite_eq_left ha]
        · exact hs hsa
      refine DifferentiableAt.congr_of_eventuallyEq ?_ h1
      refine (han a ha).differentiableAt.sub (DifferentiableAt.fun_sum fun b hb => ?_)
      exact hPPd b a (Finset.ne_of_mem_erase hb)
    · have h1 : W =ᶠ[𝓝 a] fun s => r s - ∑ b ∈ Z, PPa b s := by
        filter_upwards [Z.finite_toSet.isClosed.isOpen_compl.mem_nhds ha] with s hs
        have hs : s ∉ Z := hs
        simp only [hW]; rw [ite_eq_right hs]
      refine DifferentiableAt.congr_of_eventuallyEq ?_ h1
      refine (hr a ha).sub (DifferentiableAt.fun_sum fun b hb => ?_)
      exact hPPd b a fun h => ha (h ▸ hb)
  have hWt : Tendsto W (cocompact ℂ) (𝓝 0) := by
    rw [← Metric.cobounded_eq_cocompact]
    obtain ⟨C, hC⟩ := Z.finite_toSet.isBounded.exists_norm_le
    have hfarZ : ∀ᶠ s : ℂ in cobounded ℂ, s ∉ Z := by
      filter_upwards [tendsto_norm_cobounded_atTop.eventually_gt_atTop C] with s hs h
      exact absurd (hC s h) (not_le.2 hs)
    have ht2 : Tendsto (fun s : ℂ => ∑ b ∈ Z, PPa b s) (cobounded ℂ) (𝓝 0) := by
      have h : Tendsto (fun s : ℂ => ∑ b ∈ Z, PPa b s) (cobounded ℂ)
          (𝓝 (∑ _b ∈ Z, (0 : ℂ))) := tendsto_finsetSum _ fun b _ => hPPt b
      rw [Finset.sum_const_zero] at h
      exact h
    have ht3 := (htend.mono_left (le_of_eq Metric.cobounded_eq_cocompact)).sub ht2
    rw [sub_zero] at ht3
    refine ht3.congr' ?_
    filter_upwards [hfarZ] with s hs
    simp only [hW]; rw [ite_eq_right hs]
  intro s hs
  have hs' : s ∉ Z := hs
  have h1 := hWd.apply_eq_of_tendsto_cocompact s hWt
  simp only [hW] at h1
  rw [ite_eq_right hs'] at h1
  exact sub_eq_zero.1 h1

end SemialgMoments

end
