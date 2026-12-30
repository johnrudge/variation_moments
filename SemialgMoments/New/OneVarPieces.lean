module

public import SemialgMoments.New.CurveContourMoment

/-!
# One-variable pairs: the arc decomposition (statement) and its consequence for continuation

Milestone B1 is the statement that the moment series of a semialgebraic pair with all `N i ≤ 1`
has an *arc decomposition*: inside a disc,

```
Σ_m M_m t^m = R(t) + Σ_k ∫_{a_k}^{b_k} ρ_k(x) / (1 - t φ_k(x)) dx,
```

with `R` holomorphic off a finite set (in the application: rational, the point masses coming from
intervals on which `f` is constant) and `(φ_k, ρ_k, a_k, b_k, p_k)` analytic arc data in the sense
of `ArcData`.  **This file does not prove B1.**  It fixes the target as a structure
(`ArcDecomp`), checks that the target is inhabited by a non-trivial example
(`arcDecomp_example`), and proves what the continuation theorem B2 gives from it:

* `ArcDecomp.singSet_finite`: the singular set `{0} ∪ S₀ ∪ ⋃_k 1/excSet_k` is finite;
* `ArcDecomp.cont`: along every loop avoiding the singular set, based at a point of the disc,
  the germ `Y` of the series continues to `Y + Σ_k t⁻¹ g_k(t⁻¹)`, where `g_k` is `2πi` times an
  integer combination of branches of `p_k`;
* `ArcDecomp.continuable`: in particular `BranchClaim.Continuable` holds.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology Metric unitInterval Polynomial

namespace SemialgMoments.OneVar

open Monodromy BranchClaim

/-- An arc decomposition of the power series `Σ M_m t^m` on the disc of radius `r`. -/
structure ArcDecomp (M : ℕ → ℂ) (r : ℝ) {K : ℕ} (φ ρ : Fin K → ℂ → ℂ) (a b : Fin K → ℝ)
    (p : Fin K → ℂ[X][X]) (R : ℂ → ℂ) (S₀ : Set ℂ) : Prop where
  pos : 0 < r
  arcData : ∀ k, ArcData (φ k) (ρ k) (a k) (b k) (p k)
  reg : ∀ k, (Regular (p k))ᶜ.Finite
  crit : ∀ k, {x : ℝ | x ∈ Icc (a k) (b k) ∧ deriv (φ k) (x : ℂ) = 0}.Finite
  fin : S₀.Finite
  analytic_R : ∀ t, t ∉ S₀ → AnalyticAt ℂ R t
  off_arc : ∀ k t, ‖t‖ < r → t ≠ 0 → t⁻¹ ∉ arc (φ k) (a k) (b k)
  summable : ∀ t : ℂ, ‖t‖ < r → Summable fun m => M m * t ^ m
  sum_eq : ∀ t : ℂ, ‖t‖ < r →
    seriesSum M t = R t + ∑ k, momGen (φ k) (ρ k) (a k) (b k) t

namespace ArcDecomp

variable {M : ℕ → ℂ} {r : ℝ} {K : ℕ} {φ ρ : Fin K → ℂ → ℂ} {a b : Fin K → ℝ}
  {p : Fin K → ℂ[X][X]} {R : ℂ → ℂ} {S₀ : Set ℂ}

/-- The singular set of an arc decomposition. -/
def singSet (φ : Fin K → ℂ → ℂ) (a b : Fin K → ℝ) (p : Fin K → ℂ[X][X]) (S₀ : Set ℂ) : Set ℂ :=
  {0} ∪ S₀ ∪ ⋃ k, Inv.inv '' excSet (φ k) (a k) (b k) (p k)

variable (D : ArcDecomp M r φ ρ a b p R S₀)
include D

theorem singSet_finite : (singSet φ a b p S₀).Finite :=
  ((Set.finite_singleton _).union D.fin).union
    (Set.finite_iUnion fun k => (excSet_finite (D.reg k) (D.crit k)).image _)

/-- **Continuation of the moment series along loops.**  The terminal germ is the series plus
`Σ_k t⁻¹ g_k(t⁻¹)`, `g_k ∈ 2πi · ℤ⟨branches of p_k⟩`. -/
theorem cont {t₀ : ℂ} (ht₀ : ‖t₀‖ < r) (γ : Loop (singSet φ a b p S₀) t₀) :
    ∃ g : Fin K → ℂ → ℂ, (∀ k, AlgZ (p k) twoPiI t₀⁻¹ (g k)) ∧
      Cont γ.1 ((seriesSum M : ℂ → ℂ) : GermAt t₀)
        ((fun t => seriesSum M t + ∑ k, t⁻¹ * g k t⁻¹ : ℂ → ℂ) : GermAt t₀) := by
  have hne : ∀ t, γ.1 t ≠ 0 := fun t h => γ.2 t (Or.inl (Or.inl h))
  have hS₀ : ∀ t, γ.1 t ∉ S₀ := fun t h => γ.2 t (Or.inl (Or.inr h))
  have hE : ∀ k, ∀ t, (γ.1 t)⁻¹ ∉ excSet (φ k) (a k) (b k) (p k) := fun k t h =>
    γ.2 t (Or.inr (mem_iUnion.2 ⟨k, ⟨_, h, inv_inv _⟩⟩))
  have h0 : γ.1 0 = t₀ := γ.1.source
  have h1 : γ.1 1 = t₀ := γ.1.target
  have ht0 : t₀ ≠ 0 := h0 ▸ hne 0
  obtain ⟨F, hF, hF0, g, hg, hF1⟩ := sum_momGen_continuation (Finset.univ : Finset (Fin K))
    (fun k _ => D.arcData k) (R := R) γ.1.continuous (fun t => D.analytic_R _ (hS₀ t)) hne
    (fun k _ => hE k) (fun k _ => by rw [h0]; exact D.off_arc k t₀ ht₀ ht0)
    (fun k _ => by rw [h1]; exact D.off_arc k t₀ ht₀ ht0)
  rw [h0] at hF0
  rw [h1] at hF1 hg
  have hser : (seriesSum M : ℂ → ℂ) =ᶠ[𝓝 t₀]
      fun t => R t + ∑ k, momGen (φ k) (ρ k) (a k) (b k) t := by
    have : ∀ᶠ t in 𝓝 t₀, ‖t‖ < r := continuous_norm.continuousAt.eventually_lt
      continuousAt_const ht₀
    exact this.mono fun t ht => D.sum_eq t ht
  refine ⟨g, fun k => hg k (Finset.mem_univ k), F, hF, Germ.coe_eq.2 (hF0.trans hser.symm),
    Germ.coe_eq.2 ?_⟩
  filter_upwards [hF1, hser] with t e1 e2
  rw [e1, e2]

theorem continuable {t₀ : ℂ} (ht₀ : ‖t₀‖ < r) :
    Continuable (singSet φ a b p S₀) t₀ ((seriesSum M : ℂ → ℂ) : GermAt t₀) := fun γ => by
  obtain ⟨g, -, hc⟩ := D.cont ht₀ γ
  exact ⟨_, hc⟩

end ArcDecomp

/-- **`momGen` is the generating function of the moments of the arc**, for small `t`. -/
theorem hasSum_momGen {φ ρ : ℂ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hφ : ContinuousOn (fun x : ℝ => φ (x : ℂ)) (Icc a b))
    (hρ : ContinuousOn (fun x : ℝ => ρ (x : ℂ)) (Icc a b)) {B : ℝ}
    (hB : ∀ x ∈ Icc a b, ‖φ (x : ℂ)‖ ≤ B) {t : ℂ} (ht : ‖t‖ * B < 1) :
    HasSum (fun m : ℕ => t ^ m * ∫ x in a..b, φ (x : ℂ) ^ m * ρ (x : ℂ)) (momGen φ ρ a b t) := by
  obtain ⟨Cρ, hCρ⟩ := isCompact_Icc.exists_bound_of_continuousOn hρ
  have hsub : Set.uIoc a b ⊆ Icc a b := by rw [uIoc_of_le hab]; exact Ioc_subset_Icc_self
  have hq0 : 0 ≤ ‖t‖ * B ∨ ‖t‖ * B < 0 := le_or_gt 0 _
  have hgeom : Summable fun n : ℕ => (max (‖t‖ * B) 0) ^ n * Cρ :=
    (summable_geometric_of_lt_one (le_max_right _ _) (max_lt ht one_pos)).mul_right _
  have key := intervalIntegral.hasSum_integral_of_dominated_convergence (μ := volume)
    (a := a) (b := b) (F := fun (n : ℕ) (x : ℝ) => t ^ n * (φ (x : ℂ) ^ n * ρ (x : ℂ)))
    (f := fun x : ℝ => ρ (x : ℂ) / (1 - t * φ (x : ℂ)))
    (fun n _ => (max (‖t‖ * B) 0) ^ n * Cρ)
    (fun n => ((continuousOn_const.mul ((hφ.pow n).mul hρ)).mono hsub).aestronglyMeasurable
      measurableSet_uIoc)
    (fun n => Eventually.of_forall fun x hx => by
      have hx' := hsub hx
      rw [norm_mul, norm_mul, norm_pow, norm_pow, ← mul_assoc, ← mul_pow]
      have h1 : ‖t‖ * ‖φ (x : ℂ)‖ ≤ max (‖t‖ * B) 0 :=
        (mul_le_mul_of_nonneg_left (hB x hx') (norm_nonneg _)).trans (le_max_left _ _)
      exact mul_le_mul (pow_le_pow_left₀ (by positivity) h1 n) (hCρ x hx') (norm_nonneg _)
        (by positivity))
    (Eventually.of_forall fun _ _ => hgeom) intervalIntegrable_const
    (Eventually.of_forall fun x hx => by
      have hx' := hsub hx
      have h1 : ‖t * φ (x : ℂ)‖ < 1 := by
        rw [norm_mul]
        exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hB x hx') (norm_nonneg _)) ht
      have := (hasSum_geometric_of_norm_lt_one h1).mul_right (ρ (x : ℂ))
      have hf : (fun n : ℕ => t ^ n * (φ (x : ℂ) ^ n * ρ (x : ℂ)))
          = fun n : ℕ => (t * φ (x : ℂ)) ^ n * ρ (x : ℂ) := funext fun n => by
        rw [mul_pow]; ring
      change HasSum (fun n : ℕ => t ^ n * (φ (x : ℂ) ^ n * ρ (x : ℂ)))
        (ρ (x : ℂ) / (1 - t * φ (x : ℂ)))
      rw [hf, div_eq_inv_mul]
      exact this)
  rw [momGen]
  refine key.congr_fun fun n => ?_
  rw [intervalIntegral.integral_const_mul]

/-- **Non-vacuity of the target.**  The moments `∫_0^1 x^m dx` of Lebesgue measure on `[0, 1]`
have an arc decomposition with one arc: `φ = id`, `ρ = 1`, `p(s, w) = w - 1`. -/
theorem arcDecomp_example :
    ArcDecomp (fun m : ℕ => ∫ x in (0 : ℝ)..1, ((x : ℂ)) ^ m * 1) 1
      (fun _ : Fin 1 => fun z : ℂ => z) (fun _ _ => 1) (fun _ => 0) (fun _ => 1)
      (fun _ => (X - C 1 : ℂ[X][X])) (fun _ => 0) ∅ := by
  have hsum : ∀ t : ℂ, ‖t‖ < 1 → HasSum
      (fun m : ℕ => t ^ m * ∫ x in (0 : ℝ)..1, ((x : ℂ)) ^ m * 1)
      (momGen (fun z : ℂ => z) (fun _ => 1) 0 1 t) := fun t ht =>
    hasSum_momGen (φ := fun z : ℂ => z) (ρ := fun _ => 1) zero_le_one
      Complex.continuous_ofReal.continuousOn continuousOn_const (B := 1)
      (fun x hx => by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx.1]; exact hx.2)
      (by simpa using ht)
  refine ⟨one_pos, fun _ => ⟨zero_le_one, fun _ _ => analyticAt_id, fun _ _ => analyticAt_const,
    fun _ _ _ => Eventually.of_forall fun y => ?_⟩, fun _ => ?_, fun _ => ?_, Set.finite_empty,
    fun _ _ => analyticAt_const, fun _ t ht ht0 => ?_, fun t ht => ?_, fun t ht => ?_⟩
  · simp [spec]
  · have : Regular (X - C 1 : ℂ[X][X]) = univ := by
      ext z
      simp only [Regular, mem_ofPred_eq, mem_univ, iff_true]
      have hl : (X - C 1 : ℂ[X][X]).leadingCoeff = 1 := leadingCoeff_X_sub_C 1
      refine ⟨by rw [hl]; simp, ?_⟩
      have : spec (X - C 1 : ℂ[X][X]) z = X - C 1 := by simp [spec]
      rw [this]
      exact separable_X_sub_C
    rw [this, compl_univ]
    exact Set.finite_empty
  · convert Set.finite_empty using 1
    ext x
    simp
  · rintro ⟨x, hx, hxt⟩
    have h1 : ‖t⁻¹‖ ≤ 1 := by
      rw [← hxt, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx.1]; exact hx.2
    rw [norm_inv] at h1
    have h2 : 1 < ‖t‖⁻¹ := (one_lt_inv₀ (norm_pos_iff.2 ht0)).2 ht
    linarith
  · exact ((hsum t ht).summable).congr fun m => mul_comm _ _
  · rw [seriesSum]
    simp only [Fin.sum_univ_one, zero_add]
    rw [← (hsum t ht).tsum_eq]
    exact tsum_congr fun m => mul_comm _ _

/-- The critical points on the arc are finite in number, unless `φ' = 0` on all of `[a, b]`
(in which case `φ` is constant there and the arc contributes a point mass). -/
theorem crit_finite_or_deriv_eq_zero {φ : ℂ → ℂ} {a b : ℝ}
    (hφ : ∀ x ∈ Icc a b, AnalyticAt ℂ φ (x : ℂ)) :
    {x : ℝ | x ∈ Icc a b ∧ deriv φ (x : ℂ) = 0}.Finite ∨
      ∀ x ∈ Icc a b, deriv φ (x : ℂ) = 0 := by
  by_cases hfin : {x : ℝ | x ∈ Icc a b ∧ deriv φ (x : ℂ) = 0}.Finite
  · exact Or.inl hfin
  refine Or.inr ?_
  have hG : AnalyticOnNhd ℝ (fun x : ℝ => deriv φ (x : ℂ)) (Icc a b) := fun x hx =>
    AnalyticAt.comp (g := deriv φ) (f := fun x : ℝ => (x : ℂ))
      ((hφ x hx).deriv.restrictScalars (𝕜 := ℝ)) (Complex.ofRealCLM.analyticAt x)
  obtain ⟨x, hx, hacc⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hfin isCompact_Icc
    (fun y hy => hy.1)
  rw [accPt_iff_frequently_nhdsNE] at hacc
  have h0 : (fun x : ℝ => deriv φ (x : ℂ)) =ᶠ[𝓝 x] 0 := by
    rcases (hG x hx).eventually_eq_zero_or_eventually_ne_zero with h | h
    · exact h
    · exact absurd (h.mono fun y hy
        (hy' : y ∈ {x : ℝ | x ∈ Icc a b ∧ deriv φ (x : ℂ) = 0}) => hy hy'.2) hacc
  exact fun y hy => hG.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_Icc hx h0 hy

end SemialgMoments.OneVar
