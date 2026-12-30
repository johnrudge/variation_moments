module

public import SemialgMoments.Families.Flow

/-!
# Invariance along trajectories, and cut-offs

Generic tools for building isotopies from flows (Section 8.3 of the paper):

* `IsTraj.const_of_deriv_zero`: a function whose derivative kills the field is constant along
  trajectories.
* `linODE_zero_fwd`, `linODE_zero_bwd`: for a scalar linear equation `f' = c f` with continuous `c`,
  `f` vanishes at time `0` iff it vanishes at any later time.  This is how faces `{z_j = 0}` and the
  open set `{h ≠ 0}` are shown to be invariant.
* `ode_unique_fwd`, `ode_unique_bwd`: uniqueness for autonomous equations from either endpoint.
* `exists_cutoff_compact`: a smooth compactly supported cut-off equal to `1` on a compact set, with
  topological support in a given open neighbourhood.
* `contDiff_smul_of_tsupport`, `continuous_smul_of_tsupport`: a cut-off times a function smooth
  (continuous) on a neighbourhood of its support is smooth (continuous) everywhere.
-/

@[expose] public section
noncomputable section

open Set Filter Topology Metric
open scoped NNReal ContDiff

namespace SemialgMoments.Families

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- **Constancy along a trajectory.** -/
theorem IsTraj.const_of_deriv_zero {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']
    {g : G → G} {y : G} {α : ℝ → G} (hα : IsTraj g y α) {F : G → F'}
    {DF : ℝ → G →L[ℝ] F'} (hF : ∀ t ∈ Icc (0 : ℝ) 1, HasFDerivAt F (DF t) (α t))
    (h0 : ∀ t ∈ Icc (0 : ℝ) 1, DF t (g (α t)) = 0) :
    ∀ t ∈ Icc (0 : ℝ) 1, F (α t) = F y := by
  intro t ht
  have hd : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun s => F (α s)) 0 (Icc 0 1) s :=
    fun s hs => by
      have := (hF s hs).comp_hasDerivWithinAt s (hα.2 s hs)
      rwa [h0 s hs] at this
  have := constant_of_has_deriv_right_zero (f := fun s => F (α s)) (a := 0) (b := 1)
    (fun s hs => (hd s hs).continuousWithinAt)
    (fun s hs => (hd s (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem hs)) t ht
  rw [this, hα.1]

/-- A scalar linear equation `f' = c f` on `[a, b]`, `f a = 0`: then `f = 0`. -/
theorem linODE_zero_on {f c : ℝ → ℂ} {a b : ℝ} (hc : ContinuousOn c (Icc a b))
    (hf : ∀ t ∈ Icc a b, HasDerivWithinAt f (c t * f t) (Icc a b) t) (h0 : f a = 0) :
    ∀ t ∈ Icc a b, f t = 0 := by
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  exact eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
    (fun s hs => (hf s hs).continuousWithinAt)
    (fun s hs => (hf s (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem hs)) h0
    (fun s hs => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hB s (Ico_subset_Icc_self hs)) (norm_nonneg _))

/-- Forward vanishing for `f' = c f` on `[0, 1]`. -/
theorem linODE_zero_fwd {f c : ℝ → ℂ} (hc : ContinuousOn c (Icc 0 1))
    (hf : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt f (c t * f t) (Icc 0 1) t) (h0 : f 0 = 0) :
    ∀ t ∈ Icc (0 : ℝ) 1, f t = 0 :=
  linODE_zero_on hc hf h0

/-- Backward vanishing for `f' = c f` on `[0, 1]`: if `f t₁ = 0` then `f 0 = 0`. -/
theorem linODE_zero_bwd {f c : ℝ → ℂ} (hc : ContinuousOn c (Icc 0 1))
    (hf : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt f (c t * f t) (Icc 0 1) t) {t₁ : ℝ}
    (ht₁ : t₁ ∈ Icc (0 : ℝ) 1) (h1 : f t₁ = 0) : f 0 = 0 := by
  have hmap : MapsTo (fun s : ℝ => t₁ - s) (Icc 0 t₁) (Icc 0 1) := fun s hs =>
    ⟨by linarith [hs.2], by linarith [hs.1, ht₁.2]⟩
  have hg : ∀ s ∈ Icc 0 t₁, HasDerivWithinAt (fun s => f (t₁ - s))
      ((-c (t₁ - s)) * f (t₁ - s)) (Icc 0 t₁) s := fun s hs => by
    have h1 : HasDerivWithinAt (fun s : ℝ => t₁ - s) (-1) (Icc 0 t₁) s :=
      ((hasDerivAt_id s).const_sub t₁).hasDerivWithinAt
    have := (hf (t₁ - s) (hmap hs)).scomp s h1 hmap
    rw [neg_one_smul, ← neg_mul] at this
    exact this
  have hcont : ContinuousOn (fun s => -c (t₁ - s)) (Icc 0 t₁) :=
    (hc.comp (continuousOn_const.sub continuousOn_id) hmap).neg
  have := linODE_zero_on hcont hg (by simpa using h1) t₁ ⟨ht₁.1, le_rfl⟩
  simpa using this

/-- Uniqueness from time `0` for an autonomous equation with Lipschitz field. -/
theorem ode_unique_fwd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {v : E → E}
    {K : ℝ≥0} (hv : LipschitzWith K v) {w w' : ℝ → E}
    (hw : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt w (v (w t)) (Icc 0 1) t)
    (hw' : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt w' (v (w' t)) (Icc 0 1) t) (h0 : w 0 = w' 0) :
    EqOn w w' (Icc 0 1) :=
  isTraj_unique hv ⟨rfl, hw⟩ ⟨h0.symm, hw'⟩

/-- Uniqueness from time `1` for an autonomous equation with Lipschitz field. -/
theorem ode_unique_bwd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {v : E → E}
    {K : ℝ≥0} (hv : LipschitzWith K v) {w w' : ℝ → E}
    (hw : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt w (v (w t)) (Icc 0 1) t)
    (hw' : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt w' (v (w' t)) (Icc 0 1) t) (h1 : w 1 = w' 1) :
    EqOn w w' (Icc 0 1) :=
  ODE_solution_unique_of_mem_Icc_left (v := fun _ => v) (s := fun _ => univ)
    (fun _ _ => hv.lipschitzOnWith) (fun t ht => (hw t ht).continuousWithinAt)
    (fun t ht => (hw t (Ioc_subset_Icc_self ht)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsLE_of_mem ht)) (fun _ _ => trivial)
    (fun t ht => (hw' t ht).continuousWithinAt)
    (fun t ht => (hw' t (Ioc_subset_Icc_self ht)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsLE_of_mem ht)) (fun _ _ => trivial) h1

/-- **A smooth cut-off**: `1` on the compact set `K`, topological support compact and inside the
open set `U`. -/
theorem exists_cutoff_compact {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {K U : Set E} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ χ : E → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ U ∧
      (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧ ∀ x ∈ K, χ x = 1 := by
  obtain ⟨V, hVo, hKV, hVU, hVc⟩ := exists_open_between_and_isCompact_closure hK hU hKU
  obtain ⟨χ, hχ, hχr, hχs, hχ1⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞)) hVo hK.isClosed hKV
  have hts : tsupport χ = closure V := by rw [tsupport, hχs]
  refine ⟨χ, hχ, ?_, hts ▸ hVU, fun x => hχr (mem_range_self x), fun x hx => (hχ1 x).1 hx⟩
  rw [HasCompactSupport, hts]; exact hVc

/-- A cut-off times a function smooth on a neighbourhood of its support is smooth. -/
theorem contDiff_smul_of_tsupport {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {χ : E → ℝ} {f : E → F} {U : Set E} {n : ℕ∞}
    (hU : IsOpen U) (hχ : ContDiff ℝ n χ) (hts : tsupport χ ⊆ U) (hf : ContDiffOn ℝ n f U) :
    ContDiff ℝ n fun x => χ x • f x := by
  refine contDiff_iff_contDiffAt.2 fun x => ?_
  by_cases hx : x ∈ U
  · exact (hχ.contDiffAt).smul (hf.contDiffAt (hU.mem_nhds hx))
  · have hnx : x ∉ tsupport χ := fun h => hx (hts h)
    have hev : (fun x => χ x • f x) =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hnx] with z hz
      rw [image_eq_zero_of_notMem_tsupport hz, zero_smul]
    exact contDiffAt_const.congr_of_eventuallyEq hev

/-- A cut-off times a function continuous on a neighbourhood of its support is continuous. -/
theorem continuous_smul_of_tsupport {E F : Type*} [TopologicalSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {χ : E → ℝ} {f : E → F} {U : Set E}
    (hU : IsOpen U) (hχ : Continuous χ) (hts : tsupport χ ⊆ U) (hf : ContinuousOn f U) :
    Continuous fun x => χ x • f x := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  by_cases hx : x ∈ U
  · exact hχ.continuousAt.smul (hf.continuousAt (hU.mem_nhds hx))
  · have hnx : x ∉ tsupport χ := fun h => hx (hts h)
    have hev : (fun x => χ x • f x) =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hnx] with z hz
      rw [image_eq_zero_of_notMem_tsupport hz, zero_smul]
    exact continuousAt_const.congr hev.symm

end SemialgMoments.Families
