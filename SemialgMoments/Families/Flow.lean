module

public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.InnerProductSpace.EuclideanDist
public import Mathlib.Topology.UniformSpace.HeineCantor
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Smooth flows of compactly supported vector fields

Infrastructure for "semialgebraic geometry in families" (the Thom–Ehresmann isotopies of
(Section 8.3 of the paper).  Mathlib has the Picard–Lindelöf theorem and Grönwall's inequality, but
not the smooth dependence of solutions on the initial point.  This file proves it for autonomous
vector fields `g : G → G` on a finite-dimensional real normed space which are `C^∞` with compact
support:

* `IsTraj g y α`: `α` solves `α' = g ∘ α` on `[0, 1]` with `α 0 = y`;
  `exists_isTraj`, `isTraj_unique`, and the time-one map `flow1 g`.
* `dist_flow1_le`: Lipschitz dependence on the initial point (Grönwall).
* `hasFDerivAt_flow1`: the first variation — the derivative of `flow1 g` at `y` is `J 1`, for any
  solution `J` of the variational equation `J' = Dg(α) ∘ J`, `J 0 = id`.
* `contDiff_flow1`: **the time-one map is `C^∞`**, by a bootstrap through the variational system
  `(y, M) ↦ β(M) • (g y, Dg(y) ∘ M)` on `G × (G →L G)` (with a cut-off `β` in `M`, so that the
  system is again compactly supported).
-/

@[expose] public section
noncomputable section

open Set Filter Topology Metric Asymptotics
open scoped NNReal ContDiff

namespace SemialgMoments.Families

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- `α` is a trajectory of the autonomous field `g` on `[0, 1]` starting at `y`. -/
def IsTraj (g : G → G) (y : G) (α : ℝ → G) : Prop :=
  α 0 = y ∧ ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt α (g (α t)) (Icc 0 1) t

theorem IsTraj.continuousOn {g : G → G} {y : G} {α : ℝ → G} (h : IsTraj g y α) :
    ContinuousOn α (Icc 0 1) := fun t ht => (h.2 t ht).continuousWithinAt

theorem IsTraj.deriv_Ici {g : G → G} {y : G} {α : ℝ → G} (h : IsTraj g y α) {t : ℝ}
    (ht : t ∈ Ico (0 : ℝ) 1) : HasDerivWithinAt α (g (α t)) (Ici t) t :=
  (h.2 t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht)

/-- **Global existence** on `[0, 1]` for a bounded Lipschitz field. -/
theorem exists_isTraj [CompleteSpace G] {g : G → G} {C K : ℝ≥0} (hb : ∀ x, ‖g x‖ ≤ C)
    (hl : LipschitzWith K g) (y : G) : ∃ α, IsTraj g y α := by
  have hPL : IsPicardLindelof (fun _ : ℝ => g) (tmin := 0) (tmax := 1)
      ⟨0, by norm_num, by norm_num⟩ y C 0 C K :=
    { lipschitzOnWith := fun _ _ => hl.lipschitzOnWith
      continuousOn := fun _ _ => continuousOn_const
      norm_le := fun _ _ x _ => hb x
      mul_max_le := by simp }
  obtain ⟨α, h0, hα⟩ := hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  exact ⟨α, h0, hα⟩

/-- **Uniqueness** of trajectories. -/
theorem isTraj_unique {g : G → G} {K : ℝ≥0} (hl : LipschitzWith K g) {y : G} {α β : ℝ → G}
    (hα : IsTraj g y α) (hβ : IsTraj g y β) : EqOn α β (Icc 0 1) :=
  ODE_solution_unique_of_mem_Icc_right (v := fun _ => g) (s := fun _ => univ)
    (fun _ _ => hl.lipschitzOnWith) hα.continuousOn (fun _ ht => hα.deriv_Ici ht)
    (fun _ _ => trivial) hβ.continuousOn (fun _ ht => hβ.deriv_Ici ht) (fun _ _ => trivial)
    (hα.1.trans hβ.1.symm)

/-- **Lipschitz dependence on the initial point** (Grönwall). -/
theorem IsTraj.dist_le {g : G → G} {K : ℝ≥0} (hl : LipschitzWith K g) {y y' : G}
    {α β : ℝ → G} (hα : IsTraj g y α) (hβ : IsTraj g y' β) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    dist (α t) (β t) ≤ dist y y' * Real.exp K := by
  have := dist_le_of_trajectories_ODE (v := fun _ => g) (fun _ => hl) hα.continuousOn
    (fun _ ht => hα.deriv_Ici ht) hβ.continuousOn (fun _ ht => hβ.deriv_Ici ht)
    (le_of_eq (by rw [hα.1, hβ.1])) t ht
  refine this.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) dist_nonneg)
  rw [sub_zero]; exact mul_le_of_le_one_right K.2 ht.2

open Classical in
/-- The trajectory from `y` (junk if there is none). -/
def traj (g : G → G) (y : G) : ℝ → G :=
  if h : ∃ α, IsTraj g y α then h.choose else fun _ => y

/-- The time-one map. -/
def flow1 (g : G → G) (y : G) : G := traj g y 1

theorem isTraj_traj [CompleteSpace G] {g : G → G} {C K : ℝ≥0} (hb : ∀ x, ‖g x‖ ≤ C)
    (hl : LipschitzWith K g) (y : G) : IsTraj g y (traj g y) := by
  have h := exists_isTraj hb hl y
  rw [traj, dite_eq_left h]; exact h.choose_spec

theorem traj_eq [CompleteSpace G] {g : G → G} {C K : ℝ≥0} (hb : ∀ x, ‖g x‖ ≤ C)
    (hl : LipschitzWith K g) {y : G} {α : ℝ → G} (hα : IsTraj g y α) :
    EqOn (traj g y) α (Icc 0 1) :=
  isTraj_unique hl (isTraj_traj hb hl y) hα

theorem flow1_eq [CompleteSpace G] {g : G → G} {C K : ℝ≥0} (hb : ∀ x, ‖g x‖ ≤ C)
    (hl : LipschitzWith K g) {y : G} {α : ℝ → G} (hα : IsTraj g y α) : flow1 g y = α 1 :=
  traj_eq hb hl hα ⟨zero_le_one, le_rfl⟩

theorem lipschitz_traj [CompleteSpace G] {g : G → G} {C K : ℝ≥0} (hb : ∀ x, ‖g x‖ ≤ C)
    (hl : LipschitzWith K g) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    LipschitzWith (Real.toNNReal (Real.exp K)) fun y => traj g y t := by
  refine LipschitzWith.of_dist_le_mul fun y y' => ?_
  rw [Real.coe_toNNReal _ (Real.exp_pos _).le, mul_comm]
  exact (isTraj_traj hb hl y).dist_le hl (isTraj_traj hb hl y') ht

theorem continuous_flow1 [CompleteSpace G] {g : G → G} {C K : ℝ≥0} (hb : ∀ x, ‖g x‖ ≤ C)
    (hl : LipschitzWith K g) : Continuous (flow1 g) :=
  (lipschitz_traj hb hl ⟨zero_le_one, le_rfl⟩).continuous

/-! ## The first variation -/

/-- **The first variation.**  If `J` solves the variational equation `J' = Dg(α) ∘ J`, `J 0 = id`,
along the trajectory `α` from `y`, then `J 1` is the derivative of the time-one map at `y`. -/
theorem hasFDerivAt_flow1 [CompleteSpace G] {g : G → G} {C K : ℝ≥0} (hb : ∀ x, ‖g x‖ ≤ C)
    (hl : LipschitzWith K g) (hd : Differentiable ℝ g) (huc : UniformContinuous (fderiv ℝ g))
    {Lg : ℝ} (hLg : ∀ x, ‖fderiv ℝ g x‖ ≤ Lg) {y : G} {J : ℝ → (G →L[ℝ] G)}
    (hJ0 : J 0 = ContinuousLinearMap.id ℝ G)
    (hJ : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt J ((fderiv ℝ g (traj g y t)).comp (J t)) (Icc 0 1) t) :
    HasFDerivAt (flow1 g) (J 1) y := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  refine isLittleO_iff.2 fun c hc => ?_
  set α := traj g y with hαdef
  have hα := isTraj_traj hb hl y
  set L1 : ℝ := max Lg 0 + 1 with hL1
  have hL1p : 0 < L1 := by positivity
  set Mf : ℝ := (Real.exp L1 - 1) / L1 with hMf
  have hMfp : 0 < Mf := div_pos (by linarith [Real.add_one_lt_exp hL1p.ne']) hL1p
  set E0 : ℝ := Real.exp K with hE0
  have hE0p : 0 < E0 := Real.exp_pos _
  set η : ℝ := c / (E0 * Mf) with hη
  have hηp : 0 < η := div_pos hc (mul_pos hE0p hMfp)
  obtain ⟨ρ, hρ, hρuc⟩ := Metric.uniformContinuous_iff.1 huc η hηp
  filter_upwards [ball_mem_nhds (0 : G) (div_pos hρ hE0p)] with h hh
  rw [mem_ball_zero_iff] at hh
  set β := traj g (y + h) with hβdef
  have hβ := isTraj_traj hb hl (y + h)
  -- distance of the two trajectories
  have hdist : ∀ t ∈ Icc (0 : ℝ) 1, ‖β t - α t‖ ≤ E0 * ‖h‖ := fun t ht => by
    have := hα.dist_le hl hβ ht
    rw [dist_comm, dist_eq_norm, dist_eq_norm, show y - (y + h) = -h by abel, norm_neg] at this
    linarith
  have hρ' : E0 * ‖h‖ < ρ := by
    have := (lt_div_iff₀ hE0p).1 hh; linarith
  -- the remainder
  set δf : ℝ → G := fun t => β t - α t - J t h with hδf
  have hJc : ContinuousOn J (Icc 0 1) := fun t ht => (hJ t ht).continuousWithinAt
  have hδc : ContinuousOn δf (Icc 0 1) :=
    (hβ.continuousOn.sub hα.continuousOn).sub
      (hJc.clm_apply continuousOn_const)
  set δ' : ℝ → G := fun t => g (β t) - g (α t) - ((fderiv ℝ g (α t)).comp (J t)) h with hδ'
  have hδd : ∀ t ∈ Ico (0 : ℝ) 1, HasDerivWithinAt δf (δ' t) (Ici t) t := fun t ht => by
    have hJt := ((hJ t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem ht)).clm_apply (hasDerivWithinAt_const t (Ici t) h)
    simp only [map_zero, add_zero] at hJt
    exact ((hβ.deriv_Ici ht).sub (hα.deriv_Ici ht)).sub hJt
  have hbound : ∀ t ∈ Ico (0 : ℝ) 1, ‖δ' t‖ ≤ L1 * ‖δf t‖ + η * (E0 * ‖h‖) := fun t ht => by
    have htI := Ico_subset_Icc_self ht
    set A := fderiv ℝ g (α t)
    have hsplit : δ' t = A (δf t) + (g (β t) - g (α t) - A (β t - α t)) := by
      simp only [hδ', hδf, map_sub, ContinuousLinearMap.comp_apply]; abel
    have hR : ‖g (β t) - g (α t) - A (β t - α t)‖ ≤ η * ‖β t - α t‖ := by
      have hmv := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := fun z => g z - A z)
        (s := ball (α t) ρ) (x := α t) (y := β t)
        (fun z _ => (hd z).sub A.differentiableAt) (fun z hz => by
          rw [show (fun z => g z - A z) = g - ⇑A from rfl,
            ((hd z).hasFDerivAt.sub A.hasFDerivAt).fderiv, ← dist_eq_norm]
          exact (hρuc hz).le) (convex_ball _ _)
        (mem_ball_self hρ) (by rw [mem_ball, dist_eq_norm]; exact (hdist t htI).trans_lt hρ')
      have e : g (β t) - g (α t) - A (β t - α t) = (g (β t) - A (β t)) - (g (α t) - A (α t)) := by
        rw [map_sub]; abel
      rw [e]; exact hmv
    rw [hsplit]
    calc ‖A (δf t) + (g (β t) - g (α t) - A (β t - α t))‖
        ≤ ‖A‖ * ‖δf t‖ + η * ‖β t - α t‖ :=
          (norm_add_le _ _).trans (add_le_add (A.le_opNorm _) hR)
      _ ≤ L1 * ‖δf t‖ + η * (E0 * ‖h‖) := by
          gcongr
          · exact (hLg _).trans (by rw [hL1]; linarith [le_max_left Lg 0])
          · exact hdist t htI
  have h0 : ‖δf 0‖ ≤ 0 := by
    have e1 : α 0 = y := hα.1
    have e2 : β 0 = y + h := hβ.1
    show ‖β 0 - α 0 - J 0 h‖ ≤ 0
    rw [e1, e2, hJ0, ContinuousLinearMap.id_apply]; simp
  have hgr := norm_le_gronwallBound_of_norm_deriv_right_le hδc hδd h0 hbound 1
    ⟨zero_le_one, le_rfl⟩
  rw [gronwallBound_of_K_ne_0 hL1p.ne'] at hgr
  simp only [sub_zero, zero_mul, zero_add, mul_one] at hgr
  have hfin : flow1 g (y + h) - flow1 g y - J 1 h = δf 1 := rfl
  rw [hfin]
  refine hgr.trans (le_of_eq ?_)
  have hne : Real.exp L1 - 1 ≠ 0 := by linarith [Real.add_one_lt_exp hL1p.ne']
  rw [hη, hMf]; field_simp

/-! ## Cut-offs and bounds for compactly supported fields -/

/-- A smooth cut-off equal to `1` on the closed ball of radius `R`, in a finite-dimensional space. -/
theorem exists_cutoff {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    (R : ℝ) : ∃ β : X → ℝ, ContDiff ℝ ∞ β ∧ HasCompactSupport β ∧ (∀ x, 0 ≤ β x ∧ β x ≤ 1) ∧
      ∀ x, ‖x‖ ≤ R → β x = 1 := by
  set e := (toEuclidean : X ≃L[ℝ] _) with he
  set R' : ℝ := ‖e.toContinuousLinearMap‖ * max R 0 + 1 with hR'
  have hR'p : 0 < R' := by positivity
  let b : ContDiffBump (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ X))) :=
    ⟨R', R' + 1, hR'p, by linarith⟩
  refine ⟨fun x => b (e x), b.contDiff.comp e.contDiff, ?_, fun x => ⟨b.nonneg, b.le_one⟩,
    fun x hx => b.one_of_mem_closedBall ?_⟩
  · exact b.hasCompactSupport.comp_homeomorph e.toHomeomorph
  · rw [mem_closedBall, dist_zero_right]
    calc ‖e x‖ ≤ ‖e.toContinuousLinearMap‖ * ‖x‖ := e.toContinuousLinearMap.le_opNorm x
      _ ≤ ‖e.toContinuousLinearMap‖ * max R 0 := by gcongr; exact hx.trans (le_max_left _ _)
      _ ≤ R' := by rw [hR']; linarith

section CS

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] {g : X → Y}

theorem cs_bound (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) :
    ∃ C : ℝ≥0, ∀ x, ‖g x‖ ≤ C := by
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuous hg.continuous
  exact ⟨C.toNNReal, fun x => (hC x).trans (Real.le_coe_toNNReal C)⟩

theorem cs_lip (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) : ∃ K, LipschitzWith K g :=
  ContDiff.lipschitzWith_of_hasCompactSupport hc hg (by simp)

theorem cs_fderiv_bound (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) :
    ∃ L, ∀ x, ‖fderiv ℝ g x‖ ≤ L :=
  (hc.fderiv ℝ).exists_bound_of_continuous (hg.continuous_fderiv (by simp))

theorem cs_fderiv_uc (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) :
    UniformContinuous (fderiv ℝ g) :=
  (hc.fderiv ℝ).uniformContinuous_of_continuous (hg.continuous_fderiv (by simp))

end CS

/-! ## The variational system and the bootstrap -/

/-- The variational system of `g`, cut off in the matrix variable by `β`. -/
def varField (g : G → G) (β : (G →L[ℝ] G) → ℝ) (p : G × (G →L[ℝ] G)) : G × (G →L[ℝ] G) :=
  β p.2 • (g p.1, (fderiv ℝ g p.1).comp p.2)

theorem varField_contDiff {g : G → G} {β : (G →L[ℝ] G) → ℝ} (hg : ContDiff ℝ ∞ g)
    (hβ : ContDiff ℝ ∞ β) : ContDiff ℝ ∞ (varField g β) :=
  (hβ.comp contDiff_snd).smul ((hg.comp contDiff_fst).prodMk
    (((hg.fderiv_right (m := ∞) (by simp)).comp contDiff_fst).clm_comp contDiff_snd))

theorem varField_supp {g : G → G} {β : (G →L[ℝ] G) → ℝ} (hc : HasCompactSupport g)
    (hβc : HasCompactSupport β) : HasCompactSupport (varField g β) := by
  refine HasCompactSupport.intro (hc.isCompact.prod hβc.isCompact) fun p hp => ?_
  rw [mem_prod, not_and_or] at hp
  rcases hp with h | h
  · have h1 : g p.1 = 0 := image_eq_zero_of_notMem_tsupport h
    have h2 : fderiv ℝ g p.1 = 0 :=
      Function.notMem_support.1 fun hs => h (support_fderiv_subset ℝ hs)
    simp [varField, h1, h2]
  · simp [varField, image_eq_zero_of_notMem_tsupport h]

/-- **The derivative of the time-one map is read off from the variational system.** -/
theorem hasFDerivAt_flow1_var [FiniteDimensional ℝ G] {g : G → G} (hg : ContDiff ℝ ∞ g)
    (hc : HasCompactSupport g) {β : (G →L[ℝ] G) → ℝ} (hβ : ContDiff ℝ ∞ β)
    (hβc : HasCompactSupport β) (hβ01 : ∀ M, 0 ≤ β M ∧ β M ≤ 1) {Lg : ℝ}
    (hLg : ∀ x, ‖fderiv ℝ g x‖ ≤ Lg) (hβ1 : ∀ M, ‖M‖ ≤ Real.exp Lg → β M = 1) (y : G) :
    HasFDerivAt (flow1 g) (flow1 (varField g β) (y, ContinuousLinearMap.id ℝ G)).2 y := by
  obtain ⟨C, hC⟩ := cs_bound hg hc
  obtain ⟨K, hK⟩ := cs_lip hg hc
  obtain ⟨C', hC'⟩ := cs_bound (varField_contDiff hg hβ) (varField_supp hc hβc)
  obtain ⟨K', hK'⟩ := cs_lip (varField_contDiff hg hβ) (varField_supp hc hβc)
  have hLg0 : 0 ≤ Lg := (norm_nonneg _).trans (hLg 0)
  set Γ := traj (varField g β) (y, ContinuousLinearMap.id ℝ G) with hΓdef
  have hΓ := isTraj_traj hC' hK' (y, ContinuousLinearMap.id ℝ G)
  have hfst : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun s => (Γ s).1)
      (β (Γ t).2 • g (Γ t).1) (Icc 0 1) t := fun t ht => by
    exact (hasFDerivAt_fst (p := Γ t)).comp_hasDerivWithinAt t (hΓ.2 t ht)
  have hsnd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun s => (Γ s).2)
      (β (Γ t).2 • (fderiv ℝ g (Γ t).1).comp (Γ t).2) (Icc 0 1) t := fun t ht => by
    exact (hasFDerivAt_snd (p := Γ t)).comp_hasDerivWithinAt t (hΓ.2 t ht)
  have hΓ0 : Γ 0 = (y, ContinuousLinearMap.id ℝ G) := hΓ.1
  -- the matrix variable stays in the ball where `β = 1`
  have hMb : ∀ t ∈ Icc (0 : ℝ) 1, ‖(Γ t).2‖ ≤ Real.exp Lg := fun t ht => by
    have hgr := norm_le_gronwallBound_of_norm_deriv_right_le (f := fun s => (Γ s).2)
      (δ := 1) (K := Lg) (ε := 0) (a := 0) (b := 1)
      (fun s hs => (hsnd s hs).continuousWithinAt)
      (fun s hs => (hsnd s (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem hs))
      (by simp only [hΓ0]; exact ContinuousLinearMap.norm_id_le)
      (fun s _ => by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hβ01 _).1, add_zero]
        calc β (Γ s).2 * ‖(fderiv ℝ g (Γ s).1).comp (Γ s).2‖
            ≤ 1 * (‖fderiv ℝ g (Γ s).1‖ * ‖(Γ s).2‖) :=
              mul_le_mul (hβ01 _).2 (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
                zero_le_one
          _ ≤ Lg * ‖(Γ s).2‖ := by
              rw [one_mul]; exact mul_le_mul_of_nonneg_right (hLg _) (norm_nonneg _)) t ht
    rw [gronwallBound_ε0, one_mul, sub_zero] at hgr
    exact hgr.trans (Real.exp_le_exp.2 (by nlinarith [ht.2]))
  have hβΓ : ∀ t ∈ Icc (0 : ℝ) 1, β (Γ t).2 = 1 := fun t ht => hβ1 _ (hMb t ht)
  -- the first component is the trajectory of `g`
  have hA : IsTraj g y (fun s => (Γ s).1) := ⟨by simp only [hΓ0], fun t ht => by
    simpa [hβΓ t ht] using hfst t ht⟩
  have htr := traj_eq hC hK hA
  obtain ⟨Lg', hLg'⟩ := cs_fderiv_bound hg hc
  refine hasFDerivAt_flow1 hC hK (hg.differentiable (by simp)) (cs_fderiv_uc hg hc) hLg
    (J := fun s => (Γ s).2) (by simp only [hΓ0]) fun t ht => ?_
  rw [htr ht]
  simpa [hβΓ t ht] using hsnd t ht

/-- **Bootstrap**: the time-one map of a `C^∞` compactly supported field is `C^n` for every `n`. -/
theorem contDiff_flow1_nat (n : ℕ) : ∀ {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [FiniteDimensional ℝ G] {g : G → G}, ContDiff ℝ ∞ g → HasCompactSupport g →
    ContDiff ℝ n (flow1 g) := by
  induction n with
  | zero =>
    intro G _ _ _ g hg hc
    obtain ⟨C, hC⟩ := cs_bound hg hc
    obtain ⟨K, hK⟩ := cs_lip hg hc
    exact contDiff_zero.2 (continuous_flow1 hC hK)
  | succ n ih =>
    intro G _ _ _ g hg hc
    obtain ⟨Lg, hLg⟩ := cs_fderiv_bound hg hc
    obtain ⟨β, hβ, hβc, hβ01, hβ1⟩ := exists_cutoff (X := G →L[ℝ] G) (Real.exp Lg)
    have hD := hasFDerivAt_flow1_var hg hc hβ hβc hβ01 hLg hβ1
    have hfd : fderiv ℝ (flow1 g) =
        fun y => (flow1 (varField g β) (y, ContinuousLinearMap.id ℝ G)).2 :=
      funext fun y => (hD y).fderiv
    rw [show ((n + 1 : ℕ) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 by push_cast; rfl,
      contDiff_succ_iff_fderiv]
    refine ⟨fun y => (hD y).differentiableAt, by simp, ?_⟩
    rw [hfd]
    exact contDiff_snd.comp ((ih (varField_contDiff hg hβ) (varField_supp hc hβc)).comp
      (contDiff_id.prodMk contDiff_const))

/-- **The time-one map of a `C^∞` compactly supported vector field is `C^∞`.** -/
theorem contDiff_flow1 {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [FiniteDimensional ℝ G] {g : G → G} (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) :
    ContDiff ℝ ∞ (flow1 g) :=
  contDiff_infty.2 fun n => contDiff_flow1_nat n hg hc

/-! ## Fields depending on a parameter -/

section Param

variable {P E : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup E]
  [NormedSpace ℝ E]

/-- The parameter-augmented field `(p, y) ↦ (0, X (p, y))`. -/
def augField (X : P × E → E) (q : P × E) : P × E := (0, X q)

theorem augField_contDiff {X : P × E → E} (hX : ContDiff ℝ ∞ X) : ContDiff ℝ ∞ (augField X) :=
  contDiff_const.prodMk hX

theorem augField_supp {X : P × E → E} (hX : HasCompactSupport X) :
    HasCompactSupport (augField X) :=
  HasCompactSupport.intro hX.isCompact fun q hq => by
    simp [augField, image_eq_zero_of_notMem_tsupport hq]

theorem lipschitz_slice {X : P × E → E} {K : ℝ≥0} (hK : LipschitzWith K X) (p : P) :
    LipschitzWith K fun y => X (p, y) :=
  LipschitzWith.of_dist_le_mul fun y y' => by
    refine (hK.dist_le_mul (p, y) (p, y')).trans ?_
    rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]

/-- The time-one map of the augmented field is `(p, y) ↦ (p, flow1 (X (p, ·)) y)`. -/
theorem flow1_augField [CompleteSpace P] [CompleteSpace E] {X : P × E → E} {C K : ℝ≥0}
    (hb : ∀ q, ‖X q‖ ≤ C) (hl : LipschitzWith K X) {C' K' : ℝ≥0}
    (hb' : ∀ q, ‖augField X q‖ ≤ C') (hl' : LipschitzWith K' (augField X)) (q : P × E) :
    flow1 (augField X) q = (q.1, flow1 (fun y => X (q.1, y)) q.2) := by
  have hα := isTraj_traj (g := fun y => X (q.1, y)) (fun y => hb _) (lipschitz_slice hl q.1) q.2
  have hA : IsTraj (augField X) q (fun t => (q.1, traj (fun y => X (q.1, y)) q.2 t)) :=
    ⟨by show (q.1, traj _ q.2 0) = q; rw [hα.1], fun t ht => (hasDerivWithinAt_const t _ q.1).prodMk (hα.2 t ht)⟩
  exact flow1_eq hb' hl' hA

/-- **Smooth dependence on parameters and initial point.**  For a `C^∞` compactly supported
family of fields `X (p, ·)`, the map `(p, y) ↦ flow1 (X (p, ·)) y` is `C^∞`. -/
theorem contDiff_flow1_param [FiniteDimensional ℝ P] [FiniteDimensional ℝ E] {X : P × E → E}
    (hX : ContDiff ℝ ∞ X) (hXc : HasCompactSupport X) :
    ContDiff ℝ ∞ fun q : P × E => flow1 (fun y => X (q.1, y)) q.2 := by
  obtain ⟨C, hC⟩ := cs_bound hX hXc
  obtain ⟨K, hK⟩ := cs_lip hX hXc
  obtain ⟨C', hC'⟩ := cs_bound (augField_contDiff hX) (augField_supp hXc)
  obtain ⟨K', hK'⟩ := cs_lip (augField_contDiff hX) (augField_supp hXc)
  have heq : (fun q : P × E => flow1 (fun y => X (q.1, y)) q.2) =
      fun q => (flow1 (augField X) q).2 :=
    funext fun q => by rw [flow1_augField hC hK hC' hK']
  rw [heq]
  exact contDiff_snd.comp (contDiff_flow1 (augField_contDiff hX) (augField_supp hXc))

end Param

end SemialgMoments.Families
