module

public import SemialgMoments.New.OneVarGrowthComp

/-!
# Moderate growth of arc integrals, IV: the branches of `momGen` on a convex region

Setting (`GrowthSetup`): analytic arc data, `S` a finite set containing `0` and the inverses of
the exceptional values.

* `GrowthSetup.region_bound`: let `Ω` be a convex open set off `S` and `Hs` a comparison function
  (`Hs - cau ∈ AlgZ` off a null set) such that `t ↦ t⁻¹ Hs(t⁻¹)` is holomorphic on `Ω`.  Then every
  branch of `momGen` on `Ω` is `t⁻¹ Hs(t⁻¹)` plus a *fixed* combination of branches of the roots
  `t⁻¹ ψ_j(t⁻¹)`; consequently its derivatives are bounded by those of `t⁻¹ Hs(t⁻¹)` plus a
  constant (depending on the branch) times the Cauchy estimate for the envelope `acqEnv p`.
  The integers are fixed at one generic point of `Ω` and propagate by uniqueness of continuation:
  this is where the constants become branch dependent.
* `segBound_of_regions`: `SegBound` for the region seen from a point follows from such bounds on
  three convex regions (`RegionBound`).
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology Metric intervalIntegral unitInterval Polynomial

namespace SemialgMoments.OneVar

open Monodromy BranchClaim

/-- The root germ `t ↦ t⁻¹ ψ_j(t⁻¹)`. -/
def rootFun (p : ℂ[X][X]) {t₁ : ℂ} (hr : t₁⁻¹ ∈ Regular p) (j : Fin p.natDegree) : ℂ → ℂ :=
  fun t => t⁻¹ * (localBranches hr).φ j t⁻¹

theorem pCont_sum {ι : Type*} (T : Finset ι) {a b : ℂ} {γ : Path a b} {g : ι → GermAt a}
    {h : ι → GermAt b} (H : ∀ i ∈ T, PCont γ (g i) (h i)) :
    PCont γ (∑ i ∈ T, g i) (∑ i ∈ T, h i) := by
  classical
  induction T using Finset.induction_on with
  | empty => simpa using PCont.zero γ
  | insert i T hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (H i (Finset.mem_insert_self _ _)).add (ih fun j hj => H j (Finset.mem_insert_of_mem hj))

theorem germ_lin {z : ℂ} {ι : Type*} [Fintype ι] (F : ℂ → ℂ) (c : ι → ℂ) (A : ι → ℂ → ℂ) :
    ((fun t => F t + ∑ j, c j * A j t : ℂ → ℂ) : GermAt z) =
      (F : GermAt z) + ∑ j, c j • ((A j : ℂ → ℂ) : GermAt z) := by
  have h : (fun t => F t + ∑ j, c j * A j t) = F + fun t => ∑ j, (c j • A j) t := by
    funext t
    simp [smul_eq_mul]
  rw [h, Germ.coe_add, BranchClaim.germ_finsetSum]
  rfl

/-- The standing hypotheses. -/
structure GrowthSetup (φ ρ : ℂ → ℂ) (a b : ℝ) (p : ℂ[X][X]) (S : Set ℂ) : Prop where
  data : ArcData φ ρ a b p
  reg : (Regular p)ᶜ.Finite
  crit : {x : ℝ | x ∈ Icc a b ∧ deriv φ (x : ℂ) = 0}.Finite
  fin : S.Finite
  zero : (0 : ℂ) ∈ S
  exc : Inv.inv '' excSet φ a b p ⊆ S

namespace GrowthSetup

variable {φ ρ : ℂ → ℂ} {a b : ℝ} {p : ℂ[X][X]} {S : Set ℂ} (G : GrowthSetup φ ρ a b p S)
include G

theorem ne_zero {z : ℂ} (hz : z ∉ S) : z ≠ 0 := fun h => hz (h ▸ G.zero)

theorem notMem_exc {z : ℂ} (hz : z ∉ S) : z⁻¹ ∉ excSet φ a b p :=
  fun h => hz (G.exc ⟨z⁻¹, h, inv_inv z⟩)

theorem regular {z : ℂ} (hz : z ∉ S) : z⁻¹ ∈ Regular p := by
  by_contra h
  exact G.notMem_exc hz (Or.inr h)

theorem pathCont_momGen {t₀ : ℂ} (harc : t₀⁻¹ ∉ arc φ a b) :
    PathCont S t₀ ((momGen φ ρ a b : ℂ → ℂ) : GermAt t₀) := by
  refine pathCont_of_cont fun γ => ?_
  have h0 : γ.1 0 = t₀ := γ.1.source
  have h1 : γ.1 1 = t₀ := γ.1.target
  obtain ⟨F, hF, hF0, -⟩ := G.data.momGen_continuation γ.1.continuous
    (fun t => G.ne_zero (γ.2 t)) (fun t => G.notMem_exc (γ.2 t))
    (by rw [h0]; exact harc) (by rw [h1]; exact harc)
  rw [h0] at hF0
  exact ⟨_, F, hF, Germ.coe_eq.2 hF0, rfl⟩

/-- A branch of `momGen` at a point whose inverse is off the arc. -/
theorem branch_form {t₀ t₁ : ℂ} {γ : Path t₀ t₁} (hγ : ∀ t, γ t ∉ S)
    (harc₀ : t₀⁻¹ ∉ arc φ a b) (harc₁ : t₁⁻¹ ∉ arc φ a b) {k : GermAt t₁}
    (hk : PCont γ ((momGen φ ρ a b : ℂ → ℂ) : GermAt t₀) k) :
    ∃ g, AlgZ p twoPiI t₁⁻¹ g ∧
      k = ((fun t => momGen φ ρ a b t + t⁻¹ * g t⁻¹ : ℂ → ℂ) : GermAt t₁) := by
  obtain ⟨F, hF, hF0, g, hg, hF1⟩ := G.data.momGen_continuation γ.continuous
    (fun t => G.ne_zero (hγ t)) (fun t => G.notMem_exc (hγ t))
    (by rw [γ.source]; exact harc₀) (by rw [γ.target]; exact harc₁)
  rw [γ.source] at hF0
  rw [γ.target] at hF1 hg
  exact ⟨g, hg, hk.unique ⟨F, hF, Germ.coe_eq.2 hF0, Germ.coe_eq.2 hF1⟩⟩

theorem pathCont_root {t₁ : ℂ} (ht₁ : t₁ ∉ S) (hr : t₁⁻¹ ∈ Regular p) (j : Fin p.natDegree) :
    PathCont S t₁ ((rootFun p hr j : ℂ → ℂ) : GermAt t₁) := by
  refine pathCont_of_cont fun γ => ?_
  have hne : ∀ s, γ.1 s ≠ 0 := fun s => G.ne_zero (γ.2 s)
  have ht0 : t₁ ≠ 0 := G.ne_zero ht₁
  have hinv : Tendsto (fun t : ℂ => t⁻¹) (𝓝 t₁) (𝓝 t₁⁻¹) := (continuousAt_inv₀ ht0).tendsto
  let γk : Path t₁⁻¹ t₁⁻¹ :=
    { toFun := fun s => (γ.1 s)⁻¹
      continuous_toFun := γ.1.continuous.inv₀ hne
      source' := by simp
      target' := by simp }
  obtain ⟨π, hπ⟩ := BranchClaim.exists_perm_continuation hr γk fun s => G.regular (γ.2 s)
  obtain ⟨F, hF, hF0, -, -⟩ := hπ j
  have hF' : IsContinuation (fun s => (γ.1 s)⁻¹) F := hF
  refine ⟨_, fun s z => z⁻¹ * F s z⁻¹, isContinuation_inv hne hF', Germ.coe_eq.2 ?_, rfl⟩
  exact (hinv.eventually hF0).mono fun z hz => by simp only [rootFun]; rw [hz]

theorem envelope_root {t₁ : ℂ} (ht₁ : t₁ ∉ S) (hr : t₁⁻¹ ∈ Regular p) (j : Fin p.natDegree) :
    Envelope S t₁ ((rootFun p hr j : ℂ → ℂ) : GermAt t₁) (acqEnv p) := by
  intro b γ hγ f hf
  obtain ⟨K, hK, hK0, hK1⟩ := hf
  have hb : b ∉ S := by have := hγ 1; rwa [γ.target] at this
  have hroot := root_continuation hr (G.ne_zero ht₁) j (fun u => G.ne_zero (hγ u)) hK
    (Germ.coe_eq.1 hK0) 1
  rw [γ.target] at hroot
  have hfb : K 1 b = f b := (Germ.coe_eq.1 hK1).self_of_nhds
  have := hroot.self_of_nhds
  rw [hfb] at this
  exact norm_le_acqEnv (G.ne_zero hb) (G.regular hb).1 this

/-- Cauchy estimate for a continuation of a root germ along a segment. -/
theorem root_jet {t₁ : ℂ} (ht₁ : t₁ ∉ S) (hr : t₁⁻¹ ∈ Regular p) (j : Fin p.natDegree) {z : ℂ}
    (hseg : ∀ t, segPath t₁ z t ∉ S) {f : ℂ → ℂ}
    (hf : PCont (segPath t₁ z) ((rootFun p hr j : ℂ → ℂ) : GermAt t₁) (f : GermAt z))
    {r M : ℝ} (hr0 : 0 < r) (hball : ∀ c, dist c z < 2 * r → c ∉ S ∧ acqEnv p c ≤ M) (n : ℕ) :
    ‖iteratedDeriv n f z‖ ≤ n.factorial * M / r ^ n := by
  obtain ⟨K, hK, hK0, hK1⟩ := hf
  have hA : AnalyticAt ℂ (rootFun p hr j) t₁ :=
    (analyticAt_inv (G.ne_zero ht₁)).mul (AnalyticAt.comp (g := (localBranches hr).φ j)
      (f := Inv.inv) ((localBranches hr).analytic j _ (localBranches hr).center_mem)
      (analyticAt_inv (G.ne_zero ht₁)))
  have key := jet_bound_of_envelope (G.pathCont_root ht₁ hr j) (G.envelope_root ht₁ hr j)
    (γ := Path.refl t₁) (fun _ => ht₁) (PCont.of_analytic _ fun _ => hA) hseg hK hK0 hr0 hball n
  rwa [(Germ.coe_eq.1 hK1).iteratedDeriv_eq n] at key

/-- **The branches of `momGen` on a convex region.** -/
theorem region_bound {t₀ : ℂ} (harc₀ : t₀⁻¹ ∉ arc φ a b) {Ω : Set ℂ}
    (hΩc : Convex ℝ Ω) (hΩo : IsOpen Ω) (hΩS : Ω ⊆ Sᶜ) {Hs : ℂ → ℂ} {N : Set ℂ}
    (hN : volume N = 0)
    (hrel : ∀ s, s ∉ N → ∃ g, AlgZ p twoPiI s g ∧ Hs =ᶠ[𝓝 s] fun z => cau φ ρ a b z + g z)
    (hHs : ∀ z ∈ Ω, AnalyticAt ℂ Hs z⁻¹) {w : ℂ} (hw : w ∈ Ω) {γ : Path t₀ w}
    (hγ : ∀ t, γ t ∉ S) {k : GermAt w}
    (hk : PCont γ ((momGen φ ρ a b : ℂ → ℂ) : GermAt t₀) k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ Ω, ∀ f : ℂ → ℂ, PCont (segPath w z) k (f : GermAt z) →
      ∀ (n : ℕ) (r M : ℝ), 0 < r → (∀ c, dist c z < 2 * r → c ∉ S ∧ acqEnv p c ≤ M) →
        ‖iteratedDeriv n f z‖ ≤
          ‖iteratedDeriv n (fun t => t⁻¹ * Hs t⁻¹) z‖ + C * (n.factorial * M / r ^ n) := by
  -- a generic point of `Ω`
  set N' : Set ℂ := N ∪ arc φ a b with hN'def
  have hN' : volume N' = 0 := measure_union_null hN G.data.volume_arc
  have hM : volume (Inv.inv '' (N' \ {0})) = 0 := by
    refine addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume ?_
      (measure_mono_null sdiff_subset hN')
    intro z hz
    have hd : DifferentiableAt ℂ (fun x : ℂ => x⁻¹) z := differentiableAt_inv (show z ≠ 0 from hz.2)
    exact (hd.restrictScalars ℝ).differentiableWithinAt
  obtain ⟨t₁, ht₁Ω, ht₁M⟩ : ∃ t₁ ∈ Ω, t₁ ∉ Inv.inv '' (N' \ {0}) := by
    by_contra h
    push Not at h
    exact (hΩo.measure_pos volume ⟨w, hw⟩).ne' (measure_mono_null h hM)
  have ht₁S : t₁ ∉ S := hΩS ht₁Ω
  have ht₁0 := G.ne_zero ht₁S
  have hs₁ : t₁⁻¹ ∉ N' := fun h => ht₁M ⟨t₁⁻¹, ⟨h, inv_ne_zero ht₁0⟩, inv_inv t₁⟩
  have hr := G.regular ht₁S
  -- the branch at the generic point
  have hpc := G.pathCont_momGen harc₀
  have hkc : PathCont S w k := hpc.transport hγ hk
  have hseg₁ : ∀ t, segPath w t₁ t ∈ Ω := segPath_mem_of_convex hΩc hw ht₁Ω
  have hav₁ : ∀ t, (γ.trans (segPath w t₁)) t ∉ S :=
    path_trans_avoid (U := Sᶜ) hγ fun t => hΩS (hseg₁ t)
  obtain ⟨k₁, hk₁⟩ := hkc t₁ (segPath w t₁) fun t => hΩS (hseg₁ t)
  have hk₁' : PCont (γ.trans (segPath w t₁)) ((momGen φ ρ a b : ℂ → ℂ) : GermAt t₀) k₁ := by
    obtain ⟨m, hm⟩ := hpc t₁ (γ.trans (segPath w t₁)) hav₁
    obtain ⟨m', hm1, hm2⟩ := hm.split
    rw [hm1.unique hk] at hm2
    rwa [hm2.unique hk₁] at hm
  obtain ⟨g, hg, hkg⟩ := G.branch_form hav₁ harc₀ (fun h => hs₁ (Or.inr h)) hk₁'
  obtain ⟨g₁, hg₁, hH⟩ := hrel t₁⁻¹ fun h => hs₁ (Or.inl h)
  obtain ⟨nn, hnn⟩ := (hg.add hg₁.neg).exists_eq_sum (localBranches hr)
    (localBranches hr).center_mem
  set c : Fin p.natDegree → ℂ := fun j => twoPiI * nn j with hc
  have hinv : Tendsto (fun t : ℂ => t⁻¹) (𝓝 t₁) (𝓝 t₁⁻¹) := (continuousAt_inv₀ ht₁0).tendsto
  have hk₁eq : k₁ = ((fun t => t⁻¹ * Hs t⁻¹ : ℂ → ℂ) : GermAt t₁) +
      ∑ j, c j • ((rootFun p hr j : ℂ → ℂ) : GermAt t₁) := by
    rw [hkg, ← germ_lin]
    refine Germ.coe_eq.2 ?_
    filter_upwards [hinv.eventually hH, hinv.eventually hnn,
      continuousAt_id.eventually_ne ht₁0] with t e1 e2 e3
    have e4 : ∑ j, c j * rootFun p hr j t =
        t⁻¹ * (twoPiI * ∑ j, (nn j : ℂ) * (localBranches hr).φ j t⁻¹) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [hc, rootFun]
      ring
    rw [momGen_eq φ ρ a b (show t ≠ 0 from e3), e1, e4, ← e2]
    ring
  have hHt_an : ∀ z ∈ Ω, AnalyticAt ℂ (fun t => t⁻¹ * Hs t⁻¹) z := fun z hz =>
    (analyticAt_inv (G.ne_zero (hΩS hz))).mul (AnalyticAt.comp (g := Hs) (f := Inv.inv)
      (hHs z hz) (analyticAt_inv (G.ne_zero (hΩS hz))))
  refine ⟨∑ j, ‖c j‖, Finset.sum_nonneg fun _ _ => norm_nonneg _,
    fun z hz f hf n r M hr0 hball => ?_⟩
  have hseg₂ : ∀ t, segPath t₁ z t ∈ Ω := segPath_mem_of_convex hΩc ht₁Ω hz
  have hroot : ∀ j, ∃ fj : ℂ → ℂ,
      PCont (segPath t₁ z) ((rootFun p hr j : ℂ → ℂ) : GermAt t₁) (fj : GermAt z) := fun j => by
    obtain ⟨m, K, hK, hK0, hK1⟩ := G.pathCont_root ht₁S hr j z (segPath t₁ z)
      fun t => hΩS (hseg₂ t)
    exact ⟨K 1, K, hK, hK0, rfl⟩
  choose fj hfj using hroot
  have hsum : PCont (segPath t₁ z) k₁ (((fun t => t⁻¹ * Hs t⁻¹ : ℂ → ℂ) : GermAt z) +
      ∑ j, c j • ((fj j : ℂ → ℂ) : GermAt z)) := by
    rw [hk₁eq]
    exact (PCont.of_analytic _ fun t => hHt_an _ (hseg₂ t)).add
      (pCont_sum _ fun j _ => (hfj j).smul (c j))
  have hf' : (f : GermAt z) = ((fun t => t⁻¹ * Hs t⁻¹ : ℂ → ℂ) : GermAt z) +
      ∑ j, c j • ((fj j : ℂ → ℂ) : GermAt z) := by
    obtain ⟨m, hm⟩ := hkc z ((segPath w t₁).trans (segPath t₁ z))
      (path_trans_avoid (U := Sᶜ) (fun t => hΩS (hseg₁ t)) fun t => hΩS (hseg₂ t))
    obtain ⟨m', hm1, hm2⟩ := hm.split
    rw [hm1.unique hk₁] at hm2
    rw [hm2.unique hsum] at hm
    exact pathIndep_convex hΩc hΩS hkc z (segPath w z) _ (segPath_mem_of_convex hΩc hw hz)
      (path_trans_avoid (U := Ω) hseg₁ hseg₂) _ _ hf hm
  rw [← germ_lin] at hf'
  have hfe : f =ᶠ[𝓝 z] fun t => t⁻¹ * Hs t⁻¹ + ∑ j, c j * fj j t := Germ.coe_eq.1 hf'
  have hfja : ∀ j, AnalyticAt ℂ (fj j) z := fun j => by
    obtain ⟨K, hK, -, hK1⟩ := hfj j
    have := hK.analyticAt 1
    rw [(segPath t₁ z).target] at this
    exact this.congr (Germ.coe_eq.1 hK1)
  rw [hfe.iteratedDeriv_eq n]
  have hd : iteratedDeriv n (fun t => t⁻¹ * Hs t⁻¹ + ∑ j, c j * fj j t) z =
      iteratedDeriv n (fun t => t⁻¹ * Hs t⁻¹) z + ∑ j, c j * iteratedDeriv n (fj j) z := by
    have h1 : ∀ j ∈ (Finset.univ : Finset (Fin p.natDegree)),
        ContDiffAt ℂ n (fun t => c j * fj j t) z := fun j _ =>
      (analyticAt_const.mul (hfja j)).contDiffAt
    have h2 : ContDiffAt ℂ n (fun t => ∑ j, c j * fj j t) z :=
      (Finset.analyticAt_fun_sum _ fun j _ => analyticAt_const.mul (hfja j)).contDiffAt
    rw [iteratedDeriv_fun_add (hHt_an z hz).contDiffAt h2, iteratedDeriv_fun_sum h1]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [iteratedDeriv_const_mul_field]
  rw [hd]
  refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left
    (G.root_jet ht₁S hr j (fun t => hΩS (hseg₂ t)) (hfj j) hr0 hball n) (norm_nonneg _)

end GrowthSetup

/-! ### From convex regions to the region seen from a point -/

/-- All branches of `g` on `Ω` (continued along segments from a base point of `Ω`) are bounded,
with their derivatives, by the weights. -/
def RegionBound (S Ω : Set ℂ) (wt : ℕ → ℂ → ℝ) {t₀ : ℂ} (g : GermAt t₀) : Prop :=
  ∀ (w : ℂ) (γ : Path t₀ w), w ∈ Ω → (∀ t, γ t ∉ S) → ∀ k : GermAt w, PCont γ g k → ∀ n : ℕ,
    ∃ (N : ℕ) (C : ℝ), ∀ z ∈ Ω, ∀ f : ℂ → ℂ, PCont (segPath w z) k (f : GermAt z) →
      ‖iteratedDeriv n f z‖ ≤ C * wt N z

theorem segBound_of_regions {S U : Set ℂ} {wt : ℕ → ℂ → ℝ} {t₀ z₁ : ℂ} {g : GermAt t₀}
    (hg : PathCont S t₀ g) (hW : GrowthWeight U wt) {γ : Path t₀ z₁} (hγ : ∀ t, γ t ∉ S)
    {h : GermAt z₁} (hh : PCont γ g h) {Ω₀ Ωp Ωm : Set ℂ} (c₀ : Convex ℝ Ω₀)
    (cp : Convex ℝ Ωp) (cm : Convex ℝ Ωm) (s₀ : Ω₀ ⊆ Sᶜ) (sp : Ωp ⊆ Sᶜ) (sm : Ωm ⊆ Sᶜ)
    (hz₁ : z₁ ∈ Ω₀) {wp wm : ℂ} (hwp0 : wp ∈ Ω₀) (hwpp : wp ∈ Ωp) (hwm0 : wm ∈ Ω₀)
    (hwmm : wm ∈ Ωm) (b₀ : RegionBound S Ω₀ wt g) (bp : RegionBound S Ωp wt g)
    (bm : RegionBound S Ωm wt g)
    (hcov : ∀ z₂ : ℂ, (∀ t, segPath z₁ z₂ t ∈ U) → z₂ ∈ Ω₀ ∨
      (z₂ ∈ Ωp ∧ ∃ Ω' : Set ℂ, Convex ℝ Ω' ∧ Ω' ⊆ Sᶜ ∧ z₁ ∈ Ω' ∧ wp ∈ Ω' ∧ z₂ ∈ Ω') ∨
      (z₂ ∈ Ωm ∧ ∃ Ω' : Set ℂ, Convex ℝ Ω' ∧ Ω' ⊆ Sᶜ ∧ z₁ ∈ Ω' ∧ wm ∈ Ω' ∧ z₂ ∈ Ω')) :
    SegBound U wt h := by
  intro n
  have hhc : PathCont S z₁ h := hg.transport hγ hh
  have side : ∀ {Ωs : Set ℂ} {ws : ℂ}, Convex ℝ Ωs → Ωs ⊆ Sᶜ → ws ∈ Ω₀ → ws ∈ Ωs →
      RegionBound S Ωs wt g → ∃ (N : ℕ) (C : ℝ), ∀ z₂ ∈ Ωs,
        (∃ Ω' : Set ℂ, Convex ℝ Ω' ∧ Ω' ⊆ Sᶜ ∧ z₁ ∈ Ω' ∧ ws ∈ Ω' ∧ z₂ ∈ Ω') →
        ∀ f : ℂ → ℂ, PCont (segPath z₁ z₂) h (f : GermAt z₂) →
          ‖iteratedDeriv n f z₂‖ ≤ C * wt N z₂ := by
    intro Ωs ws cs ss h0 hs bs
    have hseg : ∀ t, segPath z₁ ws t ∉ S := fun t => s₀ (segPath_mem_of_convex c₀ hz₁ h0 t)
    have hav : ∀ t, (γ.trans (segPath z₁ ws)) t ∉ S := path_trans_avoid (U := Sᶜ) hγ hseg
    obtain ⟨ks, hks⟩ := hhc ws (segPath z₁ ws) hseg
    have hks' : PCont (γ.trans (segPath z₁ ws)) g ks := by
      obtain ⟨m, hm⟩ := hg ws (γ.trans (segPath z₁ ws)) hav
      obtain ⟨m', hm1, hm2⟩ := hm.split
      rw [hm1.unique hh] at hm2
      rwa [hm2.unique hks] at hm
    obtain ⟨N, C, hC⟩ := bs ws _ hs hav ks hks' n
    refine ⟨N, C, fun z₂ hz₂ hΩ' f hf => hC z₂ hz₂ f ?_⟩
    obtain ⟨Ω', c', s', a1, a2, a3⟩ := hΩ'
    obtain ⟨m, hm⟩ := hhc z₂ ((segPath z₁ ws).trans (segPath ws z₂))
      (path_trans_avoid (U := Sᶜ) hseg fun t => ss (segPath_mem_of_convex cs hs hz₂ t))
    obtain ⟨m', hm1, hm2⟩ := hm.split
    rw [hm1.unique hks] at hm2
    have := pathIndep_convex c' s' hhc z₂ (segPath z₁ z₂) _ (segPath_mem_of_convex c' a1 a3)
      (path_trans_avoid (U := Ω') (segPath_mem_of_convex c' a1 a2)
        (segPath_mem_of_convex c' a2 a3)) _ _ hf hm
    rwa [this]
  obtain ⟨N₀, C₀, h₀⟩ := b₀ z₁ γ hz₁ hγ h hh n
  obtain ⟨Np, Cp, hp⟩ := side cp sp hwp0 hwpp bp
  obtain ⟨Nm, Cm, hm⟩ := side cm sm hwm0 hwmm bm
  refine ⟨max N₀ (max Np Nm), |C₀| + |Cp| + |Cm|, fun z₂ hz K hK hK0 => ?_⟩
  have hz₂U := segPath_one_mem hz
  have hf : PCont (segPath z₁ z₂) h ((K 1 : ℂ → ℂ) : GermAt z₂) := ⟨K, hK, hK0, rfl⟩
  have up : ∀ (N : ℕ) (C : ℝ), N ≤ max N₀ (max Np Nm) → |C| ≤ |C₀| + |Cp| + |Cm| →
      ∀ X : ℝ, X ≤ C * wt N z₂ → X ≤ (|C₀| + |Cp| + |Cm|) * wt (max N₀ (max Np Nm)) z₂ :=
    fun N C hN hC X hX => hX.trans
      ((mul_le_mul_of_nonneg_right (le_abs_self C) (hW.nonneg N z₂)).trans
        (mul_le_mul hC (hW.mono N _ z₂ hz₂U hN) (hW.nonneg _ _) ((abs_nonneg C).trans hC)))
  have a0 := abs_nonneg C₀
  have ap := abs_nonneg Cp
  have am := abs_nonneg Cm
  rcases hcov z₂ hz with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact up N₀ C₀ (le_max_left _ _) (by linarith) _ (h₀ z₂ h1 _ hf)
  · exact up Np Cp ((le_max_left _ _).trans (le_max_right _ _)) (by linarith) _ (hp z₂ h1 h2 _ hf)
  · exact up Nm Cm ((le_max_right _ _).trans (le_max_right _ _)) (by linarith) _ (hm z₂ h1 h2 _ hf)

end SemialgMoments.OneVar

end
end
