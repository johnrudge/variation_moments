module

public import SemialgMoments.Monodromy.AlgCurve
public import Mathlib.Analysis.Analytic.Uniqueness

/-!
# Analytic continuation along a path, and the monodromy theorem for algebraic functions

* `IsContinuation γ F`: the family of germs `F t` at `γ t` is an analytic continuation along the
  path `γ`.  `IsContinuation.eventuallyEq` is uniqueness: a continuation is determined by its
  initial germ.
* `Curve.branch e`: the holomorphic germ of the algebraic function through a point `e` of the
  curve, characterised by `Curve.branch_unique`.
* `isContinuation_branch`: a continuous path on the curve *is* an analytic continuation of its
  initial branch.  Hence `exists_continuation`: an algebraic germ can be continued along every
  path in the regular locus.
* `continuation_eq_of_homotopicRel`: **the monodromy theorem** for algebraic functions.
  Continuations of the same germ along two paths that are homotopic (with fixed endpoints) inside
  the regular locus end with the same germ.
* `monodromy p x : π₁(Regular p, x) →* Perm (fibre)`, the monodromy representation, and
  `card_fiber`: the fibre has exactly `deg_w p` points.
-/

@[expose] public section
noncomputable section

open Polynomial Filter Topology Metric Set unitInterval

namespace SemialgMoments.Monodromy

/-! ### Analytic continuation along a path -/

/-- `F` is an analytic continuation along `γ`: each `F t` is holomorphic at `γ t`, and for `s`
close to `t` the germ of `F s` at `γ s` is that of `F t`. -/
structure IsContinuation (γ : I → ℂ) (F : I → ℂ → ℂ) : Prop where
  analyticAt : ∀ t, AnalyticAt ℂ (F t) (γ t)
  locally_eq : ∀ t, ∀ᶠ s in 𝓝 t, F s =ᶠ[𝓝 (γ s)] F t

/-- **Uniqueness of analytic continuation**: two continuations along the same path with the same
germ at one time have the same germ at all times. -/
theorem IsContinuation.eventuallyEq {γ : I → ℂ} (hγ : Continuous γ) {F G : I → ℂ → ℂ}
    (hF : IsContinuation γ F) (hG : IsContinuation γ G) {t₀ : I}
    (h0 : F t₀ =ᶠ[𝓝 (γ t₀)] G t₀) (t : I) : F t =ᶠ[𝓝 (γ t)] G t := by
  have hclopen : IsClopen {t | F t =ᶠ[𝓝 (γ t)] G t} := by
    constructor
    · refine isClosed_of_closure_subset fun t ht => ?_
      obtain ⟨ρ, hρ, hFa⟩ := (hF.analyticAt t).exists_ball_analyticOnNhd
      obtain ⟨ρ', hρ', hGa⟩ := (hG.analyticAt t).exists_ball_analyticOnNhd
      have hball : ∀ᶠ s in 𝓝 t, γ s ∈ ball (γ t) (min ρ ρ') :=
        hγ.continuousAt (ball_mem_nhds _ (lt_min hρ hρ'))
      obtain ⟨s, ⟨hsb, hsF, hsG⟩, hs⟩ :=
        ((hball.and ((hF.locally_eq t).and (hG.locally_eq t))).and_frequently
          (mem_closure_iff_frequently.mp ht)).exists
      have heq : F t =ᶠ[𝓝 (γ s)] G t := hsF.symm.trans (hs.trans hsG)
      have := AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
        (hFa.mono (ball_subset_ball (min_le_left _ _)))
        (hGa.mono (ball_subset_ball (min_le_right _ _)))
        (convex_ball _ _).isPreconnected hsb heq
      exact this.eventuallyEq_of_mem (ball_mem_nhds _ (lt_min hρ hρ'))
    · refine isOpen_iff_mem_nhds.mpr fun t ht => ?_
      have h1 : ∀ᶠ s in 𝓝 t, F t =ᶠ[𝓝 (γ s)] G t :=
        hγ.continuousAt (eventually_eventually_nhds.mpr ht)
      filter_upwards [h1, hF.locally_eq t, hG.locally_eq t] with s h hsF hsG
      exact hsF.trans (h.trans hsG.symm)
  have := hclopen.eq_univ ⟨t₀, h0⟩
  exact this.ge (mem_univ t)

variable {p : ℂ[X][X]}

/-! ### The branch through a point of the curve -/

namespace Curve

/-- Local branch data at the base point of `e`. -/
def localData (e : Curve p) : LocalBranches p e.z := localBranches e.2.1

/-- The index of the local branch through `e`. -/
def sheetIdx (e : Curve p) : Fin p.natDegree :=
  (e.localData.exists_eq e.localData.center_mem e.root).choose

/-- The holomorphic germ of the algebraic function through the point `e`. -/
def branch (e : Curve p) : ℂ → ℂ := e.localData.φ e.sheetIdx

lemma branch_self (e : Curve p) : e.branch e.z = e.w :=
  (e.localData.exists_eq e.localData.center_mem e.root).choose_spec.symm

lemma branch_analyticAt (e : Curve p) : AnalyticAt ℂ e.branch e.z :=
  e.localData.analytic _ _ e.localData.center_mem

lemma branch_root (e : Curve p) : ∀ᶠ z in 𝓝 e.z, (spec p z).eval (e.branch z) = 0 :=
  mem_of_superset (ball_mem_nhds _ e.localData.pos) fun z hz => e.localData.root z hz _

end Curve

/-- A continuous root function is locally one of the local branches. -/
lemma LocalBranches.eventuallyEq_of_root {z₀ : ℂ} (B : LocalBranches p z₀) {z₁ : ℂ}
    (hz₁ : z₁ ∈ ball z₀ B.ε) {g : ℂ → ℂ} (hg : ContinuousAt g z₁) (j : Fin p.natDegree)
    (h0 : g z₁ = B.φ j z₁) (hroot : ∀ᶠ z in 𝓝 z₁, (spec p z).eval (g z) = 0) :
    g =ᶠ[𝓝 z₁] B.φ j := by
  have hne : ∀ᶠ z in 𝓝 z₁, ∀ i, i ≠ j → g z ≠ B.φ i z := by
    refine eventually_all.mpr fun i => ?_
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ h => (h hij).elim
    · have hc : ContinuousAt (fun z => g z - B.φ i z) z₁ :=
        hg.sub ((B.continuousOn i).continuousAt (isOpen_ball.mem_nhds hz₁))
      have hne0 : g z₁ - B.φ i z₁ ≠ 0 := by
        rw [h0]; exact sub_ne_zero.mpr fun h => hij (B.inj _ hz₁ h).symm
      filter_upwards [hc.eventually_ne hne0] with z hz _ using sub_ne_zero.mp hz
  filter_upwards [hne, hroot, isOpen_ball.mem_nhds hz₁] with z hz hr hb
  obtain ⟨i, hi⟩ := B.exists_eq hb hr
  by_cases hij : i = j
  · rw [hi, hij]
  · exact absurd hi (hz i hij)

namespace Curve

/-- The branch through `e` is the only continuous root function through `e`. -/
theorem branch_unique (e : Curve p) {g : ℂ → ℂ} (hg : ContinuousAt g e.z) (h0 : g e.z = e.w)
    (hroot : ∀ᶠ z in 𝓝 e.z, (spec p z).eval (g z) = 0) : g =ᶠ[𝓝 e.z] e.branch :=
  e.localData.eventuallyEq_of_root e.localData.center_mem hg _ (h0.trans e.branch_self.symm) hroot

/-- On a sheet, the branch is the corresponding local branch. -/
lemma branch_eventuallyEq_of_mem_sheet {z₀ : ℂ} (B : LocalBranches p z₀) {j : Fin p.natDegree}
    {e : Curve p} (he : e ∈ B.sheet j) : e.branch =ᶠ[𝓝 e.z] B.φ j :=
  (e.branch_unique ((B.continuousOn j).continuousAt (isOpen_ball.mem_nhds he.1)) he.2.symm
    (mem_of_superset (isOpen_ball.mem_nhds he.1) fun z hz => B.root z hz j)).symm

end Curve

/-- **A path on the curve is an analytic continuation of its initial branch.** -/
theorem isContinuation_branch {Γ : I → Curve p} (hΓ : Continuous Γ) :
    IsContinuation (fun t => (Γ t).z) (fun t => (Γ t).branch) where
  analyticAt t := (Γ t).branch_analyticAt
  locally_eq t := by
    set B := (Γ t).localData
    obtain ⟨j, hj⟩ := B.exists_eq B.center_mem (Γ t).root
    have ht : Γ t ∈ B.sheet j := ⟨B.center_mem, hj⟩
    have h1 : ∀ᶠ s in 𝓝 t, Γ s ∈ B.sheet j := hΓ.continuousAt ((B.isOpen_sheet j).mem_nhds ht)
    have h2 : ∀ᶠ s in 𝓝 t, (Γ t).branch =ᶠ[𝓝 (Γ s).z] B.φ j :=
      (Curve.continuous_z.comp hΓ).continuousAt
        (eventually_eventually_nhds.mpr (Curve.branch_eventuallyEq_of_mem_sheet B ht))
    filter_upwards [h1, h2] with s hs hs'
    exact (Curve.branch_eventuallyEq_of_mem_sheet B hs).trans hs'.symm

/-! ### Continuation along arbitrary paths in the regular locus -/

/-- The lift of a path in the regular locus to the curve, starting at `e`. -/
def liftPath (γ : C(I, Regular p)) (e : Curve p) (h : γ 0 = e.proj) : C(I, Curve p) :=
  (isCoveringMap_proj p).liftPath γ e h

lemma liftPath_proj (γ : C(I, Regular p)) (e : Curve p) (h : γ 0 = e.proj) (t : I) :
    (liftPath γ e h t).proj = γ t :=
  congrFun ((isCoveringMap_proj p).liftPath_lifts γ e h) t

lemma liftPath_z (γ : C(I, Regular p)) (e : Curve p) (h : γ 0 = e.proj) (t : I) :
    (liftPath γ e h t).z = γ t :=
  congrArg Subtype.val (liftPath_proj γ e h t)

@[simp] lemma liftPath_zero (γ : C(I, Regular p)) (e : Curve p) (h : γ 0 = e.proj) :
    liftPath γ e h 0 = e :=
  (isCoveringMap_proj p).liftPath_zero γ e h

/-- **Existence of analytic continuation**: the germ of an algebraic function at a regular point
can be continued along every path in the regular locus, and the continuation consists of
branches of the same algebraic function. -/
theorem exists_continuation (γ : C(I, Regular p)) (e : Curve p) (h : γ 0 = e.proj) :
    ∃ F : I → ℂ → ℂ, IsContinuation (fun t => (γ t : ℂ)) F ∧ F 0 = e.branch ∧
      ∀ t, ∀ᶠ z in 𝓝 (γ t : ℂ), (spec p z).eval (F t z) = 0 := by
  refine ⟨fun t => (liftPath γ e h t).branch, ?_, by simp, fun t => ?_⟩
  · have := isContinuation_branch (liftPath γ e h).continuous
    simpa only [liftPath_z] using this
  · have := (liftPath γ e h t).branch_root
    rwa [liftPath_z] at this

/-- Any continuation of the branch through `e` along `γ` is the branch along the lifted path. -/
theorem IsContinuation.eq_branch_liftPath {γ : C(I, Regular p)} {e : Curve p} (h : γ 0 = e.proj)
    {F : I → ℂ → ℂ} (hF : IsContinuation (fun t => (γ t : ℂ)) F)
    (h0 : F 0 =ᶠ[𝓝 (γ 0 : ℂ)] e.branch) (t : I) :
    F t =ᶠ[𝓝 (γ t : ℂ)] (liftPath γ e h t).branch := by
  have hG : IsContinuation (fun t => (γ t : ℂ)) (fun t => (liftPath γ e h t).branch) := by
    have := isContinuation_branch (liftPath γ e h).continuous
    simpa only [liftPath_z] using this
  exact hF.eventuallyEq (continuous_subtype_val.comp γ.continuous) hG (t₀ := 0)
    (by simpa using h0) t

/-- **The monodromy theorem for algebraic functions.**  Let `γ₀`, `γ₁` be paths in the regular
locus that are homotopic relative to their endpoints, and let `F₀`, `F₁` be analytic
continuations along them of the same algebraic germ.  Then they end with the same germ. -/
theorem continuation_eq_of_homotopicRel {γ₀ γ₁ : C(I, Regular p)}
    (hγ : γ₀.HomotopicRel γ₁ {0, 1}) {e : Curve p} (h₀ : γ₀ 0 = e.proj)
    {F₀ F₁ : I → ℂ → ℂ} (hF₀ : IsContinuation (fun t => (γ₀ t : ℂ)) F₀)
    (hF₁ : IsContinuation (fun t => (γ₁ t : ℂ)) F₁)
    (h0₀ : F₀ 0 =ᶠ[𝓝 e.z] e.branch) (h0₁ : F₁ 0 =ᶠ[𝓝 e.z] e.branch) :
    F₀ 1 =ᶠ[𝓝 (γ₀ 1 : ℂ)] F₁ 1 := by
  have h01 : γ₀ 0 = γ₁ 0 := hγ.some.eq_fst 0 (by simp) |>.symm.trans (hγ.some.eq_snd 0 (by simp))
  have h11 : γ₀ 1 = γ₁ 1 := hγ.some.eq_fst 0 (by simp) |>.symm.trans (hγ.some.eq_snd 0 (by simp))
  have h₁ : γ₁ 0 = e.proj := h01 ▸ h₀
  have hz₀ : (γ₀ 0 : ℂ) = e.z := congrArg Subtype.val h₀
  have hz₁ : (γ₁ 0 : ℂ) = e.z := congrArg Subtype.val h₁
  have e₀ := hF₀.eq_branch_liftPath h₀ (by rw [hz₀]; exact h0₀) 1
  have e₁ := hF₁.eq_branch_liftPath h₁ (by rw [hz₁]; exact h0₁) 1
  have hend : liftPath γ₀ e h₀ 1 = liftPath γ₁ e h₁ 1 :=
    (isCoveringMap_proj p).liftPath_apply_one_eq_of_homotopicRel hγ e h₀ h₁
  rw [← h11] at e₁
  rw [hend] at e₀
  exact e₀.trans e₁.symm

/-! ### The monodromy representation -/

variable (p) in
/-- **The monodromy representation** of the algebraic function defined by `p`: the fundamental
group of the regular locus acts on the fibre of the curve, i.e. on the branches at `x`. -/
def monodromy (x : Regular p) :
    FundamentalGroup (Regular p) x →* Equiv.Perm (Curve.proj (p := p) ⁻¹' {x}) :=
  (isCoveringMap_proj p).monodromyPerm x

/-- The fibre over a regular point is in bijection with `Fin (deg_w p)`: there are exactly
`deg_w p` branches. -/
def fiberEquiv (x : Regular p) : Fin p.natDegree ≃ (Curve.proj (p := p) ⁻¹' {x}) :=
  Equiv.ofBijective
    (fun j => ⟨⟨(x, (localBranches x.2).φ j x), x.2,
      (localBranches x.2).root _ (localBranches x.2).center_mem j⟩, rfl⟩)
    ⟨fun i j h => (localBranches x.2).inj _ (localBranches x.2).center_mem
        (congrArg (fun e : Curve.proj (p := p) ⁻¹' {x} => e.1.w) h),
      fun ⟨e, he⟩ => by
        have hz : e.z = x := congrArg Subtype.val he
        obtain ⟨j, hj⟩ := (localBranches x.2).exists_eq
          (by rw [hz]; exact (localBranches x.2).center_mem) e.root
        exact ⟨j, Subtype.ext (Curve.ext hz.symm (by rw [hj, hz]; rfl))⟩⟩

instance (x : Regular p) : Finite (Curve.proj (p := p) ⁻¹' {x}) :=
  Finite.of_equiv _ (fiberEquiv x)

/-- **Finiteness of the branch set**: an algebraic function of degree `d` has exactly `d`
branches at each regular point. -/
theorem card_fiber (x : Regular p) : Nat.card (Curve.proj (p := p) ⁻¹' {x}) = p.natDegree := by
  rw [← Nat.card_congr (fiberEquiv x), Nat.card_fin]

end SemialgMoments.Monodromy
