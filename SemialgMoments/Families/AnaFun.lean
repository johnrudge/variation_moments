module

public import OAI.NumberTheory.Transcendence.MumfordTate.KZ.GateSystem
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Real-analytic functions on the closed cube

* `AnaL f`: near each point of the closed cube, `f` agrees on the cube with a function analytic
  at that point (used for weights and coordinate changes);
* `AnaG f`: `f` agrees on the cube with a function analytic on an open neighbourhood of the cube
  (used for units, which get differentiated).

Gates are `AnaG`.
-/

@[expose] public section
noncomputable section

open Set Filter Topology
open OAI.NumberTheory.Transcendence Rect
open scoped ContDiff

namespace SemialgMoments.Ana

variable {N M : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Local analyticity on the closed cube. -/
def AnaL (f : BoxSpace N → E) : Prop :=
  ∀ p ∈ tile, ∃ g : BoxSpace N → E, AnalyticAt ℝ g p ∧ ∀ᶠ x in 𝓝[tile] p, f x = g x

/-- Analyticity on a neighbourhood of the closed cube. -/
def AnaG (f : BoxSpace N → E) : Prop :=
  ∃ g : BoxSpace N → E, ∃ O : Set (BoxSpace N), IsOpen O ∧ tile ⊆ O ∧ AnalyticOnNhd ℝ g O ∧
    EqOn f g tile

theorem AnaG.anaL {f : BoxSpace N → E} (h : AnaG f) : AnaL f := by
  obtain ⟨g, O, hO, hsub, hg, he⟩ := h
  exact fun p hp => ⟨g, hg p (hsub hp), eventually_nhdsWithin_of_forall fun x hx => he hx⟩

theorem AnaL.congr {f f' : BoxSpace N → E} (h : AnaL f) (he : EqOn f f' tile) : AnaL f' := by
  intro p hp
  obtain ⟨g, hg, hev⟩ := h p hp
  exact ⟨g, hg, by
    filter_upwards [hev, self_mem_nhdsWithin] with x hx hxt
    rw [← he hxt, hx]⟩

theorem AnaG.congr {f f' : BoxSpace N → E} (h : AnaG f) (he : EqOn f f' tile) : AnaG f' := by
  obtain ⟨g, O, hO, hsub, hg, he'⟩ := h
  exact ⟨g, O, hO, hsub, hg, fun x hx => (he hx).symm.trans (he' hx)⟩

theorem AnaL.continuousWithinAt {f : BoxSpace N → E} (h : AnaL f) {p : BoxSpace N}
    (hp : p ∈ tile) : ContinuousWithinAt f tile p := by
  obtain ⟨g, hg, hev⟩ := h p hp
  have hp' : f p = g p := hev.self_of_nhdsWithin hp
  exact (hg.continuousAt.continuousWithinAt).congr_of_eventuallyEq hev hp'

theorem AnaL.continuousOn {f : BoxSpace N → E} (h : AnaL f) : ContinuousOn f tile :=
  fun p hp => h.continuousWithinAt hp

theorem AnaL.const (c : E) : AnaL (fun _ : BoxSpace N => c) := fun p _ =>
  ⟨fun _ => c, analyticAt_const, Eventually.of_forall fun _ => rfl⟩

theorem AnaG.const (c : E) : AnaG (fun _ : BoxSpace N => c) :=
  ⟨fun _ => c, univ, isOpen_univ, subset_univ _, fun _ _ => analyticAt_const, fun _ _ => rfl⟩

theorem AnaG.coord (i : Fin N) : AnaG (fun x : BoxSpace N => x i) :=
  ⟨fun x => x i, univ, isOpen_univ, subset_univ _,
    fun _ _ => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => ℝ) i).analyticAt _,
    fun _ _ => rfl⟩

theorem AnaL.coord (i : Fin N) : AnaL (fun x : BoxSpace N => x i) := (AnaG.coord i).anaL

theorem AnaL.add {f g : BoxSpace N → E} (hf : AnaL f) (hg : AnaL g) :
    AnaL (fun x => f x + g x) := by
  intro p hp
  obtain ⟨f', hf', ef⟩ := hf p hp
  obtain ⟨g', hg', eg⟩ := hg p hp
  exact ⟨fun x => f' x + g' x, hf'.add hg', by
    filter_upwards [ef, eg] with x h1 h2; rw [h1, h2]⟩

theorem AnaG.add {f g : BoxSpace N → E} (hf : AnaG f) (hg : AnaG g) :
    AnaG (fun x => f x + g x) := by
  obtain ⟨f', O, hO, hs, hf', ef⟩ := hf
  obtain ⟨g', O', hO', hs', hg', eg⟩ := hg
  exact ⟨fun x => f' x + g' x, O ∩ O', hO.inter hO', subset_inter hs hs',
    fun x hx => (hf' x hx.1).add (hg' x hx.2), fun x hx => by simp only [ef hx, eg hx]⟩

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

theorem AnaL.mul {f g : BoxSpace N → A} (hf : AnaL f) (hg : AnaL g) :
    AnaL (fun x => f x * g x) := by
  intro p hp
  obtain ⟨f', hf', ef⟩ := hf p hp
  obtain ⟨g', hg', eg⟩ := hg p hp
  exact ⟨fun x => f' x * g' x, hf'.mul hg', by
    filter_upwards [ef, eg] with x h1 h2; rw [h1, h2]⟩

theorem AnaG.mul {f g : BoxSpace N → A} (hf : AnaG f) (hg : AnaG g) :
    AnaG (fun x => f x * g x) := by
  obtain ⟨f', O, hO, hs, hf', ef⟩ := hf
  obtain ⟨g', O', hO', hs', hg', eg⟩ := hg
  exact ⟨fun x => f' x * g' x, O ∩ O', hO.inter hO', subset_inter hs hs',
    fun x hx => (hf' x hx.1).mul (hg' x hx.2), fun x hx => by simp only [ef hx, eg hx]⟩

theorem AnaL.prod {ι : Type*} (s : Finset ι) {f : ι → BoxSpace N → ℝ}
    (hf : ∀ i ∈ s, AnaL (f i)) : AnaL (fun x => ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using AnaL.const (N := N) (1 : ℝ)
  | @insert i s hi ih =>
    simp only [Finset.forall_mem_insert] at hf
    simpa only [Finset.prod_insert hi] using hf.1.mul (ih hf.2)

theorem AnaL.sum {ι : Type*} (s : Finset ι) {f : ι → BoxSpace N → E}
    (hf : ∀ i ∈ s, AnaL (f i)) : AnaL (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using AnaL.const (N := N) (0 : E)
  | @insert i s hi ih =>
    simp only [Finset.forall_mem_insert] at hf
    simpa only [Finset.sum_insert hi] using hf.1.add (ih hf.2)

/-- Composition with a continuous linear map. -/
theorem AnaL.clm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : BoxSpace N → E}
    (hf : AnaL f) (L : E →L[ℝ] F) : AnaL (fun x => L (f x)) := by
  intro p hp
  obtain ⟨g, hg, e⟩ := hf p hp
  exact ⟨fun x => L (g x), (L.analyticAt _).comp hg, by filter_upwards [e] with x h; rw [h]⟩

theorem AnaL.ofReal {f : BoxSpace N → ℝ} (hf : AnaL f) : AnaL (fun x => (f x : ℂ)) :=
  hf.clm Complex.ofRealCLM

/-- **Composition.** -/
theorem AnaL.comp {f : BoxSpace M → E} (hf : AnaL f) {v : BoxSpace N → BoxSpace M}
    (hv : ∀ i, AnaL (fun x => v x i)) (ht : MapsTo v tile tile) : AnaL (f ∘ v) := by
  intro p hp
  choose g hg eg using fun i => hv i p hp
  obtain ⟨F, hF, eF⟩ := hf (v p) (ht hp)
  have hG : AnalyticAt ℝ (fun x i => g i x) p := AnalyticAt.pi hg
  have eG : ∀ᶠ x in 𝓝[tile] p, v x = fun i => g i x := by
    have := eventually_all.2 eg
    filter_upwards [this] with x hx
    funext i; exact hx i
  have hvp : v p = fun i => g i p := eG.self_of_nhdsWithin hp
  have hcont : ContinuousWithinAt v tile p :=
    continuousWithinAt_pi.2 fun i => (hv i).continuousWithinAt hp
  have htend : Tendsto v (𝓝[tile] p) (𝓝[tile] (v p)) := hcont.tendsto_nhdsWithin ht
  refine ⟨F ∘ fun x i => g i x, ?_, ?_⟩
  · rw [hvp] at hF
    exact hF.comp hG
  · filter_upwards [htend.eventually eF, eG] with x h1 h2
    simp only [Function.comp_apply]
    rw [h1, h2]

/-- Composition for `AnaG`. -/
theorem AnaG.comp {f : BoxSpace M → E} (hf : AnaG f) {v : BoxSpace N → BoxSpace M}
    (hv : ∀ i, AnaG (fun x => v x i)) (ht : MapsTo v tile tile) : AnaG (f ∘ v) := by
  obtain ⟨F, O, hO, hs, hF, eF⟩ := hf
  choose g O' hO' hs' hg eg using hv
  set G : BoxSpace N → BoxSpace M := fun x i => g i x
  have hGa : AnalyticOnNhd ℝ G (⋂ i, O' i) := fun x hx =>
    AnalyticAt.pi fun i => hg i x (mem_iInter.1 hx i)
  have hGv : EqOn v G tile := fun x hx => funext fun i => eg i hx
  refine ⟨F ∘ G, (⋂ i, O' i) ∩ G ⁻¹' O, ?_, ?_, ?_, ?_⟩
  · exact hGa.continuousOn.isOpen_inter_preimage (isOpen_iInter_of_finite hO') hO
  · intro x hx
    exact ⟨mem_iInter.2 fun i => hs' i hx, by
      show G x ∈ O; rw [← hGv hx]; exact hs (ht hx)⟩
  · intro x hx
    exact hF (G x) hx.2 |>.comp (hGa x hx.1)
  · intro x hx
    simp only [Function.comp_apply]
    rw [← hGv hx]
    exact eF (ht hx)

theorem AnaG.inv {f : BoxSpace N → ℝ} (hf : AnaG f) (hpos : ∀ x ∈ tile, 0 < f x) :
    AnaG (fun x => (f x)⁻¹) := by
  obtain ⟨g, O, hO, hs, hg, e⟩ := hf
  refine ⟨fun x => (g x)⁻¹, O ∩ {x | g x ≠ 0}, ?_, ?_, ?_, ?_⟩
  · exact hg.continuousOn.isOpen_inter_preimage hO isOpen_ne
  · intro x hx; exact ⟨hs hx, by rw [Set.mem_ofPred_eq, ← e hx]; exact (hpos x hx).ne'⟩
  · intro x hx; exact (hg x hx.1).inv hx.2
  · intro x hx; simp only [e hx]

theorem AnaG.rpow {f : BoxSpace N → ℝ} (hf : AnaG f) (hpos : ∀ x ∈ tile, 0 < f x) (a : ℝ) :
    AnaG (fun x => f x ^ a) := by
  obtain ⟨g, O, hO, hs, hg, e⟩ := hf
  refine ⟨fun x => g x ^ a, O ∩ {x | 0 < g x}, ?_, ?_, ?_, ?_⟩
  · exact hg.continuousOn.isOpen_inter_preimage hO (isOpen_lt continuous_const continuous_id)
  · intro x hx; exact ⟨hs hx, by rw [Set.mem_ofPred_eq, ← e hx]; exact hpos x hx⟩
  · intro x hx
    have h1 : AnalyticAt ℝ (fun y : ℝ => y ^ a) (g x) :=
      (Real.contDiffAt_rpow_const_of_ne (n := ω) hx.2.ne').analyticAt
    exact h1.comp (hg x hx.1)
  · intro x hx; simp only [e hx]

/-- **Gates are analytic on a neighbourhood of the closed cube.** -/
theorem _root_.OAI.NumberTheory.Transcendence.Rect.Gate.anaG {f : BoxSpace N → ℝ} (hf : Gate f) :
    AnaG f := by
  obtain ⟨S, i, rfl⟩ := hf.system
  obtain ⟨g, he, t, ht, hst, hg, _⟩ := PolyImplicit.exists_extend compact_tile S.cont S.sol
  have han : AnalyticOnNhd ℝ g t :=
    ht.analyticOn_iff_analyticOnNhd.1 ((contDiffOn_omega_iff_analyticOn ht.uniqueDiffOn).1 hg)
  refine ⟨fun x => g x i, t, ht, hst, fun x hx =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin S.m => ℝ) i).analyticAt _ |>.comp
      (han x hx), fun x hx => ?_⟩
  simp only [he hx]

end SemialgMoments.Ana
