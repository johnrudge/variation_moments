module

public import SemialgMoments.New.ArithVarTwoLift
public import SemialgMoments.New.ArithVarTwoPer

/-!
# Lifting lemmas for families of paths on algebraic curves (complex parameter)

* `isLocalHomeomorph_EsmC`: for `P ∈ ℚ̄[r][x][w]` and complex `r`, the projection
  `(r, x, w) ↦ (r, x)` of `{P = 0, ∂P/∂w ≠ 0}` is a local homeomorphism (implicit function
  theorem).
* `exists_continuous_lift_param`: lifting a continuous family (over an arbitrary parameter space)
  of paths in the regular loci of the curves `P(z, ·, ·) = 0` from a continuous family of initial
  points gives a jointly continuous lift.
* `path_eq_of_proj_eq`: two continuous paths on a fixed curve over the regular locus with the same
  projection and the same initial point agree.
-/

@[expose] public section
noncomputable section

open Filter Topology Set Problem26
open OAI.NumberTheory.Transcendence

namespace SemialgMoments.ArithVar.Leray

open SemialgMoments.Monodromy SemialgMoments.ArithVar.Two Polynomial unitInterval

/-! ## The implicit function theorem with complex parameter -/

/-- Local structure of `P = 0` at a point where `∂P/∂w ≠ 0` (complex parameter `r`). -/
theorem exists_local_graphC (P : KZ.Qbar[X][X][X]) (u : (ℂ × ℂ) × ℂ)
    (h0 : Two.evC P u = 0) (hd : Two.evC (derivative P) u ≠ 0) :
    ∃ N : Set ((ℂ × ℂ) × ℂ), IsOpen N ∧ u ∈ N ∧ ∃ M : Set (ℂ × ℂ), IsOpen M ∧
      ∃ g : ℂ × ℂ → ℂ, ContinuousOn g M ∧
        (∀ e ∈ N, Two.evC P e = 0 → e.1 ∈ M ∧ g e.1 = e.2) ∧
        ∀ y ∈ M, (y, g y) ∈ N →
          Two.evC P (y, g y) = 0 ∧ Two.evC (derivative P) (y, g y) ≠ 0 := by
  obtain ⟨y₀, w₀⟩ := u
  set u : (ℂ × ℂ) × ℂ := (y₀, w₀) with hu
  have ha : AnalyticAt ℂ (Two.evC P) u := analyticAt_evC P u
  have hder : HasDerivAt (fun t => Two.evC P (u.1, t))
      ((spec (spec3C P u.1.1) u.1.2).derivative.eval u.2) u.2 :=
    (spec (spec3C P u.1.1) u.1.2).hasDerivAt u.2
  have hd' : (spec (spec3C P u.1.1) u.1.2).derivative.eval u.2 ≠ 0 := by
    rw [derivative_spec_spec3C]; exact hd
  have hi : (fderiv ℂ (Two.evC P) u ∘L .inr ℂ (ℂ × ℂ) ℂ).IsInvertible := by
    have hr : HasFDerivAt (fun t : ℂ => (u.1, t)) (ContinuousLinearMap.inr ℂ (ℂ × ℂ) ℂ) u.2 :=
      hasFDerivAt_prodMk_right u.1 u.2
    have hcomp : HasFDerivAt (fun t => Two.evC P (u.1, t))
        (fderiv ℂ (Two.evC P) u ∘L ContinuousLinearMap.inr ℂ (ℂ × ℂ) ℂ) u.2 :=
      ha.differentiableAt.hasFDerivAt.comp u.2 hr
    rw [hcomp.unique hder.hasFDerivAt]
    exact ⟨ContinuousLinearEquiv.unitsEquivAut _ (Units.mk0 _ hd'), rfl⟩
  have hc : ContDiffAt ℂ 1 (Two.evC P) u := ha.contDiffAt
  have pn : (1 : WithTop ℕ∞) ≠ 0 := by simp
  set ψ := hc.implicitFunction pn hi
  have hψ : ∀ᶠ z in 𝓝 u.1, ContinuousAt ψ z :=
    ((hc.contDiffAt_implicitFunction pn hi).eventually (by simp)).mono
      fun _ h => h.continuousAt
  have hiff := hc.eventually_apply_eq_iff_implicitFunction pn hi
  have hdc : ∀ᶠ v in 𝓝 u, Two.evC (derivative P) v ≠ 0 :=
    (analyticAt_evC (derivative P) u).continuousAt.eventually_ne hd
  obtain ⟨M', hM'1, hM'o, hM'u⟩ := eventually_nhds_iff.mp hψ
  obtain ⟨N', hN'1, hN'o, hN'u⟩ := eventually_nhds_iff.mp (hiff.and hdc)
  refine ⟨N' ∩ Prod.fst ⁻¹' M', hN'o.inter (hM'o.preimage continuous_fst), ⟨hN'u, hM'u⟩,
    M', hM'o, ψ, fun y hy => (hM'1 _ hy).continuousWithinAt, ?_, ?_⟩
  · rintro e ⟨heN, heM⟩ he0
    exact ⟨heM, ((hN'1 _ heN).1).mp (by rw [h0]; exact he0)⟩
  · rintro y hyM ⟨hyN, -⟩
    have h1 := hN'1 _ hyN
    refine ⟨?_, h1.2⟩
    have : Two.evC P (y, ψ y) = Two.evC P u := h1.1.mpr rfl
    rw [h0] at this; exact this

/-- The part of the surface `P(r, x, w) = 0` (complex `r`) where `∂P/∂w ≠ 0`. -/
def EsmC (P : KZ.Qbar[X][X][X]) : Set ((ℂ × ℂ) × ℂ) :=
  {e | Two.evC P e = 0 ∧ Two.evC (derivative P) e ≠ 0}

/-- The projection `(r, x, w) ↦ (r, x)` of the smooth part is a local homeomorphism. -/
theorem isLocalHomeomorph_EsmC (P : KZ.Qbar[X][X][X]) :
    IsLocalHomeomorph (fun e : EsmC P => e.val.1) := by
  refine isLocalHomeomorph_of_graph fun e he => ?_
  obtain ⟨N, hN, heN, M, hM, g, hg, h1, h2⟩ := exists_local_graphC P e he.1 he.2
  exact ⟨N, hN, heN, M, hM, g, hg, fun e' he' heN' => h1 e' heN' he'.1,
    fun y hy hyN => h2 y hy hyN⟩

lemma evC_derivative_ne_zero {P : KZ.Qbar[X][X][X]} {r x w : ℂ}
    (hx : x ∈ Monodromy.Regular (spec3C P r)) (hw : Two.evC P ((r, x), w) = 0) :
    Two.evC (derivative P) ((r, x), w) ≠ 0 := by
  have e : Two.evC (derivative P) ((r, x), w) = (spec (spec3C P r) x).derivative.eval w := by
    rw [derivative_spec_spec3C]; rfl
  rw [e]
  exact hx.2.eval₂_derivative_ne_zero (RingHom.id ℂ) (x := w) hw

/-! ## Jointly continuous lifts over an arbitrary parameter space -/

/-- **Joint continuity of the lift** over an arbitrary parameter space `T`. -/
theorem exists_continuous_lift_param {T : Type*} [TopologicalSpace T] (P : KZ.Qbar[X][X][X])
    (z : T → ℂ) (hz : Continuous z) (x : T → I → ℂ)
    (hx : Continuous (fun q : T × I => x q.1 q.2))
    (hreg : ∀ p τ, x p τ ∈ Monodromy.Regular (spec3C P (z p)))
    (w₀ : T → ℂ) (hw₀ : Continuous w₀) (hw₀r : ∀ p, Two.evC P ((z p, x p 0), w₀ p) = 0) :
    ∃ θ : T → I → ℂ, Continuous (fun q : T × I => θ q.1 q.2) ∧
      (∀ p τ, Two.evC P ((z p, x p τ), θ p τ) = 0) ∧ ∀ p, θ p 0 = w₀ p := by
  have hxτ : ∀ p, Continuous (x p) := fun p => hx.comp (Continuous.prodMk_right p)
  let γ : ∀ p : T, C(I, Regular (spec3C P (z p))) := fun p =>
    ⟨fun τ => ⟨x p τ, hreg p τ⟩, (hxτ p).subtype_mk _⟩
  let e : ∀ p : T, Curve (spec3C P (z p)) := fun p =>
    ⟨(x p 0, w₀ p), hreg p 0, hw₀r p⟩
  have h0 : ∀ p, γ p 0 = (e p).proj := fun p => rfl
  let L := fun p => liftPath (γ p) (e p) (h0 p)
  let θ : T → I → ℂ := fun p τ => (L p τ).w
  have hzL : ∀ p τ, (L p τ).z = x p τ := fun p τ => liftPath_z (γ p) (e p) (h0 p) τ
  have hroot : ∀ p τ, Two.evC P ((z p, x p τ), θ p τ) = 0 := by
    intro p τ
    have := (L p τ).root
    rw [hzL p τ] at this
    exact this
  have hθ0 : ∀ p, θ p 0 = w₀ p := fun p => by
    simp only [θ, L, liftPath_zero]; rfl
  let gg : I × T → EsmC P := fun q =>
    ⟨((z q.2, x q.2 q.1), θ q.2 q.1), hroot q.2 q.1,
      evC_derivative_ne_zero (hreg _ _) (hroot q.2 q.1)⟩
  let f : C(I × T, ℂ × ℂ) :=
    ⟨fun q => (z q.2, x q.2 q.1), (hz.comp continuous_snd).prodMk
      (hx.comp (continuous_snd.prodMk continuous_fst))⟩
  have cont0 : Continuous (fun p => gg (0, p)) := by
    refine continuous_induced_rng.mpr ?_
    have hx0 : Continuous (fun p => x p 0) := hx.comp (Continuous.prodMk_left 0)
    refine ((hz.prodMk hx0).prodMk hw₀).congr fun p => ?_
    simp only [Function.comp_apply, gg, hθ0]
  have contA : ∀ p, Continuous (fun τ => gg (τ, p)) := by
    intro p
    refine continuous_induced_rng.mpr ?_
    have h1 : Continuous (fun τ : I => θ p τ) :=
      Curve.continuous_w.comp (L p).continuous
    exact ((continuous_const (y := z p)).prodMk (hxτ p)).prodMk h1
  have hsep : IsSeparatedMap (fun e : EsmC P => e.val.1) := T2Space.isSeparatedMap _
  have hg : Continuous gg :=
    IsLocalHomeomorph.continuous_lift (isLocalHomeomorph_EsmC P) hsep f (g := gg) rfl
      cont0 contA
  refine ⟨θ, ?_, hroot, hθ0⟩
  exact (continuous_snd.comp (continuous_subtype_val (p := (· ∈ EsmC P)))).comp
    (hg.comp continuous_swap)

/-! ## Uniqueness of lifts on a fixed curve -/

/-- Two continuous paths on the curve `p = 0` (over the regular locus) with the same projection
to the `x`-line and the same initial point agree. -/
theorem path_eq_of_proj_eq {p : ℂ[X][X]} {γ₁ γ₂ : I → ℂ × ℂ} (h₁ : Continuous γ₁)
    (h₂ : Continuous γ₂) (hon₁ : ∀ t, OnCurve p (γ₁ t)) (hon₂ : ∀ t, OnCurve p (γ₂ t))
    (hx : ∀ t, (γ₁ t).1 = (γ₂ t).1) (h0 : γ₁ 0 = γ₂ 0) : γ₁ = γ₂ := by
  let η : C(I, Regular p) :=
    ⟨fun t => ⟨(γ₁ t).1, (hon₁ t).1⟩, (continuous_fst.comp h₁).subtype_mk _⟩
  let e : Curve p := ⟨γ₁ 0, hon₁ 0⟩
  have hη0 : η 0 = e.proj := rfl
  have hl : ∀ (γ : I → ℂ × ℂ), Continuous γ → (hon : ∀ t, OnCurve p (γ t)) →
      (∀ t, (γ₁ t).1 = (γ t).1) → γ 0 = γ₁ 0 →
      (fun t => (⟨γ t, hon t⟩ : Curve p)) = (isCoveringMap_proj p).liftPath η e hη0 := by
    intro γ hγ hon hγx hγ0
    exact ((isCoveringMap_proj p).eq_liftPath_iff hη0).2 ⟨hγ.subtype_mk _,
      funext fun t => Subtype.ext (hγx t).symm, Subtype.ext hγ0⟩
  have e1 := hl γ₁ h₁ hon₁ (fun _ => rfl) rfl
  have e2 := hl γ₂ h₂ hon₂ hx h0.symm
  funext t
  have := congrArg Subtype.val (congrFun (e1.trans e2.symm) t)
  exact this

end SemialgMoments.ArithVar.Leray
