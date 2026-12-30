module

public import SemialgMoments.New.ArithVarTwoDefs
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.MeasureTheory.Integral.DivergenceTheorem

/-!
# Periods along paths on a plane curve: existence, well-definedness, homotopy invariance, FTC

For the curve `p(x, w) = 0` and the form `R(x, w) dx` (`ArithVarTwoDefs.lean`):

* `exists_prim_continuation`: (general) if the germs `f t` form an analytic continuation along a
  path `γ`, then primitives of them can be continued along `γ`, from any initial primitive germ;
* `exists_isPrimAlong`, `exists_isPrimAlong_of_germ`: along a continuous path on the curve on
  which `R` is holomorphic, primitives of `R(x, w(x)) dx` can be continued;
* `per_eq`: the period `per p R γ` is computed by *any* continuation of primitives;
* `per_eq_of_homotopy`: the period depends only on the homotopy class (with fixed end points of
  the projection) of the path, through a homotopy of the projections in a set `G` of regular
  points over which `R` is holomorphic on the curve;
* `per_eq_integral`: for a piecewise differentiable path, the period is the line integral.
-/

@[expose] public section
noncomputable section

open Filter Topology Set Polynomial unitInterval Metric

namespace SemialgMoments.ArithVar.Two

open SemialgMoments.Monodromy

/-- `q = (x, w)` is a point of the curve `p = 0` over a regular point `x`. -/
def OnCurve (p : ℂ[X][X]) (q : ℂ × ℂ) : Prop :=
  q.1 ∈ Monodromy.Regular p ∧ (Monodromy.spec p q.1).eval q.2 = 0

/-! ### 1. Generalities on primitives of germs -/

/-- Two functions with the same derivative near `z` and the same value at `z` agree near `z`. -/
theorem eventuallyEq_of_hasDerivAt {F G g : ℂ → ℂ} {z : ℂ}
    (hF : ∀ᶠ x in 𝓝 z, HasDerivAt F (g x) x) (hG : ∀ᶠ x in 𝓝 z, HasDerivAt G (g x) x)
    (h : F z = G z) : F =ᶠ[𝓝 z] G := by
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff_ball.1 (hF.and hG)
  have := IsOpen.eqOn_of_deriv_eq (𝕜 := ℂ) isOpen_ball (convex_ball z ε).isPreconnected
    (fun x hx => (hb x hx).1.differentiableAt.differentiableWithinAt)
    (fun x hx => (hb x hx).2.differentiableAt.differentiableWithinAt)
    (fun x hx => by simp only [(hb x hx).1.deriv, (hb x hx).2.deriv]) (mem_ball_self hε) h
  exact this.eventuallyEq_of_mem (ball_mem_nhds z hε)

/-- A local primitive is holomorphic. -/
theorem analyticAt_of_hasDerivAt {F g : ℂ → ℂ} {z : ℂ}
    (hF : ∀ᶠ x in 𝓝 z, HasDerivAt F (g x) x) : AnalyticAt ℂ F z :=
  Complex.analyticAt_iff_eventually_differentiableAt.2 (hF.mono fun _ h => h.differentiableAt)

/-- A holomorphic germ has a local primitive. -/
theorem exists_primitive {g : ℂ → ℂ} {z : ℂ} (hg : AnalyticAt ℂ g z) :
    ∃ P : ℂ → ℂ, ∀ᶠ x in 𝓝 z, HasDerivAt P (g x) x := by
  obtain ⟨r, hr, ha⟩ := hg.exists_ball_analyticOnNhd
  obtain ⟨P, hP⟩ := ha.differentiableOn.isExactOn_ball
  exact ⟨P, mem_of_superset (ball_mem_nhds z hr) fun x hx => hP x hx⟩

/-- Along a continuation the values `F t (γ t)` depend continuously on `t`. -/
theorem continuous_diag_of_isContinuation {γ : I → ℂ} {F : I → ℂ → ℂ} (hγ : Continuous γ)
    (hF : IsContinuation γ F) : Continuous fun t => F t (γ t) := by
  refine continuous_iff_continuousAt.2 fun t => ?_
  have h1 : ContinuousAt (fun s => F t (γ s)) t :=
    ContinuousAt.comp (f := γ) (hF.analyticAt t).continuousAt hγ.continuousAt
  refine h1.congr ?_
  filter_upwards [hF.locally_eq t] with s hs
  exact hs.self_of_nhds.symm

/-! ### 2. Continuation of primitives along a path -/

/-- Primitives of the germs `f t` continued along the part `[0, τ]` of the path `γ`, starting
from `Φ₀`. -/
def PartPrim (γ : I → ℂ) (f : I → ℂ → ℂ) (Φ₀ : ℂ → ℂ) (τ : I) : Prop :=
  ∃ Φ : I → ℂ → ℂ, Φ 0 = Φ₀ ∧ (∀ t ≤ τ, ∀ᶠ x in 𝓝 (γ t), HasDerivAt (Φ t) (f t x) x) ∧
    ∀ t ≤ τ, ∀ᶠ s in 𝓝 t, s ≤ τ → Φ s =ᶠ[𝓝 (γ s)] Φ t

theorem PartPrim.step {γ : I → ℂ} (hγ : Continuous γ) {f : I → ℂ → ℂ} {Φ₀ : ℂ → ℂ}
    {z₀ : ℂ} {r : ℝ} {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (ball z₀ r))
    {τ₁ τ₂ : I} (hmem : ∀ t, τ₁ ≤ t → t ≤ τ₂ → γ t ∈ ball z₀ r ∧ f t =ᶠ[𝓝 (γ t)] g)
    (h : PartPrim γ f Φ₀ τ₁) (h12 : τ₁ ≤ τ₂) : PartPrim γ f Φ₀ τ₂ := by
  obtain ⟨Φ, h0, hder, hcont⟩ := h
  obtain ⟨P, hP⟩ := hg.isExactOn_ball
  set c := Φ τ₁ (γ τ₁) - P (γ τ₁) with hc
  have hPd : ∀ t, τ₁ ≤ t → t ≤ τ₂ →
      ∀ᶠ x in 𝓝 (γ t), HasDerivAt (fun z => P z + c) (f t x) x := by
    intro t ht1 ht2
    obtain ⟨hb, hf⟩ := hmem t ht1 ht2
    filter_upwards [isOpen_ball.mem_nhds hb, hf] with x hx hfx
    rw [hfx]; exact (hP x hx).add_const c
  have hjoin : (fun z => P z + c) =ᶠ[𝓝 (γ τ₁)] Φ τ₁ :=
    eventuallyEq_of_hasDerivAt (hPd τ₁ le_rfl h12) (hder τ₁ le_rfl) (by simp [hc])
  refine ⟨fun t => if t ≤ τ₁ then Φ t else fun z => P z + c, ?_, ?_, ?_⟩
  · change (if (0 : I) ≤ τ₁ then Φ 0 else _) = Φ₀
    simp only [nonneg', ite_true, h0]
  · intro t ht
    by_cases h1 : t ≤ τ₁
    · simp only [h1, ite_true]; exact hder t h1
    · simp only [h1, ite_false]
      exact hPd t (le_of_not_ge h1) ht
  · intro t ht
    rcases lt_trichotomy t τ₁ with h1 | h1 | h1
    · filter_upwards [hcont t h1.le, eventually_lt_nhds h1] with s hs hs1 _
      simp only [hs1.le, h1.le, ite_true]
      exact hs hs1.le
    · subst h1
      have hev : ∀ᶠ s in 𝓝 t, (fun z => P z + c) =ᶠ[𝓝 (γ s)] Φ t :=
        hγ.continuousAt (eventually_eventually_nhds.2 hjoin)
      filter_upwards [hcont t le_rfl, hev] with s hs hs' _
      by_cases h2 : s ≤ t
      · simp only [h2, le_refl, ite_true]; exact hs h2
      · simp only [h2, le_refl, ite_true, ite_false]; exact hs'
    · filter_upwards [eventually_gt_nhds h1] with s hs1 _
      simp only [not_le.2 hs1, not_le.2 h1, ite_false]
      exact EventuallyEq.rfl

/-- **Continuation of primitives.**  If `f` is an analytic continuation along `γ`, then every
local primitive `Φ₀` of `f 0` at `γ 0` continues along `γ` through local primitives of `f t`. -/
theorem exists_prim_continuation {γ : I → ℂ} (hγ : Continuous γ) {f : I → ℂ → ℂ}
    (hf : IsContinuation γ f) {Φ₀ : ℂ → ℂ} (hΦ₀ : ∀ᶠ x in 𝓝 (γ 0), HasDerivAt Φ₀ (f 0 x) x) :
    ∃ Φ : I → ℂ → ℂ, IsContinuation γ Φ ∧ Φ 0 = Φ₀ ∧
      ∀ t, ∀ᶠ x in 𝓝 (γ t), HasDerivAt (Φ t) (f t x) x := by
  choose r hr hfa using fun t => (hf.analyticAt t).exists_ball_analyticOnNhd
  let U : I → Set I := fun t => {s | γ s ∈ ball (γ t) (r t) ∧ f s =ᶠ[𝓝 (γ s)] f t}
  have hU : ∀ t, U t ∈ 𝓝 t := fun t =>
    Filter.Eventually.and (hγ.continuousAt.eventually (ball_mem_nhds _ (hr t)))
      (hf.locally_eq t)
  obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric (s := (univ : Set I))
    (c := fun t : I => interior (U t)) isCompact_univ (fun t => isOpen_interior)
    (fun t _ => mem_iUnion.2 ⟨t, mem_interior_iff_mem_nhds.2 (hU t)⟩)
  have key : ∀ k : ℕ, ∀ τ : I, (τ : ℝ) ≤ k * (δ / 2) → PartPrim γ f Φ₀ τ := by
    intro k
    induction k with
    | zero =>
      intro τ hτ
      have hτ0 : τ = 0 :=
        le_antisymm (by exact_mod_cast (by simpa using hτ : (τ : ℝ) ≤ 0)) nonneg'
      subst hτ0
      refine ⟨fun _ => Φ₀, rfl, fun t ht => ?_, fun t _ => Eventually.of_forall fun _ _ =>
        EventuallyEq.rfl⟩
      have : t = 0 := le_antisymm ht nonneg'
      subst this; exact hΦ₀
    | succ k ih =>
      intro τ hτ
      have hτ1 : max ((τ : ℝ) - δ / 2) 0 ∈ I :=
        ⟨le_max_right _ _, max_le (by linarith [τ.2.2]) zero_le_one⟩
      set τ₁ : I := ⟨max ((τ : ℝ) - δ / 2) 0, hτ1⟩ with hτ₁
      have h1 : (τ₁ : ℝ) ≤ k * (δ / 2) := by
        refine max_le ?_ (by positivity)
        push_cast at hτ; linarith
      have h12 : τ₁ ≤ τ := by
        change (τ₁ : ℝ) ≤ τ
        exact max_le (by linarith) τ.2.1
      obtain ⟨i, hi⟩ := hleb τ (mem_univ _)
      have hball : ∀ t, τ₁ ≤ t → t ≤ τ → t ∈ ball τ δ := by
        intro t ht1 ht2
        rw [mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt]
        have a1 : (τ₁ : ℝ) ≤ t := ht1
        have a2 : (t : ℝ) ≤ τ := ht2
        have a3 : (τ : ℝ) - δ / 2 ≤ τ₁ := le_max_left _ _
        constructor <;> linarith
      exact PartPrim.step hγ (hfa i).differentiableOn
        (fun t ht1 ht2 => interior_subset (s := U i) (hi (hball t ht1 ht2))) (ih τ₁ h1) h12
  obtain ⟨k, hk⟩ := exists_nat_ge (2 / δ)
  have h1 : ((1 : I) : ℝ) ≤ k * (δ / 2) := by
    have : 2 / δ * (δ / 2) = 1 := by field_simp
    calc ((1 : I) : ℝ) = 2 / δ * (δ / 2) := by rw [this]; rfl
      _ ≤ k * (δ / 2) := by gcongr
  obtain ⟨Φ, h0, hder, hcont⟩ := key k 1 h1
  exact ⟨Φ, ⟨fun t => analyticAt_of_hasDerivAt (hder t le_one'),
    fun t => (hcont t le_one').mono fun s h => h le_one'⟩, h0, fun t => hder t le_one'⟩

/-! ### 3. The integrand along a path on the curve -/

theorem brAt_eq {p : ℂ[X][X]} {q : ℂ × ℂ} (hq : OnCurve p q) :
    brAt p q = Curve.branch (p := p) ⟨q, hq⟩ :=
  dite_eq_left_of_eq_true (eq_true hq)

theorem brAt_self {p : ℂ[X][X]} {q : ℂ × ℂ} (hq : OnCurve p q) : brAt p q q.1 = q.2 := by
  rw [brAt_eq hq]; exact Curve.branch_self _

/-- Along a continuous path on the curve on which `R` is holomorphic, the germs of
`x ↦ R(x, w(x))` form an analytic continuation along the projection. -/
theorem isContinuation_integrand {p : ℂ[X][X]} {R : ℂ → ℂ → ℂ} {γ : I → ℂ × ℂ}
    (hγ : Continuous γ) (hon : ∀ t, OnCurve p (γ t))
    (hR : ∀ t, AnalyticAt ℂ (fun q : ℂ × ℂ => R q.1 q.2) (γ t)) :
    IsContinuation (fun t => (γ t).1) (fun t x => R x (brAt p (γ t) x)) := by
  let Γ : I → Curve p := fun t => ⟨γ t, hon t⟩
  have hΓ : Continuous Γ := hγ.subtype_mk _
  have hb := isContinuation_branch hΓ
  have e : ∀ t, brAt p (γ t) = (Γ t).branch := fun t => brAt_eq (hon t)
  refine ⟨fun t => ?_, fun t => ?_⟩
  · rw [e t]
    have h1 : AnalyticAt ℂ (fun x => (x, (Γ t).branch x)) (γ t).1 :=
      analyticAt_id.prod (hb.analyticAt t)
    have hpt : ((γ t).1, (Γ t).branch (γ t).1) = γ t := Prod.ext rfl (Γ t).branch_self
    have h2 : AnalyticAt ℂ (fun q : ℂ × ℂ => R q.1 q.2) ((γ t).1, (Γ t).branch (γ t).1) := by
      rw [hpt]; exact hR t
    exact AnalyticAt.comp (f := fun x => (x, (Γ t).branch x)) h2 h1
  · filter_upwards [hb.locally_eq t] with s hs
    have hs' : (Γ s).branch =ᶠ[𝓝 (γ s).1] (Γ t).branch := hs
    filter_upwards [hs'] with x hx
    simp only [e, hx]

/-- **Existence of a continuation of primitives** along a path on the curve, from a prescribed
initial primitive germ. -/
theorem exists_isPrimAlong_of_germ {p : ℂ[X][X]} {R : ℂ → ℂ → ℂ} {γ : I → ℂ × ℂ}
    (hγ : Continuous γ) (hon : ∀ t, OnCurve p (γ t))
    (hR : ∀ t, AnalyticAt ℂ (fun q : ℂ × ℂ => R q.1 q.2) (γ t)) {Φ₀ : ℂ → ℂ}
    (hΦ₀ : ∀ᶠ x in 𝓝 (γ 0).1, HasDerivAt Φ₀ (R x (brAt p (γ 0) x)) x) :
    ∃ Φ, IsPrimAlong p R γ Φ ∧ Φ 0 = Φ₀ := by
  obtain ⟨Φ, hΦ, h0, hd⟩ :=
    exists_prim_continuation (continuous_fst.comp hγ) (isContinuation_integrand hγ hon hR) hΦ₀
  exact ⟨Φ, ⟨hΦ, hd⟩, h0⟩

/-- **Existence of a continuation of primitives** along a path on the curve. -/
theorem exists_isPrimAlong {p : ℂ[X][X]} {R : ℂ → ℂ → ℂ} {γ : I → ℂ × ℂ}
    (hγ : Continuous γ) (hon : ∀ t, OnCurve p (γ t))
    (hR : ∀ t, AnalyticAt ℂ (fun q : ℂ × ℂ => R q.1 q.2) (γ t)) : ∃ Φ, IsPrimAlong p R γ Φ := by
  obtain ⟨P, hP⟩ := exists_primitive ((isContinuation_integrand hγ hon hR).analyticAt 0)
  obtain ⟨Φ, h, -⟩ := exists_isPrimAlong_of_germ hγ hon hR hP
  exact ⟨Φ, h⟩

/-! ### 4. The period is computed by any continuation of primitives -/

/-- Two continuations of primitives along the same path have the same increment. -/
theorem IsPrimAlong.increment_eq {p : ℂ[X][X]} {R : ℂ → ℂ → ℂ} {γ : I → ℂ × ℂ}
    (hγ : Continuous γ) {Φ Ψ : I → ℂ → ℂ} (hΦ : IsPrimAlong p R γ Φ)
    (hΨ : IsPrimAlong p R γ Ψ) :
    Ψ 1 (γ 1).1 - Ψ 0 (γ 0).1 = Φ 1 (γ 1).1 - Φ 0 (γ 0).1 := by
  set D : I → ℂ := fun t => Ψ t (γ t).1 - Φ t (γ t).1 with hD
  have hloc : ∀ t, ∀ᶠ s in 𝓝 t, D s = D t := by
    intro t
    have hE : Ψ t =ᶠ[𝓝 (γ t).1] fun x => Φ t x + D t :=
      eventuallyEq_of_hasDerivAt (hΨ.2 t) ((hΦ.2 t).mono fun x h => h.add_const _)
        (by simp [hD])
    have hE' : ∀ᶠ s in 𝓝 t, Ψ t (γ s).1 = Φ t (γ s).1 + D t :=
      (continuous_fst.comp hγ).continuousAt.eventually hE
    filter_upwards [hE', hΨ.1.locally_eq t, hΦ.1.locally_eq t] with s h1 h2 h3
    simp only [hD]
    rw [h2.self_of_nhds, h3.self_of_nhds, h1]; ring
  have hlc : IsLocallyConstant D := (IsLocallyConstant.iff_eventually_eq D).2 hloc
  have h10 : D 1 = D 0 := hlc.apply_eq_of_isPreconnected isPreconnected_univ trivial trivial
  simp only [hD] at h10
  linear_combination h10

/-- `per` is computed by any continuation of primitives (without the curve hypothesis). -/
theorem per_eq' {p : ℂ[X][X]} {R : ℂ → ℂ → ℂ} {γ : I → ℂ × ℂ} {Φ : I → ℂ → ℂ}
    (hγ : Continuous γ) (hΦ : IsPrimAlong p R γ Φ) :
    per p R γ = Φ 1 (γ 1).1 - Φ 0 (γ 0).1 := by
  have h : ∃ Φ, IsPrimAlong p R γ Φ := ⟨Φ, hΦ⟩
  rw [per, dite_eq_left_of_eq_true (eq_true h)]
  exact hΦ.increment_eq hγ h.choose_spec

/-- **The period is computed by any continuation of primitives.** -/
theorem per_eq {p : ℂ[X][X]} {R : ℂ → ℂ → ℂ} {γ : I → ℂ × ℂ} {Φ : I → ℂ → ℂ}
    (hγ : Continuous γ) (_hon : ∀ t, OnCurve p (γ t)) (hΦ : IsPrimAlong p R γ Φ) :
    per p R γ = Φ 1 (γ 1).1 - Φ 0 (γ 0).1 :=
  per_eq' hγ hΦ

/-! ### 5. Homotopy invariance -/

/-- **Homotopy invariance of periods.** -/
theorem per_eq_of_homotopy {p : ℂ[X][X]} {R : ℂ → ℂ → ℂ} {γ₀ γ₁ : I → ℂ × ℂ}
    (h₀ : Continuous γ₀) (h₁ : Continuous γ₁)
    (hon₀ : ∀ t, OnCurve p (γ₀ t)) (hon₁ : ∀ t, OnCurve p (γ₁ t)) (h01 : γ₀ 0 = γ₁ 0)
    (G : Set ℂ)
    (hG : ∀ x ∈ G, x ∈ Monodromy.Regular p ∧ ∀ w, (Monodromy.spec p x).eval w = 0 →
      AnalyticAt ℂ (fun q : ℂ × ℂ => R q.1 q.2) (x, w))
    (H : I × I → ℂ) (hH : Continuous H) (hH0 : ∀ t, H (0, t) = (γ₀ t).1)
    (hH1 : ∀ t, H (1, t) = (γ₁ t).1) (hHs0 : ∀ s, H (s, 0) = (γ₀ 0).1)
    (hHs1 : ∀ s, H (s, 1) = (γ₀ 1).1) (hHG : ∀ q, H q ∈ G) : per p R γ₀ = per p R γ₁ := by
  have hreg : ∀ q, H q ∈ Regular p := fun q => (hG _ (hHG q)).1
  let η : I → C(I, Regular p) := fun s =>
    ⟨fun t => ⟨H (s, t), hreg _⟩, (hH.comp (Continuous.prodMk_right s)).subtype_mk _⟩
  let e : Curve p := ⟨γ₀ 0, hon₀ 0⟩
  have hη0 : ∀ s, η s 0 = e.proj := fun s => Subtype.ext (hHs0 s)
  let L : I → C(I, Curve p) := fun s => liftPath (η s) e (hη0 s)
  let Γ : I → I → ℂ × ℂ := fun s t => (L s t).1
  have hΓc : ∀ s, Continuous (Γ s) := fun s => continuous_subtype_val.comp (L s).continuous
  have hΓon : ∀ s t, OnCurve p (Γ s t) := fun s t => (L s t).2
  have hΓ1 : ∀ s t, (Γ s t).1 = H (s, t) := fun s t => liftPath_z (η s) e (hη0 s) t
  have hΓ0 : ∀ s, Γ s 0 = γ₀ 0 := fun s => by
    change ((liftPath (η s) e (hη0 s)) 0).1 = γ₀ 0
    rw [liftPath_zero]
  have hΓR : ∀ s t, AnalyticAt ℂ (fun q : ℂ × ℂ => R q.1 q.2) (Γ s t) := fun s t => by
    have hpt : Γ s t = (H (s, t), (Γ s t).2) := Prod.ext (hΓ1 s t) rfl
    rw [hpt]
    exact (hG _ (hHG _)).2 _ (by rw [← hΓ1 s t]; exact (hΓon s t).2)
  -- a common initial primitive germ
  obtain ⟨P, hP⟩ := exists_primitive ((isContinuation_integrand (hΓc 0) (hΓon 0)
    (hΓR 0)).analyticAt 0)
  choose Φ hΦ hΦ0 using fun s => exists_isPrimAlong_of_germ (hΓc s) (hΓon s) (hΓR s)
    (Φ₀ := P) (by rw [hΓ0 s]; rw [hΓ0 0] at hP; exact hP)
  have hF : ∀ s, IsContinuation (fun t => H (s, t)) (Φ s) := fun s => by
    have := (hΦ s).1
    have e' : (fun t => (Γ s t).1) = fun t => H (s, t) := funext (hΓ1 s)
    rwa [e'] at this
  have hmono := monodromy_theorem hH hF (fun s => (hHs0 s).trans (hHs0 0).symm)
    (fun s => (hHs1 s).trans (hHs1 0).symm) (fun s => by rw [hΦ0 s, hΦ0 0]) 1
  have hper : ∀ s, per p R (Γ s) = Φ s 1 (H (0, 1)) - P (γ₀ 0).1 := fun s => by
    rw [per_eq' (hΓc s) (hΦ s), hΦ0 s, hΓ1, hΓ0, (hHs1 s).trans (hHs1 0).symm]
  -- the lifts at `s = 0, 1` are `γ₀`, `γ₁`
  have hlift : ∀ s (γ : I → ℂ × ℂ), Continuous γ → (hon : ∀ t, OnCurve p (γ t)) →
      (∀ t, H (s, t) = (γ t).1) → γ 0 = γ₀ 0 → Γ s = γ := by
    intro s γ hγ hon hHγ hγ0
    let Γ' : I → Curve p := fun t => ⟨γ t, hon t⟩
    have : Γ' = (isCoveringMap_proj p).liftPath (η s) e (hη0 s) :=
      ((isCoveringMap_proj p).eq_liftPath_iff (hη0 s)).2 ⟨hγ.subtype_mk _,
        funext fun t => Subtype.ext (hHγ t).symm, Subtype.ext hγ0⟩
    funext t
    exact (congrArg Subtype.val (congrFun this t)).symm
  have e0 : Γ 0 = γ₀ := hlift 0 γ₀ h₀ hon₀ hH0 rfl
  have e1 : Γ 1 = γ₁ := hlift 1 γ₁ h₁ hon₁ hH1 h01.symm
  rw [← e0, ← e1, hper, hper, hmono.self_of_nhds]

/-! ### 6. Periods as line integrals -/

/-- **Fundamental theorem of calculus**: along a path which is differentiable off a finite set,
the period is the line integral of `R dx`. -/
theorem per_eq_integral {p : ℂ[X][X]} {R : ℂ → ℂ → ℂ} (xe we : ℝ → ℂ) (γ : I → ℂ × ℂ)
    (hγe : ∀ t : I, γ t = (xe t, we t))
    (hγ : Continuous γ) (hon : ∀ t, OnCurve p (γ t))
    (hR : ∀ t, AnalyticAt ℂ (fun q : ℂ × ℂ => R q.1 q.2) (γ t))
    (F : Finset ℝ) (hd : ∀ τ ∈ Set.Ioo (0 : ℝ) 1, τ ∉ F → HasDerivAt xe (deriv xe τ) τ)
    (hi : IntervalIntegrable (fun τ => R (xe τ) (we τ) * deriv xe τ) MeasureTheory.volume 0 1) :
    per p R γ = ∫ τ in (0 : ℝ)..1, R (xe τ) (we τ) * deriv xe τ := by
  obtain ⟨Φ, hΦ⟩ := exists_isPrimAlong hγ hon hR
  rw [per_eq' hγ hΦ]
  set pr : ℝ → I := Set.projIcc 0 1 zero_le_one with hpr
  set g : ℝ → ℂ := fun τ => Φ (pr τ) (xe τ) with hgdef
  have hx : ∀ t : I, xe t = (γ t).1 := fun t => by rw [hγe]
  have hg : ∀ t : I, g t = Φ t (γ t).1 := fun t => by
    simp only [hgdef, hpr, Set.projIcc_val, hx]
  have hdiag := continuous_diag_of_isContinuation (continuous_fst.comp hγ) hΦ.1
  have hc : ContinuousOn g (Icc 0 1) := by
    refine (hdiag.comp (continuous_projIcc (a := (0 : ℝ)) (b := 1) (h := zero_le_one))).continuousOn.congr fun τ hτ => ?_
    simp only [hgdef, Function.comp_apply, hpr, Set.projIcc_of_mem _ hτ]
    rw [hx ⟨τ, hτ⟩]
  have hder : ∀ τ ∈ Ioo (0 : ℝ) 1 \ (F : Set ℝ),
      HasDerivAt g (R (xe τ) (we τ) * deriv xe τ) τ := by
    rintro τ ⟨hτ, hτF⟩
    set s₀ : I := ⟨τ, Ioo_subset_Icc_self hτ⟩ with hs₀
    have hprs₀ : pr τ = s₀ := Set.projIcc_of_mem _ _
    have hloc : g =ᶠ[𝓝 τ] fun τ' => Φ s₀ (xe τ') := by
      have h1 : ∀ᶠ τ' in 𝓝 τ, τ' ∈ Icc (0 : ℝ) 1 := Icc_mem_nhds hτ.1 hτ.2
      have h2 : ∀ᶠ τ' in 𝓝 τ, Φ (pr τ') =ᶠ[𝓝 (γ (pr τ')).1] Φ (pr τ) :=
        (continuous_projIcc.tendsto τ).eventually (hΦ.1.locally_eq (pr τ))
      filter_upwards [h1, h2] with τ' hτ' h
      have hxe : xe τ' = (γ (pr τ')).1 := by
        rw [hpr, Set.projIcc_of_mem _ hτ', ← hx]
      simp only [hgdef]
      rw [hxe, ← hprs₀]
      exact h.self_of_nhds
    have hγs₀ : γ s₀ = (xe τ, we τ) := hγe s₀
    have hD := (hΦ.2 s₀).self_of_nhds
    rw [brAt_self (hon s₀), hγs₀] at hD
    exact (hD.comp τ (hd τ hτ hτF)).congr_of_eventuallyEq hloc
  rw [MeasureTheory.integral_eq_of_hasDerivAt_off_countable_of_le g _ zero_le_one
    F.countable_toSet hc hder hi]
  have g1 : g 1 = Φ 1 (γ 1).1 := hg 1
  have g0 : g 0 = Φ 0 (γ 0).1 := hg 0
  rw [g1, g0]

end SemialgMoments.ArithVar.Two
