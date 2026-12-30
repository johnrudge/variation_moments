module

public import SemialgMoments.Families.ThmDPath
public import SemialgMoments.ThmE.Analytic.Operator
public import SemialgMoments.New.ArithVarDefs
public import OAI.NumberTheory.Transcendence.Shared.TaylorSeries

/-!
# Continuing germs down the positive ray

The base point `τ > 0` is real and the ray `(0, τ]` avoids the punctures. For `t₁ ∈ (0, τ]`,
`raySeg τ t₁` is the segment from `τ` to `t₁`.

* `RayRep t₁ w Φ`: the continuation of `w` along the segment ends at the germ of `Φ`; it is
  compatible with sums, products, polynomials and derivatives.
* `exists_ray`: an element of the Nilsson ring has, near `0`, a ray representative holomorphic on
  a slit disc (from the Nilsson condition at `0`).
* `varOf_ray`: for `g` in the monodromy group, the difference of the ray representatives of
  `g • G` and of `G` is a difference of two branches of the moment series (`VarOf`).
* `iteratedDeriv_ofReal`: real and complex derivatives agree on the ray.
-/

@[expose] public section
noncomputable section

open Filter Topology Set Metric Complex unitInterval

namespace SemialgMoments.ThmE.Analytic

open SemialgMoments.Monodromy SemialgMoments.ArithVar

/-! ### Real and complex derivatives -/

theorem iteratedDeriv_ofReal {U : Set ℂ} (hU : IsOpen U) (i : ℕ) :
    ∀ {f : ℂ → ℂ}, AnalyticOnNhd ℂ f U → ∀ {t : ℝ}, (t : ℂ) ∈ U →
      iteratedDeriv i (fun s : ℝ => f s) t = iteratedDeriv i f t := by
  induction i with
  | zero => intro f _ t _; simp
  | succ i ih =>
    intro f hf t ht
    have hd : (_root_.deriv fun s : ℝ => f s) =ᶠ[𝓝 t] fun s : ℝ => _root_.deriv f s := by
      have hopen : IsOpen {s : ℝ | (s : ℂ) ∈ U} := hU.preimage continuous_ofReal
      filter_upwards [hopen.mem_nhds ht] with s hs
      exact ((hf _ hs).differentiableAt.hasDerivAt.comp_ofReal).deriv
    rw [iteratedDeriv_succ', iteratedDeriv_succ', hd.iteratedDeriv_eq]
    exact ih hf.deriv ht

/-! ### The segment -/

/-- The segment from `τ` to `t₁`. -/
def raySeg (τ t₁ : ℝ) : Path (τ : ℂ) (t₁ : ℂ) where
  toFun s := (τ : ℂ) + ((s : ℝ) : ℂ) * ((t₁ : ℂ) - τ)
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp

theorem raySeg_apply (τ t₁ : ℝ) (s : I) :
    raySeg τ t₁ s = (((τ : ℝ) + (s : ℝ) * (t₁ - τ) : ℝ) : ℂ) := by
  simp [raySeg]

theorem raySeg_mem {τ t₁ : ℝ} (h1 : 0 < t₁) (h2 : t₁ ≤ τ) (s : I) :
    ∃ r : ℝ, t₁ ≤ r ∧ r ≤ τ ∧ raySeg τ t₁ s = (r : ℂ) :=
  ⟨_, by nlinarith [s.2.1, s.2.2], by nlinarith [s.2.1, s.2.2], raySeg_apply τ t₁ s⟩

variable {S : Set ℂ} (hS : S.Finite) {τ : ℝ}

/-- The ray `(0, τ]` avoids the punctures. -/
def RayFree (S : Set ℂ) (τ : ℝ) : Prop := ∀ r : ℝ, 0 < r → r ≤ τ → (r : ℂ) ∉ S

theorem raySeg_avoid (hray : RayFree S τ) {t₁ : ℝ} (h1 : 0 < t₁) (h2 : t₁ ≤ τ) (s : I) :
    raySeg τ t₁ s ∉ S := by
  obtain ⟨r, hr1, hr2, hr⟩ := raySeg_mem h1 h2 s
  rw [hr]; exact hray r (by linarith) hr2

/-! ### Ray representatives -/

/-- The continuation of `w` along the segment ends at the germ of `Φ`. -/
def RayRep (t₁ : ℝ) (w : O S (τ : ℂ)) (Φ : ℂ → ℂ) : Prop :=
  ∀ F : I → ℂ → ℂ, IsContinuation (raySeg τ t₁) F → F 0 =ᶠ[𝓝 (τ : ℂ)] rep w →
    F 1 =ᶠ[𝓝 (t₁ : ℂ)] Φ

section Rep

variable (hray : RayFree S τ) {t₁ : ℝ} (h1 : 0 < t₁) (h2 : t₁ ≤ τ)
include hray h1 h2

theorem exists_segCont (w : O S (τ : ℂ)) :
    ∃ F : I → ℂ → ℂ, IsContinuation (raySeg τ t₁) F ∧ F 0 =ᶠ[𝓝 (τ : ℂ)] rep w :=
  (rep_cont w).2 _ (raySeg τ t₁) (raySeg_avoid hray h1 h2)

theorem RayRep.add {w w' : O S (τ : ℂ)} {Φ Φ' : ℂ → ℂ} (h : RayRep t₁ w Φ)
    (h' : RayRep t₁ w' Φ') : RayRep t₁ (w + w') (Φ + Φ') := by
  intro F hF hF0
  obtain ⟨F₁, hF₁, hF₁0⟩ := exists_segCont hray h1 h2 w
  obtain ⟨F₂, hF₂, hF₂0⟩ := exists_segCont hray h1 h2 w'
  have hsum := hF₁.add hF₂
  have e := hF.eventuallyEq (raySeg τ t₁).continuous hsum (t₀ := 0)
    (by rw [(raySeg τ t₁).source]; exact hF0.trans ((rep_add w w').trans (hF₁0.symm.add hF₂0.symm)))
    1
  rw [(raySeg τ t₁).target] at e
  exact e.trans ((h F₁ hF₁ hF₁0).add (h' F₂ hF₂ hF₂0))

theorem RayRep.mul {w w' : O S (τ : ℂ)} {Φ Φ' : ℂ → ℂ} (h : RayRep t₁ w Φ)
    (h' : RayRep t₁ w' Φ') : RayRep t₁ (w * w') (Φ * Φ') := by
  intro F hF hF0
  obtain ⟨F₁, hF₁, hF₁0⟩ := exists_segCont hray h1 h2 w
  obtain ⟨F₂, hF₂, hF₂0⟩ := exists_segCont hray h1 h2 w'
  have hprod := hF₁.mul hF₂
  have e := hF.eventuallyEq (raySeg τ t₁).continuous hprod (t₀ := 0)
    (by rw [(raySeg τ t₁).source]; exact hF0.trans ((rep_mul w w').trans (hF₁0.symm.mul hF₂0.symm)))
    1
  rw [(raySeg τ t₁).target] at e
  exact e.trans ((h F₁ hF₁ hF₁0).mul (h' F₂ hF₂ hF₂0))

theorem RayRep.neg {w : O S (τ : ℂ)} {Φ : ℂ → ℂ} (h : RayRep t₁ w Φ) :
    RayRep t₁ (-w) (-Φ) := by
  intro F hF hF0
  obtain ⟨F₁, hF₁, hF₁0⟩ := exists_segCont hray h1 h2 w
  have e := hF.eventuallyEq (raySeg τ t₁).continuous hF₁.neg (t₀ := 0)
    (by rw [(raySeg τ t₁).source]; exact hF0.trans ((rep_neg w).trans hF₁0.symm.neg)) 1
  rw [(raySeg τ t₁).target] at e
  exact e.trans (h F₁ hF₁ hF₁0).neg

theorem RayRep.deriv {w : O S (τ : ℂ)} {Φ : ℂ → ℂ} (h : RayRep t₁ w Φ) :
    RayRep t₁ (derivO w) (_root_.deriv Φ) := by
  intro F hF hF0
  obtain ⟨F₁, hF₁, hF₁0⟩ := exists_segCont hray h1 h2 w
  have e := hF.eventuallyEq (raySeg τ t₁).continuous hF₁.deriv (t₀ := 0)
    (by rw [(raySeg τ t₁).source]; exact hF0.trans ((rep_derivO w).trans hF₁0.symm.deriv)) 1
  rw [(raySeg τ t₁).target] at e
  exact e.trans (h F₁ hF₁ hF₁0).deriv

/-- A function holomorphic along the segment is its own ray representative. -/
theorem rayRep_of_analytic {w : O S (τ : ℂ)} {f : ℂ → ℂ}
    (hf : ∀ r : ℝ, t₁ ≤ r → r ≤ τ → AnalyticAt ℂ f r) (hw : rep w =ᶠ[𝓝 (τ : ℂ)] f) :
    RayRep t₁ w f := by
  intro F hF hF0
  have hc : IsContinuation (raySeg τ t₁) (fun _ => f) :=
    ⟨fun s => by obtain ⟨r, hr1, hr2, hr⟩ := raySeg_mem h1 h2 s; rw [hr]; exact hf r hr1 hr2,
      fun _ => Eventually.of_forall fun _ => EventuallyEq.rfl⟩
  have e := hF.eventuallyEq (raySeg τ t₁).continuous hc (t₀ := 0)
    (by rw [(raySeg τ t₁).source]; exact hF0.trans hw) 1
  rwa [(raySeg τ t₁).target] at e

theorem rayRep_polyO (p : Polynomial ℂ) :
    RayRep t₁ (polyO (S := S) (t₀ := (τ : ℂ)) p) (fun z => p.eval z) :=
  rayRep_of_analytic hray h1 h2 (fun r _ _ => p.differentiable.analyticAt _) (rep_mk _)

theorem RayRep.unique {w : O S (τ : ℂ)} {Φ Φ' : ℂ → ℂ} (h : RayRep t₁ w Φ)
    (h' : RayRep t₁ w Φ') : Φ =ᶠ[𝓝 (t₁ : ℂ)] Φ' := by
  obtain ⟨F, hF, hF0⟩ := exists_segCont hray h1 h2 w
  exact (h F hF hF0).symm.trans (h' F hF hF0)

end Rep

/-! ### The ray representative from the Nilsson condition at `0` -/

/-- The slit disc. -/
def slitDisc (R : ℝ) : Set ℂ := slitPlane ∩ ball 0 R

theorem isOpen_slitDisc (R : ℝ) : IsOpen (slitDisc R) := isOpen_slitPlane.inter isOpen_ball

theorem ofReal_mem_slitDisc {R r : ℝ} (hr : 0 < r) (hrR : r < R) : (r : ℂ) ∈ slitDisc R :=
  ⟨ofReal_mem_slitPlane.2 hr, by rw [mem_ball_zero_iff, norm_real, Real.norm_of_nonneg hr.le]; exact hrR⟩

/-- **Ray representatives of Nilsson germs.** -/
theorem exists_ray (hray : RayFree S τ) (h0S : (0 : ℂ) ∈ S) (w : NR (τ : ℂ) hS) :
    ∃ c : ℝ, ∀ t₁ : ℝ, 0 < t₁ → t₁ ≤ τ → t₁ < Real.exp c →
      ∃ Φ : ℂ → ℂ, AnalyticOnNhd ℂ Φ (slitDisc (Real.exp c)) ∧ RayRep t₁ (w : O S (τ : ℂ)) Φ := by
  obtain ⟨c, -, hN⟩ := w.2.1 0 h0S
  refine ⟨c, fun t₁ h1 h2 h3 => ?_⟩
  have hlog : Real.log t₁ < c := (Real.log_lt_iff_lt_exp h1).2 h3
  have hw₀ : ((Real.log t₁ : ℝ) : ℂ).re < c := by simpa using hlog
  have hend : chartAt 0 ((Real.log t₁ : ℝ) : ℂ) = (t₁ : ℂ) := by
    simp [chartAt, ← ofReal_exp, Real.exp_log h1]
  let δ : Path (τ : ℂ) (chartAt 0 ((Real.log t₁ : ℝ) : ℂ)) := (raySeg τ t₁).cast rfl hend
  have hδ : ∀ s, δ s ∉ S := fun s => raySeg_avoid hray h1 h2 s
  obtain ⟨F₀, hF₀, hF₀0⟩ := exists_segCont hray h1 h2 (w : O S (τ : ℂ))
  obtain ⟨u, -, hua, hue⟩ := hN _ hw₀ δ hδ F₀ hF₀ hF₀0
  refine ⟨fun z => u (log z), fun z hz => ?_, fun F hF hF0 => ?_⟩
  · have hz1 : z ∈ slitPlane := hz.1
    have hz2 : ‖z‖ < Real.exp c := mem_ball_zero_iff.1 hz.2
    have hz0 : z ≠ 0 := slitPlane_ne_zero hz1
    have hre : (log z).re < c := by
      rw [log_re]
      exact (Real.log_lt_iff_lt_exp (norm_pos_iff.2 hz0)).2 hz2
    exact (hua _ hre).comp (analyticAt_clog hz1)
  · have e0 := hF.eventuallyEq (raySeg τ t₁).continuous hF₀ (t₀ := 0)
      (by rw [(raySeg τ t₁).source]; exact hF0.trans hF₀0.symm) 1
    rw [(raySeg τ t₁).target] at e0
    refine e0.trans ?_
    have hmem : (t₁ : ℂ) ∈ slitPlane := ofReal_mem_slitPlane.2 h1
    have htend : Tendsto log (𝓝 (t₁ : ℂ)) (𝓝 ((Real.log t₁ : ℝ) : ℂ)) := by
      have := (continuousAt_clog hmem).tendsto
      rwa [← ofReal_log h1.le] at this
    filter_upwards [htend.eventually hue, isOpen_slitPlane.mem_nhds hmem] with z hz hzs
    simp only [Function.comp_apply, chartAt, zero_add, exp_log (slitPlane_ne_zero hzs)] at hz
    exact hz

/-! ### Branch differences -/

/-- The sum of a power series is holomorphic on its disc. -/
theorem analyticOnNhd_of_hasSum {M : ℕ → ℂ} {Gf : ℂ → ℂ} {ρ : ℝ}
    (hG : ∀ t : ℂ, ‖t‖ < ρ → HasSum (fun m => M m * t ^ m) (Gf t)) :
    AnalyticOnNhd ℂ Gf (ball 0 ρ) :=
  OAI.NumberTheory.Transcendence.analyticOnNhd_ball_of_hasSum (a := M) fun z hz => by
    simpa using hG z (mem_ball_zero_iff.1 hz)

/-- **Loop differences are branch differences.** -/
theorem varOf_ray (hray : RayFree S τ) (hτ0 : 0 < τ) {M : ℕ → ℂ} {Gf : ℂ → ℂ} {ρ : ℝ}
    (hG : ∀ t : ℂ, ‖t‖ < ρ → HasSum (fun m => M m * t ^ m) (Gf t)) (hτρ : τ < ρ)
    (x : NR (τ : ℂ) hS) (hx : rep (x : O S (τ : ℂ)) =ᶠ[𝓝 (τ : ℂ)] Gf)
    {g : Γ S (τ : ℂ)} {ℓ : Loop S (τ : ℂ)} (hℓ : Realises hS g ℓ) (y : NR (τ : ℂ) hS)
    (hy : g • algebraMap (NR (τ : ℂ) hS) (FN (t₀ := (τ : ℂ)) hS) x =
      algebraMap (NR (τ : ℂ) hS) (FN (t₀ := (τ : ℂ)) hS) y)
    {t₁ : ℝ} (h1 : 0 < t₁) (h2 : t₁ ≤ τ) {Φ : ℂ → ℂ} {R : ℝ} (hR : t₁ < R)
    (hΦ : AnalyticOnNhd ℂ Φ (slitDisc R)) (hΦy : RayRep t₁ (y : O S (τ : ℂ)) Φ) :
    VarOf M (fun t : ℝ => Φ t - Gf t) := by
  obtain ⟨y', hy', hcont⟩ := hℓ x
  have hyy : y' = y := IsFractionRing.injective _ _ (hy'.symm.trans hy)
  subst hyy
  have hGan := analyticOnNhd_of_hasSum hG
  have hτmem : (τ : ℂ) ∈ ball (0 : ℂ) ρ := by
    rw [mem_ball_zero_iff, norm_real, Real.norm_of_nonneg hτ0.le]; exact hτρ
  -- continuation along the loop
  obtain ⟨F₁, hF₁, hF₁0⟩ := (rep_cont (x : O S (τ : ℂ))).2 _ ℓ.1 ℓ.2
  have hend : rep (y' : O S (τ : ℂ)) =ᶠ[𝓝 (τ : ℂ)] F₁ 1 := hcont F₁ hF₁ hF₁0
  have hc1 : Cont S (τ : ℂ) (F₁ 1) := cont_end ℓ (rep_cont _) hF₁ hF₁0
  obtain ⟨F₂, hF₂, hF₂0⟩ := hc1.2 _ (raySeg τ t₁) (raySeg_avoid hray h1 h2)
  have hT := hF₁.trans' hF₂ hF₂0.symm
  have hF₂1 : F₂ 1 =ᶠ[𝓝 (t₁ : ℂ)] Φ := hΦy F₂ hF₂ (hF₂0.trans hend.symm)
  -- the constant continuation of `G` along the segment
  have hGseg : IsContinuation (raySeg τ t₁) (fun _ => Gf) :=
    ⟨fun s => by
      obtain ⟨r, hr1, hr2, hr⟩ := raySeg_mem h1 h2 s
      rw [hr]
      exact hGan _ (by rw [mem_ball_zero_iff, norm_real, Real.norm_of_nonneg (by linarith)]; linarith),
      fun _ => Eventually.of_forall fun _ => EventuallyEq.rfl⟩
  refine ⟨Gf, ρ, τ, t₁, ℓ.1.trans (raySeg τ t₁), raySeg τ t₁, transFam F₁ F₂, fun _ => Gf, Φ, Gf, hG,
    ?_, h1, (ℓ.1.trans (raySeg τ t₁)).continuous, (raySeg τ t₁).continuous, by simp, by simp, by simp,
    by simp, hT, hGseg, ?_, EventuallyEq.rfl, ?_, ?_, EventuallyEq.rfl, ?_⟩
  · rw [norm_real, Real.norm_of_nonneg hτ0.le]; exact hτρ
  · rw [transFam_zero]; exact hF₁0.trans hx
  · intro r hr hr1
    refine ⟨hΦ _ (ofReal_mem_slitDisc hr (by linarith)), hGan _ ?_⟩
    rw [mem_ball_zero_iff, norm_real, Real.norm_of_nonneg hr.le]; linarith
  · rw [transFam_one]; exact hF₂1.symm
  · exact Eventually.of_forall fun _ => rfl

end SemialgMoments.ThmE.Analytic
