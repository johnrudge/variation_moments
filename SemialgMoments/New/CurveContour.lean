module

public import SemialgMoments.New.CurveContourAlg
public import SemialgMoments.New.CurveContourCross
public import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Analytic continuation of a Cauchy integral along an analytic arc (milestone B2)

Data (`ArcData φ ρ a b p`): real `a ≤ b`; `φ`, `ρ` holomorphic at every point of `[a, b]` (so on
some thin complex neighbourhood, which never has to be named); and a polynomial `p(s, w)` such
that `p(φ(y), ρ(y)/φ'(y)) = 0` for `y` near every non-critical point of `[a, b]` – i.e. the
density `h = (ρ/φ') ∘ φ⁻¹` of the pushed-forward form `φ_*(ρ dx) = h(s) ds` is a branch of the
algebraic function `p(s, w) = 0`.

`cau φ ρ a b s = ∫ x in a..b, ρ(x) / (s - φ(x))` is the Cauchy transform of the arc.

The exceptional set `excSet φ a b p` consists of the two end values `φ(a)`, `φ(b)`, the critical
values `φ(x)`, `φ'(x) = 0`, `x ∈ [a, b]`, and the non-regular points of `p`.

* `cau_adm`: at every non-exceptional point, `cau` is, off the arc, a holomorphic germ plus
  `2πi` times an integer combination of branches of `p` (`Adm (AlgZ p (2πi)) …`).
* `cau_continuation`: **the continuation theorem.**  `cau` continues analytically along *every*
  path avoiding the exceptional set (the path may cross and re-cross the arc, run along it, and the
  arc may intersect itself).  If the endpoints are off the arc, the terminal germ is
  `cau + 2πi Σ_j n_j ψ_j` with `n_j ∈ ℤ` and `ψ_j` branches of `p` at the endpoint
  (`cau_continuation_branches`: in terms of `localBranches`).
* `momGen_continuation`: the same for the generating function
  `momGen φ ρ a b t = ∫ x in a..b, ρ(x) / (1 - t φ(x)) = Σ_m t^m ∫ φ^m ρ`, in the variable
  `t = 1/s`.
* `excSet_finite`, `volume_arc`: the exceptional set is finite, the arc is a null set.

No contour is deformed globally: `cau` is single valued off the arc, the jump across the arc is
`2πi h` (`crossing`, a local statement, where the contour is pushed inside a small disc), and the
jumps are algebraic, hence continue along every path in the regular locus of `p`.  The
bookkeeping is `exists_continuation` of `New/CurveContourGlue.lean`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology Metric intervalIntegral unitInterval Polynomial

namespace SemialgMoments.OneVar

open Monodromy

/-- `2πi`. -/
def twoPiI : ℂ := 2 * Real.pi * Complex.I

/-- The arc `φ([a, b])`. -/
def arc (φ : ℂ → ℂ) (a b : ℝ) : Set ℂ := (fun x : ℝ => φ (x : ℂ)) '' Icc a b

/-- The Cauchy transform `∫_a^b ρ(x) dx / (s - φ(x))` of the arc. -/
def cau (φ ρ : ℂ → ℂ) (a b : ℝ) : ℂ → ℂ := pathK φ ρ (fun x : ℝ => (x : ℂ)) a b

/-- Analytic arc data: `φ`, `ρ` holomorphic along `[a, b]` and `ρ/φ'` algebraic over `φ` via
`p`. -/
structure ArcData (φ ρ : ℂ → ℂ) (a b : ℝ) (p : ℂ[X][X]) : Prop where
  le : a ≤ b
  analytic_φ : ∀ x ∈ Icc a b, AnalyticAt ℂ φ (x : ℂ)
  analytic_ρ : ∀ x ∈ Icc a b, AnalyticAt ℂ ρ (x : ℂ)
  alg : ∀ x ∈ Icc a b, deriv φ (x : ℂ) ≠ 0 →
    ∀ᶠ y in 𝓝 (x : ℂ), (spec p (φ y)).eval (ρ y / deriv φ y) = 0

/-- The exceptional set: end values, critical values, and non-regular points of `p`. -/
def excSet (φ : ℂ → ℂ) (a b : ℝ) (p : ℂ[X][X]) : Set ℂ :=
  {φ (a : ℂ), φ (b : ℂ)} ∪ (fun x : ℝ => φ (x : ℂ)) '' {x | x ∈ Icc a b ∧ deriv φ (x : ℂ) = 0}
    ∪ (Regular p)ᶜ

theorem excSet_finite {φ : ℂ → ℂ} {a b : ℝ} {p : ℂ[X][X]} (hreg : (Regular p)ᶜ.Finite)
    (hcrit : {x : ℝ | x ∈ Icc a b ∧ deriv φ (x : ℂ) = 0}.Finite) : (excSet φ a b p).Finite :=
  (((Set.finite_singleton _).insert _).union (hcrit.image _)).union hreg

theorem GermSystem.mono {Ω Ω' : Set ℂ} {A : ℂ → (ℂ → ℂ) → Prop} (h : GermSystem Ω A)
    (hsub : Ω' ⊆ Ω) : GermSystem Ω' A :=
  ⟨h.congr, h.zero, h.add, h.neg, fun s hs => h.loc s (hsub hs)⟩

variable {φ ρ : ℂ → ℂ} {a b : ℝ} {p : ℂ[X][X]}

namespace ArcData

variable (H : ArcData φ ρ a b p)
include H

theorem continuousOn_φ {c d : ℝ} (hc : a ≤ c) (hd : d ≤ b) :
    ContinuousOn (fun x : ℝ => φ (x : ℂ)) (Icc c d) := fun x hx =>
  ((H.analytic_φ x ⟨hc.trans hx.1, hx.2.trans hd⟩).continuousAt.comp
    Complex.continuous_ofReal.continuousAt).continuousWithinAt

theorem continuousOn_ρ {c d : ℝ} (hc : a ≤ c) (hd : d ≤ b) :
    ContinuousOn (fun x : ℝ => ρ (x : ℂ)) (Icc c d) := fun x hx =>
  ((H.analytic_ρ x ⟨hc.trans hx.1, hx.2.trans hd⟩).continuousAt.comp
    Complex.continuous_ofReal.continuousAt).continuousWithinAt

theorem isClosed_arc {c d : ℝ} (hc : a ≤ c) (hd : d ≤ b) : IsClosed (arc φ c d) :=
  (isCompact_Icc.image_of_continuousOn (H.continuousOn_φ hc hd)).isClosed

/-- **The arc is a null set.** -/
theorem volume_arc : volume (arc φ a b) = 0 := by
  have himg : arc φ a b = φ '' ((fun x : ℝ => (x : ℂ)) '' Icc a b) := by
    rw [arc, image_image]
  rw [himg]
  refine addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩
    exact ((H.analytic_φ x hx).differentiableAt.restrictScalars ℝ).differentiableWithinAt
  · have hne : LinearMap.ker Complex.imLm ≠ ⊤ := by
      intro h
      have : Complex.I ∈ LinearMap.ker Complex.imLm := h ▸ Submodule.mem_top
      simp at this
    refine measure_mono_null ?_ (Measure.addHaar_submodule volume _ hne)
    rintro _ ⟨x, -, rfl⟩
    simp

theorem frequently_notMem_arc (s : ℂ) : ∃ᶠ s' in 𝓝 s, s' ∉ arc φ a b := by
  intro h
  have h' : arc φ a b ∈ 𝓝 s := by
    filter_upwards [h] with z hz using not_not.1 hz
  exact (Measure.measure_pos_of_mem_nhds volume h').ne' H.volume_arc

/-- Additivity of the Cauchy transform off the arc. -/
theorem cau_add {c m d : ℝ} (hc : a ≤ c) (hcm : c ≤ m) (hmd : m ≤ d) (hd : d ≤ b) {z : ℂ}
    (hz : z ∉ arc φ c d) : cau φ ρ c m z + cau φ ρ m d z = cau φ ρ c d z := by
  have hint : ∀ c' d' : ℝ, c ≤ c' → c' ≤ d' → d' ≤ d →
      IntervalIntegrable (fun x : ℝ => ρ (x : ℂ) / (z - φ (x : ℂ))) volume c' d' := by
    intro c' d' h1 h2 h3
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le h2]
    refine (H.continuousOn_ρ (hc.trans h1) (h3.trans hd)).div
      (continuousOn_const.sub (H.continuousOn_φ (hc.trans h1) (h3.trans hd))) fun x hx h => ?_
    exact hz ⟨x, ⟨h1.trans hx.1, hx.2.trans h3⟩, (sub_eq_zero.1 h).symm⟩
  exact integral_add_adjacent_intervals (hint c m le_rfl hcm hmd) (hint m d hcm hmd le_rfl)

/-- Off the arc the Cauchy transform is holomorphic. -/
theorem adm_of_forall_ne {c d : ℝ} (hc : a ≤ c) (hcd : c ≤ d) (hd : d ≤ b) {s₀ : ℂ}
    (hne : ∀ x ∈ Icc c d, φ (x : ℂ) ≠ s₀) :
    Adm (AlgZ p twoPiI) (arc φ c d) (cau φ ρ c d) s₀ (cau φ ρ c d) :=
  ⟨analyticAt_pathK hcd (H.continuousOn_φ hc hd) (H.continuousOn_ρ hc hd) hne,
    Eventually.of_forall fun _ _ => ⟨fun _ => 0, AlgZ.zero, Eventually.of_forall fun z => by simp⟩⟩

theorem adm_add {c m d : ℝ} (hc : a ≤ c) (hcm : c ≤ m) (hmd : m ≤ d) (hd : d ≤ b) {s₀ : ℂ}
    {f₁ f₂ : ℂ → ℂ} (h1 : Adm (AlgZ p twoPiI) (arc φ c m) (cau φ ρ c m) s₀ f₁)
    (h2 : Adm (AlgZ p twoPiI) (arc φ m d) (cau φ ρ m d) s₀ f₂) :
    Adm (AlgZ p twoPiI) (arc φ c d) (cau φ ρ c d) s₀ fun z => f₁ z + f₂ z := by
  refine ⟨h1.1.add h2.1, ?_⟩
  filter_upwards [h1.2, h2.2] with s' e1 e2 hC
  have hC1 : s' ∉ arc φ c m := fun h => hC (image_mono (Icc_subset_Icc_right hmd) h)
  have hC2 : s' ∉ arc φ m d := fun h => hC (image_mono (Icc_subset_Icc_left hcm) h)
  obtain ⟨g1, hg1, hJ1⟩ := e1 hC1
  obtain ⟨g2, hg2, hJ2⟩ := e2 hC2
  refine ⟨fun z => g1 z + g2 z, hg1.add hg2, ?_⟩
  have hopen : ∀ᶠ z in 𝓝 s', z ∉ arc φ c d :=
    (H.isClosed_arc hc hd).isOpen_compl.mem_nhds hC
  filter_upwards [hJ1, hJ2, hopen] with z a1 a2 a3
  rw [← H.cau_add hc hcm hmd hd a3, a1, a2]
  ring

/-- The local structure at a simple crossing point. -/
theorem adm_cross {x : ℝ} (hx : x ∈ Icc a b) (hdx : deriv φ (x : ℂ) ≠ 0) :
    ∃ δ > 0, (∀ y : ℝ, |y - x| < δ → φ (y : ℂ) = φ (x : ℂ) → y = x) ∧
      ∀ c d : ℝ, x - δ < c → c < x → x < d → d < x + δ →
        ∃ f, Adm (AlgZ p twoPiI) (arc φ c d) (cau φ ρ c d) (φ (x : ℂ)) f := by
  obtain ⟨δ, hδ, ξ, hξ, hξ0, hright, hinj, hcr⟩ :=
    crossing (H.analytic_φ x hx) (H.analytic_ρ x hx) hdx
  refine ⟨δ, hδ, hinj, fun c d h1 h2 h3 h4 => ?_⟩
  obtain ⟨Jt, hJt, hev⟩ := hcr c d h1 h2 h3 h4
  refine ⟨Jt, hJt, ?_⟩
  have hξc : Tendsto ξ (𝓝 (φ (x : ℂ))) (𝓝 (x : ℂ)) := by
    have := hξ.continuousAt
    rwa [ContinuousAt, hξ0] at this
  have hcomp : ∀ {f : ℂ → ℂ}, AnalyticAt ℂ f (x : ℂ) →
      AnalyticAt ℂ (fun s => f (ξ s)) (φ (x : ℂ)) :=
    fun {f} hf => AnalyticAt.comp (g := f) (f := ξ) (by rw [hξ0]; exact hf) hξ
  have hh : AnalyticAt ℂ (fun s => ρ (ξ s) / deriv φ (ξ s)) (φ (x : ℂ)) :=
    (hcomp (H.analytic_ρ x hx)).div (hcomp (H.analytic_φ x hx).deriv) (by rw [hξ0]; exact hdx)
  have hroot : ∀ᶠ s in 𝓝 (φ (x : ℂ)), (spec p s).eval (ρ (ξ s) / deriv φ (ξ s)) = 0 := by
    filter_upwards [hξc.eventually (H.alg x hx hdx), hright] with s e1 e2
    rwa [e2] at e1
  have hall := eventually_eventually_nhds.2
    (((hev.and hroot).and hh.eventually_analyticAt).and hξ.eventually_analyticAt)
  filter_upwards [hall] with s' hs' hC
  obtain ⟨⟨⟨⟨e1, e2, e3⟩, -⟩, hhs'⟩, hξs'⟩ := hs'.self_of_nhds
  have him : (ξ s').im ≠ 0 := fun h => by
    obtain ⟨y, hy, rfl⟩ := e3 h
    exact hC ⟨y, Ioo_subset_Icc_self hy, rfl⟩
  have hcont : ContinuousAt (fun s => (ξ s).im) s' :=
    Complex.continuous_im.continuousAt.comp hξs'.continuousAt
  rcases lt_or_gt_of_ne him with hneg | hpos
  · refine ⟨fun s => twoPiI * (ρ (ξ s) / deriv φ (ξ s)),
      AlgZ.root _ hhs'.continuousAt (hs'.mono fun s h => h.1.1.2), ?_⟩
    filter_upwards [hs', hcont.eventually_lt continuousAt_const hneg] with s h hlt
    exact h.1.1.1.2.1 hlt
  · refine ⟨fun _ => 0, AlgZ.zero, ?_⟩
    filter_upwards [hs', continuousAt_const.eventually_lt hcont hpos] with s h hlt
    rw [add_zero]
    exact h.1.1.1.1 hlt

/-- The preimages of a non-critical value are finite in number. -/
theorem finite_preimage {s₀ : ℂ}
    (hcrit : ∀ x ∈ Icc a b, φ (x : ℂ) = s₀ → deriv φ (x : ℂ) ≠ 0) :
    {x : ℝ | x ∈ Icc a b ∧ φ (x : ℂ) = s₀}.Finite := by
  by_contra hinf
  obtain ⟨x, hx, hacc⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hinf isCompact_Icc
    (fun y hy => hy.1)
  rw [accPt_iff_frequently] at hacc
  have hφx : φ (x : ℂ) = s₀ := by
    by_contra hne
    have hc : ContinuousAt (fun y : ℝ => φ (y : ℂ)) x :=
      (H.analytic_φ x hx).continuousAt.comp Complex.continuous_ofReal.continuousAt
    exact hacc ((hc.eventually_ne hne).mono fun y hy h => hy h.2.2)
  obtain ⟨δ, hδ, hinj, -⟩ := H.adm_cross hx (hcrit x hx hφx)
  refine hacc ?_
  have hnear : ∀ᶠ y in 𝓝 x, |y - x| < δ := by
    have : Tendsto (fun y : ℝ => |y - x|) (𝓝 x) (𝓝 0) := by
      have h : Continuous fun y : ℝ => |y - x| := by fun_prop
      simpa using h.tendsto x
    exact this.eventually (gt_mem_nhds hδ)
  filter_upwards [hnear] with y hy h
  exact h.1 (hinj y hy (h.2.2.trans hφx.symm))

/-- **Local structure of the Cauchy transform at a non-exceptional point.** -/
theorem cau_adm {s₀ : ℂ} (hs₀ : s₀ ∉ excSet φ a b p) :
    ∃ f, Adm (AlgZ p twoPiI) (arc φ a b) (cau φ ρ a b) s₀ f := by
  have hsa : φ (a : ℂ) ≠ s₀ := fun h => hs₀ (Or.inl (Or.inl (Or.inl h.symm)))
  have hsb : φ (b : ℂ) ≠ s₀ := fun h => hs₀ (Or.inl (Or.inl (Or.inr h.symm)))
  have hcrit : ∀ x ∈ Icc a b, φ (x : ℂ) = s₀ → deriv φ (x : ℂ) ≠ 0 := fun x hx h h' =>
    hs₀ (Or.inl (Or.inr ⟨x, ⟨hx, h'⟩, h⟩))
  have hfin := H.finite_preimage hcrit
  have key : ∀ n : ℕ, ∀ c d : ℝ, a ≤ c → c ≤ d → d ≤ b → φ (c : ℂ) ≠ s₀ → φ (d : ℂ) ≠ s₀ →
      ({x : ℝ | x ∈ Icc a b ∧ φ (x : ℂ) = s₀} ∩ Icc c d).ncard = n →
      ∃ f, Adm (AlgZ p twoPiI) (arc φ c d) (cau φ ρ c d) s₀ f := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro c d hc hcd hd hφc hφd hn
    by_cases hemp : ∀ x ∈ Icc c d, φ (x : ℂ) ≠ s₀
    · exact ⟨_, H.adm_of_forall_ne hc hcd hd hemp⟩
    push Not at hemp
    obtain ⟨x, hx, hφx⟩ := hemp
    have hxab : x ∈ Icc a b := ⟨hc.trans hx.1, hx.2.trans hd⟩
    have hcx : c < x := lt_of_le_of_ne hx.1 fun h => hφc (h ▸ hφx)
    have hxd : x < d := lt_of_le_of_ne hx.2 fun h => hφd (h ▸ hφx)
    obtain ⟨δ, hδ, hinj, hcr⟩ := H.adm_cross hxab (hcrit x hxab hφx)
    rw [hφx] at hinj hcr
    set c' := max c (x - δ / 2) with hc'
    set d' := min d (x + δ / 2) with hd'
    have h1 : c ≤ c' := le_max_left _ _
    have h2 : c' < x := max_lt hcx (by linarith)
    have h3 : x < d' := lt_min hxd (by linarith)
    have h4 : d' ≤ d := min_le_left _ _
    have h5 : x - δ < c' := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    have h6 : d' < x + δ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
    have hφc' : φ (c' : ℂ) ≠ s₀ := fun h => h2.ne (hinj c' (abs_lt.2 ⟨by linarith, by linarith⟩) h)
    have hφd' : φ (d' : ℂ) ≠ s₀ := fun h => h3.ne' (hinj d' (abs_lt.2 ⟨by linarith, by linarith⟩) h)
    have hfin' : ({x : ℝ | x ∈ Icc a b ∧ φ (x : ℂ) = s₀} ∩ Icc c d).Finite :=
      hfin.subset inter_subset_left
    have hxmem : x ∈ {x : ℝ | x ∈ Icc a b ∧ φ (x : ℂ) = s₀} ∩ Icc c d := ⟨⟨hxab, hφx⟩, hx⟩
    obtain ⟨f₁, hf₁⟩ := ih _ (by
      rw [← hn]
      refine Set.ncard_lt_ncard ⟨inter_subset_inter_right _ (Icc_subset_Icc_right
        (h2.le.trans hx.2)), fun h => ?_⟩ hfin'
      exact absurd (h hxmem).2.2 (not_le.2 h2)) c c' hc h1 (h2.le.trans (hxd.le.trans hd))
        hφc hφc' rfl
    obtain ⟨f₃, hf₃⟩ := ih _ (by
      rw [← hn]
      refine Set.ncard_lt_ncard ⟨inter_subset_inter_right _ (Icc_subset_Icc_left
        (hx.1.trans h3.le)), fun h => ?_⟩ hfin'
      exact absurd (h hxmem).2.1 (not_le.2 h3)) d' d (hc.trans (hcx.le.trans h3.le)) h4 hd
        hφd' hφd rfl
    obtain ⟨f₂, hf₂⟩ := hcr c' d' h5 h2 h3 h6
    have h12 := H.adm_add (hc.trans h1) (h2.le.trans h3.le) h4 hd hf₂ hf₃
    exact ⟨_, H.adm_add hc h1 ((h2.trans h3).le.trans h4) hd hf₁ h12⟩
  exact key _ a b le_rfl H.le le_rfl hsa hsb rfl

/-- **Continuation of the Cauchy transform of an analytic arc (B2).**  Along every path avoiding
the exceptional set, with endpoints off the arc, `cau` continues analytically, and the terminal
germ is `cau` plus `2πi` times an integer combination of branches of the algebraic function `p`. -/
theorem cau_continuation {γ : I → ℂ} (hγ : Continuous γ) (hE : ∀ t, γ t ∉ excSet φ a b p)
    (h0 : γ 0 ∉ arc φ a b) (h1 : γ 1 ∉ arc φ a b) :
    ∃ F : I → ℂ → ℂ, IsContinuation γ F ∧ F 0 =ᶠ[𝓝 (γ 0)] cau φ ρ a b ∧
      ∃ g, AlgZ p twoPiI (γ 1) g ∧ F 1 =ᶠ[𝓝 (γ 1)] fun z => cau φ ρ a b z + g z :=
  exists_continuation_of_notMem (Ω := (excSet φ a b p)ᶜ)
    ((germSystem_algZ p twoPiI).mono fun s hs => by
      by_contra h; exact hs (Or.inr h))
    (fun s _ => H.frequently_notMem_arc s) (fun s hs => H.cau_adm hs) hγ hE h0 h1

/-- The same, with the terminal germ written in the local branches at the endpoint. -/
theorem cau_continuation_branches {γ : I → ℂ} (hγ : Continuous γ)
    (hE : ∀ t, γ t ∉ excSet φ a b p) (h0 : γ 0 ∉ arc φ a b) (h1 : γ 1 ∉ arc φ a b)
    (hreg : γ 1 ∈ Regular p) :
    ∃ F : I → ℂ → ℂ, IsContinuation γ F ∧ F 0 =ᶠ[𝓝 (γ 0)] cau φ ρ a b ∧
      ∃ n : Fin p.natDegree → ℤ, F 1 =ᶠ[𝓝 (γ 1)] fun z =>
        cau φ ρ a b z + twoPiI * ∑ j, (n j : ℂ) * (localBranches hreg).φ j z := by
  obtain ⟨F, hF, hF0, g, hg, hF1⟩ := H.cau_continuation hγ hE h0 h1
  obtain ⟨n, hn⟩ := hg.exists_eq_sum (localBranches hreg) (localBranches hreg).center_mem
  refine ⟨F, hF, hF0, n, ?_⟩
  filter_upwards [hF1, hn] with z e1 e2
  rw [e1, e2]

end ArcData

end SemialgMoments.OneVar
