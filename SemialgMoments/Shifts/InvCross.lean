module

public import SemialgMoments.ThmE.Analytic.Invariants

/-!
# Lemma invariants(1) from the cross identity

`ThmE/Analytic/{Ratio,Local,Invariants}` use the hypothesis "`a/b` is fixed by every loop" only
through the cross identity `A₁ B₂ = A₂ B₁` for continuations `(A_i, B_i)` of `(a, b)` along two
paths with the same end point (`cross_eq`). Here the same results are stated with that identity as
the hypothesis (`CrossHyp`): `invariants_coreX`.
-/

@[expose] public section
noncomputable section

open Filter Topology Set unitInterval Metric Complex Polynomial Real
open scoped Classical

namespace SemialgMoments.ThmE.Analytic

open SemialgMoments.Monodromy

variable {S : Set ℂ} {t₀ : ℂ}

/-- The cross identity for continuations of `(a, b)` along two paths with the same end point. -/
def CrossHyp (a b : O S t₀) : Prop :=
  ∀ {z : ℂ} (δ₁ δ₂ : Path t₀ z), (∀ t, δ₁ t ∉ S) → (∀ t, δ₂ t ∉ S) →
    ∀ {A₁ B₁ A₂ B₂ : I → ℂ → ℂ}, IsContinuation δ₁ A₁ → IsContinuation δ₁ B₁ →
      IsContinuation δ₂ A₂ → IsContinuation δ₂ B₂ →
      A₁ 0 =ᶠ[𝓝 t₀] rep a → B₁ 0 =ᶠ[𝓝 t₀] rep b → A₂ 0 =ᶠ[𝓝 t₀] rep a →
      B₂ 0 =ᶠ[𝓝 t₀] rep b → A₁ 1 * B₂ 1 =ᶠ[𝓝 z] A₂ 1 * B₁ 1

/-- Invariance under every loop gives the cross identity. -/
theorem crossHyp_of_fix {a b : O S t₀}
    (hfix : ∀ γ : Loop S t₀, contMap γ a * b = a * contMap γ b) : CrossHyp a b :=
  fun δ₁ δ₂ h₁ h₂ _ _ _ _ hA₁ hB₁ hA₂ hB₂ hA₁0 hB₁0 hA₂0 hB₂0 =>
    cross_eq a b hfix δ₁ δ₂ h₁ h₂ hA₁ hB₁ hA₂ hB₂ hA₁0 hB₁0 hA₂0 hB₂0

theorem Br.crossX {a b : O S t₀} (hfix : CrossHyp a b)
    {z : ℂ} (β β' : Br a b z) : β.A 1 * β'.B 1 =ᶠ[𝓝 z] β'.A 1 * β.B 1 :=
  hfix β.δ β'.δ β.hδ β'.hδ β.hA β.hB β'.hA β'.hB β.hA0 β.hB0 β'.hA0 β'.hB0

theorem ratio_eqX {a b : O S t₀} (hfix : CrossHyp a b)
    {z : ℂ} (β : Br a b z) (hβ : β.B 1 z ≠ 0) : ratio a b z = β.A 1 z / β.B 1 z := by
  have h : ∃ β : Br a b z, β.B 1 z ≠ 0 := ⟨β, hβ⟩
  rw [ratio, dite_eq_left h]
  have hc := (Br.crossX hfix h.choose β).eq_of_nhds
  simp only [Pi.mul_apply] at hc
  rw [div_eq_div_iff h.choose_spec hβ]
  linear_combination hc


/-- Near `z`, the ratio is `A/B` for any branch at `z`. -/
theorem ratio_localX {a b : O S t₀} (hfix : CrossHyp a b)
    (hb : b ≠ 0) (hS : IsClosed S) {z : ℂ} (β : Br a b z) :
    ratio a b =ᶠ[𝓝[≠] z] fun y => β.A 1 y / β.B 1 y := by
  have hzS : z ∉ S := by simpa [β.δ.target] using β.hδ 1
  have hAz : AnalyticAt ℂ (β.A 1) z := by simpa [β.δ.target] using β.hA.analyticAt 1
  have hBz : AnalyticAt ℂ (β.B 1) z := by simpa [β.δ.target] using β.hB.analyticAt 1
  obtain ⟨r₁, hr₁, hA⟩ := hAz.exists_ball_analyticOnNhd
  obtain ⟨r₂, hr₂, hB⟩ := hBz.exists_ball_analyticOnNhd
  obtain ⟨r₃, hr₃, hS'⟩ := Metric.isOpen_iff.1 hS.isOpen_compl z hzS
  set r := min r₁ (min r₂ r₃)
  have hr : 0 < r := lt_min hr₁ (lt_min hr₂ hr₃)
  have hne : ∀ᶠ y in 𝓝[≠] z, β.B 1 y ≠ 0 :=
    (hBz.eventually_eq_zero_or_eventually_ne_zero).resolve_left (Br.B_ne hb β)
  have hball : ∀ᶠ y in 𝓝[≠] z, y ∈ ball z r :=
    nhdsWithin_le_nhds (ball_mem_nhds z hr)
  filter_upwards [hne, hball] with y hy hyb
  have hseg : ∀ t, seg z y t ∈ ball z r :=
    seg_mem (convex_ball z r) (mem_ball_self hr) hyb
  have hs : ∀ t, seg z y t ∉ S := fun t h =>
    hS' (ball_subset_ball (min_le_right _ _ |>.trans (min_le_right _ _)) (hseg t)) h
  have hA' : ∀ t, AnalyticAt ℂ (β.A 1) (seg z y t) := fun t =>
    hA _ (ball_subset_ball (min_le_left _ _) (hseg t))
  have hB' : ∀ t, AnalyticAt ℂ (β.B 1) (seg z y t) := fun t =>
    hB _ (ball_subset_ball (min_le_right _ _ |>.trans (min_le_left _ _)) (hseg t))
  have := ratio_eqX hfix (β.ext hs hA' hB') (by rw [Br.ext_B]; exact hy)
  rw [this, Br.ext_A, Br.ext_B]

/-- Near `z`, the ratio is `A/B` for any branch at `z` with `B(z) ≠ 0`. -/
theorem ratio_local'X {a b : O S t₀} (hfix : CrossHyp a b)
    (hb : b ≠ 0) (hS : IsClosed S) {z : ℂ} (β : Br a b z) (hβ : β.B 1 z ≠ 0) :
    ratio a b =ᶠ[𝓝 z] fun y => β.A 1 y / β.B 1 y := by
  have hzS : z ∉ S := by simpa [β.δ.target] using β.hδ 1
  have hAz : AnalyticAt ℂ (β.A 1) z := by simpa [β.δ.target] using β.hA.analyticAt 1
  have hBz : AnalyticAt ℂ (β.B 1) z := by simpa [β.δ.target] using β.hB.analyticAt 1
  obtain ⟨r₁, hr₁, hA⟩ := hAz.exists_ball_analyticOnNhd
  obtain ⟨r₂, hr₂, hB⟩ := hBz.exists_ball_analyticOnNhd
  obtain ⟨r₃, hr₃, hS'⟩ := Metric.isOpen_iff.1 hS.isOpen_compl z hzS
  set r := min r₁ (min r₂ r₃)
  have hr : 0 < r := lt_min hr₁ (lt_min hr₂ hr₃)
  have hne : ∀ᶠ y in 𝓝 z, β.B 1 y ≠ 0 := hBz.continuousAt.eventually_ne hβ
  have hball : ∀ᶠ y in 𝓝 z, y ∈ ball z r := ball_mem_nhds z hr
  filter_upwards [hne, hball] with y hy hyb
  have hseg : ∀ t, seg z y t ∈ ball z r :=
    seg_mem (convex_ball z r) (mem_ball_self hr) hyb
  have hs : ∀ t, seg z y t ∉ S := fun t h =>
    hS' (ball_subset_ball (min_le_right _ _ |>.trans (min_le_right _ _)) (hseg t)) h
  have hA' : ∀ t, AnalyticAt ℂ (β.A 1) (seg z y t) := fun t =>
    hA _ (ball_subset_ball (min_le_left _ _) (hseg t))
  have hB' : ∀ t, AnalyticAt ℂ (β.B 1) (seg z y t) := fun t =>
    hB _ (ball_subset_ball (min_le_right _ _ |>.trans (min_le_left _ _)) (hseg t))
  have := ratio_eqX hfix (β.ext hs hA' hB') (by rw [Br.ext_B]; exact hy)
  rw [this, Br.ext_A, Br.ext_B]

theorem ratio_meromorphicAt_of_brX {a b : O S t₀}
    (hfix : CrossHyp a b) (hb : b ≠ 0) (hS : IsClosed S)
    {z : ℂ} (β : Br a b z) : MeromorphicAt (ratio a b) z := by
  have hAz : AnalyticAt ℂ (β.A 1) z := by simpa [β.δ.target] using β.hA.analyticAt 1
  have hBz : AnalyticAt ℂ (β.B 1) z := by simpa [β.δ.target] using β.hB.analyticAt 1
  exact (hAz.meromorphicAt.div hBz.meromorphicAt).congr (ratio_localX hfix hb hS β).symm

/-- A branch exists at every point of `ℂ ∖ S` when `S` is countable. -/
theorem ratio_meromorphicAtX {a b : O S t₀}
    (hfix : CrossHyp a b) (hb : b ≠ 0) (hS : IsClosed S)
    (hSc : S.Countable) (ht₀ : t₀ ∉ S) {z : ℂ} (hz : z ∉ S) : MeromorphicAt (ratio a b) z :=
  ratio_meromorphicAt_of_brX hfix hb hS (exists_br a b hSc ht₀ hz).some

/-- Near `t₀` the ratio is `rep a / rep b`. -/
theorem ratio_baseX {a b : O S t₀}
    (hfix : CrossHyp a b) (hb : b ≠ 0) (hS : IsClosed S)
    (ht₀ : t₀ ∉ S) : ratio a b =ᶠ[𝓝[≠] t₀] fun y => rep a y / rep b y := by
  have ha := (rep_cont a).1
  have hb' := (rep_cont b).1
  let β : Br a b t₀ := ⟨Path.refl t₀, fun _ => ht₀, fun _ => rep a, fun _ => rep b,
    isContinuation_const fun _ => ha, isContinuation_const fun _ => hb', EventuallyEq.rfl,
    EventuallyEq.rfl⟩
  exact ratio_localX hfix hb hS β


/-- **Lemma invariants(1), local part.** -/
theorem mero_chartX (hS : IsClosed S) (hSc : S.Countable) (ht₀ : t₀ ∉ S) {a b : O S t₀}
    (hfix : CrossHyp a b) (hb : b ≠ 0) {h : ℂ → ℂ}
    (he : Differentiable ℂ (fun w => h (cexp w))) (heo : IsOpenMap (fun w => h (cexp w)))
    (ha : NilsAt a (fun w => h (cexp w))) (hbN : NilsAt b (fun w => h (cexp w))) :
    MeromorphicAt (fun s => ratio a b (h s)) 0 := by
  set e : ℂ → ℂ := fun w => h (cexp w) with he_def
  have hper : ∀ (w : ℂ) (k : ℤ), e (w + k * (2 * π * Complex.I)) = e w := fun w k => by
    simp only [e, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  obtain ⟨ca, hca⟩ := ha.mono
  obtain ⟨cb, hcb⟩ := hbN.mono
  set c := min ca cb
  obtain ⟨hSa, hNa⟩ := hca c (min_le_left _ _)
  obtain ⟨-, hNb⟩ := hcb c (min_le_right _ _)
  -- a base branch
  set w₀ : ℂ := ((c - 1 : ℝ) : ℂ)
  have hw₀ : w₀.re < c := by simp [w₀]
  obtain ⟨β₀⟩ := exists_br a b hSc ht₀ (hSa w₀ hw₀)
  obtain ⟨ua, hua, huaA, huae⟩ := hNa w₀ hw₀ β₀.δ β₀.hδ β₀.A β₀.hA β₀.hA0
  obtain ⟨ub, hub, hubA, hube⟩ := hNb w₀ hw₀ β₀.δ β₀.hδ β₀.B β₀.hB β₀.hB0
  -- branches at chart points
  have hbr : ∀ w₁ : ℂ, w₁.re < c → ∃ β : Br a b (e w₁),
      β.A 1 ∘ e =ᶠ[𝓝 w₁] ua ∧ β.B 1 ∘ e =ᶠ[𝓝 w₁] ub := by
    intro w₁ hw₁
    have hav : ∀ t, (β₀.δ.trans (echart he.continuous w₀ w₁)) t ∉ S := by
      intro t; rw [Path.trans_apply]; split_ifs
      · exact β₀.hδ _
      · exact hSa _ (seg_mem (convex_halfSpace_re_lt c) hw₀ hw₁ _)
    obtain ⟨HA, hHA, hHA0⟩ := (rep_cont a).2 _ _ hav
    obtain ⟨HB, hHB, hHB0⟩ := (rep_cont b).2 _ _ hav
    exact ⟨⟨_, hav, HA, HB, hHA, hHB, hHA0, hHB0⟩,
      chart_end he hw₀ hw₁ β₀.hA β₀.hA0 huaA huae hHA hHA0,
      chart_end he hw₀ hw₁ β₀.hB β₀.hB0 hubA hube hHB hHB0⟩
  -- `ub` is not zero on any half plane
  have hne : ¬ ∃ c₀ : ℝ, ∀ w : ℂ, w.re < c₀ → ub w = 0 := by
    rintro ⟨c₀, hc₀⟩
    set w₂ : ℂ := ((min c c₀ - 1 : ℝ) : ℂ)
    have hw₂ : w₂.re < c := by simp only [w₂, ofReal_re]; linarith [min_le_left c c₀]
    have hw₂' : w₂.re < c₀ := by simp only [w₂, ofReal_re]; linarith [min_le_right c c₀]
    obtain ⟨β, -, hβB⟩ := hbr w₂ hw₂
    have hz : ub =ᶠ[𝓝 w₂] 0 := by
      filter_upwards [(isOpen_lt continuous_re continuous_const).mem_nhds hw₂'] with w hw
      exact hc₀ w hw
    exact Br.B_ne hb β (eventually_zero_of_comp heo (hβB.trans hz))
  obtain ⟨Ra⟩ := hua
  obtain ⟨Rb⟩ := hub
  obtain ⟨κ, hκ, L₂, c₂, hlow⟩ := Rb.lower hne π
  obtain ⟨C, L₁, c₁, hC, hup⟩ := Ra.upper π
  set c' := min c (min c₁ c₂)
  have hc'c : c' ≤ c := min_le_left _ _
  have hc'1 : c' ≤ c₁ := (min_le_right _ _).trans (min_le_left _ _)
  have hc'2 : c' ≤ c₂ := (min_le_right _ _).trans (min_le_right _ _)
  set v : ℂ → ℂ := fun w => ratio a b (e w)
  -- on the strip, `v = ua / ub`
  have hstrip : ∀ w₁ : ℂ, w₁.re < c' → |w₁.im| ≤ π →
      ub w₁ ≠ 0 ∧ v =ᶠ[𝓝 w₁] fun w => ua w / ub w := by
    intro w₁ hw₁ hi
    have hl := hlow w₁ (lt_of_lt_of_le hw₁ hc'2) hi
    have hub0 : ub w₁ ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hl; nlinarith [Real.exp_pos (L₂ * w₁.re)]
    refine ⟨hub0, ?_⟩
    obtain ⟨β, hβA, hβB⟩ := hbr w₁ (lt_of_lt_of_le hw₁ hc'c)
    have hB1 : β.B 1 (e w₁) ≠ 0 := by
      have := hβB.eq_of_nhds; simp only [Function.comp_apply] at this; rwa [this]
    have hloc := ratio_local'X hfix hb hS β hB1
    have hloc' := hloc.comp_tendsto (he.continuous.tendsto w₁)
    filter_upwards [hloc', hβA, hβB] with w h1 h2 h3
    simp only [Function.comp_apply] at h1 h2 h3
    simp only [v, h1, h2, h3]
  have hvper : ∀ (w : ℂ) (k : ℤ), v (w + k * (2 * π * Complex.I)) = v w := fun w k => by
    simp only [v, hper]
  -- `v` is holomorphic on the half plane
  have hvd : DifferentiableOn ℂ v {w | w.re < c'} := by
    intro w hw
    obtain ⟨k, hk⟩ := exists_shift w
    set w' := w + k * (2 * π * Complex.I)
    have hw' : w'.re < c' := by simpa [w'] using hw
    obtain ⟨hub0, hvloc⟩ := hstrip w' hw' hk
    have hd' : DifferentiableAt ℂ v w' := by
      refine DifferentiableAt.congr_of_eventuallyEq ?_ hvloc
      exact (huaA w' (lt_of_lt_of_le hw' hc'c)).differentiableAt.div
        (hubA w' (lt_of_lt_of_le hw' hc'c)).differentiableAt hub0
    have : v = fun y => v (y + k * (2 * π * Complex.I)) := funext fun y => (hvper y k).symm
    rw [this]
    exact (hd'.comp w (differentiableAt_id.add_const _)).differentiableWithinAt
  -- the bound
  have hbd : ∀ w : ℂ, w.re < c' → |w.im| ≤ π →
      ‖v w‖ ≤ (C / κ) * Real.exp (-(L₁ + L₂) * w.re) := by
    intro w hw hi
    obtain ⟨hub0, hvloc⟩ := hstrip w hw hi
    rw [hvloc.eq_of_nhds, norm_div]
    have hl := hlow w (lt_of_lt_of_le hw hc'2) hi
    have hu := hup w (lt_of_lt_of_le hw hc'1) hi
    have hpos : 0 < κ * Real.exp (L₂ * w.re) := by positivity
    rw [div_le_iff₀ (norm_pos_iff.2 hub0)]
    calc ‖ua w‖ ≤ C * Real.exp (-L₁ * w.re) := hu
      _ = (C / κ) * Real.exp (-(L₁ + L₂) * w.re) * (κ * Real.exp (L₂ * w.re)) := by
        rw [show -L₁ * w.re = -(L₁ + L₂) * w.re + L₂ * w.re by ring, Real.exp_add]
        field_simp
      _ ≤ (C / κ) * Real.exp (-(L₁ + L₂) * w.re) * ‖ub w‖ := by gcongr
  obtain ⟨hmero, -⟩ := meromorphicAt_of_log hvd (fun w hw => by simpa using hvper w 1) hbd
  refine hmero.congr ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  simp only [v, e, Complex.exp_log (show s ≠ 0 from hs)]


/-- **Lemma invariants(1).** -/
theorem invariants_coreX (hS : S.Finite) (ht₀ : t₀ ∉ S) {a b : O S t₀}
    (hfix : CrossHyp a b) (hb : b ≠ 0)
    (hNa : ∀ p ∈ S, NilsAt a (chartAt p)) (hNb : ∀ p ∈ S, NilsAt b (chartAt p))
    (hNa' : NilsAt a chartInf) (hNb' : NilsAt b chartInf) :
    ∃ P Q : ℂ[X], Q ≠ 0 ∧ polyO Q * a = polyO P * b := by
  have hSc : IsClosed S := hS.isClosed
  have hSn : S.Countable := hS.countable
  -- meromorphic everywhere
  have hV : ∀ z, MeromorphicAt (ratio a b) z := by
    intro z
    by_cases hz : z ∈ S
    · apply meromorphicAt_of_translate
      exact mero_chartX (h := fun s => z + s) hSc hSn ht₀ hfix hb
        (differentiable_const _ |>.add differentiable_exp)
        ((Homeomorph.addLeft z).isOpenMap.comp isOpenMap_exp) (hNa z hz) (hNb z hz)
    · exact ratio_meromorphicAtX hfix hb hSc hSn ht₀ hz
  have hinv : (fun w => (cexp w)⁻¹) = fun w => cexp (-w) := funext fun w => (exp_neg w).symm
  have hinf : MeromorphicAt (fun s => ratio a b s⁻¹) 0 := by
    refine mero_chartX (h := fun s => s⁻¹) hSc hSn ht₀ hfix hb ?_ ?_ hNa' hNb'
    · show Differentiable ℂ (fun w => (cexp w)⁻¹)
      rw [hinv]; exact differentiable_exp.comp differentiable_neg
    · show IsOpenMap (fun w => (cexp w)⁻¹)
      rw [hinv]; exact isOpenMap_exp.comp (Homeomorph.neg ℂ).isOpenMap
  obtain ⟨P, Q, hQ, hPQ⟩ := rational_of_meromorphic hV hinf
  refine ⟨P, Q, hQ, ?_⟩
  -- compare near `t₀`
  have hbase := ratio_baseX hfix hb hSc ht₀
  have haA := (rep_cont a).1
  have hbA := (rep_cont b).1
  have hne : ∀ᶠ y in 𝓝[≠] t₀, rep b y ≠ 0 :=
    (hbA.eventually_eq_zero_or_eventually_ne_zero).resolve_left (rep_ne_zero hb)
  set f : ℂ → ℂ := fun y => Q.eval y * rep a y - P.eval y * rep b y
  have hfA : AnalyticAt ℂ f t₀ :=
    ((Q.differentiable.analyticAt t₀).mul haA).sub ((P.differentiable.analyticAt t₀).mul hbA)
  have hf0 : ∀ᶠ y in 𝓝[≠] t₀, f y = 0 := by
    filter_upwards [hbase, hne] with y h1 h2
    have := hPQ y
    rw [h1] at this
    simp only [f]
    field_simp at this
    linear_combination this
  have hf : f =ᶠ[𝓝 t₀] 0 := by
    rcases hfA.eventually_eq_zero_or_eventually_ne_zero with h | h
    · exact h
    · exfalso
      have := (hf0.and h).exists
      obtain ⟨y, h1, h2⟩ := this
      exact h2 h1
  rw [eq_mk a, eq_mk b]
  simp only [polyO]
  rw [← mk_mul, ← mk_mul]
  apply mk_eq_mk
  filter_upwards [hf] with y hy
  simp only [f, Pi.zero_apply] at hy
  simp only [Pi.mul_apply]
  linear_combination hy

end SemialgMoments.ThmE.Analytic
