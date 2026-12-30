module

public import SemialgMoments.New.OneVarStructureArcs
public import SemialgMoments.New.OneVarStructurePuiseux

/-!
# Gluing local holomorphic extensions, and arcs from a parametrised piece

* `CxAn` calculus (sums, products, real analyticity, identity theorem on an interval).
* `exists_global_extension`: local holomorphic extensions of a function on `[a, b]` glue to a
  single function `ℂ → ℂ` holomorphic at every point of `[a, b]`.
* `endpoint_ext`: at an end of a parameter interval, meromorphic `φ₀`, `ρ₀` with all `φ₀^m ρ₀`
  integrable and `ρ₀ ≢ 0` extend holomorphically.
* `exists_arc`: the resulting `ArcData`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology Metric Polynomial

namespace SemialgMoments.OneVar

open Monodromy

/-! ### Calculus of `CxAn` -/

theorem tendsto_ofReal_nhdsNE (p : ℝ) :
    Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[≠] p) (𝓝[≠] (p : ℂ)) :=
  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    (Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (eventually_nhdsWithin_of_forall fun t ht => by
      simpa using ht)

theorem CxAn.congr {h h' : ℝ → ℂ} {x : ℝ} (H : CxAn h x) (e : h =ᶠ[𝓝 x] h') : CxAn h' x := by
  obtain ⟨G, hG, hGe⟩ := H
  exact ⟨G, hG, by filter_upwards [hGe, e] with y h1 h2 using h1.trans h2⟩

theorem cxAn_const (c : ℂ) (x : ℝ) : CxAn (fun _ => c) x :=
  ⟨fun _ => c, analyticAt_const, Eventually.of_forall fun _ => rfl⟩

theorem CxAn.add {h h' : ℝ → ℂ} {x : ℝ} (H : CxAn h x) (H' : CxAn h' x) :
    CxAn (fun y => h y + h' y) x := by
  obtain ⟨G, hG, hGe⟩ := H
  obtain ⟨G', hG', hGe'⟩ := H'
  exact ⟨fun z => G z + G' z, hG.add hG',
    by filter_upwards [hGe, hGe'] with y h1 h2; rw [h1, h2]⟩

theorem CxAn.mul {h h' : ℝ → ℂ} {x : ℝ} (H : CxAn h x) (H' : CxAn h' x) :
    CxAn (fun y => h y * h' y) x := by
  obtain ⟨G, hG, hGe⟩ := H
  obtain ⟨G', hG', hGe'⟩ := H'
  exact ⟨fun z => G z * G' z, hG.mul hG',
    by filter_upwards [hGe, hGe'] with y h1 h2; rw [h1, h2]⟩

theorem CxAn.pow {h : ℝ → ℂ} {x : ℝ} (H : CxAn h x) (m : ℕ) : CxAn (fun y => h y ^ m) x := by
  obtain ⟨G, hG, hGe⟩ := H
  exact ⟨fun z => G z ^ m, hG.pow m, by filter_upwards [hGe] with y h1; rw [h1]⟩

/-- A function with a holomorphic extension is real analytic. -/
theorem CxAn.analyticAt {h : ℝ → ℂ} {x : ℝ} (H : CxAn h x) : AnalyticAt ℝ h x := by
  obtain ⟨G, hG, hGe⟩ := H
  have h1 : AnalyticAt ℝ (fun y : ℝ => G (y : ℂ)) x :=
    AnalyticAt.comp (g := G) (f := fun y : ℝ => (y : ℂ))
      (hG.restrictScalars (𝕜 := ℝ)) (Complex.ofRealCLM.analyticAt x)
  exact h1.congr hGe

theorem CxAn.continuousAt {h : ℝ → ℂ} {x : ℝ} (H : CxAn h x) : ContinuousAt h x :=
  H.analyticAt.continuousAt

/-- The real derivative is the complex derivative of the extension. -/
theorem CxAn.exists_deriv {h : ℝ → ℂ} {x : ℝ} (H : CxAn h x) :
    ∃ G : ℂ → ℂ, AnalyticAt ℂ G (x : ℂ) ∧ (∀ᶠ y : ℝ in 𝓝 x, G (y : ℂ) = h y) ∧
      ∀ᶠ y : ℝ in 𝓝 x, deriv G (y : ℂ) = deriv h y := by
  obtain ⟨G, hG, hGe⟩ := H
  refine ⟨G, hG, hGe, ?_⟩
  have h1 : ∀ᶠ y : ℝ in 𝓝 x, AnalyticAt ℂ G (y : ℂ) :=
    Complex.continuous_ofReal.continuousAt.eventually hG.eventually_analyticAt
  filter_upwards [h1, hGe.eventually_nhds] with y hy hye
  have h2 : HasDerivAt (fun t : ℝ => G (t : ℂ)) (deriv G (y : ℂ)) y :=
    hy.differentiableAt.hasDerivAt.comp_ofReal
  exact ((h2.congr_of_eventuallyEq (hye.mono fun _ h => h.symm)).deriv).symm

theorem CxAn.deriv {h : ℝ → ℂ} {x : ℝ} (H : CxAn h x) : CxAn (fun y => deriv h y) x := by
  obtain ⟨G, hG, -, hd⟩ := H.exists_deriv
  exact ⟨_, hG.deriv, hd⟩

/-- Identity theorem on an open interval-like set. -/
theorem cxAn_eq_zero {J : Set ℝ} (hJ : IsPreconnected J) {h : ℝ → ℂ}
    (hh : ∀ y ∈ J, CxAn h y) {x₁ : ℝ} (hx₁ : x₁ ∈ J) (h0 : h =ᶠ[𝓝 x₁] 0) :
    ∀ x ∈ J, h x = 0 := fun x hx =>
  AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero (fun y hy => (hh y hy).analyticAt)
    hJ hx₁ h0 hx

/-! ### Gluing -/

/-- **Gluing local holomorphic extensions along a segment.** -/
theorem exists_global_extension {a b : ℝ} (φ0 : ℝ → ℂ)
    (h : ∀ x ∈ Icc a b, ∃ H : ℂ → ℂ, AnalyticAt ℂ H (x : ℂ) ∧
      ∀ᶠ y : ℝ in 𝓝[Icc a b] x, H (y : ℂ) = φ0 y) :
    ∃ Φ : ℂ → ℂ, ∀ x ∈ Icc a b, AnalyticAt ℂ Φ (x : ℂ) ∧ Φ (x : ℂ) = φ0 x := by
  classical
  have h' : ∀ x : ℝ, ∃ (H : ℂ → ℂ) (r : ℝ), x ∈ Icc a b → 0 < r ∧
      AnalyticOnNhd ℂ H (ball (x : ℂ) r) ∧
      ∀ y ∈ Icc a b, |y - x| < r → H (y : ℂ) = φ0 y := by
    intro x
    by_cases hx : x ∈ Icc a b
    · obtain ⟨H, hH, hHe⟩ := h x hx
      obtain ⟨r₁, hr₁, hb₁⟩ := Metric.eventually_nhds_iff_ball.1 hH.eventually_analyticAt
      obtain ⟨r₂, hr₂, hb₂⟩ := Metric.mem_nhdsWithin_iff.1 hHe
      refine ⟨H, min r₁ r₂, fun _ => ⟨lt_min hr₁ hr₂, fun z hz =>
        hb₁ z (ball_subset_ball (min_le_left _ _) hz), fun y hy hyx => ?_⟩⟩
      exact hb₂ ⟨by rw [mem_ball, Real.dist_eq]; exact hyx.trans_le (min_le_right _ _), hy⟩
    · exact ⟨0, 0, fun h => absurd h hx⟩
  choose H r hHr using h'
  have agree_lt : ∀ x y : ℝ, x ∈ Icc a b → y ∈ Icc a b → x < y → ∀ z : ℂ,
      z ∈ ball (x : ℂ) (r x) → z ∈ ball (y : ℂ) (r y) → H x z = H y z := by
    intro x y hx hy hxy z hzx hzy
    obtain ⟨hrx, hax, hex⟩ := hHr x hx
    obtain ⟨hry, hay, hey⟩ := hHr y hy
    have hd : y - x < r x + r y := by
      have h1 : dist (x : ℂ) (y : ℂ) < r x + r y :=
        (dist_triangle_left _ _ z).trans_lt (add_lt_add (mem_ball.1 hzx) (mem_ball.1 hzy))
      rw [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        abs_sub_comm, abs_of_pos (sub_pos.2 hxy)] at h1
      exact h1
    have hs : 0 < r x + r y := by linarith
    set p : ℝ := x + (y - x) * r x / (r x + r y) with hp
    have hp1 : 0 < p - x := by
      rw [hp, add_sub_cancel_left]; exact div_pos (mul_pos (sub_pos.2 hxy) hrx) hs
    have hp2 : p - x < r x := by
      rw [hp, add_sub_cancel_left, div_lt_iff₀ hs]; nlinarith
    have hp3 : 0 < y - p := by
      have : y - p = (y - x) * r y / (r x + r y) := by rw [hp]; field_simp; ring
      rw [this]; exact div_pos (mul_pos (sub_pos.2 hxy) hry) hs
    have hp4 : y - p < r y := by
      have : y - p = (y - x) * r y / (r x + r y) := by rw [hp]; field_simp; ring
      rw [this, div_lt_iff₀ hs]; nlinarith
    set U : Set ℂ := ball (x : ℂ) (r x) ∩ ball (y : ℂ) (r y) with hU
    have hUc : IsPreconnected U := ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected
    have hpU : (p : ℂ) ∈ U := by
      constructor
      · rw [mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hp1]; exact hp2
      · rw [mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
          abs_sub_comm, abs_of_pos hp3]; exact hp4
    have hev : ∀ᶠ t : ℝ in 𝓝 p, H x (t : ℂ) = H y (t : ℂ) := by
      have hopen : IsOpen {t : ℝ | |t - x| < r x ∧ |t - y| < r y ∧ x < t ∧ t < y} := by
        refine (isOpen_lt (continuous_abs.comp (continuous_id.sub continuous_const))
          continuous_const).inter
          ((isOpen_lt (continuous_abs.comp (continuous_id.sub continuous_const))
            continuous_const).inter
            ((isOpen_lt continuous_const continuous_id).inter
              (isOpen_lt continuous_id continuous_const)))
      have hmem : p ∈ {t : ℝ | |t - x| < r x ∧ |t - y| < r y ∧ x < t ∧ t < y} :=
        ⟨by rw [abs_of_pos hp1]; exact hp2, by rw [abs_sub_comm, abs_of_pos hp3]; exact hp4,
          by linarith, by linarith⟩
      filter_upwards [hopen.mem_nhds hmem] with t ht
      have htI : t ∈ Icc a b := ⟨hx.1.trans ht.2.2.1.le, ht.2.2.2.le.trans hy.2⟩
      rw [hex t htI ht.1, hey t htI ht.2.1]
    have hfreq : ∃ᶠ z in 𝓝[≠] (p : ℂ), H x z = H y z :=
      (tendsto_ofReal_nhdsNE p).frequently
        ((hev.filter_mono nhdsWithin_le_nhds).frequently)
    have hax' : AnalyticOnNhd ℂ (H x) U := hax.mono inter_subset_left
    have hay' : AnalyticOnNhd ℂ (H y) U := hay.mono inter_subset_right
    have heq := hax'.eqOn_of_preconnected_of_eventuallyEq hay' hUc hpU
      (((hax' _ hpU).frequently_eq_iff_eventually_eq (hay' _ hpU)).1 hfreq)
    exact heq ⟨hzx, hzy⟩
  have agree : ∀ x y : ℝ, x ∈ Icc a b → y ∈ Icc a b → ∀ z : ℂ,
      z ∈ ball (x : ℂ) (r x) → z ∈ ball (y : ℂ) (r y) → H x z = H y z := by
    intro x y hx hy z hzx hzy
    rcases lt_trichotomy x y with hxy | rfl | hxy
    · exact agree_lt x y hx hy hxy z hzx hzy
    · rfl
    · exact (agree_lt y x hy hx hxy z hzy hzx).symm
  set Φ : ℂ → ℂ := fun z =>
    if hz : ∃ x : ℝ, x ∈ Icc a b ∧ z ∈ ball (x : ℂ) (r x) then H hz.choose z else 0 with hΦ
  refine ⟨Φ, fun x hx => ?_⟩
  obtain ⟨hrx, hax, hex⟩ := hHr x hx
  have hΦeq : ∀ z ∈ ball (x : ℂ) (r x), Φ z = H x z := by
    intro z hz
    have hz' : ∃ x : ℝ, x ∈ Icc a b ∧ z ∈ ball (x : ℂ) (r x) := ⟨x, hx, hz⟩
    simp only [hΦ, hz', ↓reduceDIte]
    exact agree _ _ hz'.choose_spec.1 hx z hz'.choose_spec.2 hz
  have hxb : (x : ℂ) ∈ ball (x : ℂ) (r x) := mem_ball_self hrx
  refine ⟨(hax _ hxb).congr ?_, ?_⟩
  · filter_upwards [isOpen_ball.mem_nhds hxb] with z hz using (hΦeq z hz).symm
  · rw [hΦeq _ hxb]; exact hex x hx (by simpa using hrx)

/-- Extension over the two ends. -/
theorem glue_ends {a b : ℝ} (hab : a < b) {φ0 : ℝ → ℂ} (hφ : ∀ u ∈ Ioo a b, CxAn φ0 u)
    {Fa Fb : ℂ → ℂ} (hFa : AnalyticAt ℂ Fa (a : ℂ)) (hFb : AnalyticAt ℂ Fb (b : ℂ))
    (hea : ∀ᶠ u : ℝ in 𝓝[>] a, Fa (u : ℂ) = φ0 u) (heb : ∀ᶠ u : ℝ in 𝓝[<] b, Fb (u : ℂ) = φ0 u) :
    ∃ Φ : ℂ → ℂ, (∀ x ∈ Icc a b, AnalyticAt ℂ Φ (x : ℂ)) ∧ ∀ u ∈ Ioo a b, Φ (u : ℂ) = φ0 u := by
  classical
  set φ1 : ℝ → ℂ := fun u => if u = a then Fa (a : ℂ) else if u = b then Fb (b : ℂ) else φ0 u
    with hφ1
  have h1 : ∀ u ∈ Ioo a b, φ1 u = φ0 u := fun u hu => by
    simp [hφ1, hu.1.ne', hu.2.ne]
  obtain ⟨Φ, hΦ⟩ := exists_global_extension (a := a) (b := b) φ1 (by
    intro x hx
    rcases eq_or_lt_of_le hx.1 with hxa | hax
    · rw [← hxa]
      refine ⟨Fa, hFa, ?_⟩
      have hlt : ∀ᶠ y : ℝ in 𝓝 a, y < b := eventually_lt_nhds hab
      rw [eventually_nhdsWithin_iff] at hea ⊢
      filter_upwards [hea, hlt] with y hy hyb hyI
      rcases eq_or_lt_of_le hyI.1 with hya | hlt'
      · rw [← hya]; simp [hφ1]
      · rw [h1 y ⟨hlt', hyb⟩]; exact hy hlt'
    rcases eq_or_lt_of_le hx.2 with hxb | hxb
    · rw [hxb]
      refine ⟨Fb, hFb, ?_⟩
      have hlt : ∀ᶠ y : ℝ in 𝓝 b, a < y := eventually_gt_nhds hab
      rw [eventually_nhdsWithin_iff] at heb ⊢
      filter_upwards [heb, hlt] with y hy hya hyI
      rcases eq_or_lt_of_le hyI.2 with hyb' | hlt'
      · rw [hyb']; simp [hφ1, hab.ne']
      · rw [h1 y ⟨hya, hlt'⟩]; exact hy hlt'
    · obtain ⟨H, hH, hHe⟩ := hφ x ⟨hax, hxb⟩
      refine ⟨H, hH, nhdsWithin_le_nhds ?_⟩
      filter_upwards [hHe, Ioo_mem_nhds hax hxb] with y hy hyI
      rw [h1 y hyI]; exact hy)
  exact ⟨Φ, fun x hx => (hΦ x hx).1, fun u hu => by
    rw [(hΦ u (Ioo_subset_Icc_self hu)).2, h1 u hu]⟩

/-! ### The ends of a parameter interval -/

/-- At an end `e` of the parameter interval (approached as `e + σ u`, `u → 0+`, `σ = ±1`):
if `φ₀`, `ρ₀` are meromorphic at `e`, all `φ₀^m ρ₀` are integrable and `ρ₀` does not vanish
identically near `e`, then both extend holomorphically to `e`. -/
theorem endpoint_ext {e σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {δ : ℝ} (hδ : 0 < δ) {φ0 ρ0 : ℝ → ℂ}
    {Fm Gm : ℂ → ℂ} (hF : MeromorphicAt Fm (e : ℂ)) (hG : MeromorphicAt Gm (e : ℂ))
    (heq : ∀ u : ℝ, 0 < u → u < δ → Fm ((e + σ * u : ℝ) : ℂ) = φ0 (e + σ * u) ∧
      Gm ((e + σ * u : ℝ) : ℂ) = ρ0 (e + σ * u))
    (hint : ∀ m : ℕ, IntegrableOn (fun u : ℝ => φ0 (e + σ * u) ^ m * ρ0 (e + σ * u)) (Ioo 0 δ))
    (hne : ∃ᶠ u in 𝓝[>] (0 : ℝ), ρ0 (e + σ * u) ≠ 0) :
    ∃ F G : ℂ → ℂ, AnalyticAt ℂ F (e : ℂ) ∧ AnalyticAt ℂ G (e : ℂ) ∧
      ∀ᶠ z in 𝓝[≠] (e : ℂ), F z = Fm z ∧ G z = Gm z := by
  have hσσ : (σ : ℂ) * σ = 1 := by
    rcases hσ with rfl | rfl <;> norm_num
  have hσ0 : (σ : ℂ) ≠ 0 := fun h => by rw [h] at hσσ; simp at hσσ
  set A : ℂ → ℂ := fun z => (e : ℂ) + σ * z with hA
  have hA0 : A 0 = e := by simp [hA]
  have hAan : AnalyticAt ℂ A 0 := analyticAt_const.add (analyticAt_const.mul analyticAt_id)
  have hF' : MeromorphicAt (Fm ∘ A) 0 := by
    refine MeromorphicAt.comp_analyticAt ?_ hAan; rw [hA0]; exact hF
  have hG' : MeromorphicAt (Gm ∘ A) 0 := by
    refine MeromorphicAt.comp_analyticAt ?_ hAan; rw [hA0]; exact hG
  have hAr : ∀ u : ℝ, A (u : ℂ) = ((e + σ * u : ℝ) : ℂ) := fun u => by simp [hA]
  -- nonnegativity of the orders of `F^m G`
  have hK : ∀ m : ℕ, 0 ≤ meromorphicOrderAt ((Fm ∘ A) ^ m * (Gm ∘ A)) 0 := by
    intro m
    have hKm : MeromorphicAt ((Fm ∘ A) ^ m * (Gm ∘ A)) 0 := (hF'.pow m).mul hG'
    have hi : IntegrableOn (fun u : ℝ => ((Fm ∘ A) ^ m * (Gm ∘ A)) (u : ℂ)) (Ioo 0 δ) := by
      refine (hint m).congr_fun (fun u hu => ?_) measurableSet_Ioo
      obtain ⟨h1, h2⟩ := heq u hu.1 hu.2
      simp only [Pi.mul_apply, Pi.pow_apply, Function.comp_apply, hAr, h1, h2]
    obtain ⟨g, hg, hge⟩ := analytic_of_meromorphic_integrable hKm hδ hi
    exact hKm.meromorphicOrderAt_nonneg_iff.2 ⟨g, hg, hge.mono fun z hz => hz.symm⟩
  have hGtop : meromorphicOrderAt (Gm ∘ A) 0 ≠ ⊤ := by
    intro htop
    rw [meromorphicOrderAt_eq_top_iff] at htop
    have h1 := partE_tendsto_ofReal.eventually htop
    refine hne ?_
    filter_upwards [h1, Ioo_mem_nhdsGT hδ] with u hu huδ
    intro hne'
    apply hne'
    rw [← (heq u huδ.1 huδ.2).2, ← hAr]; exact hu
  have hFnn : 0 ≤ meromorphicOrderAt (Fm ∘ A) 0 := by
    by_contra hneg
    push Not at hneg
    obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.1 hGtop
    have hFt : meromorphicOrderAt (Fm ∘ A) 0 ≠ ⊤ := fun h => by rw [h] at hneg; simp at hneg
    obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.1 hFt
    rw [← hk] at hneg
    have hk1 : k ≤ -1 := by
      have : k < 0 := by exact_mod_cast hneg
      omega
    have := hK (n.toNat + 1)
    rw [meromorphicOrderAt_mul (hF'.pow _) hG', meromorphicOrderAt_pow hF', ← hk, ← hn] at this
    have h2 : (0 : ℤ) ≤ ((n.toNat + 1 : ℕ) : ℤ) * k + n := by exact_mod_cast this
    have h3 : ((n.toNat + 1 : ℕ) : ℤ) * k ≤ ((n.toNat + 1 : ℕ) : ℤ) * (-1) :=
      mul_le_mul_of_nonneg_left hk1 (by positivity)
    have h4 := Int.self_le_toNat n
    push_cast at h2 h3
    omega
  obtain ⟨F1, hF1, hF1e⟩ := hF'.meromorphicOrderAt_nonneg_iff.1 hFnn
  have hGnn : 0 ≤ meromorphicOrderAt (Gm ∘ A) 0 := by
    have := hK 0
    simpa using this
  obtain ⟨G1, hG1, hG1e⟩ := hG'.meromorphicOrderAt_nonneg_iff.1 hGnn
  set B : ℂ → ℂ := fun z => (σ : ℂ) * (z - e) with hB
  have hBe : B e = 0 := by simp [hB]
  have hBan : AnalyticAt ℂ B (e : ℂ) := analyticAt_const.mul (analyticAt_id.sub analyticAt_const)
  have hBt : Tendsto B (𝓝[≠] (e : ℂ)) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have := hBan.continuousAt.tendsto
      rw [hBe] at this
      exact this.mono_left nhdsWithin_le_nhds
    · exact eventually_nhdsWithin_of_forall fun z hz =>
        mul_ne_zero hσ0 (sub_ne_zero.2 hz)
  have hAB : ∀ z, A (B z) = z := fun z => by
    simp only [hA, hB]; rw [← mul_assoc, hσσ]; ring
  refine ⟨F1 ∘ B, G1 ∘ B, ?_, ?_, ?_⟩
  · exact AnalyticAt.comp (by rw [hBe]; exact hF1) hBan
  · exact AnalyticAt.comp (by rw [hBe]; exact hG1) hBan
  · filter_upwards [hBt.eventually hF1e, hBt.eventually hG1e] with z h1 h2
    simp only [Function.comp_apply] at h1 h2 ⊢
    rw [← h1, ← h2, hAB]
    exact ⟨rfl, rfl⟩

theorem integrableOn_comp_affine {e σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {f : ℝ → ℂ} {s : Set ℝ}
    (hs : MeasurableSet s) (h : IntegrableOn f ((fun u => e + σ * u) '' s)) :
    IntegrableOn (fun u => f (e + σ * u)) s := by
  have hσ0 : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  have habs : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have h1 := (integrableOn_image_iff_integrableOn_abs_deriv_smul (f := fun u => e + σ * u)
    (f' := fun _ => σ * 1) hs
    (fun x _ => (((hasDerivAt_id x).const_mul σ).const_add e).hasDerivWithinAt)
    (fun x _ y _ hxy => by simpa [hσ0] using hxy) f).1 h
  simpa [habs] using h1

/-- **An analytic arc from a parametrised piece.**  `φ₀`, `ρ₀` on the open parameter interval,
with holomorphic extensions at interior points, meromorphic at the two ends, all `φ₀^m ρ₀`
integrable, `ρ₀ ≢ 0`, `φ₀` non-constant, and `ρ₀/φ₀'` a root of `p(φ₀, ·)`. -/
theorem exists_arc {a b : ℝ} (hab : a < b) {φ0 ρ0 : ℝ → ℂ} {p : ℂ[X][X]}
    (hφ : ∀ u ∈ Ioo a b, CxAn φ0 u) (hρ : ∀ u ∈ Ioo a b, CxAn ρ0 u)
    (hma : ∃ Fm Gm : ℂ → ℂ, MeromorphicAt Fm (a : ℂ) ∧ MeromorphicAt Gm (a : ℂ) ∧
      ∀ᶠ u : ℝ in 𝓝[>] a, Fm (u : ℂ) = φ0 u ∧ Gm (u : ℂ) = ρ0 u)
    (hmb : ∃ Fm Gm : ℂ → ℂ, MeromorphicAt Fm (b : ℂ) ∧ MeromorphicAt Gm (b : ℂ) ∧
      ∀ᶠ u : ℝ in 𝓝[<] b, Fm (u : ℂ) = φ0 u ∧ Gm (u : ℂ) = ρ0 u)
    (hint : ∀ m : ℕ, IntegrableOn (fun u => φ0 u ^ m * ρ0 u) (Ioo a b))
    (hne : ∃ u ∈ Ioo a b, ρ0 u ≠ 0)
    (hp : ∀ u ∈ Ioo a b, deriv φ0 u ≠ 0 → (spec p (φ0 u)).eval (ρ0 u / deriv φ0 u) = 0)
    (hd : ∃ u ∈ Ioo a b, deriv φ0 u ≠ 0) :
    ∃ φ ρ : ℂ → ℂ, ArcData φ ρ a b p ∧
      {x : ℝ | x ∈ Icc a b ∧ deriv φ (x : ℂ) = 0}.Finite ∧
      ∀ m : ℕ, ∫ u in a..b, φ (u : ℂ) ^ m * ρ (u : ℂ) = ∫ u in Ioo a b, φ0 u ^ m * ρ0 u := by
  -- `ρ₀` does not vanish identically near any point of the interval
  have hnz : ∀ x₁ ∈ Ioo a b, ¬ (ρ0 =ᶠ[𝓝 x₁] 0) := fun x₁ hx₁ h0 => by
    obtain ⟨u, hu, hu0⟩ := hne
    exact hu0 (cxAn_eq_zero isPreconnected_Ioo hρ hx₁ h0 u hu)
  -- the left end
  have endA : ∃ F G : ℂ → ℂ, AnalyticAt ℂ F (a : ℂ) ∧ AnalyticAt ℂ G (a : ℂ) ∧
      (∀ᶠ u : ℝ in 𝓝[>] a, F (u : ℂ) = φ0 u) ∧ ∀ᶠ u : ℝ in 𝓝[>] a, G (u : ℂ) = ρ0 u := by
    obtain ⟨Fm, Gm, hFm, hGm, he⟩ := hma
    obtain ⟨c, hc, hcs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 he
    set δ := min (c - a) (b - a) with hδ
    have hδ0 : 0 < δ := lt_min (sub_pos.2 hc) (sub_pos.2 hab)
    have himg : (fun u : ℝ => a + 1 * u) '' Ioo 0 δ ⊆ Ioo a b := by
      rintro _ ⟨u, hu, rfl⟩
      have := hu.2.trans_le (min_le_right _ _)
      constructor <;> dsimp only <;> linarith [hu.1]
    obtain ⟨F, G, hF, hG, hFG⟩ := endpoint_ext (e := a) (σ := 1) (Or.inl rfl) hδ0 hFm hGm
      (φ0 := φ0) (ρ0 := ρ0)
      (fun u h0 h1 => hcs ⟨by linarith, by linarith [h1.trans_le (min_le_left _ _)]⟩)
      (fun m => integrableOn_comp_affine (f := fun u => φ0 u ^ m * ρ0 u) (Or.inl rfl)
        measurableSet_Ioo ((hint m).mono_set himg))
      (by
        by_contra hcon
        rw [not_frequently] at hcon
        simp only [not_not] at hcon
        obtain ⟨η, hη, hηs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hcon
        have hη0 : (0 : ℝ) < η := hη
        set μ := min η (b - a) with hμ
        have hμ0 : 0 < μ := lt_min hη0 (sub_pos.2 hab)
        refine hnz (a + μ / 2) ⟨by linarith, by linarith [min_le_right η (b - a)]⟩ ?_
        filter_upwards [Ioo_mem_nhds (show a < a + μ / 2 by linarith)
          (show a + μ / 2 < a + μ by linarith)] with y hy
        have := hηs (show y - a ∈ Ioo 0 η from
          ⟨by linarith [hy.1], by linarith [hy.2, min_le_left η (b - a)]⟩)
        simpa using this)
    have hFG' := (tendsto_ofReal_nhdsNE a).eventually hFG
    have hFG'' := hFG'.filter_mono (nhdsWithin_mono a fun u (hu : a < u) => hu.ne')
    refine ⟨F, G, hF, hG, ?_, ?_⟩
    · filter_upwards [hFG'', he] with u h1 h2 using h1.1.trans h2.1
    · filter_upwards [hFG'', he] with u h1 h2 using h1.2.trans h2.2
  -- the right end
  have endB : ∃ F G : ℂ → ℂ, AnalyticAt ℂ F (b : ℂ) ∧ AnalyticAt ℂ G (b : ℂ) ∧
      (∀ᶠ u : ℝ in 𝓝[<] b, F (u : ℂ) = φ0 u) ∧ ∀ᶠ u : ℝ in 𝓝[<] b, G (u : ℂ) = ρ0 u := by
    obtain ⟨Fm, Gm, hFm, hGm, he⟩ := hmb
    obtain ⟨c, hc, hcs⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 he
    set δ := min (b - c) (b - a) with hδ
    have hδ0 : 0 < δ := lt_min (sub_pos.2 hc) (sub_pos.2 hab)
    have himg : (fun u : ℝ => b + (-1) * u) '' Ioo 0 δ ⊆ Ioo a b := by
      rintro _ ⟨u, hu, rfl⟩
      have := hu.2.trans_le (min_le_right _ _)
      constructor <;> dsimp only <;> linarith [hu.1]
    obtain ⟨F, G, hF, hG, hFG⟩ := endpoint_ext (e := b) (σ := -1) (Or.inr rfl) hδ0 hFm hGm
      (φ0 := φ0) (ρ0 := ρ0)
      (fun u h0 h1 => hcs ⟨by linarith [h1.trans_le (min_le_left _ _)], by linarith⟩)
      (fun m => integrableOn_comp_affine (f := fun u => φ0 u ^ m * ρ0 u) (Or.inr rfl)
        measurableSet_Ioo ((hint m).mono_set himg))
      (by
        by_contra hcon
        rw [not_frequently] at hcon
        simp only [not_not] at hcon
        obtain ⟨η, hη, hηs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hcon
        have hη0 : (0 : ℝ) < η := hη
        set μ := min η (b - a) with hμ
        have hμ0 : 0 < μ := lt_min hη0 (sub_pos.2 hab)
        refine hnz (b - μ / 2) ⟨by linarith [min_le_right η (b - a)], by linarith⟩ ?_
        filter_upwards [Ioo_mem_nhds (show b - μ < b - μ / 2 by linarith)
          (show b - μ / 2 < b by linarith)] with y hy
        have := hηs (show b - y ∈ Ioo 0 η from
          ⟨by linarith [hy.2], by linarith [hy.1, min_le_left η (b - a)]⟩)
        simpa using this)
    have hFG' := (tendsto_ofReal_nhdsNE b).eventually hFG
    have hFG'' := hFG'.filter_mono (nhdsWithin_mono b fun u (hu : u < b) => hu.ne)
    refine ⟨F, G, hF, hG, ?_, ?_⟩
    · filter_upwards [hFG'', he] with u h1 h2 using h1.1.trans h2.1
    · filter_upwards [hFG'', he] with u h1 h2 using h1.2.trans h2.2
  obtain ⟨Fa, Ga, hFa, hGa, hFae, hGae⟩ := endA
  obtain ⟨Fb, Gb, hFb, hGb, hFbe, hGbe⟩ := endB
  obtain ⟨φ, hφan, hφeq⟩ := glue_ends hab hφ hFa hFb hFae hFbe
  obtain ⟨ρ, hρan, hρeq⟩ := glue_ends hab hρ hGa hGb hGae hGbe
  have hderiv : ∀ u ∈ Ioo a b, deriv φ (u : ℂ) = deriv φ0 u := by
    intro u hu
    have h2 : HasDerivAt (fun t : ℝ => φ (t : ℂ)) (deriv φ (u : ℂ)) u :=
      (hφan u (Ioo_subset_Icc_self hu)).differentiableAt.hasDerivAt.comp_ofReal
    have h3 : φ0 =ᶠ[𝓝 u] fun t : ℝ => φ (t : ℂ) := by
      filter_upwards [Ioo_mem_nhds hu.1 hu.2] with t ht using (hφeq t ht).symm
    exact ((h2.congr_of_eventuallyEq h3).deriv).symm
  have hfreq : ∀ x ∈ Icc a b, ∃ᶠ t in 𝓝[≠] x, t ∈ Ioo a b := by
    intro x hx
    rcases lt_or_eq_of_le hx.2 with hxb | hxb
    · have h1 : ∀ᶠ t in 𝓝[>] x, t ∈ Ioo a b := by
        filter_upwards [Ioo_mem_nhdsGT hxb] with t ht using ⟨hx.1.trans_lt ht.1, ht.2⟩
      exact (h1.frequently).filter_mono (nhdsWithin_mono x fun u (hu : x < u) => hu.ne')
    · have hax : a < x := hxb ▸ hab
      have h1 : ∀ᶠ t in 𝓝[<] x, t ∈ Ioo a b := by
        filter_upwards [Ioo_mem_nhdsLT hax] with t ht using ⟨ht.1, ht.2.trans_le hx.2⟩
      exact (h1.frequently).filter_mono (nhdsWithin_mono x fun u (hu : u < x) => hu.ne)
  refine ⟨φ, ρ, ⟨hab.le, hφan, hρan, fun x hx hdx => ?_⟩, ?_, fun m => ?_⟩
  · have hE : AnalyticAt ℂ (fun z => (spec p (φ z)).eval (ρ z / deriv φ z)) (x : ℂ) :=
      AnalyticAt.comp (g := fun y : ℂ × ℂ => (spec p y.1).eval y.2)
        (f := fun z => (φ z, ρ z / deriv φ z)) (analyticAt_spec_eval _)
        ((hφan x hx).prod ((hρan x hx).div (hφan x hx).deriv hdx))
    rcases hE.eventually_eq_zero_or_eventually_ne_zero with h | h
    · exact h
    · exfalso
      have hdne : ∀ᶠ t : ℝ in 𝓝[≠] x, deriv φ (t : ℂ) ≠ 0 :=
        ((Complex.continuous_ofReal.continuousAt (x := x)).eventually
          ((hφan x hx).deriv.continuousAt.eventually_ne hdx)).filter_mono nhdsWithin_le_nhds
      have h1 := (tendsto_ofReal_nhdsNE x).eventually h
      obtain ⟨t, ⟨htI, htd⟩, htE⟩ := (((hfreq x hx).and_eventually hdne).and_eventually h1).exists
      apply htE
      rw [hφeq t htI, hρeq t htI, hderiv t htI]
      exact hp t htI (by rwa [← hderiv t htI])
  · rcases crit_finite_or_deriv_eq_zero hφan with h | h
    · exact h
    · obtain ⟨u, hu, hu0⟩ := hd
      exact absurd (h u (Ioo_subset_Icc_self hu)) (by rwa [hderiv u hu])
  · rw [intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo fun u hu => by
      simp only [hφeq u hu, hρeq u hu]

end SemialgMoments.OneVar
