module

public import SemialgMoments.ThmE.Analytic.Global
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# Global functions from continuation on a star-shaped domain

The star-shaped version of `ThmE/Analytic/Global.lean`: if a germ at `w₀` continues along every
path in an open set `D` which is star-shaped with respect to `w₀`, it is the germ of a holomorphic
function on `D`, and every continuation along a path in `D` ends with its germ
(`exists_globalS`). Two paths in `D` with the same endpoints are homotopic in `D`, since `D` is
contractible (`end_eq_of_star`).
-/

@[expose] public section
noncomputable section

open Filter Topology Set unitInterval
open scoped Classical

namespace SemialgMoments.ThmE.Analytic

open SemialgMoments.Monodromy

variable {D : Set ℂ} {w₀ : ℂ} {g : ℂ → ℂ}

theorem star_seg_mem (hD : StarConvex ℝ w₀ D) {b : ℂ} (hb : b ∈ D) (t : I) : seg w₀ b t ∈ D := by
  rw [seg_apply]
  have := hD hb (sub_nonneg.2 t.2.2) t.2.1 (by ring : (1 - (t : ℝ)) + t = 1)
  convert this using 1
  simp only [Complex.real_smul]
  push_cast
  ring

/-- Continuations along two paths in a star-shaped domain with the same endpoints end with the
same germ. -/
theorem end_eq_of_star (hD : StarConvex ℝ w₀ D) (hw₀ : w₀ ∈ D) (hg : ContIn D w₀ g) {x : ℂ}
    {δ₁ δ₂ : Path w₀ x} (h₁ : ∀ t, δ₁ t ∈ D) (h₂ : ∀ t, δ₂ t ∈ D) {G₁ G₂ : I → ℂ → ℂ}
    (hG₁ : IsContinuation δ₁ G₁) (hG₂ : IsContinuation δ₂ G₂) (h01 : G₁ 0 =ᶠ[𝓝 w₀] g)
    (h02 : G₂ 0 =ᶠ[𝓝 w₀] g) : G₁ 1 =ᶠ[𝓝 x] G₂ 1 := by
  haveI : ContractibleSpace D := hD.contractibleSpace ⟨w₀, hw₀⟩
  have hx : x ∈ D := by simpa using h₁ 1
  let p₁ : Path (⟨w₀, hw₀⟩ : D) ⟨x, hx⟩ :=
    ⟨⟨fun t => ⟨δ₁ t, h₁ t⟩, by fun_prop⟩, Subtype.ext (by simp), Subtype.ext (by simp)⟩
  let p₂ : Path (⟨w₀, hw₀⟩ : D) ⟨x, hx⟩ :=
    ⟨⟨fun t => ⟨δ₂ t, h₂ t⟩, by fun_prop⟩, Subtype.ext (by simp), Subtype.ext (by simp)⟩
  obtain ⟨K⟩ := SimplyConnectedSpace.paths_homotopic p₁ p₂
  let H : I × I → ℂ := fun q => (K q : ℂ)
  have hH : Continuous H := continuous_subtype_val.comp K.continuous
  have hK0 : ∀ s, H (s, 0) = w₀ := fun s => by
    have := K.source s
    simp only [H]; rw [this]
  have hK1 : ∀ s, H (s, 1) = x := fun s => by
    have := K.target s
    simp only [H]; rw [this]
  have hp : ∀ s, ∃ F : I → ℂ → ℂ, IsContinuation (fun t => H (s, t)) F ∧ F 0 =ᶠ[𝓝 w₀] g := by
    intro s
    exact hg x (mkPath (fun t => H (s, t)) (by fun_prop) (hK0 s) (hK1 s)) (fun t => (K (s, t)).2)
  choose F hF hF0 using hp
  have hm := monodromy_theorem hH hF (fun s => by rw [hK0, hK0]) (fun s => by rw [hK1, hK1])
    (fun s => by rw [hK0]; exact (hF0 s).trans (hF0 0).symm) 1
  rw [hK1] at hm
  have hp0 : (fun t => H (0, t)) = δ₁ := by
    funext t; simp only [H]; rw [K.apply_zero]; rfl
  have hp1 : (fun t => H (1, t)) = δ₂ := by
    funext t; simp only [H]; rw [K.apply_one]; rfl
  have a1 := (hF 1).congr_path hp1
  have a0 := (hF 0).congr_path hp0
  have b2 : F 1 1 =ᶠ[𝓝 x] G₂ 1 := by
    have := a1.eventuallyEq δ₂.continuous hG₂ (t₀ := 0) (by simpa using (hF0 1).trans h02.symm) 1
    simpa using this
  have b1 : F 0 1 =ᶠ[𝓝 x] G₁ 1 := by
    have := a0.eventuallyEq δ₁.continuous hG₁ (t₀ := 0) (by simpa using (hF0 0).trans h01.symm) 1
    simpa using this
  exact b1.symm.trans (hm.symm.trans b2)

/-- The germ at `w` obtained along the segment from `w₀`. -/
def segGermS (hg : ContIn D w₀ g) (hD : StarConvex ℝ w₀ D) (hw₀ : w₀ ∈ D) {w : ℂ} (hw : w ∈ D) :
    I → ℂ → ℂ :=
  Classical.choose (hg w (seg w₀ w) (star_seg_mem hD hw))

theorem segGermS_spec (hg : ContIn D w₀ g) (hD : StarConvex ℝ w₀ D) (hw₀ : w₀ ∈ D) {w : ℂ} (hw : w ∈ D) :
    IsContinuation (seg w₀ w) (segGermS hg hD hw₀ hw) ∧ segGermS hg hD hw₀ hw 0 =ᶠ[𝓝 w₀] g :=
  Classical.choose_spec (hg w (seg w₀ w) (star_seg_mem hD hw))

/-- The segment germs near `w₁` agree with the germ at `w₁`. -/
theorem segGermS_local (hg : ContIn D w₀ g) (hD : StarConvex ℝ w₀ D) (hDo : IsOpen D) (hw₀ : w₀ ∈ D)
    {w₁ : ℂ} (hw₁ : w₁ ∈ D) :
    ∀ᶠ w in 𝓝 w₁, ∀ hw : w ∈ D,
      segGermS hg hD hw₀ hw 1 =ᶠ[𝓝 w] segGermS hg hD hw₀ hw₁ 1 := by
  obtain ⟨hG₁, hG₁0⟩ := segGermS_spec hg hD hw₀ hw₁
  set G₁ := segGermS hg hD hw₀ hw₁
  obtain ⟨ρ, hρ, hball⟩ := (by simpa using hG₁.analyticAt 1 :
    AnalyticAt ℂ (G₁ 1) w₁).exists_ball_analyticOnNhd
  obtain ⟨ε, hε, hεD⟩ := Metric.isOpen_iff.1 hDo w₁ hw₁
  filter_upwards [Metric.ball_mem_nhds w₁ (lt_min hρ hε)] with w hwb hw
  have hwρ : w ∈ Metric.ball w₁ ρ := Metric.ball_subset_ball (min_le_left _ _) hwb
  -- the segment from `w` to `w₁` lies in the ball
  have hsegB : ∀ t, seg w w₁ t ∈ Metric.ball w₁ ρ := fun t =>
    seg_mem (convex_ball w₁ ρ) hwρ (Metric.mem_ball_self hρ) t
  -- the piecewise linear homotopy `w₀ → z_s → w₁`, `z_s = w₁ + s (w - w₁)`
  let z : I → ℂ := fun s => w₁ + (s : ℝ) * (w - w₁)
  let H : I × I → ℂ := fun p =>
    if (p.2 : ℝ) ≤ 1 / 2 then w₀ + (2 * (p.2 : ℝ)) * (z p.1 - w₀)
    else z p.1 + (2 * (p.2 : ℝ) - 1) * (w₁ - z p.1)
  have hH : Continuous H := by
    refine Continuous.if_le (by fun_prop) (by fun_prop) (by fun_prop) continuous_const ?_
    intro p hp
    simp only [hp]
    push_cast
    ring
  have hzD : ∀ s, z s ∈ Metric.ball w₁ (min ρ ε) := fun s =>
    seg_mem (convex_ball w₁ _) (Metric.mem_ball_self (lt_min hρ hε)) hwb s
  have hHD : ∀ s t, H (s, t) ∈ D := by
    intro s t
    have hz := hεD (Metric.ball_subset_ball (min_le_right _ _) (hzD s))
    simp only [H]
    split_ifs with ht
    · have := star_seg_mem hD hz ⟨2 * t, by constructor <;> nlinarith [t.2.1]⟩
      simpa [seg_apply] using this
    · have h1 := seg_mem (convex_ball w₁ (min ρ ε)) (hzD s) (Metric.mem_ball_self (lt_min hρ hε))
        ⟨2 * t - 1, by constructor <;> nlinarith [t.2.2]⟩
      have := hεD (Metric.ball_subset_ball (min_le_right _ _) h1)
      simpa [seg_apply] using this
  have hp : ∀ s, ∃ F : I → ℂ → ℂ, IsContinuation (fun t => H (s, t)) F ∧ F 0 =ᶠ[𝓝 w₀] g := by
    intro s
    have h0 : H (s, 0) = w₀ := by simp [H]
    have h1 : H (s, 1) = w₁ := by norm_num [H]
    exact hg w₁ (mkPath (fun t => H (s, t)) (by fun_prop) h0 h1) (fun t => hHD s t)
  choose F hF hF0 using hp
  have h00 : H (0, 0) = w₀ := by simp [H]
  have h01 : H (0, 1) = w₁ := by norm_num [H]
  have hm := monodromy_theorem hH hF (fun s => by simp [H]) (fun s => by norm_num [H])
    (fun s => by rw [h00]; exact (hF0 s).trans (hF0 0).symm) 1
  rw [h01] at hm
  -- halves of the paths
  let φ₁ : I → I := fun t => ⟨(t : ℝ) / 2, by constructor <;> nlinarith [t.2.1, t.2.2]⟩
  let φ₂ : I → I := fun t => ⟨(1 + (t : ℝ)) / 2, by constructor <;> nlinarith [t.2.1, t.2.2]⟩
  have hφ₁ : Continuous φ₁ := by fun_prop
  have hφ₂ : Continuous φ₂ := by fun_prop
  have first : ∀ s, (fun t => H (s, t)) ∘ φ₁ = seg w₀ (z s) := by
    intro s; funext t
    simp only [Function.comp_apply, H, φ₁, seg_apply]
    rw [ite_eq_left (by linarith [t.2.2])]
    push_cast
    ring
  have second : ∀ s, (fun t => H (s, t)) ∘ φ₂ = seg (z s) w₁ := by
    intro s; funext t
    simp only [Function.comp_apply, H, φ₂, seg_apply]
    split_ifs with ht
    · have h0 : (t : ℝ) = 0 := by linarith [t.2.1]
      rw [h0]; push_cast; ring
    · push_cast; ring
  have eφ : φ₂ 0 = φ₁ 1 := Subtype.ext (by simp [φ₁, φ₂])
  have eφ0 : φ₁ 0 = 0 := Subtype.ext (by simp [φ₁])
  have eφ1 : φ₂ 1 = 1 := Subtype.ext (by norm_num [φ₂])
  -- at `s = 0` the second half is the constant path at `w₁`
  have hs0 : F 0 1 =ᶠ[𝓝 w₁] G₁ 1 := by
    have hc : IsContinuation (fun _ : I => w₁) (F 0 ∘ φ₂) :=
      ((hF 0).comp hφ₂).congr_path (by rw [second 0]; funext t; simp [z, seg_apply])
    have := hc.const_path 1
    simp only [Function.comp_apply, eφ1, eφ] at this
    refine this.trans ?_
    have hf1 : IsContinuation (seg w₀ w₁) (F 0 ∘ φ₁) :=
      ((hF 0).comp hφ₁).congr_path (by rw [first 0]; funext t; simp [seg_apply, z])
    have := hf1.eventuallyEq (seg w₀ w₁).continuous hG₁ (t₀ := 0)
      (by simp only [Function.comp_apply, eφ0]; simpa using (hF0 0).trans hG₁0.symm) 1
    simpa using this
  -- at `s = 1`: the first half is the segment to `w`
  have hz1 : z 1 = w := by simp [z]
  obtain ⟨hGw, hGw0⟩ := segGermS_spec hg hD hw₀ hw
  have hf1 : IsContinuation (seg w₀ w) (F 1 ∘ φ₁) :=
    ((hF 1).comp hφ₁).congr_path (by rw [first 1, hz1])
  have hmid : (F 1 ∘ φ₁) 1 =ᶠ[𝓝 w] segGermS hg hD hw₀ hw 1 := by
    have := hf1.eventuallyEq (seg w₀ w).continuous hGw (t₀ := 0)
      (by simp only [Function.comp_apply, eφ0]; simpa using (hF0 1).trans hGw0.symm) 1
    simpa using this
  -- the second half at `s = 1` ends at `G₁ 1`, and so does the constant family of `G₁ 1`
  have hf2 : IsContinuation (seg w w₁) (F 1 ∘ φ₂) :=
    ((hF 1).comp hφ₂).congr_path (by rw [second 1, hz1])
  have hconst : IsContinuation (seg w w₁) (fun _ => G₁ 1) :=
    ⟨fun t => hball _ (hsegB t), fun _ => Eventually.of_forall fun _ => EventuallyEq.rfl⟩
  have hend : (F 1 ∘ φ₂) 1 =ᶠ[𝓝 (seg w w₁ 1)] G₁ 1 := by
    simp only [Function.comp_apply, eφ1, (seg w w₁).target]
    exact hm.trans hs0
  have hback := hf2.eventuallyEq (seg w w₁).continuous hconst (t₀ := 1) hend 0
  simp only [Function.comp_apply, eφ, (seg w w₁).source] at hback
  exact hmid.symm.trans hback

/-- **Global function.** A germ which continues along every path in a convex open set is the
germ of a holomorphic function there, and every continuation ends with its germ. -/
theorem exists_globalS (hD : StarConvex ℝ w₀ D) (hDo : IsOpen D) (hw₀ : w₀ ∈ D) (hg : ContIn D w₀ g) :
    ∃ u : ℂ → ℂ, AnalyticOnNhd ℂ u D ∧ u =ᶠ[𝓝 w₀] g ∧
      ∀ (x : ℂ) (δ : Path w₀ x), (∀ t, δ t ∈ D) → ∀ G : I → ℂ → ℂ, IsContinuation δ G →
        G 0 =ᶠ[𝓝 w₀] g → G 1 =ᶠ[𝓝 x] u := by
  let u : ℂ → ℂ := fun w => if hw : w ∈ D then segGermS hg hD hw₀ hw 1 w else 0
  have hu : ∀ w₁ (hw₁ : w₁ ∈ D), u =ᶠ[𝓝 w₁] segGermS hg hD hw₀ hw₁ 1 := by
    intro w₁ hw₁
    filter_upwards [segGermS_local hg hD hDo hw₀ hw₁, hDo.mem_nhds hw₁] with w h hw
    simp only [u, dite_eq_left hw]
    exact (h hw).self_of_nhds
  refine ⟨u, fun w hw => ?_, ?_, fun x δ hδ G hG h0 => ?_⟩
  · have := (segGermS_spec hg hD hw₀ hw).1.analyticAt 1
    simp only [(seg w₀ w).target] at this
    exact this.congr (hu w hw).symm
  · refine (hu w₀ hw₀).trans ?_
    obtain ⟨hG, hG0⟩ := segGermS_spec hg hD hw₀ hw₀
    have hc : IsContinuation (fun _ : I => w₀) (segGermS hg hD hw₀ hw₀) :=
      hG.congr_path (by funext t; simp [seg_apply])
    exact (hc.const_path 1).trans hG0
  · have hx : x ∈ D := by simpa using hδ 1
    obtain ⟨hS, hS0⟩ := segGermS_spec hg hD hw₀ hx
    exact (end_eq_of_star hD hw₀ hg hδ (star_seg_mem hD hx) hG hS h0 hS0).trans (hu x hx).symm

end SemialgMoments.ThmE.Analytic
