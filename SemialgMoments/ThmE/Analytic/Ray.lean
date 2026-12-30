module

public import SemialgMoments.ThmE.Analytic.ModelField

/-!
# Continuation along the ray towards `0`

Let `t₀ = τ > 0` and suppose the segment `(0, τ]` avoids `S`. `ctr s φ` is the germ at `s ∈ (0, τ]`
of the continuation of `φ ∈ O` along the segment from `τ` to `s`. It is an injective ring
homomorphism `O → Germ (𝓝 s) ℂ` (`ctrHom`, `ctr_injective`), independent of the path inside the
segment (`ctr_spec`). A relation `ctr s b · f = ctr s a` with `f` holomorphic on `[s₁, s]` moves to
`s₁` (`ctr_move`).
-/

@[expose] public section
noncomputable section

open Filter Topology Set Metric Complex unitInterval
open scoped Classical

namespace SemialgMoments.ThmE.Analytic

open SemialgMoments.Monodromy

variable {S : Set ℂ} {τ : ℝ} (hray : ∀ s : ℝ, 0 < s → s ≤ τ → (s : ℂ) ∉ S)

/-- The part `[s₁, τ]` of the real axis. -/
def strip (τ s₁ : ℝ) : Set ℂ := {z | z.im = 0 ∧ s₁ ≤ z.re ∧ z.re ≤ τ}

theorem convex_strip (τ s₁ : ℝ) : Convex ℝ (strip τ s₁) := by
  have h1 : Convex ℝ {z : ℂ | z.im = 0} := by
    have : {z : ℂ | z.im = 0} = Complex.imLm ⁻¹' {0} := rfl
    rw [this]; exact (convex_singleton _).linear_preimage _
  have h2 : Convex ℝ {z : ℂ | s₁ ≤ z.re} := convex_halfSpace_re_ge s₁
  have h3 : Convex ℝ {z : ℂ | z.re ≤ τ} := convex_halfSpace_re_le τ
  have : strip τ s₁ = {z : ℂ | z.im = 0} ∩ ({z : ℂ | s₁ ≤ z.re} ∩ {z : ℂ | z.re ≤ τ}) := by
    ext z; simp [strip]
  rw [this]; exact h1.inter (h2.inter h3)

include hray in
theorem strip_avoid {s₁ : ℝ} (hs₁ : 0 < s₁) {z : ℂ} (hz : z ∈ strip τ s₁) : z ∉ S := by
  have : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [hz.1])
  rw [this]
  exact hray z.re (lt_of_lt_of_le hs₁ hz.2.1) hz.2.2

theorem seg_mem_strip {s₁ a b : ℝ} (ha : s₁ ≤ a) (ha' : a ≤ τ) (hb : s₁ ≤ b) (hb' : b ≤ τ)
    (t : I) : seg (a : ℂ) (b : ℂ) t ∈ strip τ s₁ := by
  rw [seg_apply]
  have h0 := t.2.1
  have h1 := t.2.2
  refine ⟨by simp, ?_, ?_⟩ <;> simp only [add_re, ofReal_re, mul_re, ofReal_im, sub_re, sub_im,
    zero_mul, sub_zero] <;> nlinarith

/-- The segment from `τ` to `s`. -/
def ray (τ s : ℝ) : Path (τ : ℂ) (s : ℂ) := seg (τ : ℂ) (s : ℂ)

variable {s : ℝ} (hs : 0 < s) (hsτ : s ≤ τ)

include hray hs hsτ in
theorem ray_avoid : ∀ t, ray τ s t ∉ S := fun t =>
  strip_avoid hray hs (seg_mem_strip hsτ le_rfl le_rfl hsτ t)

/-- A continuation of `φ` along the ray. -/
def ctrF (φ : O S (τ : ℂ)) : I → ℂ → ℂ :=
  Classical.choose ((rep_cont φ).2 (s : ℂ) (ray τ s) (ray_avoid hray hs hsτ))

theorem ctrF_spec (φ : O S (τ : ℂ)) :
    IsContinuation (ray τ s) (ctrF hray hs hsτ φ) ∧ ctrF hray hs hsτ φ 0 =ᶠ[𝓝 (τ : ℂ)] rep φ :=
  Classical.choose_spec ((rep_cont φ).2 (s : ℂ) (ray τ s) (ray_avoid hray hs hsτ))

/-- The germ at `s` of the continuation along the ray. -/
def ctr (φ : O S (τ : ℂ)) : Germ (𝓝 (s : ℂ)) ℂ := (ctrF hray hs hsτ φ 1 : ℂ → ℂ)

include hray in
theorem contIn_strip {s₁ : ℝ} (hs₁ : 0 < s₁) (φ : O S (τ : ℂ)) :
    ContIn (strip τ s₁) (τ : ℂ) (rep φ) := fun x δ hδ =>
  (rep_cont φ).2 x δ fun t => strip_avoid hray hs₁ (hδ t)

/-- **Path independence inside the segment.** -/
theorem ctr_spec {s₁ : ℝ} (hs₁ : 0 < s₁) (h1s : s₁ ≤ s) (φ : O S (τ : ℂ))
    (δ : Path (τ : ℂ) (s : ℂ)) (hδ : ∀ t, δ t ∈ strip τ s₁) {G : I → ℂ → ℂ}
    (hG : IsContinuation δ G) (hG0 : G 0 =ᶠ[𝓝 (τ : ℂ)] rep φ) :
    ((G 1 : ℂ → ℂ) : Germ (𝓝 (s : ℂ)) ℂ) = ctr hray hs hsτ φ := by
  obtain ⟨hF, hF0⟩ := ctrF_spec hray hs hsτ φ
  apply Germ.coe_eq.2
  exact end_eq_of_convex (convex_strip τ s₁) (contIn_strip hray hs₁ φ) hδ
    (fun t => seg_mem_strip (le_trans h1s hsτ) le_rfl h1s hsτ t) hG hF hG0 hF0

include hsτ in
theorem ray_mem_strip (t : I) : ray τ s t ∈ strip τ s :=
  seg_mem_strip hsτ le_rfl le_rfl hsτ t

/-- `ctr` as a ring homomorphism. -/
def ctrHom : O S (τ : ℂ) →+* Germ (𝓝 (s : ℂ)) ℂ where
  toFun := ctr hray hs hsτ
  map_one' := by
    have h := ctr_spec hray hs hsτ hs le_rfl 1 (ray τ s) (ray_mem_strip hsτ)
      (isContinuation_const (f := 1) fun _ => analyticAt_const)
      (Germ.coe_eq.1 (rep_coe 1)).symm
    rw [← h]; rfl
  map_mul' φ ψ := by
    obtain ⟨h1, h10⟩ := ctrF_spec hray hs hsτ φ
    obtain ⟨h2, h20⟩ := ctrF_spec hray hs hsτ ψ
    have h := ctr_spec hray hs hsτ hs le_rfl (φ * ψ) (ray τ s) (ray_mem_strip hsτ) (h1.mul h2)
      ((h10.mul h20).trans (rep_mul φ ψ).symm)
    rw [← h]; rfl
  map_zero' := by
    have h := ctr_spec hray hs hsτ hs le_rfl 0 (ray τ s) (ray_mem_strip hsτ)
      (isContinuation_const (f := 0) fun _ => analyticAt_const)
      (Germ.coe_eq.1 (rep_coe 0)).symm
    rw [← h]; rfl
  map_add' φ ψ := by
    obtain ⟨h1, h10⟩ := ctrF_spec hray hs hsτ φ
    obtain ⟨h2, h20⟩ := ctrF_spec hray hs hsτ ψ
    have h := ctr_spec hray hs hsτ hs le_rfl (φ + ψ) (ray τ s) (ray_mem_strip hsτ) (h1.add h2)
      ((h10.add h20).trans (rep_add φ ψ).symm)
    rw [← h]; rfl

theorem ctrHom_apply (φ : O S (τ : ℂ)) : ctrHom hray hs hsτ φ = ctr hray hs hsτ φ := rfl

theorem ctr_injective : Function.Injective (ctrHom hray hs hsτ) := by
  rw [injective_iff_map_eq_zero]
  intro φ hφ
  obtain ⟨hF, hF0⟩ := ctrF_spec hray hs hsτ φ
  have h1 : ctrF hray hs hsτ φ 1 =ᶠ[𝓝 (s : ℂ)] 0 := Germ.coe_eq.1 hφ
  have h0 := hF.eq_zero_of_end (ray τ s).continuous (by simpa using h1)
  rw [(ray τ s).source] at h0
  rw [eq_mk φ]
  have : Analytic.mk (rep_cont φ) =
      Analytic.mk (Cont.entire (S := S) (t₀ := (τ : ℂ)) (differentiable_const (0 : ℂ))) :=
    mk_eq_mk _ _ (hF0.symm.trans h0)
  rw [this]; rfl

theorem ctr_polyO (P : Polynomial ℂ) :
    ctr hray hs hsτ (polyO P) = ((fun z => P.eval z : ℂ → ℂ) : Germ (𝓝 (s : ℂ)) ℂ) := by
  have h := ctr_spec hray hs hsτ hs le_rfl (polyO P) (ray τ s) (ray_mem_strip hsτ)
    (isContinuation_const (f := fun z => P.eval z) fun _ => P.differentiable.analyticAt _)
    (rep_mk _).symm
  exact h.symm

/-- **Moving a relation along the ray.** -/
theorem ctr_move {s₁ : ℝ} (hs₁ : 0 < s₁) (h1s : s₁ ≤ s) {f : ℂ → ℂ}
    (hf : ∀ x : ℝ, s₁ ≤ x → x ≤ s → AnalyticAt ℂ f x) {a b : O S (τ : ℂ)}
    (h : ctr hray hs hsτ b * (f : Germ (𝓝 (s : ℂ)) ℂ) = ctr hray hs hsτ a) :
    ctr hray hs₁ (le_trans h1s hsτ) b * (f : Germ (𝓝 (s₁ : ℂ)) ℂ) =
      ctr hray hs₁ (le_trans h1s hsτ) a := by
  set P := (ray τ s).trans (seg (s : ℂ) (s₁ : ℂ))
  have hP : ∀ t, P t ∈ strip τ s₁ := by
    intro t; simp only [P, Path.trans_apply]; split_ifs
    · exact seg_mem_strip (le_trans h1s hsτ) le_rfl h1s hsτ _
    · exact seg_mem_strip h1s hsτ le_rfl (le_trans h1s hsτ) _
  obtain ⟨Ha, hHa, hHa0⟩ := (rep_cont a).2 _ P fun t => strip_avoid hray hs₁ (hP t)
  obtain ⟨Hb, hHb, hHb0⟩ := (rep_cont b).2 _ P fun t => strip_avoid hray hs₁ (hP t)
  have ea := ctr_spec hray hs₁ (le_trans h1s hsτ) hs₁ le_rfl a P hP hHa hHa0
  have eb := ctr_spec hray hs₁ (le_trans h1s hsτ) hs₁ le_rfl b P hP hHb hHb0
  rw [← ea, ← eb]
  -- first halves
  have fa := (hHa.comp continuous_half₁).congr_path (trans_half₁ _ _)
  have fb := (hHb.comp continuous_half₁).congr_path (trans_half₁ _ _)
  have ma := ctr_spec hray hs hsτ hs le_rfl a (ray τ s) (ray_mem_strip hsτ) fa
    (by simpa [half₁_zero] using hHa0)
  have mb := ctr_spec hray hs hsτ hs le_rfl b (ray τ s) (ray_mem_strip hsτ) fb
    (by simpa [half₁_zero] using hHb0)
  rw [← ma, ← mb] at h
  have h0 : (Hb ∘ half₁) 1 * f =ᶠ[𝓝 (s : ℂ)] (Ha ∘ half₁) 1 := Germ.coe_eq.1 h
  -- second halves along `[s₁, s]`
  have sa := (hHa.comp continuous_half₂).congr_path (trans_half₂ _ _)
  have sb := (hHb.comp continuous_half₂).congr_path (trans_half₂ _ _)
  have hfc : IsContinuation (seg (s : ℂ) (s₁ : ℂ)) (fun _ => f) := isContinuation_const fun t => by
    have hm := seg_mem_strip (τ := s) h1s le_rfl le_rfl h1s t
    have : seg (s : ℂ) (s₁ : ℂ) t = ((seg (s : ℂ) (s₁ : ℂ) t).re : ℂ) :=
      Complex.ext (by simp) (by simp [hm.1])
    rw [this]; exact hf _ hm.2.1 hm.2.2
  have K := (sb.mul hfc).add sa.neg
  have K0 : ((Hb ∘ half₂ * (fun _ : I => f) + -(Ha ∘ half₂) : I → ℂ → ℂ)) 0
      =ᶠ[𝓝 (seg (s : ℂ) (s₁ : ℂ) 0)] (fun _ : I => (0 : ℂ → ℂ)) 0 := by
    simp only [Pi.add_apply, Pi.mul_apply, Pi.neg_apply, Function.comp_apply, half₂_zero,
      Path.source]
    filter_upwards [h0] with z hz
    simp only [Function.comp_apply, Pi.mul_apply] at hz
    simp [hz]
  have K1 := K.eventuallyEq (seg (s : ℂ) (s₁ : ℂ)).continuous
    (isContinuation_const (f := 0) fun _ => analyticAt_const) (t₀ := 0) K0 1
  simp only [Pi.add_apply, Pi.mul_apply, Pi.neg_apply, Function.comp_apply, half₂_one,
    Path.target] at K1
  apply Germ.coe_eq.2
  filter_upwards [K1] with z hz
  simp only [Pi.add_apply, Pi.mul_apply, Pi.neg_apply, Pi.zero_apply] at hz ⊢
  linear_combination hz

end SemialgMoments.ThmE.Analytic
