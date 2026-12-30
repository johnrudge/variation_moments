module

public import SemialgMoments.ThmE.Analytic.Germ

/-!
# Path independence of ratios fixed by monodromy

Halves of a continuation along a composite path, the continuation along a reversed path, and
`cross_eq`: if `a, b ∈ O` satisfy `γ(a) b = a γ(b)` for every loop `γ`, then continuations
`(A₁, B₁)`, `(A₂, B₂)` of `(a, b)` along two paths with the same end point satisfy
`A₁ B₂ = A₂ B₁` near the end point.
-/

@[expose] public section
noncomputable section

open Filter Topology Set unitInterval
open scoped Classical

namespace SemialgMoments.ThmE.Analytic

open SemialgMoments.Monodromy

/-- The first half of `[0,1]`. -/
def half₁ : I → I := fun t => ⟨(t : ℝ) / 2, by constructor <;> nlinarith [t.2.1, t.2.2]⟩
/-- The second half of `[0,1]`. -/
def half₂ : I → I := fun t => ⟨(1 + (t : ℝ)) / 2, by constructor <;> nlinarith [t.2.1, t.2.2]⟩

theorem continuous_half₁ : Continuous half₁ := by unfold half₁; fun_prop
theorem continuous_half₂ : Continuous half₂ := by unfold half₂; fun_prop
theorem half₁_zero : half₁ 0 = 0 := Subtype.ext (by simp [half₁])
theorem half₂_one : half₂ 1 = 1 := Subtype.ext (by norm_num [half₂])
theorem half₂_zero : half₂ 0 = half₁ 1 := Subtype.ext (by simp [half₁, half₂])

theorem trans_half₁ {x y z : ℂ} (γ : Path x y) (δ : Path y z) : (γ.trans δ) ∘ half₁ = γ := by
  funext t
  simp only [Function.comp_apply, Path.trans_apply, half₁]
  rw [dite_eq_left (by linarith [t.2.2])]
  congr 1
  ext; simp only; ring

theorem trans_half₂ {x y z : ℂ} (γ : Path x y) (δ : Path y z) : (γ.trans δ) ∘ half₂ = δ := by
  funext t
  simp only [Function.comp_apply, Path.trans_apply, half₂]
  split_ifs with ht
  · have h0 : (t : ℝ) = 0 := by linarith [t.2.1]
    have : t = 0 := Subtype.ext h0
    subst this
    have : (⟨2 * ((1 + ((0 : I) : ℝ)) / 2), by simp⟩ : I) = 1 := Subtype.ext (by simp)
    rw [this, γ.target, δ.source]
  · congr 1
    ext; simp only; ring

variable {S : Set ℂ} {t₀ : ℂ}

/-- **Path independence of ratios.** -/
theorem cross_eq (a b : O S t₀) (hfix : ∀ γ : Loop S t₀, contMap γ a * b = a * contMap γ b)
    {z : ℂ} (δ₁ δ₂ : Path t₀ z) (h₁ : ∀ t, δ₁ t ∉ S) (h₂ : ∀ t, δ₂ t ∉ S)
    {A₁ B₁ A₂ B₂ : I → ℂ → ℂ} (hA₁ : IsContinuation δ₁ A₁) (hB₁ : IsContinuation δ₁ B₁)
    (hA₂ : IsContinuation δ₂ A₂) (hB₂ : IsContinuation δ₂ B₂)
    (hA₁0 : A₁ 0 =ᶠ[𝓝 t₀] rep a) (hB₁0 : B₁ 0 =ᶠ[𝓝 t₀] rep b)
    (hA₂0 : A₂ 0 =ᶠ[𝓝 t₀] rep a) (hB₂0 : B₂ 0 =ᶠ[𝓝 t₀] rep b) :
    A₁ 1 * B₂ 1 =ᶠ[𝓝 z] A₂ 1 * B₁ 1 := by
  -- the loop `δ₁ δ₂⁻¹`
  have hγ : ∀ t, (δ₁.trans δ₂.symm) t ∉ S := by
    intro t; rw [Path.trans_apply]; split_ifs
    · exact h₁ _
    · exact h₂ _
  let γ : Loop S t₀ := ⟨δ₁.trans δ₂.symm, hγ⟩
  -- continuations of `a` and `b` along the loop
  obtain ⟨Ha, hHa, hHa0⟩ := (rep_cont a).2 t₀ γ.1 γ.2
  obtain ⟨Hb, hHb, hHb0⟩ := (rep_cont b).2 t₀ γ.1 γ.2
  have ea : contMap γ a = mk (cont_end γ (rep_cont a) hHa hHa0) := by
    conv_lhs => rw [eq_mk a]
    exact contMap_eq γ _ hHa hHa0
  have eb : contMap γ b = mk (cont_end γ (rep_cont b) hHb hHb0) := by
    conv_lhs => rw [eq_mk b]
    exact contMap_eq γ _ hHb hHb0
  -- the fixed point relation as germs at `t₀`
  have hrel : Ha 1 * rep b =ᶠ[𝓝 t₀] rep a * Hb 1 := by
    have h := congrArg Subtype.val (hfix γ)
    rw [ea, eb, Subring.coe_mul, Subring.coe_mul, ← rep_coe a, ← rep_coe b] at h
    exact Germ.coe_eq.1 h
  -- first halves agree with `A₁`, `B₁`
  have fa := (hHa.comp continuous_half₁).congr_path (trans_half₁ δ₁ δ₂.symm)
  have fb := (hHb.comp continuous_half₁).congr_path (trans_half₁ δ₁ δ₂.symm)
  have ma : Ha (half₁ 1) =ᶠ[𝓝 z] A₁ 1 := by
    have := fa.eventuallyEq δ₁.continuous hA₁ (t₀ := 0)
      (by simp only [Function.comp_apply, half₁_zero, δ₁.source]; exact hHa0.trans hA₁0.symm) 1
    simpa [δ₁.target] using this
  have mb : Hb (half₁ 1) =ᶠ[𝓝 z] B₁ 1 := by
    have := fb.eventuallyEq δ₁.continuous hB₁ (t₀ := 0)
      (by simp only [Function.comp_apply, half₁_zero, δ₁.source]; exact hHb0.trans hB₁0.symm) 1
    simpa [δ₁.target] using this
  -- second halves, reversed, are continuations along `δ₂`
  have hp : ((δ₂.symm : I → ℂ) ∘ σ) = δ₂ := by
    funext t; show δ₂ (σ (σ t)) = δ₂ t; rw [symm_symm]
  have sa : IsContinuation δ₂ ((Ha ∘ half₂) ∘ σ) :=
    (((hHa.comp continuous_half₂).congr_path (trans_half₂ δ₁ δ₂.symm)).comp
      continuous_symm).congr_path hp
  have sb : IsContinuation δ₂ ((Hb ∘ half₂) ∘ σ) :=
    (((hHb.comp continuous_half₂).congr_path (trans_half₂ δ₁ δ₂.symm)).comp
      continuous_symm).congr_path hp
  have p1 := sa.mul hB₂
  have p2 := hA₂.mul sb
  have hstart : (fun t => ((Ha ∘ half₂) ∘ σ) t * B₂ t) 0 =ᶠ[𝓝 (δ₂ 0)]
      (fun t => A₂ t * ((Hb ∘ half₂) ∘ σ) t) 0 := by
    simp only [Function.comp_apply, symm_zero, half₂_one, δ₂.source]
    exact ((EventuallyEq.rfl.mul hB₂0).trans hrel).trans (hA₂0.symm.mul EventuallyEq.rfl)
  have hend := p1.eventuallyEq δ₂.continuous p2 hstart 1
  simp only [Pi.mul_apply, Function.comp_apply, symm_one, half₂_zero, δ₂.target] at hend
  exact ((ma.symm.mul EventuallyEq.rfl).trans hend).trans (EventuallyEq.rfl.mul mb)

end SemialgMoments.ThmE.Analytic
