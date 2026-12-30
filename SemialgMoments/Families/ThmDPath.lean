module

public import SemialgMoments.ThmE.Analytic.Words

/-!
# Loops realising the monodromy group

For every `g` in the free group on loops there is one loop `ℓ` such that, for every element `x`
of the Nilsson ring, `g • x` is the end germ of the continuation of `x` along `ℓ`
(`exists_realises`).
-/

@[expose] public section
noncomputable section

open Filter Topology Set unitInterval

namespace SemialgMoments.ThmE.Analytic

open SemialgMoments.Monodromy

/-- The two halves of a concatenated continuation. -/
theorem split_trans {a b c : ℂ} {γ₁ : Path a b} {γ₂ : Path b c} {F : I → ℂ → ℂ}
    (hF : IsContinuation (γ₁.trans γ₂) F) :
    ∃ F₁ F₂ : I → ℂ → ℂ, IsContinuation γ₁ F₁ ∧ IsContinuation γ₂ F₂ ∧ F₁ 0 = F 0 ∧
      F₁ 1 = F₂ 0 ∧ F₂ 1 = F 1 := by
  let φ₁ : I → I := fun t => ⟨(t : ℝ) / 2, by constructor <;> nlinarith [t.2.1, t.2.2]⟩
  let φ₂ : I → I := fun t => ⟨(1 + (t : ℝ)) / 2, by constructor <;> nlinarith [t.2.1, t.2.2]⟩
  have hφ₁ : Continuous φ₁ := by fun_prop
  have hφ₂ : Continuous φ₂ := by fun_prop
  have e₁ : (γ₁.trans γ₂) ∘ φ₁ = γ₁ := by
    funext t
    simp only [Function.comp_apply, Path.trans_apply, φ₁]
    rw [dite_eq_left (by linarith [t.2.2])]
    congr 1
    ext; simp only; ring
  have e₂ : (γ₁.trans γ₂) ∘ φ₂ = γ₂ := by
    funext t
    simp only [Function.comp_apply, Path.trans_apply, φ₂]
    split_ifs with ht
    · have h0 : (t : ℝ) = 0 := by linarith [t.2.1]
      have : t = 0 := Subtype.ext h0
      subst this
      have : (⟨2 * ((1 + ((0 : I) : ℝ)) / 2), by simp⟩ : I) = 1 := Subtype.ext (by simp)
      rw [this, γ₁.target, γ₂.source]
    · congr 1
      ext; simp only; ring
  refine ⟨F ∘ φ₁, F ∘ φ₂, (hF.comp hφ₁).congr_path e₁, (hF.comp hφ₂).congr_path e₂, ?_, ?_, ?_⟩
  · simp only [Function.comp_apply]
    congr 1; exact Subtype.ext (by simp [φ₁])
  · simp only [Function.comp_apply]
    congr 1; exact Subtype.ext (by simp [φ₁, φ₂])
  · simp only [Function.comp_apply]
    congr 1; exact Subtype.ext (by simp [φ₂])

variable {S : Set ℂ} {t₀ : ℂ} (hS : S.Finite)

local notation "ιN" => algebraMap (NR t₀ hS) (FN (t₀ := t₀) hS)

/-- `ℓ` realises `g`. -/
def Realises (g : Γ S t₀) (ℓ : Loop S t₀) : Prop :=
  ∀ x : NR t₀ hS, ∃ y : NR t₀ hS, g • ιN x = ιN y ∧
    ∀ F : I → ℂ → ℂ, IsContinuation ℓ.1 F → F 0 =ᶠ[𝓝 t₀] rep (x : O S t₀) →
      rep (y : O S t₀) =ᶠ[𝓝 t₀] F 1

theorem realises_of (γ : Loop S t₀) : Realises hS (FreeGroup.of γ) γ := by
  intro x
  refine ⟨contEquivN hS γ x, by rw [smul_of, contFieldN_algebraMap], fun F hF hF0 => ?_⟩
  obtain ⟨hG, hG0⟩ := contFam_spec γ (x : O S t₀)
  have h1 : rep (contMap γ (x : O S t₀)) =ᶠ[𝓝 t₀] contFam γ (x : O S t₀) 1 := rep_mk _
  exact h1.trans (end_unique γ hG hF (hG0.trans hF0.symm))

theorem realises_inv_of (γ : Loop S t₀) : Realises hS (FreeGroup.of γ)⁻¹ γ.symm := by
  intro x
  obtain ⟨y, hy, hcont⟩ := realises_of hS γ.symm x
  refine ⟨y, ?_, hcont⟩
  rw [inv_smul_eq_iff, smul_of]
  have hyx : y = contEquivN hS γ.symm x :=
    IsFractionRing.injective (NR t₀ hS) (FN (t₀ := t₀) hS)
      (by rw [← hy, smul_of, contFieldN_algebraMap])
  rw [hyx, contFieldN_algebraMap]
  congr 1
  apply Subtype.ext
  exact ((contEquiv γ).right_inv (x : O S t₀)).symm

theorem realises_mul {g h : Γ S t₀} {ℓg ℓh : Loop S t₀} (hg : Realises hS g ℓg)
    (hh : Realises hS h ℓh) : Realises hS (g * h) (ℓh.trans ℓg) := by
  intro x
  obtain ⟨y, hy, hcy⟩ := hh x
  obtain ⟨z, hz, hcz⟩ := hg y
  refine ⟨z, by rw [mul_smul, hy, hz], fun F hF hF0 => ?_⟩
  obtain ⟨F₁, F₂, h₁, h₂, e0, e1, e2⟩ := split_trans hF
  have hy1 := hcy F₁ h₁ (by rw [e0]; exact hF0)
  have hz1 := hcz F₂ h₂ (by rw [← e1]; exact hy1.symm)
  rw [e2] at hz1
  exact hz1

/-- **Every element of the monodromy group is realised by a loop.** -/
theorem exists_realises (ht₀ : t₀ ∉ S) (g : Γ S t₀) : ∃ ℓ : Loop S t₀, Realises hS g ℓ := by
  induction g using FreeGroup.induction_on with
  | one =>
    refine ⟨Loop.refl ht₀, fun x => ⟨x, by rw [one_smul], fun F hF hF0 => ?_⟩⟩
    have := IsContinuation.const_path (x := t₀) hF 1
    exact hF0.symm.trans this.symm
  | of γ => exact ⟨γ, realises_of hS γ⟩
  | inv_of γ _ => exact ⟨γ.symm, realises_inv_of hS γ⟩
  | mul g h ihg ihh =>
    obtain ⟨ℓg, hg⟩ := ihg
    obtain ⟨ℓh, hh⟩ := ihh
    exact ⟨ℓh.trans ℓg, realises_mul hS hg hh⟩

end SemialgMoments.ThmE.Analytic
