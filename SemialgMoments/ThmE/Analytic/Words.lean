module

public import SemialgMoments.ThmE.Analytic.Operator
public import SemialgMoments.ThmE.Analytic.Single

/-!
# Words of loops act as single loops

`contMap_trans`: continuation along `γ.trans δ` is continuation along `γ` then along `δ`.
`exists_loop`: every element of `Γ = FreeGroup (Loop S t₀)` acts on `NR` as continuation along
one loop.
-/

@[expose] public section
noncomputable section

open Filter Topology Set Complex unitInterval
open scoped Classical

namespace SemialgMoments.ThmE.Analytic

open SemialgMoments.Monodromy

variable {S : Set ℂ} {t₀ : ℂ}

/-- Concatenation of loops. -/
def Loop.trans (γ δ : Loop S t₀) : Loop S t₀ :=
  ⟨γ.1.trans δ.1, fun t => by
    rw [Path.trans_apply]; split_ifs
    · exact γ.2 _
    · exact δ.2 _⟩

/-- The constant loop. -/
def Loop.refl (ht₀ : t₀ ∉ S) : Loop S t₀ := ⟨Path.refl t₀, fun _ => ht₀⟩

theorem contMap_trans (γ δ : Loop S t₀) (φ : O S t₀) :
    Analytic.contMap (γ.trans δ) φ = Analytic.contMap δ (Analytic.contMap γ φ) := by
  obtain ⟨h₁, h₁0⟩ := contFam_spec γ φ
  obtain ⟨h₂, h₂0⟩ := contFam_spec δ (contMap γ φ)
  have e1 : rep (contMap γ φ) =ᶠ[𝓝 t₀] contFam γ φ 1 :=
    rep_mk (cont_end γ (rep_cont φ) h₁ h₁0)
  have hj : contFam γ φ 1 =ᶠ[𝓝 t₀] contFam δ (contMap γ φ) 0 := e1.symm.trans h₂0.symm
  have hT := h₁.trans' h₂ hj
  have hT0 : transFam (contFam γ φ) (contFam δ (contMap γ φ)) 0 =ᶠ[𝓝 t₀] rep φ := by
    rw [transFam_zero]; exact h₁0
  have eL : Analytic.contMap (γ.trans δ) φ = mk _ :=
    (congrArg _ (eq_mk φ)).trans (contMap_eq (γ.trans δ) (rep_cont φ) hT hT0)
  have eR : Analytic.contMap δ (contMap γ φ) = mk _ :=
    (congrArg _ (eq_mk (contMap γ φ))).trans (contMap_eq δ (rep_cont _) h₂ h₂0)
  rw [eL, eR]
  apply mk_eq_mk
  rw [transFam_one]

theorem contMap_refl (ht₀ : t₀ ∉ S) (φ : O S t₀) : Analytic.contMap (Loop.refl ht₀) φ = φ := by
  have hF : IsContinuation (Loop.refl (S := S) ht₀).1 (fun _ => rep φ) :=
    isContinuation_const fun t => by simpa [Loop.refl] using (rep_cont φ).1
  rw [eq_mk φ, contMap_eq _ (rep_cont φ) hF EventuallyEq.rfl]

variable (hS : S.Finite)

local notation "ι" => algebraMap (NR t₀ hS) (FN (t₀ := t₀) hS)

/-- **Every group element acts as a single loop.** -/
theorem exists_loop (ht₀ : t₀ ∉ S) (g : Γ S t₀) :
    ∃ δ : Loop S t₀, ∀ x : NR t₀ hS, g • ι x = ι (contEquivN hS δ x) := by
  induction g using FreeGroup.induction_on with
  | one =>
    refine ⟨Loop.refl ht₀, fun x => ?_⟩
    rw [one_smul]; congr 1; exact Subtype.ext (contMap_refl ht₀ x).symm
  | of γ => exact ⟨γ, gen_smul hS γ⟩
  | inv_of γ _ =>
    refine ⟨γ.symm, fun x => ?_⟩
    rw [inv_smul_eq_iff, gen_smul]
    congr 1
    exact ((contEquivN hS γ).right_inv x).symm
  | mul g h hg hh =>
    obtain ⟨δg, hδg⟩ := hg
    obtain ⟨δh, hδh⟩ := hh
    refine ⟨δh.trans δg, fun x => ?_⟩
    rw [mul_smul, hδh, hδg]
    congr 1
    exact Subtype.ext (contMap_trans δh δg x).symm

end SemialgMoments.ThmE.Analytic
