module

public import Mathlib.RingTheory.AlgebraicIndependent.Defs
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal

/-!
# Theorem E, Lemma ranklemma, Step 1: the orbit

A group `Γ` acts on a field `F` by ring automorphisms, with fixed field contained in a subfield
`K`. If `w` is algebraically independent over `K`, no nonzero polynomial over `F` vanishes on the
orbit `Γ • w`. This is the minimal-support argument of Lemma invariants(2), applied directly to
polynomials.
-/

@[expose] public section
noncomputable section

namespace SemialgMoments.ThmE

open MvPolynomial

variable {F : Type*} [Field F] {Γ : Type*} [Group Γ] [MulSemiringAction Γ F]
variable {ι : Type*}

/-- Apply `γ` to the coefficients of a polynomial. -/
def polySmul (γ : Γ) (Q : MvPolynomial ι F) : MvPolynomial ι F :=
  map (MulSemiringAction.toRingHom Γ F γ) Q

theorem eval_polySmul (γ : Γ) (Q : MvPolynomial ι F) (x : ι → F) :
    eval (fun i => γ • x i) (polySmul γ Q) = γ • eval x Q := by
  unfold polySmul
  rw [eval_map]
  change _ = MulSemiringAction.toRingHom Γ F γ (eval₂ (RingHom.id F) x Q)
  rw [eval₂_comp_left]
  rfl

theorem coeff_polySmul (γ : Γ) (Q : MvPolynomial ι F) (m : ι →₀ ℕ) :
    (polySmul γ Q).coeff m = γ • Q.coeff m := by
  unfold polySmul; rw [coeff_map]; rfl

/-- **Orbit lemma.** -/
theorem eq_zero_of_vanish_orbit (K : Subfield F) (hK : ∀ x : F, (∀ γ : Γ, γ • x = x) → x ∈ K)
    {w : ι → F} (hw : AlgebraicIndependent K w) :
    ∀ Q : MvPolynomial ι F, (∀ γ : Γ, eval (fun i => γ • w i) Q = 0) → Q = 0 := by
  -- strong induction on the size of the support
  suffices H : ∀ n, ∀ Q : MvPolynomial ι F, Q.support.card = n →
      (∀ γ : Γ, eval (fun i => γ • w i) Q = 0) → Q = 0 from fun Q hQ => H _ Q rfl hQ
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
  intro Q hn hQ
  by_contra hne
  obtain ⟨m, hcm⟩ := ne_zero_iff.1 hne
  have hm : m ∈ Q.support := mem_support_iff.2 hcm
  set Q' := C (Q.coeff m)⁻¹ * Q with hQ'
  have hQ'v : ∀ γ : Γ, eval (fun i => γ • w i) Q' = 0 := fun γ => by
    simp [hQ', hQ γ]
  have hsupp : Q'.support = Q.support := by
    ext m'; simp [hQ', mem_support_iff, coeff_C_mul, hcm]
  have hQ'm : Q'.coeff m = 1 := by simp [hQ', coeff_C_mul, hcm]
  -- every coefficient of `Q'` is fixed by `Γ`
  have hfix : ∀ γ : Γ, polySmul γ Q' = Q' := by
    intro γ
    have hR : polySmul γ Q' - Q' = 0 := by
      refine IH (polySmul γ Q' - Q').support.card ?_ _ rfl ?_
      · rw [← hn, ← hsupp]
        apply Finset.card_lt_card
        refine ⟨fun m' hm' => ?_, fun h => ?_⟩
        · rw [mem_support_iff] at hm' ⊢
          intro h0; apply hm'; simp [coeff_polySmul, h0]
        · have := h (show m ∈ Q'.support by rw [hsupp]; exact hm)
          rw [mem_support_iff] at this
          apply this; simp [coeff_polySmul, hQ'm]
      · intro δ
        have h1 : eval (fun i => δ • w i) (polySmul γ Q')
            = γ • eval (fun i => (γ⁻¹ * δ) • w i) Q' := by
          rw [← eval_polySmul]; congr 2; funext i; rw [smul_smul, mul_inv_cancel_left]
        simp [h1, hQ'v]
    exact sub_eq_zero.1 hR
  have hcoeffK : ∀ m', Q'.coeff m' ∈ K := fun m' =>
    hK _ fun γ => by rw [← coeff_polySmul, hfix]
  obtain ⟨QK, hQK⟩ : Q' ∈ Set.range (map K.subtype) := by
    rw [mem_range_map_iff_coeffs_subset]
    intro x hx
    obtain ⟨m', -, rfl⟩ := mem_coeffs_iff.1 hx
    simpa using hcoeffK m'
  have h0 : aeval w QK = 0 := by
    have := hQ'v 1
    simp only [one_smul] at this
    rw [← hQK, eval_map] at this
    rw [aeval_def]; convert this using 2; rfl
  have hQK0 : QK = 0 := by
    rw [algebraicIndependent_iff_injective_aeval] at hw
    exact hw (by rw [h0, map_zero])
  have : Q'.coeff m = 0 := by rw [← hQK, hQK0, map_zero]; rfl
  exact one_ne_zero (hQ'm.symm.trans this)

end SemialgMoments.ThmE
