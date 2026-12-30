module

public import SemialgMoments.Shifts.ShiftMain

/-!
# Theorem `shifts` for the field of fractions of `ℂ[[t]]`

In `Ω = Frac ℂ[[t]]` the substitutions `t ↦ a t` and `t ↦ t/(1+bt)` are automorphisms of `ℂ[[t]]`
and extend to `Ω`. So the families `IsDil` and `IsShift` exist, and `shifts_one`, `shifts_two`
apply to them: `shifts_one_frac`, `shifts_two_frac`.
-/

@[expose] public section
noncomputable section

open PowerSeries
open scoped PowerSeries
open SemialgMoments.ThmE.Concrete

namespace SemialgMoments.Shifts

/-- `t ↦ a t` as a ring automorphism of `ℂ[[t]]`. -/
def rescaleEquiv (a : ℂˣ) : ℂ⟦X⟧ ≃+* ℂ⟦X⟧ where
  toFun := rescale (a : ℂ)
  invFun := rescale ((a⁻¹ : ℂˣ) : ℂ)
  left_inv p := by
    show (rescale _).comp (rescale _) p = p
    rw [← rescale_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, rescale_one]; rfl
  right_inv p := by
    show (rescale _).comp (rescale _) p = p
    rw [← rescale_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, rescale_one]; rfl
  map_mul' := map_mul _
  map_add' := map_add _

theorem subst_gB_inv (b : ℂ) (p : ℂ⟦X⟧) : PowerSeries.subst (gB (-b)) (PowerSeries.subst (gB b) p) = p := by
  rw [subst_comp_subst_apply (hasSubst_gB b) (hasSubst_gB (-b)), gB_comp, neg_add_cancel,
    gB_zero, X_subst]

theorem subst_gB_inv' (b : ℂ) (p : ℂ⟦X⟧) : PowerSeries.subst (gB b) (PowerSeries.subst (gB (-b)) p) = p := by
  have := subst_gB_inv (-b) p
  rwa [neg_neg] at this

/-- `t ↦ t/(1+bt)` as a ring automorphism of `ℂ[[t]]`. -/
def substEquiv (b : ℂ) : ℂ⟦X⟧ ≃+* ℂ⟦X⟧ where
  toFun p := p.subst (gB b)
  invFun p := p.subst (gB (-b))
  left_inv := subst_gB_inv b
  right_inv := subst_gB_inv' b
  map_mul' p q := subst_mul (hasSubst_gB b) p q
  map_add' p q := subst_add (hasSubst_gB b) p q

/-- `Frac ℂ[[t]]`. -/
abbrev ΩF := FractionRing ℂ⟦X⟧

instance : CharZero ΩF := charZero_of_injective_algebraMap (algebraMap ℂ ΩF).injective

/-- The embedding `ℂ[[t]] → Frac ℂ[[t]]`. -/
def embF : ℂ⟦X⟧ →ₐ[ℂ] ΩF := IsScalarTower.toAlgHom ℂ ℂ⟦X⟧ ΩF

theorem embF_apply (p : ℂ⟦X⟧) : embF p = algebraMap ℂ⟦X⟧ ΩF p := rfl

theorem embF_injective : Function.Injective embF := IsFractionRing.injective ℂ⟦X⟧ ΩF

/-- The dilations of `Frac ℂ[[t]]`. -/
def dilF (a : ℂˣ) : ΩF ≃+* ΩF := IsFractionRing.ringEquivOfRingEquiv (rescaleEquiv a)

/-- The substitutions `t ↦ t/(1+bt)` of `Frac ℂ[[t]]`. -/
def shiftF (b : ℂ) : ΩF ≃+* ΩF := IsFractionRing.ringEquivOfRingEquiv (substEquiv b)

theorem isDil_dilF : IsDil embF dilF := fun a p => by
  rw [embF_apply, embF_apply, dilF, IsFractionRing.ringEquivOfRingEquiv_algebraMap]; rfl

theorem isShift_shiftF : IsShift embF shiftF := fun b p => by
  rw [embF_apply, embF_apply, shiftF, IsFractionRing.ringEquivOfRingEquiv_algebraMap]; rfl

/-- **Theorem `shifts`(1)** in `Frac ℂ[[t]]`. -/
theorem shifts_one_frac {Y : ΩF} (hYM : Y ∈ Mf embF) (hYK : Y ∉ Kt embF) (A : Subgroup ℂˣ)
    (hA : ∀ a ∈ A, ∀ n : ℕ, n ≠ 0 → a ^ n = 1 → a = 1) :
    AlgebraicIndependent (ThmE.Transc.Rbar embF) (fun a : A => dilF a Y) :=
  shifts_one embF_injective isDil_dilF hYM hYK A hA

/-- **Theorem `shifts`(2)** in `Frac ℂ[[t]]`. -/
theorem shifts_two_frac {Y : ΩF} (hYM : Y ∈ Mf embF) (hYK : Y ∉ Kt embF) :
    AlgebraicIndependent (ThmE.Transc.Rbar embF) (fun b : ℂ => shiftF b Y) :=
  shifts_two embF_injective isShift_shiftF hYM hYK

end SemialgMoments.Shifts

end
