module

public import SemialgMoments.Families.AnDeriv
public import SemialgMoments.Families.TaylorAlg
public import SemialgMoments.Families.LiftBuild

/-!
# The Taylor ring hom `anC Ω → ℂ⟦Z⟧` at a point

`taylor hΩ x : anC Ω →+* ℂ⟦Z⟧` sends `f` to its Taylor series at `x`: constant term `f x`,
constants to constants and the coordinate `z_i` to `x_i + Z_i`.
-/

@[expose] public section

open MvPowerSeries

namespace SemialgMoments.Families.LiftFun

variable {p : ℕ} {Ω : Set (Fin p → ℝ)} (hΩ : IsOpen Ω)

/-- The coordinate partial derivatives. -/
noncomputable def dd (i : Fin p) : AddMonoid.End (anC Ω) := pd hΩ (Pi.single i 1)

theorem dd_comm (i j : Fin p) : Commute (dd hΩ i) (dd hΩ j) := by
  change dd hΩ i * dd hΩ j = dd hΩ j * dd hΩ i
  ext h : 1
  exact pd_comm hΩ _ _ h

theorem dd_mul (i : Fin p) (f g : anC Ω) :
    dd hΩ i (f * g) = dd hΩ i f * g + f * dd hΩ i g := pd_mul hΩ _ f g

/-- Evaluation at `x`. -/
noncomputable def evx (x : Ω) : anC Ω →+* ℂ :=
  (Pi.evalRingHom (fun _ : Ω => ℂ) x).comp (anC Ω).val.toRingHom

/-- The Taylor ring hom at `x`. -/
noncomputable def taylor (x : Ω) : anC Ω →+* MvPowerSeries (Fin p) ℂ :=
  TaylorAlg.tauHom (dd hΩ) (dd_comm hΩ) (evx x) (dd_mul hΩ)

theorem constantCoeff_taylor (x : Ω) (f : anC Ω) :
    constantCoeff (taylor hΩ x f) = (f : Ω → ℂ) x :=
  TaylorAlg.constantCoeff_tau _ _ _ f

theorem pderiv_taylor (x : Ω) (i : Fin p) (f : anC Ω) :
    MvPowerSeries.pderiv i (taylor hΩ x f) = taylor hΩ x (dd hΩ i f) :=
  TaylorAlg.pderiv_tau _ _ _ i f

theorem dd_const (i : Fin p) (c : ℂ) : dd hΩ i (algebraMap ℂ (anC Ω) c) = 0 := by
  apply Subtype.ext; funext y
  change ((pd hΩ (Pi.single i 1) (algebraMap ℂ (anC Ω) c) : anC Ω) : Ω → ℂ) y = 0
  rw [pd_apply_of hΩ _ _ (F := fun _ => c) (fun z => rfl) y]
  simp

theorem taylor_const (x : Ω) (c : ℂ) :
    taylor hΩ x (algebraMap ℂ (anC Ω) c) = MvPowerSeries.C c := by
  rw [← sub_eq_zero]
  apply TaylorAlg.eq_zero_of_pderiv
  · rw [map_sub, constantCoeff_taylor, constantCoeff_C]; simp
  · intro j
    rw [map_sub, pderiv_taylor, dd_const, map_zero, MvPowerSeries.pderiv_C, sub_zero]

theorem dd_coord (i j : Fin p) :
    dd hΩ j ⟨coordF Ω i, coordF_anC i⟩ =
      algebraMap ℂ (anC Ω) ((Pi.single j (1 : ℝ) : Fin p → ℝ) i : ℂ) := by
  apply Subtype.ext; funext y
  change ((pd hΩ (Pi.single j 1) ⟨coordF Ω i, coordF_anC i⟩ : anC Ω) : Ω → ℂ) y = _
  rw [pd_apply_of hΩ _ _
    (F := ⇑(Complex.ofRealCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin p => ℝ) i)))
    (fun z => rfl) y, ContinuousLinearMap.fderiv]
  rfl

theorem taylor_coord (x : Ω) (i : Fin p) :
    taylor hΩ x ⟨coordF Ω i, coordF_anC i⟩ =
      MvPowerSeries.C (((x : Fin p → ℝ) i : ℝ) : ℂ) + MvPowerSeries.X i := by
  classical
  rw [← sub_eq_zero]
  apply TaylorAlg.eq_zero_of_pderiv
  · rw [map_sub, constantCoeff_taylor, map_add, constantCoeff_C, constantCoeff_X]
    simp [coordF]
  · intro j
    rw [map_sub, pderiv_taylor, dd_coord, taylor_const, map_add, MvPowerSeries.pderiv_C,
      zero_add, MvPowerSeries.pderiv_X]
    by_cases h : j = i
    · subst h; simp
    · simp [Pi.single_apply, h, Ne.symm h]

end SemialgMoments.Families.LiftFun

end
