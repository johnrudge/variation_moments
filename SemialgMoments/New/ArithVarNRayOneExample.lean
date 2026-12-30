module

public import SemialgMoments.New.ArithVarNRayOneHyp
public import SemialgMoments.New.ArithVarNTransportPlane
public import SemialgMoments.New.ArithVarTwoChecks

/-!
# Non-vacuity of `PlaneRepHyp`

For the surface datum `planeDatum` (`Y = ℂ²`, `U = z₁`, fibres the lines `z₁ = s`, `D ∩ F_s` the
two points `z₂ ∈ {0, 1}`), `PlaneRepHyp` holds with the plane model: the curve `w = 0`, the form
`dx / r`, no avoided points (`B = 1`), base point `x₀ = 0` and end points `E = x - 1`: every fibre
period at `s = 1/r` is an integer `K` (`plane_fibPer`), and `r⁻¹ K = K ∫_0^1 dx / r`.

* `planeRepHyp_plane : PlaneRepHyp planeDatum`;
* `rayFibHyp_plane'`: `RayFibHyp planeDatum` through `rayFibHyp_of_planeRep` (a second proof);
* guard `planeRep_not_empty`: the representation in `PlaneRepHyp` is not satisfiable with empty
  combinations (some fibre periods of `planeDatum` are nonzero at every point).
-/

@[expose] public section
noncomputable section

open Filter Topology Set Metric MeasureTheory Polynomial unitInterval
open OAI.NumberTheory.Transcendence Problem26

namespace SemialgMoments.ArithVar.VarN.RayOne

open SemialgMoments.OneVar SemialgMoments.Monodromy SemialgMoments.ArithVar.Incl
open SemialgMoments.ArithVar.Two CubeDatum

/-- The polynomial `r ∈ ℚ̄[r][x][w]`. -/
def rPoly : KZ.Qbar[X][X][X] := C (C X)

theorem ev3_rPoly (r : ℝ) (x w : ℂ) : ev3 rPoly r x w = r := by
  simp [rPoly, ev3, spec3, spec]

theorem famOK_plane : FamOK X rPoly 1 (1 / 2) := by
  intro r hr
  refine ⟨by simp [specR], fun x _ => ⟨regular_X r x, fun w _ => ?_⟩⟩
  rw [ev3_rPoly]
  exact Complex.ofReal_ne_zero.2 hr.1.ne'

theorem regular_Ec_X_sub_one (z : ℂ) : z ∈ Regular (Ec (X - 1)) := by
  have e : Ec (X - 1 : KZ.Qbar[X][X]) = X - 1 := by simp [Ec]
  rw [e]
  have hlc : (X - 1 : ℂ[X][X]).leadingCoeff = 1 := by
    rw [← C_1, leadingCoeff_X_sub_C]
  refine ⟨by rw [hlc]; simp, ?_⟩
  have : spec (X - 1 : ℂ[X][X]) z = X - C 1 := by simp [spec]
  rw [this]
  exact separable_X_sub_C

/-- The straight path from `0` to `1` on the curve `w = 0`. -/
def seg01 (τ : I) : ℂ × ℂ := (((τ : ℝ) : ℂ), 0)

theorem per_seg01 (r : ℝ) :
    per (spec3 X r) (Rfun 1 rPoly r) seg01 = (r : ℂ)⁻¹ := by
  have hR : ∀ x w, Rfun 1 rPoly r x w = (r : ℂ)⁻¹ := fun x w => by
    simp [Rfun, ev3_one, ev3_rPoly]
  have hder : ∀ τ : ℝ, HasDerivAt (fun τ : ℝ => (τ : ℂ)) 1 τ := fun τ => by
    simpa using (hasDerivAt_id τ).ofReal_comp
  have hdf : deriv (fun τ : ℝ => (τ : ℂ)) = fun _ => 1 := funext fun τ => (hder τ).deriv
  rw [per_eq_integral (fun τ : ℝ => (τ : ℂ)) (fun _ => 0) seg01 (fun t => rfl)
    (by unfold seg01; fun_prop)
    (fun t => ⟨regular_X r _, by simp [seg01, spec3, spec]⟩)
    (fun t => by simp only [hR]; exact analyticAt_const) ∅
    (fun τ _ _ => by rw [hdf]; exact hder τ)
    (by rw [hdf]; simp only [hR]; exact intervalIntegrable_const)]
  rw [hdf]
  simp only [hR, mul_one, intervalIntegral.integral_const]
  simp

/-- **`PlaneRepHyp` holds for the plane datum.** -/
theorem planeRepHyp_plane : PlaneRepHyp planeDatum := by
  refine ⟨X, 1, rPoly, 1, X - 1, 0, 1 / 2, by norm_num, famOK_plane,
    fun r _ => ⟨by rw [bev_one]; exact one_ne_zero, regular_Ec_X_sub_one _⟩,
    fun r hr Φ => ?_⟩
  have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.1.ne'
  have hs0 : (r : ℂ)⁻¹ ≠ 0 := inv_ne_zero hr0
  have hs1 : (r : ℂ)⁻¹ ≠ 1 := by
    intro h
    have : (r : ℂ) = 1 := by rw [← inv_inv (r : ℂ), h, inv_one]
    have : r = 1 := by exact_mod_cast this
    linarith [hr.2]
  obtain ⟨K, hK⟩ := plane_fibPer hs0 hs1 Φ
  refine ⟨1, fun _ => K, fun _ => seg01, fun _ => ⟨by unfold seg01; fun_prop,
    fun τ => ⟨by simp [seg01, ev3_X], by rw [bev_one]; exact one_ne_zero⟩,
    by simp [seg01], by simp [seg01, bev]⟩, ?_⟩
  rw [hK.self_of_nhds, Fin.sum_univ_one, per_seg01 r, mul_comm]

/-- `RayFibHyp planeDatum` through the plane model (a second proof of `rayFibHyp_plane`). -/
theorem rayFibHyp_plane' : RayFibHyp planeDatum :=
  rayFibHyp_of_planeRep planeDatum rfl fibLocSysHyp_plane planeRepHyp_plane

/-- The fibre family `vFam s 1` has period `1`. -/
theorem fibPer_vFam_one (s : ℂ) : planeDatum.fibPer (vFam s 1) s = 1 := by
  rw [(fibPer_plane (vFam s 1)).self_of_nhds]
  simp [vFam, pth, vpath]
  rfl

/-- **Guard.**  The representation clause of `PlaneRepHyp` cannot be met with empty
combinations: at every `r > 0` the plane datum has a fibre period at `1/r` which is not `0`. -/
theorem planeRep_not_empty (r : ℝ) (hr : 0 < r) :
    ¬ ∀ Φ : planeDatum.FibFam ((r : ℂ)⁻¹), (r : ℂ)⁻¹ * planeDatum.fibPer Φ (r : ℂ)⁻¹ = 0 := by
  intro h
  have := h (vFam _ 1)
  rw [fibPer_vFam_one, mul_one] at this
  exact inv_ne_zero (Complex.ofReal_ne_zero.2 hr.ne') this

end SemialgMoments.ArithVar.VarN.RayOne
