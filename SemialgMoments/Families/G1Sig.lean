module

public import SemialgMoments.Families.G1Chart
public import SemialgMoments.New.MassHypAll

/-!
# The transport map `sig` has invertible derivative

`jac_sig_ne`: the Jacobian of `sig : (0,1)^N → ℝ^N` does not vanish. The map has the differentiable
left inverse `x ↦ ((x_i / √(1 + x_i²) + 1) / 2)_i`.
-/

@[expose] public section
noncomputable section

open Set Filter Topology
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Rect (BoxSpace box mem_box open_box jac)
open Problem26.ThmZ (sig sig_differentiableAt inv_phi two_mul_sub_mem)

namespace SemialgMoments.Growth1Gen

variable {N : ℕ}

/-- The inverse of `sig`. -/
def sigInv (x : Fin N → ℝ) : Fin N → ℝ := fun i => (x i / √(1 + x i ^ 2) + 1) / 2

theorem sigInv_sig {y : BoxSpace N} (hy : y ∈ box) : sigInv (sig y) = y := by
  ext i
  simp only [sigInv, sig]
  rw [inv_phi (two_mul_sub_mem ((mem_box.1 hy) i))]
  ring

theorem sigInv_differentiableAt (x : Fin N → ℝ) : DifferentiableAt ℝ sigInv x := by
  rw [differentiableAt_pi]
  intro i
  have h1 : (1 + x i ^ 2) ≠ 0 := by positivity
  have h2 : √(1 + x i ^ 2) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  have hs : DifferentiableAt ℝ (fun x : Fin N → ℝ => √(1 + x i ^ 2)) x :=
    ((differentiableAt_const _).add ((differentiableAt_apply i x).pow 2)).sqrt h1
  have hq : DifferentiableAt ℝ (fun x : Fin N → ℝ => x i / √(1 + x i ^ 2)) x := by
    simp only [div_eq_mul_inv]
    exact (differentiableAt_apply i x).mul (hs.inv h2)
  have h3 : DifferentiableAt ℝ (fun x : Fin N → ℝ => (x i / √(1 + x i ^ 2) + 1) * (1 / 2)) x :=
    (hq.add (differentiableAt_const (1 : ℝ))).mul (differentiableAt_const _)
  refine h3.congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
  simp only [sigInv]
  ring

/-- **The Jacobian of `sig` does not vanish.** -/
theorem jac_sig_ne {y : BoxSpace N} (hy : y ∈ box) : jac sig y ≠ 0 := by
  intro h0
  have hf := (sig_differentiableAt hy).hasFDerivAt
  have hg := (sigInv_differentiableAt (sig y)).hasFDerivAt
  have hc := hg.comp y hf
  have hid : HasFDerivAt (sigInv ∘ sig) (ContinuousLinearMap.id ℝ (Fin N → ℝ)) y := by
    refine (hasFDerivAt_id y).congr_of_eventuallyEq ?_
    filter_upwards [open_box.mem_nhds hy] with z hz
    exact sigInv_sig hz
  have he := hc.unique hid
  have hdet := congrArg (fun L : (Fin N → ℝ) →L[ℝ] (Fin N → ℝ) =>
    LinearMap.det (L : (Fin N → ℝ) →ₗ[ℝ] (Fin N → ℝ))) he
  simp only [ContinuousLinearMap.coe_id, LinearMap.det_id] at hdet
  have hcomp : LinearMap.det ((fderiv ℝ sigInv (sig y)).comp (fderiv ℝ sig y) :
      (Fin N → ℝ) →ₗ[ℝ] (Fin N → ℝ)) = LinearMap.det (fderiv ℝ sigInv (sig y) :
      (Fin N → ℝ) →ₗ[ℝ] (Fin N → ℝ)) * LinearMap.det (fderiv ℝ sig y :
      (Fin N → ℝ) →ₗ[ℝ] (Fin N → ℝ)) := LinearMap.det_comp _ _
  rw [hcomp] at hdet
  have : LinearMap.det ((fderiv ℝ sig y : (Fin N → ℝ) →L[ℝ] (Fin N → ℝ)) :
      (Fin N → ℝ) →ₗ[ℝ] (Fin N → ℝ)) = 0 := h0
  rw [this, mul_zero] at hdet
  exact zero_ne_one hdet

end SemialgMoments.Growth1Gen

end
