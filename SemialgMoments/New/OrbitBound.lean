module

public import SemialgMoments.New.Witness
public import SemialgMoments.New.HolomorphicWitness

/-!
# The constructive half of survey Claim 7.1

Claim 7.1 says that for a real polynomial automorphism `T` of the plane of degree `N`,

  `δ_alg(T𝔻) = 1`  and  `δ_rat(T𝔻) = δ_ev(T𝔻) = δ_simp(T𝔻) = δ(T𝔻) = N`,

the least-degree witnesses being the nonzero multiples of `z ∘ T⁻¹` and `z̄ ∘ T⁻¹`.

The **upper bound** `δ(T𝔻) ≤ deg(z ∘ T⁻¹)` is proved here, and it is the half that says why the
claim is plausible at all.  A polynomial automorphism of the plane has constant nonzero Jacobian,
so the change of variables turns a moment of `z ∘ T⁻¹` on `T𝔻` into a constant multiple of the
corresponding moment of `z` on `𝔻`, and those vanish (`integral_disc_pow`).  Nothing here needs
`T` to be holomorphic: it is a real map, and the Jacobian enters only as a constant.

The matching **lower bound** is the hard half.  It needs the Deligne invariant cycle theorem, via
the orbit argument of `orbit.tex`, and is not formalised.
-/

@[expose] public section
noncomputable section

namespace SemialgMoments

open MeasureTheory Metric

/-- **Survey Claim 7.1, the constructive half, as a moment identity.**  If `T` is injective on the
unit disc with Jacobian determinant constantly `c`, and `Tinv` inverts it there, then every
positive moment of `Tinv` over `T 𝔻` vanishes. -/
theorem moment_image_comp_inv_eq_zero {T Tinv : ℂ → ℂ} {T' : ℂ → (ℂ →L[ℝ] ℂ)} {c : ℝ}
    (hd : ∀ w ∈ ball (0 : ℂ) 1, HasFDerivWithinAt T (T' w) (ball (0 : ℂ) 1) w)
    (hinj : Set.InjOn T (ball (0 : ℂ) 1))
    (hdet : ∀ w ∈ ball (0 : ℂ) 1, (T' w).det = c)
    (hinv : ∀ w ∈ ball (0 : ℂ) 1, Tinv (T w) = w)
    {m : ℕ} (hm : 1 ≤ m) :
    ∫ z in T '' (ball (0 : ℂ) 1), (Tinv z) ^ m = 0 := by
  rw [integral_image_eq_integral_abs_det_fderiv_smul (μ := volume) measurableSet_ball hd hinj]
  have hcongr : ∀ w ∈ ball (0 : ℂ) 1, |(T' w).det| • (Tinv (T w)) ^ m = |c| • w ^ m := by
    intro w hw
    rw [hdet w hw, hinv w hw]
  rw [setIntegral_congr_fun measurableSet_ball hcongr, MeasureTheory.integral_smul,
    integral_ball_eq_disc (fun w => w ^ m), integral_disc_pow hm, smul_zero]

/-- **Survey Claim 7.1, the upper bound.**  If `T` is injective on the disc with constant
Jacobian and its inverse is given there by a polynomial `Q` in the real coordinates, then
`δ(T𝔻) ≤ deg Q`.  Taking `Q = z ∘ T⁻¹` this is the bound the claim asserts to be an equality. -/
theorem delta_image_le_of_const_jacobian {T : ℂ → ℂ} {T' : ℂ → (ℂ →L[ℝ] ℂ)} {c : ℝ}
    {Q : MvPolynomial (Fin 2) ℂ}
    (hd : ∀ w ∈ ball (0 : ℂ) 1, HasFDerivWithinAt T (T' w) (ball (0 : ℂ) 1) w)
    (hinj : Set.InjOn T (ball (0 : ℂ) 1))
    (hdet : ∀ w ∈ ball (0 : ℂ) 1, (T' w).det = c)
    (hQ : ∀ w ∈ ball (0 : ℂ) 1, evC Q (T w) = w)
    (hQdeg : 0 < Q.totalDegree) :
    delta (T '' (ball (0 : ℂ) 1)) ≤ (Q.totalDegree : ℕ∞) := by
  refine delta_le_of_isWitness ⟨hQdeg, fun m hm => ?_⟩
  exact moment_image_comp_inv_eq_zero hd hinj hdet hQ hm

end SemialgMoments

end
end
