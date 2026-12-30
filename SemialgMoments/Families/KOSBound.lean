module

public import SemialgMoments.Families.PolyBound

/-!
# The derivative bound for the weighted lift

For `a : ι → ℂ`, with `x = S⁻¹ u`: `|ūᵀ a|² ≤ NQ · Q(a)`, `Q(a) = ‖a‖² + ‖M(w ⊙ a)‖² + |ℓ·(w ⊙ a)|²`
(`QLin.cs_bound`), Cauchy–Schwarz for the inner product `⟨·, S ·⟩`. Applied to a tangent vector
`lift v` of `Y` with `v = w ⊙ a`: `|DU(lift v)|² ≤ NQ · Q(a)`, which bounds the speed of `U`
along curves in `Y` (`dU_sq_le`).

The face weights satisfy `1/|c'| ≤ 5 (1 + 1/|z| + 1/|z - 1|)` (`inv_norm_cw_le`).
-/

@[expose] public section
noncomputable section

open Matrix ComplexConjugate

namespace SemialgMoments.ArithVar.VarN.QLin

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
variable (w : ι → ℂ) (M : Matrix κ ι ℂ) (ℓ : ι → ℂ)

/-- The quadratic form `Q`. -/
def Qf (a : ι → ℂ) : ℝ := sq2 a + sq2 (M *ᵥ wx w a) + ‖ℓ ⬝ᵥ wx w a‖ ^ 2

theorem norm_dot_sq_le {α : Type} [Fintype α] (p q : α → ℂ) :
    ‖star p ⬝ᵥ q‖ ^ 2 ≤ sq2 p * sq2 q := by
  have h1 : ‖star p ⬝ᵥ q‖ ≤ ∑ i, ‖p i‖ * ‖q i‖ := by
    simp only [dotProduct, Pi.star_apply]
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    exact Finset.sum_congr rfl fun i _ => by rw [norm_mul, norm_star]
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => ‖p i‖) (fun i => ‖q i‖)
  calc ‖star p ⬝ᵥ q‖ ^ 2 ≤ (∑ i, ‖p i‖ * ‖q i‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ _ := h2

theorem star_S_dot (x a : ι → ℂ) :
    star (Smat w M ℓ *ᵥ x) ⬝ᵥ a = star x ⬝ᵥ a + star (M *ᵥ wx w x) ⬝ᵥ (M *ᵥ wx w a) +
      conj (ℓ ⬝ᵥ wx w x) * (ℓ ⬝ᵥ wx w a) := by
  rw [star_mulVec, ← dotProduct_mulVec, Smat_conjT, Smat_mulVec, dotProduct_add, star_dot_diag,
    dotProduct_add, star_dot_conjT, dotProduct_smul, smul_eq_mul]
  have h3 : star (wx w x) ⬝ᵥ star ℓ = conj (ℓ ⬝ᵥ wx w x) := by
    simp only [dotProduct, wx, Pi.star_apply, map_sum, map_mul, Complex.star_def]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [h3]; ring

/-- **Cauchy–Schwarz for `⟨·, S ·⟩`.** -/
theorem cs_bound (u a : ι → ℂ) : ‖star u ⬝ᵥ a‖ ^ 2 ≤ NQ w M ℓ u * Qf w M ℓ a := by
  set x := solx w M ℓ u
  have e : star u ⬝ᵥ a = star (Smat w M ℓ *ᵥ x) ⬝ᵥ a := by rw [S_solx]
  rw [e, star_S_dot]
  set A := star x ⬝ᵥ a
  set B := star (M *ᵥ wx w x) ⬝ᵥ (M *ᵥ wx w a)
  set C := conj (ℓ ⬝ᵥ wx w x) * (ℓ ⬝ᵥ wx w a)
  have hA := norm_dot_sq_le x a
  have hB := norm_dot_sq_le (M *ᵥ wx w x) (M *ᵥ wx w a)
  have hC : ‖C‖ = ‖ℓ ⬝ᵥ wx w x‖ * ‖ℓ ⬝ᵥ wx w a‖ := by rw [norm_mul, Complex.norm_conj]
  set p1 := sq2 x; set p2 := sq2 (M *ᵥ wx w x); set p3 := ‖ℓ ⬝ᵥ wx w x‖
  set q1 := sq2 a; set q2 := sq2 (M *ᵥ wx w a); set q3 := ‖ℓ ⬝ᵥ wx w a‖
  have hp1 : 0 ≤ p1 := sq2_nonneg _; have hp2 : 0 ≤ p2 := sq2_nonneg _
  have hq1 : 0 ≤ q1 := sq2_nonneg _; have hq2 : 0 ≤ q2 := sq2_nonneg _
  have hp3 : 0 ≤ p3 := norm_nonneg _; have hq3 : 0 ≤ q3 := norm_nonneg _
  have hNQ : NQ w M ℓ u = p1 + p2 + p3 ^ 2 := rfl
  have hQ : Qf w M ℓ a = q1 + q2 + q3 ^ 2 := rfl
  rw [hNQ, hQ]
  -- reduce to real Cauchy–Schwarz on `(√p1, √p2, p3)` and `(√q1, √q2, q3)`
  have hA' : ‖A‖ ≤ Real.sqrt p1 * Real.sqrt q1 := by
    rw [← Real.sqrt_mul hp1]; exact Real.le_sqrt_of_sq_le hA
  have hB' : ‖B‖ ≤ Real.sqrt p2 * Real.sqrt q2 := by
    rw [← Real.sqrt_mul hp2]; exact Real.le_sqrt_of_sq_le hB
  have hsum : ‖A + B + C‖ ≤ Real.sqrt p1 * Real.sqrt q1 + Real.sqrt p2 * Real.sqrt q2 + p3 * q3 := by
    calc ‖A + B + C‖ ≤ ‖A‖ + ‖B‖ + ‖C‖ := norm_add₃_le
      _ ≤ _ := by rw [hC]; linarith
  have s1 := Real.sq_sqrt hp1; have s2 := Real.sq_sqrt hp2
  have s3 := Real.sq_sqrt hq1; have s4 := Real.sq_sqrt hq2
  have hx0 : 0 ≤ Real.sqrt p1 * Real.sqrt q1 + Real.sqrt p2 * Real.sqrt q2 + p3 * q3 := by positivity
  calc ‖A + B + C‖ ^ 2 ≤ (Real.sqrt p1 * Real.sqrt q1 + Real.sqrt p2 * Real.sqrt q2 + p3 * q3) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hsum 2
    _ ≤ (p1 + p2 + p3 ^ 2) * (q1 + q2 + q3 ^ 2) := by
        have real_cs : ∀ a1 a2 a3 b1 b2 b3 : ℝ,
            (a1 * b1 + a2 * b2 + a3 * b3) ^ 2 ≤ (a1 ^ 2 + a2 ^ 2 + a3 ^ 2) * (b1 ^ 2 + b2 ^ 2 + b3 ^ 2) :=
          fun a1 a2 a3 b1 b2 b3 => by
            nlinarith [sq_nonneg (a1 * b2 - a2 * b1), sq_nonneg (a1 * b3 - a3 * b1),
              sq_nonneg (a2 * b3 - a3 * b2)]
        have := real_cs (Real.sqrt p1) (Real.sqrt p2) p3 (Real.sqrt q1) (Real.sqrt q2) q3
        rwa [s1, s2, s3, s4] at this

end SemialgMoments.ArithVar.VarN.QLin

namespace SemialgMoments.ArithVar.VarN.QLift

open CubeDatum LerayCalc ExplLift QLin

variable (𝔇 : CubeDatum)

/-- **The speed of `U` along a tangent vector.** If `v = c' ⊙ a`, then
`|DU(lift v)|² ≤ NQ · Q(a)`. -/
theorem dU_sq_le (y : Fin 𝔇.N → ℂ) (v a : Fin (𝔇.q + 1) → ℂ) (hva : ∀ j, v j = cw 𝔇 y j * a j) :
    ‖polyD 𝔇.U y (liftv 𝔇 y v)‖ ^ 2 ≤ NQy 𝔇 y * Qf (cw 𝔇 y) (Mz 𝔇 y) (ℓv 𝔇 y) a := by
  have e : polyD 𝔇.U y (liftv 𝔇 y v) = star (uv 𝔇 y) ⬝ᵥ a := by
    rw [polyD_liftv_gradP, gradP_U]
    simp only [dotProduct, uv, Pi.star_apply, Complex.star_def, Complex.conj_conj, hva]
    exact Finset.sum_congr rfl fun m _ => by ring
  rw [e]
  exact cs_bound _ _ _ _ _

/-- The `w`-part of `Q`: `M (c' ⊙ a)` is minus the `w`-part of `lift (c' ⊙ a)`. -/
theorem Mz_wx (y : Fin 𝔇.N → ℂ) (a : Fin (𝔇.q + 1) → ℂ) (j : Fin 𝔇.k) :
    (Mz 𝔇 y *ᵥ wx (cw 𝔇 y) a) j = -(liftv 𝔇 y (wx (cw 𝔇 y) a) (Fin.natAdd (𝔇.q + 1) j)) := by
  simp [liftv, Fin.append_right]

/-- The `h`-part of `Q`: `ℓ · (c' ⊙ a) = h⁻² Dh(lift (c' ⊙ a))`. -/
theorem ℓv_wx (y : Fin 𝔇.N → ℂ) (a : Fin (𝔇.q + 1) → ℂ) :
    ℓv 𝔇 y ⬝ᵥ wx (cw 𝔇 y) a =
      (MvPolynomial.eval y 𝔇.h)⁻¹ ^ 2 * polyD 𝔇.h y (liftv 𝔇 y (wx (cw 𝔇 y) a)) := by
  rw [polyD_liftv_gradP]
  simp only [dotProduct, ℓv, Finset.mul_sum]
  exact Finset.sum_congr rfl fun m _ => by ring

/-- **The face weights**: `1/|c'| ≤ 5 (1 + 1/|z| + 1/|z - 1|)` off `{0, 1}`. -/
theorem inv_norm_cw_le {z : ℂ} (h0 : z ≠ 0) (h1 : z ≠ 1) :
    ‖z * (z - 1) * (((1 + ‖z‖ ^ 2 : ℝ) : ℂ))⁻¹‖⁻¹ ≤ 5 * (1 + ‖z‖⁻¹ + ‖z - 1‖⁻¹) := by
  have ha : 0 < ‖z‖ := norm_pos_iff.2 h0
  have hb : 0 < ‖z - 1‖ := norm_pos_iff.2 (sub_ne_zero.2 h1)
  have hD : (0 : ℝ) < 1 + ‖z‖ ^ 2 := by positivity
  rw [norm_mul, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hD]
  set a := ‖z‖; set b := ‖z - 1‖
  have htri : 1 ≤ a + b := by
    have := norm_sub_le z (z - 1)
    rw [sub_sub_cancel, norm_one] at this
    exact this
  have hba : a ≤ b + 1 := by
    have := norm_sub_le (z - 1) (-1)
    rw [sub_neg_eq_add, sub_add_cancel, norm_neg, norm_one] at this; linarith
  rw [show (a * b * (1 + a ^ 2)⁻¹)⁻¹ = (1 + a ^ 2) / (a * b) by field_simp]
  rw [div_le_iff₀ (by positivity)]
  have key : 5 * (1 + a⁻¹ + b⁻¹) * (a * b) = 5 * (a * b + b + a) := by field_simp
  rw [key]
  have hab : 0 ≤ a * b := mul_nonneg ha.le hb.le
  by_cases h2 : a ≤ 2
  · have : a ^ 2 ≤ 4 := by nlinarith
    nlinarith
  · have hb2 : a / 2 ≤ b := by
      have := norm_sub_norm_le z 1; rw [norm_one] at this; linarith
    have := mul_le_mul_of_nonneg_left hb2 ha.le
    nlinarith

end SemialgMoments.ArithVar.VarN.QLift
