module

public import SemialgMoments.Families.GrowthCex

/-!
# Linear algebra of the weighted least-norm lift

For `w : ι → ℂ` (face weights), `M : Matrix κ ι ℂ` and `ℓ : ι → ℂ`, put
`S = 1 + diag(w̄) (Mᴴ M + ℓ̄ ℓᵀ) diag(w)`. Then
`x̄ᵀ S x = ‖x‖² + ‖M (w ⊙ x)‖² + |ℓ · (w ⊙ x)|²` (`quad`), so `S` is invertible (`det_S_ne`), and for
`x = S⁻¹ u` (`u = w̄ ⊙ ḡ`): `ūᵀ x = NQ := x̄ᵀ S x`, a positive real when `u ≠ 0`, and each of
`‖x‖²`, `‖M(w ⊙ x)‖²`, `|ℓ · (w ⊙ x)|²` is at most `NQ` (`bounds`).
-/

@[expose] public section
noncomputable section

open Matrix ComplexConjugate

namespace SemialgMoments.ArithVar.VarN.QLin

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]

/-- `Σ ‖v_i‖²`. -/
def sq2 {α : Type} [Fintype α] (v : α → ℂ) : ℝ := ∑ i, ‖v i‖ ^ 2

theorem sq2_nonneg {α : Type} [Fintype α] (v : α → ℂ) : 0 ≤ sq2 v :=
  Finset.sum_nonneg fun _ _ => by positivity

theorem star_dot_self {α : Type} [Fintype α] (v : α → ℂ) : star v ⬝ᵥ v = (sq2 v : ℂ) := by
  simp only [dotProduct, sq2, Pi.star_apply, Complex.star_def, Complex.ofReal_sum,
    Complex.ofReal_pow, Complex.conj_mul']

/-- The matrix `S`. -/
def Smat (w : ι → ℂ) (M : Matrix κ ι ℂ) (ℓ : ι → ℂ) : Matrix ι ι ℂ :=
  1 + diagonal (star w) * (Mᴴ * M + vecMulVec (star ℓ) ℓ) * diagonal w

variable (w : ι → ℂ) (M : Matrix κ ι ℂ) (ℓ : ι → ℂ)

/-- `w ⊙ x`. -/
def wx (x : ι → ℂ) : ι → ℂ := fun i => w i * x i

theorem Smat_mulVec (x : ι → ℂ) :
    Smat w M ℓ *ᵥ x = x + diagonal (star w) *ᵥ
      (Mᴴ *ᵥ (M *ᵥ wx w x) + (ℓ ⬝ᵥ wx w x) • star ℓ) := by
  have h1 : diagonal w *ᵥ x = wx w x := by ext i; simp [wx, mulVec_diagonal]
  have h2 : vecMulVec (star ℓ) ℓ *ᵥ wx w x = (ℓ ⬝ᵥ wx w x) • star ℓ := by
    ext i
    simp only [vecMulVec, mulVec, dotProduct, of_apply, Pi.smul_apply, smul_eq_mul, Pi.star_apply]
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => by ring
  rw [Smat, add_mulVec, one_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, h1, add_mulVec,
    ← mulVec_mulVec, h2]

theorem star_dot_diag (x y : ι → ℂ) :
    star x ⬝ᵥ (diagonal (star w) *ᵥ y) = star (wx w x) ⬝ᵥ y := by
  simp only [dotProduct, mulVec_diagonal, wx, Pi.star_apply, star_mul', Pi.star_apply]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem star_dot_conjT (v : ι → ℂ) (y : κ → ℂ) :
    star v ⬝ᵥ (Mᴴ *ᵥ y) = star (M *ᵥ v) ⬝ᵥ y := by
  rw [dotProduct_mulVec, star_mulVec]

/-- **The quadratic form of `S`.** -/
theorem quad (x : ι → ℂ) :
    star x ⬝ᵥ (Smat w M ℓ *ᵥ x) =
      ((sq2 x + sq2 (M *ᵥ wx w x) + ‖ℓ ⬝ᵥ wx w x‖ ^ 2 : ℝ) : ℂ) := by
  rw [Smat_mulVec, dotProduct_add, star_dot_diag, dotProduct_add, star_dot_conjT,
    dotProduct_smul, star_dot_self, star_dot_self]
  have h3 : star (wx w x) ⬝ᵥ star ℓ = conj (ℓ ⬝ᵥ wx w x) := by
    simp only [dotProduct, wx, Pi.star_apply, map_sum, map_mul, Complex.star_def]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [h3, smul_eq_mul, Complex.mul_conj']
  push_cast; ring

theorem sq2_eq_zero {α : Type} [Fintype α] {v : α → ℂ} (h : sq2 v = 0) : v = 0 := by
  ext i
  have := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => by positivity).1 h i (Finset.mem_univ _)
  simpa using this

/-- `S` is invertible. -/
theorem det_S_ne : (Smat w M ℓ).det ≠ 0 := by
  intro h
  obtain ⟨x, hx0, hx⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h
  have hq := quad w M ℓ x
  rw [hx, dotProduct_zero] at hq
  have hq' : sq2 x + sq2 (M *ᵥ wx w x) + ‖ℓ ⬝ᵥ wx w x‖ ^ 2 = 0 := by exact_mod_cast hq.symm
  have : sq2 x = 0 := by
    have := sq2_nonneg (M *ᵥ wx w x); have := sq2_nonneg x; nlinarith [sq_nonneg ‖ℓ ⬝ᵥ wx w x‖]
  exact hx0 (sq2_eq_zero this)

/-- `x = S⁻¹ u`. -/
def solx (u : ι → ℂ) : ι → ℂ := (Smat w M ℓ)⁻¹ *ᵥ u

theorem S_solx (u : ι → ℂ) : Smat w M ℓ *ᵥ solx w M ℓ u = u := by
  rw [solx, mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (det_S_ne w M ℓ)), one_mulVec]

/-- `NQ = x̄ᵀ S x`. -/
def NQ (u : ι → ℂ) : ℝ :=
  sq2 (solx w M ℓ u) + sq2 (M *ᵥ wx w (solx w M ℓ u)) + ‖ℓ ⬝ᵥ wx w (solx w M ℓ u)‖ ^ 2

theorem NQ_nonneg (u : ι → ℂ) : 0 ≤ NQ w M ℓ u := by
  have := sq2_nonneg (solx w M ℓ u); have := sq2_nonneg (M *ᵥ wx w (solx w M ℓ u))
  unfold NQ; positivity

theorem Smat_conjT : (Smat w M ℓ)ᴴ = Smat w M ℓ := by
  simp only [Smat, conjTranspose_add, conjTranspose_one, conjTranspose_mul,
    diagonal_conjTranspose, star_star, conjTranspose_conjTranspose, conjTranspose_vecMulVec,
    Matrix.mul_assoc]

/-- **`ūᵀ x = NQ`.** -/
theorem star_u_dot_solx (u : ι → ℂ) : star u ⬝ᵥ solx w M ℓ u = (NQ w M ℓ u : ℂ) := by
  have e : star u ⬝ᵥ solx w M ℓ u =
      star (Smat w M ℓ *ᵥ solx w M ℓ u) ⬝ᵥ solx w M ℓ u := by rw [S_solx]
  rw [e, star_mulVec, ← dotProduct_mulVec, Smat_conjT, quad]
  rfl

theorem NQ_pos {u : ι → ℂ} (hu : u ≠ 0) : 0 < NQ w M ℓ u := by
  refine lt_of_le_of_ne (NQ_nonneg w M ℓ u) fun h => hu ?_
  have h1 : sq2 (solx w M ℓ u) = 0 := by
    have := sq2_nonneg (solx w M ℓ u); have := sq2_nonneg (M *ᵥ wx w (solx w M ℓ u))
    unfold NQ at h; nlinarith [sq_nonneg ‖ℓ ⬝ᵥ wx w (solx w M ℓ u)‖]
  rw [← S_solx w M ℓ u, sq2_eq_zero h1, mulVec_zero]

/-- **The three bounds.** -/
theorem bounds (u : ι → ℂ) :
    sq2 (solx w M ℓ u) ≤ NQ w M ℓ u ∧ sq2 (M *ᵥ wx w (solx w M ℓ u)) ≤ NQ w M ℓ u ∧
      ‖ℓ ⬝ᵥ wx w (solx w M ℓ u)‖ ^ 2 ≤ NQ w M ℓ u := by
  have := sq2_nonneg (solx w M ℓ u); have := sq2_nonneg (M *ᵥ wx w (solx w M ℓ u))
  have := sq_nonneg ‖ℓ ⬝ᵥ wx w (solx w M ℓ u)‖
  unfold NQ; refine ⟨by linarith, by linarith, by linarith⟩

theorem norm_le_sq2 {α : Type} [Fintype α] (v : α → ℂ) (i : α) : ‖v i‖ ^ 2 ≤ sq2 v :=
  Finset.single_le_sum (f := fun j => ‖v j‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ i)

end SemialgMoments.ArithVar.VarN.QLin
