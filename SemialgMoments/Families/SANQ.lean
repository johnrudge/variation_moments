module

public import SemialgMoments.Families.KOSBound

/-!
# `NQ` is semialgebraic

**`sa_NQy : SA kp (NQy 𝔇)`**: the weighted Malgrange quantity is a `ℚ̄`-semialgebraic function
of `y`, through `S⁻¹ = det(S)⁻¹ adj(S)` (`sa_det`, `sa_adjugate`).
-/

@[expose] public section
noncomputable section

open Set Matrix ComplexConjugate

namespace SemialgMoments.ArithVar.VarN

variable {kp : Set ℝ}

open OAI.NumberTheory.Transcendence.Geo OAI.NumberTheory.Transcendence.Geo.SA
open SemialgMoments.Families.OMin CubeDatum LerayCalc ExplLift QLin QLift
open OAI.NumberTheory.Transcendence Problem26

namespace SANQ

variable (𝔇 : CubeDatum) [𝔇.CoeffK kp]

/-- Entrywise semialgebraic matrix-valued functions. -/
def SAM (kp : Set ℝ) {α β : Type} (F : (Fin 𝔇.N → ℂ) → Matrix α β ℂ) : Prop :=
  ∀ i j, SA kp fun y => F y i j

variable {𝔇}

theorem sam_mul {α β γ : Type} [Fintype β] {A : (Fin 𝔇.N → ℂ) → Matrix α β ℂ}
    {B : (Fin 𝔇.N → ℂ) → Matrix β γ ℂ} (hA : SAM 𝔇 kp A) (hB : SAM 𝔇 kp B) :
    SAM 𝔇 kp fun y => A y * B y := fun i j => by
  simp only [mul_apply]; exact SA.sum fun k _ => SA.mul (hA i k) (hB k j)

theorem sam_add {α β : Type} {A B : (Fin 𝔇.N → ℂ) → Matrix α β ℂ} (hA : SAM 𝔇 kp A)
    (hB : SAM 𝔇 kp B) : SAM 𝔇 kp fun y => A y + B y := fun i j => by
  simp only [Matrix.add_apply]; exact SA.add (hA i j) (hB i j)

theorem sam_one {ι : Type} [DecidableEq ι] : SAM 𝔇 kp fun _ => (1 : Matrix ι ι ℂ) := fun i j => by
  by_cases h : i = j
  · subst h; simp only [one_apply_eq]; sadef
  · simp only [one_apply_ne h]; sadef

theorem sam_diag {ι : Type} [DecidableEq ι] {w : (Fin 𝔇.N → ℂ) → ι → ℂ}
    (hw : ∀ i, SA kp fun y => w y i) : SAM 𝔇 kp fun y => diagonal (w y) := fun i j => by
  by_cases h : i = j
  · subst h; simpa using hw i
  · simp only [diagonal_apply_ne _ h]; sadef

theorem sa_conj' {f : (Fin 𝔇.N → ℂ) → ℂ} (hf : SA kp f) : SA kp fun y => conj (f y) := by sadef

theorem sam_conjT {α β : Type} {A : (Fin 𝔇.N → ℂ) → Matrix α β ℂ} (hA : SAM 𝔇 kp A) :
    SAM 𝔇 kp fun y => (A y)ᴴ := fun i j => by
  simp only [conjTranspose_apply, Complex.star_def]; exact sa_conj' (hA j i)

theorem sam_vecMulVec {ι : Type} {a b : (Fin 𝔇.N → ℂ) → ι → ℂ} (ha : ∀ i, SA kp fun y => a y i)
    (hb : ∀ i, SA kp fun y => b y i) : SAM 𝔇 kp fun y => vecMulVec (a y) (b y) := fun i j => by
  simp only [vecMulVec_apply]; exact SA.mul (ha i) (hb j)

theorem sa_normSq {f : (Fin 𝔇.N → ℂ) → ℂ} (hf : SA kp f) :
    SA kp fun y => (((‖f y‖ ^ 2 : ℝ)) : ℂ) := by
  have e : ∀ y, ‖f y‖ ^ 2 = (f y).re ^ 2 + (f y).im ^ 2 := fun y => by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  simp only [e]; sadef

theorem sa_cw (j : Fin (𝔇.q + 1)) : SA kp fun y => cw 𝔇 y j := by
  have hz : SA kp fun y : Fin 𝔇.N → ℂ => 𝔇.z y j := by unfold CubeDatum.z; sadef
  have h1 := sa_normSq hz
  have h2 : SA kp fun y : Fin 𝔇.N → ℂ => (((1 + ‖𝔇.z y j‖ ^ 2 : ℝ)) : ℂ) := by
    have : (fun y : Fin 𝔇.N → ℂ => (((1 + ‖𝔇.z y j‖ ^ 2 : ℝ)) : ℂ)) =
        fun y => 1 + (((‖𝔇.z y j‖ ^ 2 : ℝ)) : ℂ) := funext fun y => by push_cast; ring
    rw [this]; exact SA.add (by sadef) h1
  unfold cw wt
  exact SA.mul (SA.mul hz (SA.sub hz (by sadef))) (SA.inv h2)

theorem sa_gradP_h (m : Fin (𝔇.q + 1)) : SA kp fun y => gradP 𝔇 𝔇.h y m := by
  have h1 : SA kp fun y : Fin 𝔇.N → ℂ => MvPolynomial.eval y (MvPolynomial.pderiv (zi 𝔇 m) 𝔇.h) :=
    sa_evalK (const_pderiv (CubeDatum.CoeffK.h (𝔇 := 𝔇) (k := kp)) _) SA.self
  have h2 : ∀ j, SA kp fun y : Fin 𝔇.N → ℂ =>
      MvPolynomial.eval y (MvPolynomial.pderiv (wi 𝔇 j) 𝔇.h) := fun j =>
    sa_evalK (const_pderiv (CubeDatum.CoeffK.h (𝔇 := 𝔇) (k := kp)) _) SA.self
  unfold gradP
  exact SA.sub h1 (SA.sum fun j _ => SA.mul (h2 j) (sa_Mz 𝔇 j m))

theorem sa_ℓv (m : Fin (𝔇.q + 1)) : SA kp fun y => ℓv 𝔇 y m := by
  have hh : SA kp fun y : Fin 𝔇.N → ℂ => MvPolynomial.eval y 𝔇.h := 𝔇.sa_h SA.self
  unfold ℓv
  have : SA kp fun y : Fin 𝔇.N → ℂ => (MvPolynomial.eval y 𝔇.h)⁻¹ ^ 2 := by
    simp only [sq]; exact SA.mul (SA.inv hh) (SA.inv hh)
  exact SA.mul this (sa_gradP_h m)

theorem sa_uv (j : Fin (𝔇.q + 1)) : SA kp fun y => uv 𝔇 y j := by
  unfold uv; exact sa_conj' (SA.mul (sa_cw j) (sa_grad 𝔇 j))

theorem sam_Mz : SAM 𝔇 kp fun y => Mz 𝔇 y := fun i j => sa_Mz 𝔇 i j

theorem sam_Smat : SAM 𝔇 kp fun y => Smat (cw 𝔇 y) (Mz 𝔇 y) (ℓv 𝔇 y) := by
  unfold Smat
  have hs : ∀ i, SA kp fun y => star (cw 𝔇 y) i := fun i => by
    simp only [Pi.star_apply, Complex.star_def]; exact sa_conj' (sa_cw i)
  have hsl : ∀ i, SA kp fun y => star (ℓv 𝔇 y) i := fun i => by
    simp only [Pi.star_apply, Complex.star_def]; exact sa_conj' (sa_ℓv i)
  exact sam_add sam_one (sam_mul (sam_mul (sam_diag hs)
    (sam_add (sam_mul (sam_conjT sam_Mz) sam_Mz) (sam_vecMulVec hsl sa_ℓv))) (sam_diag sa_cw))

theorem sam_inv {ι : Type} [Fintype ι] [DecidableEq ι] {A : (Fin 𝔇.N → ℂ) → Matrix ι ι ℂ}
    (hA : SAM 𝔇 kp A) (hn : ι ≃ Fin (Fintype.card ι)) : SAM 𝔇 kp fun y => (A y)⁻¹ := fun i j => by
  -- transport to `Fin n` to use `sa_det` / `sa_adjugate`
  set B : (Fin 𝔇.N → ℂ) → Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) ℂ :=
    fun y => (A y).submatrix hn.symm hn.symm
  have hB : ∀ a b, SA kp fun y => B y a b := fun a b => hA _ _
  have hdet : ∀ y, (A y).det = (B y).det := fun y => (det_submatrix_equiv_self hn.symm (A y)).symm
  have hinv : ∀ y, (A y)⁻¹ i j = (B y)⁻¹ (hn i) (hn j) := fun y => by
    have : (B y)⁻¹ = ((A y)⁻¹).submatrix hn.symm hn.symm := by
      simp only [B]; exact inv_submatrix_equiv (A y) hn.symm hn.symm
    rw [this]; simp
  simp only [hinv, inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]
  exact SA.mul (SA.inv (sa_det hB)) (sa_adjugate hB _ _)

theorem sa_xv (j : Fin (𝔇.q + 1)) : SA kp fun y => xv 𝔇 y j := by
  have hI := sam_inv (sam_Smat (kp := kp)) (Fintype.equivFin (Fin (𝔇.q + 1)))
  unfold xv solx
  simp only [mulVec, dotProduct]
  exact SA.sum fun i _ => SA.mul (hI j i) (sa_uv i)

theorem sa_sq2 {α : Type} [Fintype α] {v : (Fin 𝔇.N → ℂ) → α → ℂ} (hv : ∀ j, SA kp fun y => v y j) :
    SA kp fun y => ((sq2 (v y) : ℝ) : ℂ) := by
  simp only [sq2, Complex.ofReal_sum]
  exact SA.sum fun j _ => sa_normSq (hv j)

theorem sa_NQc : SA kp fun y => ((NQy 𝔇 y : ℝ) : ℂ) := by
  have hwx : ∀ j, SA kp fun y => wx (cw 𝔇 y) (xv 𝔇 y) j := fun j => SA.mul (sa_cw j) (sa_xv j)
  have h1 := sa_sq2 (sa_xv (𝔇 := 𝔇) (kp := kp))
  have h2 : SA kp fun y => ((sq2 (Mz 𝔇 y *ᵥ wx (cw 𝔇 y) (xv 𝔇 y)) : ℝ) : ℂ) := by
    refine sa_sq2 fun i => ?_
    simp only [mulVec, dotProduct]
    exact SA.sum fun j _ => SA.mul (sa_Mz 𝔇 i j) (hwx j)
  have h3 : SA kp fun y => (((‖ℓv 𝔇 y ⬝ᵥ wx (cw 𝔇 y) (xv 𝔇 y)‖ ^ 2 : ℝ)) : ℂ) := by
    refine sa_normSq ?_
    simp only [dotProduct]
    exact SA.sum fun j _ => SA.mul (sa_ℓv j) (hwx j)
  have e : (fun y => ((NQy 𝔇 y : ℝ) : ℂ)) = fun y =>
      ((sq2 (xv 𝔇 y) : ℝ) : ℂ) + ((sq2 (Mz 𝔇 y *ᵥ wx (cw 𝔇 y) (xv 𝔇 y)) : ℝ) : ℂ) +
        (((‖ℓv 𝔇 y ⬝ᵥ wx (cw 𝔇 y) (xv 𝔇 y)‖ ^ 2 : ℝ)) : ℂ) := funext fun y => by
    simp only [NQy, NQ]; push_cast; rfl
  rw [e]; exact SA.add (SA.add h1 h2) h3

/-- **`NQ` is semialgebraic.** -/
theorem sa_NQy : SA kp (NQy 𝔇) := by
  have := sa_NQc (𝔇 := 𝔇) (kp := kp)
  have e : NQy 𝔇 = fun y => (((NQy 𝔇 y : ℝ) : ℂ)).re := funext fun y => by simp
  rw [e]; sadef

end SANQ

end SemialgMoments.ArithVar.VarN
