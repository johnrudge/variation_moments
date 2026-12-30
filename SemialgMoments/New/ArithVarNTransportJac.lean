module

public import Mathlib.RingTheory.Unramified.Field
public import Mathlib.RingTheory.Kaehler.Basic
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# The Jacobian criterion for algebraicity

`isAlgebraic_of_jacobian`: let `L / K` be a field extension of characteristic zero and let
`x ∈ L^N` be a common zero of `N` polynomials `P_1, …, P_N ∈ K[X_1, …, X_N]` whose Jacobian
determinant `det (∂P_i/∂X_l)(x)` is non-zero.  Then every `x_l` is algebraic over `K`.

Proof: on `F = K(x_1, …, x_N)` every `K`-derivation `D` satisfies `Σ_l ∂_l P_i(x) D x_l = 0`, so
`D x_l = 0` (Cramer), hence `D = 0` on `F` and `Ω_{F/K} = 0`: `F / K` is formally unramified and
essentially of finite type, hence separable (Mathlib: `Algebra.FormallyUnramified.isSeparable`),
in particular algebraic.  (No characteristic assumption is needed in this form.)
-/

@[expose] public section
noncomputable section

namespace SemialgMoments.ArithVar.VarN

open MvPolynomial

/-- The chain rule for a derivation applied to a polynomial expression. -/
theorem derivation_aeval {R A M : Type*} [CommRing R] [CommRing A] [Algebra R A] [AddCommGroup M]
    [Module A M] [Module R M] [IsScalarTower R A M] {σ : Type*} [Fintype σ] [DecidableEq σ]
    (D : Derivation R A M) (x : σ → A) (P : MvPolynomial σ R) :
    D (aeval x P) = ∑ l, aeval x (pderiv l P) • D (x l) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [Derivation.map_algebraMap]
  | add p q hp hq =>
    simp only [map_add, hp, hq, add_smul, Finset.sum_add_distrib]
  | mul_X p i hp =>
    rw [map_mul, Derivation.leibniz, aeval_X, hp]
    have h1 : ∀ l, pderiv l (p * X i) = pderiv l p * X i + p * Pi.single (M := fun _ => MvPolynomial σ R) l 1 i := by
      intro l
      rw [(pderiv l).leibniz, pderiv_X, smul_eq_mul, smul_eq_mul]
      ring
    simp only [h1, map_add, map_mul, aeval_X, add_smul, Finset.sum_add_distrib]
    rw [add_comm]
    congr 1
    · rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [smul_smul, mul_comm]
    · rw [Finset.sum_eq_single i]
      · simp
      · intro l _ hl
        simp [hl.symm]
      · simp

/-- **The Jacobian criterion.** -/
theorem isAlgebraic_of_jacobian {K L : Type*} [Field K] [Field L] [Algebra K L] {N : ℕ}
    (x : Fin N → L) (P : Fin N → MvPolynomial (Fin N) K) (hP : ∀ i, aeval x (P i) = 0)
    (hJ : (Matrix.of fun i l => aeval x (pderiv l (P i))).det ≠ 0) (l : Fin N) :
    IsAlgebraic K (x l) := by
  classical
  set F := IntermediateField.adjoin K (Set.range x) with hF
  have hxF : ∀ l, x l ∈ F := fun l => IntermediateField.subset_adjoin K _ ⟨l, rfl⟩
  set x' : Fin N → F := fun l => ⟨x l, hxF l⟩ with hx'
  have hval : ∀ Q : MvPolynomial (Fin N) K, F.val (aeval x' Q) = aeval x Q := fun Q => by
    rw [comp_aeval_apply]; rfl
  have hP' : ∀ i, aeval x' (P i) = 0 := fun i => by
    apply F.val.toRingHom.injective
    change F.val (aeval x' (P i)) = F.val 0
    rw [hval, map_zero, hP]
  set J : Matrix (Fin N) (Fin N) F := Matrix.of fun i l => aeval x' (pderiv l (P i)) with hJdef
  have hJ' : IsUnit J.det := by
    refine isUnit_iff_ne_zero.2 fun h0 => hJ ?_
    have : F.val.toRingHom.mapMatrix J = Matrix.of fun i l => aeval x (pderiv l (P i)) := by
      ext i l
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, hJdef, Matrix.of_apply]
      exact hval _
    rw [← this, ← RingHom.map_det, h0, map_zero]
  set D := KaehlerDifferential.D K F with hD
  -- `D x'_l = 0`
  have hDx : ∀ l, D (x' l) = 0 := by
    have hrel : ∀ i, ∑ l, J i l • D (x' l) = 0 := fun i => by
      have := derivation_aeval D x' (P i)
      rw [hP' i, D.map_zero] at this
      exact this.symm
    intro m
    have hinv : J⁻¹ * J = 1 := Matrix.nonsing_inv_mul J hJ'
    have : D (x' m) = ∑ i, J⁻¹ m i • ∑ l, J i l • D (x' l) := by
      simp only [Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      simp only [← Finset.sum_smul]
      have h2 : ∀ l, ∑ i, J⁻¹ m i * J i l = (1 : Matrix (Fin N) (Fin N) F) m l := fun l => by
        rw [← hinv, Matrix.mul_apply]
      simp only [h2, Matrix.one_apply, ite_smul, one_smul, zero_smul]
      simp
    rw [this]
    simp [hrel]
  -- `D = 0` on `F`
  have hD0 : ∀ f : F, D f = 0 := by
    rintro ⟨f, hf⟩
    induction hf using IntermediateField.adjoin_induction with
    | mem y hy =>
      obtain ⟨l, rfl⟩ := hy
      exact hDx l
    | algebraMap k =>
      exact D.map_algebraMap k
    | add a b ha hb h1 h2 =>
      have : (⟨a + b, add_mem ha hb⟩ : F) = ⟨a, ha⟩ + ⟨b, hb⟩ := rfl
      rw [this, D.map_add, h1, h2, add_zero]
    | inv a ha h1 =>
      have : (⟨a⁻¹, inv_mem ha⟩ : F) = (⟨a, ha⟩ : F)⁻¹ := rfl
      rw [this, Derivation.leibniz_inv, h1, smul_zero]
    | mul a b ha hb h1 h2 =>
      have : (⟨a * b, mul_mem ha hb⟩ : F) = ⟨a, ha⟩ * ⟨b, hb⟩ := rfl
      rw [this, D.leibniz, h1, h2, smul_zero, smul_zero, add_zero]
  have hsub : Subsingleton (Ω[F⁄K]) := by
    have hspan := KaehlerDifferential.span_range_derivation K F
    have : Submodule.span F (Set.range (KaehlerDifferential.D K F)) = ⊥ := by
      rw [Submodule.span_eq_bot]
      rintro _ ⟨f, rfl⟩
      exact hD0 f
    rw [this] at hspan
    refine subsingleton_of_forall_eq 0 fun ω => ?_
    have hω : ω ∈ (⊤ : Submodule F (Ω[F⁄K])) := trivial
    rw [← hspan] at hω
    exact (Submodule.mem_bot F).1 hω
  have hU : Algebra.FormallyUnramified K F := ⟨hsub⟩
  have hE : Algebra.EssFiniteType K F := by
    rw [IntermediateField.essFiniteType_iff]
    have : Set.range x = ((Finset.univ.image x : Finset L) : Set L) := by simp
    rw [hF, this]
    exact IntermediateField.fg_adjoin_finset _
  have hS : Algebra.IsSeparable K F := Algebra.FormallyUnramified.isSeparable K F
  have := (Algebra.IsSeparable.isAlgebraic K F).isAlgebraic (x' l)
  exact this.algHom F.val

end SemialgMoments.ArithVar.VarN
