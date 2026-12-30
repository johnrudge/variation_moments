module

public import SemialgMoments.Families.LiftNorm2
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# Lemma lift: coordinates and algebraicity over `k[x]`

* `coordHom k Ω : k[x₁, …, x_p] → (Ω → ℂ)`, `x_i ↦` the `i`-th coordinate function.
* **`isAlgebraic_of_poly`**: a real function `φ` whose graph lies in the zero set of a nonzero
  integer polynomial `P(x, t)` is algebraic over `k[x]` inside `Ω → ℂ`.
-/

@[expose] public section
noncomputable section

open Set MvPolynomial

namespace SemialgMoments.Families.LiftFun

variable {p : ℕ}

/-- The `i`-th coordinate function on `Ω`. -/
def coordF (Ω : Set (Fin p → ℝ)) (i : Fin p) : Ω → ℂ := fun x => ((x : Fin p → ℝ) i : ℂ)

variable (k : Type*) [Field k] [Algebra k ℂ]

/-- `k[x] → (Ω → ℂ)`. -/
def coordHom (Ω : Set (Fin p → ℝ)) : MvPolynomial (Fin p) k →ₐ[k] (Ω → ℂ) :=
  aeval (coordF Ω)

variable {k}

theorem coordHom_eval (Ω : Set (Fin p → ℝ)) (x : Ω) :
    (Pi.evalRingHom (fun _ : Ω => ℂ) x).comp (coordHom k Ω).toRingHom =
      eval₂Hom (algebraMap k ℂ) (fun i => ((x : Fin p → ℝ) i : ℂ)) := by
  refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
  · simp [coordHom]
  · simp [coordHom, coordF]

theorem eval₂_finSuccEquiv_X (ψ : MvPolynomial (Fin p) k →+* ℂ) (v : Fin p → ℂ)
    (hψ : ∀ i, ψ (X i) = v i) (t : ℂ) (m : Fin (p + 1)) :
    Polynomial.eval₂ ψ t (finSuccEquiv k p (X m)) = (Fin.cons t v : Fin (p + 1) → ℂ) m := by
  induction m using Fin.cases with
  | zero => simp [finSuccEquiv_X_zero]
  | succ i => simp [finSuccEquiv_X_succ, hψ]

theorem eval₂_finSuccEquiv_rename (v : Fin p → ℂ) (t : ℂ) (F : MvPolynomial (Fin (p + 1)) k) :
    Polynomial.eval₂ (eval₂Hom (algebraMap k ℂ) v) t
        (finSuccEquiv k p (rename (finRotate (p + 1)) F)) =
      eval₂ (algebraMap k ℂ) (Fin.snoc v t) F := by
  let f : MvPolynomial (Fin (p + 1)) k →+* ℂ :=
    (Polynomial.eval₂RingHom (eval₂Hom (algebraMap k ℂ) v) t).comp
      ((finSuccEquiv k p).toRingEquiv.toRingHom.comp (rename (finRotate (p + 1))).toRingHom)
  have hf : f = eval₂Hom (algebraMap k ℂ) (Fin.snoc v t) := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) (fun j => ?_)
    · simp only [f, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, rename_C,
        RingEquiv.toRingHom_eq_coe, AlgEquiv.toRingEquiv_toRingHom, coe_eval₂Hom, eval₂_C]
      rw [show (C r : MvPolynomial (Fin (p + 1)) k) = algebraMap k _ r from rfl,
        AlgEquiv.commutes]
      simp [Polynomial.algebraMap_apply]
    · simp only [f, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, rename_X,
        RingEquiv.toRingHom_eq_coe, AlgEquiv.toRingEquiv_toRingHom, coe_eval₂Hom, eval₂_X,
        Polynomial.coe_eval₂RingHom]
      rw [eval₂_finSuccEquiv_X _ v (fun i => by simp) t, Fin.snoc_eq_cons_rotate]
  exact congrArg (fun g : MvPolynomial (Fin (p + 1)) k →+* ℂ => g F) hf

/-- **Algebraicity of a polynomial-graph function.** -/
theorem isAlgebraic_of_poly {Ω : Set (Fin p → ℝ)} {φ : (Fin p → ℝ) → ℝ}
    {P : MvPolynomial (Fin (p + 1)) ℝ} (hPZ : ∀ d, P.coeff d ∈ range (Int.cast : ℤ → ℝ))
    (hP0 : P ≠ 0) (hPφ : ∀ x ∈ Ω, eval (Fin.snoc x (φ x) : Fin (p + 1) → ℝ) P = 0) :
    letI := (coordHom k Ω).toAlgebra
    IsAlgebraic (MvPolynomial (Fin p) k) (fun x : Ω => ((φ x : ℝ) : ℂ)) := by
  letI := (coordHom k Ω).toAlgebra
  haveI : CharZero k := (algebraMap k ℂ).charZero
  obtain ⟨PZ, hPZ'⟩ : P ∈ Set.range (MvPolynomial.map (Int.castRingHom ℝ)) := by
    rw [mem_range_map_iff_coeffs_subset]
    intro c hc
    obtain ⟨d, _, rfl⟩ := mem_coeffs_iff.1 hc
    exact hPZ d
  set F : MvPolynomial (Fin (p + 1)) k := MvPolynomial.map (Int.castRingHom k) PZ
  set Q := finSuccEquiv k p (rename (finRotate (p + 1)) F)
  refine ⟨Q, ?_, ?_⟩
  · intro hQ
    have hF : F = 0 := by
      have h1 := (finSuccEquiv k p).injective (hQ.trans (map_zero _).symm)
      exact rename_injective _ (finRotate (p + 1)).injective (h1.trans (map_zero _).symm)
    apply hP0
    rw [← hPZ']
    have : PZ = 0 := MvPolynomial.map_injective _ (Int.castRingHom k).injective_int
      (hF.trans (map_zero _).symm)
    rw [this, map_zero]
  · funext x
    rw [Polynomial.aeval_def]
    have h1 := Polynomial.hom_eval₂ Q (algebraMap (MvPolynomial (Fin p) k) (Ω → ℂ))
      (Pi.evalRingHom (fun _ : Ω => ℂ) x) (fun x : Ω => ((φ x : ℝ) : ℂ))
    simp only [Pi.evalRingHom_apply] at h1
    rw [Pi.zero_apply, h1]
    have h2 : (Pi.evalRingHom (fun _ : Ω => ℂ) x).comp
        (algebraMap (MvPolynomial (Fin p) k) (Ω → ℂ)) =
        eval₂Hom (algebraMap k ℂ) (fun i => ((x : Fin p → ℝ) i : ℂ)) := coordHom_eval Ω x
    rw [h2, eval₂_finSuccEquiv_rename, MvPolynomial.eval₂_map]
    have h3 := hPφ x x.2
    rw [← hPZ', MvPolynomial.eval_map] at h3
    have h4 := congrArg (fun r : ℝ => (r : ℂ)) h3
    simp only [Complex.ofReal_zero] at h4
    rw [← h4, show ((eval₂ (Int.castRingHom ℝ) (Fin.snoc (x : Fin p → ℝ) (φ x)) PZ : ℝ) : ℂ) =
      Complex.ofRealHom (eval₂ (Int.castRingHom ℝ) (Fin.snoc (x : Fin p → ℝ) (φ x)) PZ) from rfl,
      eval₂_comp_left]
    congr 1
    · exact RingHom.ext_int _ _
    · funext i
      induction i using Fin.lastCases with
      | last => simp
      | cast j => simp

end SemialgMoments.Families.LiftFun
