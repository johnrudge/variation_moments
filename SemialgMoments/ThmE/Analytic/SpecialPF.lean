module

public import SemialgMoments.ThmE.SpecialW

/-!
# Coefficient polynomials in the coordinates of Lemma special

`PF.extPt`: a family with polynomial coefficients in the parameters has polynomial coefficients
in the coordinates `z` of `extPt u z`. `fval_congr`: the value of a family depends only on the
parameters it uses.
-/

@[expose] public section
noncomputable section

open Filter Topology Set
open scoped Classical PowerSeries

namespace SemialgMoments.ThmE.Concrete

open MvPolynomial

variable {Param : Type}

theorem aeval_extPt {n m : ℕ} (u : Fin n → Param) (z : Fin n ⊕ Fin m → ℂ)
    (q : MvPolynomial Param ℚ) :
    aeval z (aeval (fun p : Param => if h : ∃ j, u j = p then
      (MvPolynomial.X (Sum.inl (Classical.choose h)) : MvPolynomial (Fin n ⊕ Fin m) ℚ) else 0) q) =
      aeval (extPt u z) q := by
  rw [← AlgHom.comp_apply, comp_aeval]
  congr 2
  funext p
  simp only [extPt]
  split_ifs <;> simp

theorem PF.extPt {n m : ℕ} (u : Fin n → Param) {S : Set Param} {F : (Param → ℂ) → ℂ⟦X⟧}
    (hF : PF S F) : PF (univ : Set (Fin n ⊕ Fin m)) (fun z => F (Concrete.extPt u z)) := by
  intro N
  obtain ⟨p, -, hp⟩ := hF N
  refine ⟨aeval (fun p : Param => if h : ∃ j, u j = p then
      (MvPolynomial.X (Sum.inl (Classical.choose h)) : MvPolynomial (Fin n ⊕ Fin m) ℚ) else 0) p,
    by rw [supported_univ]; trivial, fun z => ?_⟩
  rw [hp, aeval_extPt]

theorem fval_congr (W : Fam Param) {c c' : Param → ℂ} (h : ∀ p ∈ paramsF W, c p = c' p) :
    fval c W = fval c' W := by
  ext N
  obtain ⟨q, hq, hcoef⟩ := PF.fval W N
  rw [hcoef, hcoef]
  refine aeval_eq_of_vars q c c' fun v hv => h v ?_
  exact_mod_cast (mem_supported.1 hq) hv

theorem extPt_apply {n m : ℕ} {u : Fin n → Param} (hu : Function.Injective u)
    (z : Fin n ⊕ Fin m → ℂ) (j : Fin n) : extPt u z (u j) = z (Sum.inl j) := by
  have h : ∃ j', u j' = u j := ⟨j, rfl⟩
  simp only [extPt, dite_eq_left h]
  rw [hu (Classical.choose_spec h)]

theorem continuous_extPt {n m : ℕ} (u : Fin n → Param) :
    Continuous (fun z : Fin n ⊕ Fin m → ℂ => extPt u z) := by
  refine continuous_pi fun p => ?_
  simp only [extPt]
  split_ifs
  · exact continuous_apply _
  · exact continuous_const

end SemialgMoments.ThmE.Concrete
