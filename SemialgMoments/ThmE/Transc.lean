module

public import SemialgMoments.ThmE.Mom1.TheoremE9

/-!
# Corollary `transc` of the variation manuscript

From Theorem E (`theoremE₉`):

1. every element of `𝔐` is either a rational function or transcendental over `ℜ`
   (`transc_one`);
2. elements of `𝔐` algebraically independent over `K = ℂ(t)` stay algebraically independent over
   the algebraic closure `ℜ̄` of `ℜ` (`transc_two`);
3. a diagonal (or a derivative of one) that lies in `𝔐` is a rational function (`transc_three`).

The algebra is in the first section and holds for any two linearly disjoint intermediate fields:
an intersection statement (`mem_bot_of_linearDisjoint`) and the transfer of algebraic independence
(`algebraicIndependent_of_linearDisjoint`).  The latter uses
`algebraicIndependent_iff_linearIndependent_monomials`, which Mathlib does not have in this form.
The three statements carry exactly the hypotheses of `theoremE₉`: `AtomHyp₃` and `InputHyp`.
-/

@[expose] public section
noncomputable section

open scoped PowerSeries

namespace SemialgMoments.ThmE.Transc

/-! ### Linear disjointness -/

/-- **Algebraic independence is linear independence of the monomials.** -/
theorem algebraicIndependent_iff_linearIndependent_monomials {R A : Type*} [Field R] [CommRing A]
    [Algebra R A] {ι : Type*} (x : ι → A) :
    AlgebraicIndependent R x ↔
      LinearIndependent R (fun m : ι →₀ ℕ => m.prod fun i e => x i ^ e) := by
  have hcomp : (fun m : ι →₀ ℕ => m.prod fun i e => x i ^ e)
      = (MvPolynomial.aeval x).toLinearMap ∘ (MvPolynomial.basisMonomials ι R) := by
    funext m
    simp [MvPolynomial.aeval_monomial]
  rw [algebraicIndependent_iff_injective_aeval, hcomp]
  constructor
  · intro h
    exact (MvPolynomial.basisMonomials ι R).linearIndependent.map' _ (LinearMap.ker_eq_bot.mpr h)
  · intro h
    exact LinearMap.injective_of_linearIndependent (MvPolynomial.basisMonomials ι R).span_eq h

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

/-- Linearly disjoint intermediate fields meet in `F`. -/
theorem mem_bot_of_linearDisjoint {A B : IntermediateField F E} (H : A.LinearDisjoint B) {u : E}
    (hA : u ∈ A) (hB : u ∈ B) : u ∈ (⊥ : IntermediateField F E) := by
  rw [← H.inf_eq_bot]
  exact ⟨hA, hB⟩

/-- Elements of `A` algebraically independent over `F` stay algebraically independent over `B`. -/
theorem algebraicIndependent_of_linearDisjoint {A B : IntermediateField F E} (H : A.LinearDisjoint B)
    {ι : Type*} {x : ι → E} (hx : ∀ i, x i ∈ A) (hind : AlgebraicIndependent F x) :
    AlgebraicIndependent B x := by
  rw [algebraicIndependent_iff_linearIndependent_monomials] at hind ⊢
  let a : (ι →₀ ℕ) → A := fun m =>
    ⟨m.prod fun i e => x i ^ e, by
      unfold Finsupp.prod
      exact prod_mem fun i _ => pow_mem (hx i) _⟩
  have ha : LinearIndependent F a := LinearIndependent.of_comp A.val.toLinearMap hind
  exact H.linearIndependent_left ha

/-! ### Corollary `transc` -/

variable {Ω : Type} [Field Ω] [CharZero Ω] [Algebra ℂ Ω] (emb : ℂ⟦X⟧ →ₐ[ℂ] Ω)

open Concrete Analytic Mom1

/-- `ℜ̄`, the algebraic closure of `ℜ` in `Ω`, as a field over `K`. -/
abbrev Rbar : IntermediateField (Kt emb) Ω :=
  (algebraicClosure (Rf emb) Ω).restrictScalars (Kt emb)

/-- **Corollary `transc`(1).**  An element of `𝔐` algebraic over `ℜ` is a rational function. -/
theorem transc_one (hemb : Function.Injective emb) (hA : AtomHyp₃) (hI : InputHyp) {u : Ω}
    (hu : u ∈ Mf emb) (halg : IsAlgebraic (Rf emb) u) :
    u ∈ (⊥ : IntermediateField (Kt emb) Ω) :=
  mem_bot_of_linearDisjoint (theoremE₉ emb hemb hA hI).1 hu
    (show u ∈ algebraicClosure (Rf emb) Ω from mem_algebraicClosure_iff.mpr halg)

/-- **Corollary `transc`(2).**  Elements of `𝔐` algebraically independent over `K` are
algebraically independent over `ℜ̄`. -/
theorem transc_two (hemb : Function.Injective emb) (hA : AtomHyp₃) (hI : InputHyp) {ι : Type*}
    {x : ι → Ω} (hx : ∀ i, x i ∈ Mf emb) (hind : AlgebraicIndependent (Kt emb) x) :
    AlgebraicIndependent (Rbar emb) x :=
  algebraicIndependent_of_linearDisjoint (theoremE₉ emb hemb hA hI).1 hx hind

/-- **Corollary `transc`(3).**  A diagonal, or a derivative of one, which lies in `𝔐` is a rational
function. -/
theorem transc_three (hemb : Function.Injective emb) (hA : AtomHyp₃) (hI : InputHyp) {x : Ω}
    (hdiag : x ∈ diagGen emb) (hx : x ∈ Mf emb) : x ∈ (⊥ : IntermediateField (Kt emb) Ω) := by
  have hR : x ∈ Rf emb := IntermediateField.subset_adjoin _ _ hdiag
  refine transc_one emb hemb hA hI hx ?_
  have := isAlgebraic_algebraMap (R := Rf emb) (A := Ω) ⟨x, hR⟩
  simpa using this

/-! ### Theorem `shifts`: the dilation identity

The proof of Theorem `shifts` begins with `G_{f,h}(at) = G_{af,h}(t)` and
`G_{f,h}(t/(1+bt)) = (1+bt) G_{f-b,h}(t)`, which make `𝔐` stable under the substitutions, and then
reduces to `transc_two`.  The full theorem is proved in `SemialgMoments/Shifts/` (indexed as
`SemialgMoments.Paper.thm_12_1_i` and `thm_12_1_ii`).  Here is the first identity. -/

/-- `G_{f,h}(at) = G_{af,h}(t)`. -/
theorem momentSeries_rescale (n : ℕ) (f h : MvPolynomial (Fin n) ℂ) (a : ℂ) :
    PowerSeries.rescale a (momentSeries n f h) = momentSeries n (MvPolynomial.C a * f) h := by
  ext m
  simp only [momentSeries, PowerSeries.coeff_rescale, PowerSeries.coeff_mk, cubeMoment]
  rw [← MeasureTheory.integral_const_mul]
  congr 1
  funext x
  simp [mul_pow, mul_assoc]

end SemialgMoments.ThmE.Transc
