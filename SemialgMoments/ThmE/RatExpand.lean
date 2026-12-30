module

public import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
public import Mathlib.RingTheory.MvPolynomial.Tower

/-!
# Theorem E: the rational expansion trick (Lemma closure (1))

Let `Hs` be a set of rational points of `σ → ℚ` and `I` its vanishing ideal. For a commutative
`ℚ`-algebra `B`, a polynomial with coefficients in `B` that vanishes on `Hs` vanishes at every
`B`-point of the zero set of `I`. The proof expands the coefficients in a `ℚ`-basis of `B`.
-/

@[expose] public section
noncomputable section

namespace SemialgMoments.ThmE

open MvPolynomial
open scoped Classical

variable {σ : Type*} (Hs : Set (σ → ℚ))

/-- The vanishing ideal of `Hs`, as a set of rational polynomials. -/
def vanI : Set (MvPolynomial σ ℚ) := {Q | ∀ h ∈ Hs, eval h Q = 0}

variable (B : Type*) [CommRing B] [Algebra ℚ B]

/-- The `B`-points of the zero set of `vanI Hs`. -/
def Apts : Set (σ → B) := {x | ∀ Q ∈ vanI Hs, aeval x Q = 0}

variable {Hs B}

/-- The rational point `h` viewed in `B`. -/
def ratPt (h : σ → ℚ) : σ → B := fun s => algebraMap ℚ B (h s)

theorem aeval_ratPt (h : σ → ℚ) (Q : MvPolynomial σ ℚ) :
    aeval (ratPt h : σ → B) Q = algebraMap ℚ B (eval h Q) := by
  induction Q using MvPolynomial.induction_on <;> simp_all [ratPt]

theorem ratPt_mem_Apts {h : σ → ℚ} (hh : h ∈ Hs) : (ratPt h : σ → B) ∈ Apts Hs B := by
  intro Q hQ
  rw [aeval_ratPt, hQ h hh, map_zero]

/-- The `α`-th rational component of a polynomial over `B`, for a `ℚ`-basis `b` of `B`. -/
def ratComp {κ : Type*} (b : Module.Basis κ ℚ B) (α : κ) (P : MvPolynomial σ B) : MvPolynomial σ ℚ :=
  ∑ m ∈ P.support, monomial m (b.repr (P.coeff m) α)

theorem coeff_ratComp {κ : Type*} (b : Module.Basis κ ℚ B) (α : κ) (P : MvPolynomial σ B)
    (m : σ →₀ ℕ) : (ratComp b α P).coeff m = b.repr (P.coeff m) α := by
  unfold ratComp
  rw [coeff_sum]
  by_cases hm : m ∈ P.support
  · rw [Finset.sum_eq_single m]
    · rw [coeff_monomial, ite_eq_left rfl]
    · intro m' _ hne; rw [coeff_monomial, ite_eq_right hne]
    · intro h; exact absurd hm h
  · rw [Finset.sum_eq_zero]
    · rw [mem_support_iff, not_not] at hm; simp [hm]
    · intro m' hm'; rw [coeff_monomial, ite_eq_right]; rintro rfl; exact hm hm'

/-- The finite set of basis indices used by `P`. -/
def ratIdx {κ : Type*} (b : Module.Basis κ ℚ B) (P : MvPolynomial σ B) : Finset κ :=
  P.support.biUnion fun m => (b.repr (P.coeff m)).support

theorem expand_eq {κ : Type*} (b : Module.Basis κ ℚ B) (P : MvPolynomial σ B) :
    P = ∑ α ∈ ratIdx b P, C (b α) * map (algebraMap ℚ B) (ratComp b α P) := by
  ext m
  rw [coeff_sum]
  simp only [coeff_C_mul, coeff_map, coeff_ratComp]
  set c := b.repr (P.coeff m) with hc
  have key : P.coeff m = ∑ α ∈ c.support, c α • b α := by
    conv_lhs => rw [← b.linearCombination_repr (P.coeff m)]
    rw [Finsupp.linearCombination_apply, Finsupp.sum]
  by_cases hm : m ∈ P.support
  · have hsub : c.support ⊆ ratIdx b P :=
      Finset.subset_biUnion_of_mem (fun m => (b.repr (P.coeff m)).support) hm
    rw [key, Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun α _ => ?_
      rw [Algebra.smul_def, mul_comm]
    · intro α _ hα
      rw [Finsupp.notMem_support_iff] at hα
      rw [hα, zero_smul]
  · rw [mem_support_iff, not_not] at hm
    have hc0 : c = 0 := by rw [hc, hm, map_zero]
    rw [hm, hc0]; simp

variable [Module.Free ℚ B]

/-- **Lemma closure (1).** A polynomial over `B` vanishing on `Hs` vanishes on `Apts Hs B`. -/
theorem vanish_of_vanish_H (P : MvPolynomial σ B)
    (hP : ∀ h ∈ Hs, eval (ratPt h) P = 0) : ∀ x ∈ Apts Hs B, eval x P = 0 := by
  intro x hx
  set b := Module.Free.chooseBasis ℚ B
  -- each rational component lies in the ideal
  have hcomp : ∀ α, ratComp b α P ∈ vanI Hs := by
    intro α h hh
    have h0 := hP h hh
    rw [expand_eq b P] at h0
    simp only [map_sum, map_mul, eval_C, eval_map] at h0
    have hev : ∀ β, eval₂ (algebraMap ℚ B) (ratPt h) (ratComp b β P)
        = algebraMap ℚ B (eval h (ratComp b β P)) := by
      intro β
      rw [← aeval_def, aeval_ratPt]
    simp only [hev] at h0
    have hli := b.linearIndependent
    rw [linearIndependent_iff'] at hli
    have := hli (ratIdx b P) (fun β => eval h (ratComp b β P)) (by
      rw [← h0]; refine Finset.sum_congr rfl fun β _ => ?_
      rw [Algebra.smul_def, mul_comm])
    by_cases hα : α ∈ ratIdx b P
    · exact this α hα
    · -- outside the index set the component is zero
      have : ratComp b α P = 0 := by
        ext m; rw [coeff_ratComp]; change _ = (0 : ℚ)
        by_contra hne
        apply hα
        refine Finset.mem_biUnion.2 ⟨m, ?_, Finsupp.mem_support_iff.2 hne⟩
        rw [mem_support_iff]; intro h0; rw [h0, map_zero] at hne; exact hne rfl
      rw [this, map_zero]
  rw [expand_eq b P]
  simp only [map_sum, map_mul, eval_C, eval_map]
  refine Finset.sum_eq_zero fun α _ => ?_
  have := hx _ (hcomp α)
  rw [aeval_def] at this
  rw [this, mul_zero]

/-- The rational components of a polynomial vanishing on `Hs` lie in the vanishing ideal. -/
theorem ratComp_mem_vanI {κ : Type*} (b : Module.Basis κ ℚ B) (P : MvPolynomial σ B)
    (hP : ∀ h ∈ Hs, eval (ratPt h) P = 0) (α : κ) : ratComp b α P ∈ vanI Hs := by
  intro h hh
  have h0 := hP h hh
  rw [expand_eq b P] at h0
  simp only [map_sum, map_mul, eval_C, eval_map] at h0
  have hev : ∀ β, eval₂ (algebraMap ℚ B) (ratPt h) (ratComp b β P)
      = algebraMap ℚ B (eval h (ratComp b β P)) := by
    intro β
    rw [← aeval_def, aeval_ratPt]
  simp only [hev] at h0
  have hli := b.linearIndependent
  rw [linearIndependent_iff'] at hli
  have := hli (ratIdx b P) (fun β => eval h (ratComp b β P)) (by
    rw [← h0]; refine Finset.sum_congr rfl fun β _ => ?_
    rw [Algebra.smul_def, mul_comm])
  by_cases hα : α ∈ ratIdx b P
  · exact this α hα
  · have : ratComp b α P = 0 := by
      ext m; rw [coeff_ratComp]; change _ = (0 : ℚ)
      by_contra hne
      apply hα
      refine Finset.mem_biUnion.2 ⟨m, ?_, Finsupp.mem_support_iff.2 hne⟩
      rw [mem_support_iff]; intro h0; rw [h0, map_zero] at hne; exact hne rfl
    rw [this, map_zero]

/-- **Lemma closure (1)**, for points in an algebra over the coefficient ring. -/
theorem vanish_of_vanish_H_alg {L : Type*} [CommRing L] [Algebra B L] [Algebra ℚ L]
    [IsScalarTower ℚ B L] (P : MvPolynomial σ B)
    (hP : ∀ h ∈ Hs, eval (ratPt h) P = 0) : ∀ x ∈ Apts Hs L, aeval x P = 0 := by
  intro x hx
  set b := Module.Free.chooseBasis ℚ B
  rw [expand_eq b P]
  simp only [map_sum, map_mul, aeval_C, aeval_map_algebraMap]
  refine Finset.sum_eq_zero fun α _ => ?_
  rw [hx _ (ratComp_mem_vanI b P hP α), mul_zero]

end SemialgMoments.ThmE
