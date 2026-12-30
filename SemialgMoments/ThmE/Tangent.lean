module

public import SemialgMoments.ThmE.Closure
public import Mathlib.Algebra.DualNumber
public import Mathlib.Algebra.MvPolynomial.PDeriv

/-!
# Theorem E: tangent spaces and Lemma closure (3)

The Zariski tangent space at a point `a ∈ A(B)` is defined through dual numbers: `v` is tangent at
`a` when `a + ε v` is a `B[ε]`-point of `A`. Left translation by a point of `A(B)` maps tangent
spaces to tangent spaces, so `T_a = a · 𝔟` (Lemma closure (3)). The tangent space at `1` over `B`
is spanned by the rational tangent vectors (`tangent_one_expand`).
-/

@[expose] public section
noncomputable section

namespace SemialgMoments.ThmE

open MvPolynomial Matrix TrivSqZeroExt
open scoped Classical
set_option linter.unusedSectionVars false

variable {n : Type*} [Fintype n] [DecidableEq n] (G : Subgroup (GL n ℚ))

section Dual
variable {σ : Type*} [Fintype σ] {B : Type*} [CommRing B] [Algebra ℚ B]

/-- The point `c + ε v`. -/
def dualPt (c v : σ → B) : σ → TrivSqZeroExt B B := fun s => inl (c s) + inr (v s)

/-- First-order Taylor formula for polynomials at a dual point. -/
theorem aeval_dualPt (Q : MvPolynomial σ ℚ) (c v : σ → B) :
    aeval (dualPt c v) Q = inl (aeval c Q) + inr (∑ s, aeval c (pderiv s Q) * v s) := by
  induction Q using MvPolynomial.induction_on with
  | C a =>
    simp [pderiv_C, algebraMap_eq_inl']
  | add p q hp hq =>
    simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib, inl_add, inr_add]
    abel
  | mul_X p i hp =>
    simp only [map_mul, hp, aeval_X, dualPt]
    ext
    · simp
    · simp only [snd_mul, fst_add, fst_inl, fst_inr, snd_add, snd_inl, snd_inr, add_zero,
        zero_add, smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
      simp only [Derivation.leibniz, pderiv_X, smul_eq_mul, map_add, map_mul, aeval_X, add_mul,
        Finset.sum_add_distrib, Pi.single_apply]
      simp [Finset.sum_mul, Finset.mul_sum, mul_comm, mul_left_comm, mul_assoc]

end Dual

section Tan
variable {B : Type*} [CommRing B] [Algebra ℚ B]

/-- Tangent vectors at `a`. -/
def Tset (a : Sig n → B) : Set (Sig n → B) :=
  {v | dualPt a v ∈ Apts (Hset G) (TrivSqZeroExt B B)}

theorem inl_comp_mem {a : Sig n → B} (ha : a ∈ Apts (Hset G) B) :
    (fun s => (inl (a s) : TrivSqZeroExt B B)) ∈ Apts (Hset G) (TrivSqZeroExt B B) :=
  algHom_mem G (inlAlgHom ℚ B B) ha

theorem mulPt_dualPt (a a' v : Sig n → B) :
    mulPt (fun s => (inl (a s) : TrivSqZeroExt B B)) (dualPt a' v)
      = dualPt (mulPt a a') (mulPt a v) := by
  funext s
  rcases s with ⟨i, j⟩ | ⟨⟩
  · simp only [mulPt, ofPair, Matrix.mul_apply, mat, dualPt]
    ext
    · simp [fst_sum]
    · simp [snd_sum]
  · simp only [mulPt, ofPair, dco, dualPt]
    ext <;> simp

/-- **Lemma closure (3)**, one inclusion: translation maps tangent spaces to tangent spaces. -/
theorem tangent_translate {a a' v : Sig n → B} (ha : a ∈ Apts (Hset G) B)
    (hv : v ∈ Tset G a') : mulPt a v ∈ Tset G (mulPt a a') := by
  unfold Tset
  rw [Set.mem_ofPred_eq, ← mulPt_dualPt]
  exact mulPt_mem G (inl_comp_mem G ha) hv

/-- **Lemma closure (3).** Every tangent vector at `x` is `x · β` with `β` tangent at `1`. -/
theorem tangent_at {x v : Sig n → B} (hx : x ∈ Apts (Hset G) B) (hv : v ∈ Tset G x) :
    ∃ β ∈ Tset G (onePt : Sig n → B), v = mulPt x β := by
  refine ⟨mulPt (invPt x) v, ?_, ?_⟩
  · have := tangent_translate G (invPt_mem G hx) hv
    rwa [invPt_mulPt G hx] at this
  · rw [← mulPt_assoc, mulPt_invPt G hx, onePt_mulPt]

theorem onePt_eq_ratPt : (onePt : Sig n → B) = ratPt (onePt : Sig n → ℚ) := by
  have := comp_onePt (n := n) (algebraMap ℚ B)
  exact this.symm

/-- The tangent condition at `1`, through the first-order Taylor formula. -/
theorem mem_Tset_one_iff (v : Sig n → B) :
    v ∈ Tset G (onePt : Sig n → B) ↔ ∀ Q ∈ vanI (Hset G),
      ∑ s, algebraMap ℚ B (eval (onePt : Sig n → ℚ) (pderiv s Q)) * v s = 0 := by
  have h1 : (onePt : Sig n → B) ∈ Apts (Hset G) B := by
    rw [onePt_eq_ratPt]; exact ratPt_mem_Apts (onePt_mem_Hset G)
  have hev : ∀ P : MvPolynomial (Sig n) ℚ,
      aeval (onePt : Sig n → B) P = algebraMap ℚ B (eval (onePt : Sig n → ℚ) P) := by
    intro P; rw [onePt_eq_ratPt, aeval_ratPt]
  unfold Tset
  simp only [Set.mem_ofPred_eq, Apts, aeval_dualPt]
  refine forall₂_congr fun Q hQ => ?_
  rw [h1 Q hQ, inl_zero, zero_add]
  simp only [hev]
  constructor
  · intro h; have := congrArg snd h; simpa using this
  · intro h; rw [h, inr_zero]

/-- The tangent space at `1` over `B` is spanned by rational tangent vectors. -/
theorem tangent_one_expand {κ : Type*} (b : Module.Basis κ ℚ B)
    {β : Sig n → B} (hβ : β ∈ Tset G (onePt : Sig n → B)) :
    (∀ α, (fun s => b.repr (β s) α) ∈ Tset G (onePt : Sig n → ℚ)) ∧
    β = ∑ α ∈ Finset.univ.biUnion (fun s => (b.repr (β s)).support),
      b α • ratPt (fun s => b.repr (β s) α) := by
  set S := Finset.univ.biUnion (fun s => (b.repr (β s)).support)
  have hexp : ∀ s, β s = ∑ α ∈ S, b α * algebraMap ℚ B (b.repr (β s) α) := by
    intro s
    set c := b.repr (β s) with hc
    have key : β s = ∑ α ∈ c.support, c α • b α := by
      conv_lhs => rw [← b.linearCombination_repr (β s)]
      rw [Finsupp.linearCombination_apply, Finsupp.sum]
    have hsub : c.support ⊆ S :=
      Finset.subset_biUnion_of_mem (fun s => (b.repr (β s)).support) (Finset.mem_univ s)
    rw [key, Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun α _ => ?_
      rw [Algebra.smul_def, mul_comm]
    · intro α _ hα
      rw [Finsupp.notMem_support_iff] at hα
      rw [hα, zero_smul]
  refine ⟨fun α => ?_, ?_⟩
  · rw [mem_Tset_one_iff] at hβ ⊢
    intro Q hQ
    have h0 : ∑ s, algebraMap ℚ B (eval (onePt : Sig n → ℚ) (pderiv s Q)) *
        (∑ α ∈ S, b α * algebraMap ℚ B (b.repr (β s) α)) = 0 := by
      rw [← hβ Q hQ]; refine Finset.sum_congr rfl fun s _ => ?_; rw [← hexp s]
    simp only [Finset.mul_sum] at h0
    rw [Finset.sum_comm] at h0
    have hli := b.linearIndependent
    rw [linearIndependent_iff'] at hli
    have := hli S (fun α => ∑ s, eval (onePt : Sig n → ℚ) (pderiv s Q) * b.repr (β s) α) (by
      rw [← h0]; refine Finset.sum_congr rfl fun α _ => ?_
      rw [Finset.sum_smul]; refine Finset.sum_congr rfl fun s _ => ?_
      rw [Algebra.smul_def, map_mul]; ring)
    simp only [Algebra.algebraMap_self, RingHom.id_apply]
    by_cases hα : α ∈ S
    · exact this α hα
    · refine Finset.sum_eq_zero fun s _ => ?_
      have : b.repr (β s) α = 0 := by
        by_contra hne; exact hα (Finset.mem_biUnion.2 ⟨s, Finset.mem_univ _,
          Finsupp.mem_support_iff.2 hne⟩)
      rw [this, mul_zero]
  · funext s
    rw [Finset.sum_apply, hexp s]
    refine Finset.sum_congr rfl fun α _ => ?_
    simp [ratPt, smul_eq_mul]

end Tan

end SemialgMoments.ThmE
