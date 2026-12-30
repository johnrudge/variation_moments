module

public import SemialgMoments.ThmE.Furst.Lift
public import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Auxiliary lemmas for the proof of Furstenberg's theorem

* `eval_spec_factor`: with `n = deg S` distinct roots `φ_j`, `S_z(x) = lead(z) ∏ (x - φ_j)`.
* `sum_image_res`: rewriting the residue sum over the root set as a sum over indices.
-/

@[expose] public section
noncomputable section

open Complex Real Metric Set Polynomial
open scoped Classical

namespace SemialgMoments.ThmE.Furst

open SemialgMoments.Monodromy

theorem eval_factor {p : ℂ[X]} (hp : p ≠ 0) {n : ℕ} (hn : p.natDegree = n) (φ : Fin n → ℂ)
    (hinj : Function.Injective φ) (hroot : ∀ j, p.eval (φ j) = 0) (x : ℂ) :
    p.eval x = p.leadingCoeff * ∏ ξ ∈ Finset.univ.image φ, (x - ξ) := by
  have hcard := IsAlgClosed.card_roots_eq_natDegree (p := p)
  have hle : (Finset.univ.image φ).val ≤ p.roots := by
    rw [Multiset.le_iff_subset (Finset.univ.image φ).nodup]
    intro ξ hξ
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 (show ξ ∈ Finset.univ.image φ from hξ)
    exact (mem_roots hp).2 (hroot j)
  have heq : (Finset.univ.image φ).val = p.roots := by
    refine Multiset.eq_of_le_of_card_le hle ?_
    rw [hcard, hn, Finset.card_val, Finset.card_image_of_injective _ hinj, Finset.card_univ,
      Fintype.card_fin]
  have h := C_leadingCoeff_mul_prod_multiset_X_sub_C hcard
  conv_lhs => rw [← h]
  rw [← heq, eval_mul, eval_C, eval_multiset_prod, Multiset.map_map, Finset.prod_eq_multiset_prod]
  congr 2
  refine Multiset.map_congr rfl fun ξ _ => ?_
  simp

theorem sum_image_res {n : ℕ} (φ : Fin n → ℂ) (hinj : Function.Injective φ) (A : ℂ[X]) (r : ℝ) :
    ∑ ξ ∈ Finset.univ.image φ with ‖ξ‖ < r, A.eval ξ / ∏ η ∈ (Finset.univ.image φ).erase ξ, (ξ - η) =
      ∑ j ∈ Finset.univ.filter (fun j => ‖φ j‖ < r),
        A.eval (φ j) * ∏ i ∈ Finset.univ.erase j, (φ j - φ i)⁻¹ := by
  rw [Finset.filter_image, Finset.sum_image fun a _ b _ h => hinj h]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.image_erase hinj, Finset.prod_image fun a _ b _ h => hinj h, div_eq_mul_inv,
    Finset.prod_inv_distrib]

end SemialgMoments.ThmE.Furst
