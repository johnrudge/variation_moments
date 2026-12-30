module

public import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
public import Mathlib.RingTheory.Algebraic.Basic

/-!
# Transferring algebraicity along ring homomorphisms

Small lemmas used in Theorem `shifts`: algebraicity is transported along a ring homomorphism
`f` which is compatible with a homomorphism of coefficient rings (`isAlgebraic_transfer`), and
pulled back along an injective `f` when the coefficient map is bijective
(`isAlgebraic_transfer_rev`). A finite family each of whose members is transcendental over the
others (for all subfamilies) is algebraically independent (`indepOn_of_transcendental`).
-/

@[expose] public section
noncomputable section

open Polynomial

namespace SemialgMoments.Shifts

theorem isAlgebraic_transfer {R B R₂ F₂ : Type*} [CommRing R] [CommRing B] [CommRing R₂]
    [CommRing F₂] [Algebra R B] [Algebra R₂ F₂] (f : B →+* F₂) (g : R →+* R₂)
    (hg : Function.Injective g) (hcomm : ∀ r, algebraMap R₂ F₂ (g r) = f (algebraMap R B r))
    {y : B} (h : IsAlgebraic R y) : IsAlgebraic R₂ (f y) := by
  obtain ⟨p, hp0, hpy⟩ := h
  refine ⟨p.map g, (Polynomial.map_ne_zero_iff hg).2 hp0, ?_⟩
  rw [aeval_def, eval₂_map]
  have : (algebraMap R₂ F₂).comp g = f.comp (algebraMap R B) := RingHom.ext hcomm
  rw [this, ← hom_eval₂, ← aeval_def, hpy, map_zero]

theorem isAlgebraic_transfer_rev {R B R₂ F₂ : Type*} [CommRing R] [CommRing B] [CommRing R₂]
    [CommRing F₂] [Algebra R B] [Algebra R₂ F₂] (f : B →+* F₂) (hf : Function.Injective f)
    (g : R ≃+* R₂) (hcomm : ∀ r, algebraMap R₂ F₂ (g r) = f (algebraMap R B r))
    {y : B} (h : IsAlgebraic R₂ (f y)) : IsAlgebraic R y := by
  obtain ⟨q, hq0, hqy⟩ := h
  refine ⟨q.map (g.symm : R₂ →+* R), (Polynomial.map_ne_zero_iff g.symm.injective).2 hq0, ?_⟩
  apply hf
  rw [map_zero, aeval_def, hom_eval₂]
  have : f.comp (algebraMap R B) = (algebraMap R₂ F₂).comp (g : R →+* R₂) :=
    RingHom.ext fun r => (hcomm r).symm
  rw [this, ← eval₂_map, Polynomial.map_map]
  have : (g : R →+* R₂).comp (g.symm : R₂ →+* R) = RingHom.id R₂ :=
    RingHom.ext fun r => g.apply_symm_apply r
  rw [this, Polynomial.map_id, ← aeval_def, hqy]

/-- Algebraicity over a subalgebra is transported by a ring hom mapping it into another. -/
theorem isAlgebraic_subalgebra_map {K F : Type*} [Field K] [Field F] [Algebra K F]
    (A B : Subalgebra K F) (τ : F →+* F) (hτ : Function.Injective τ) (hAB : ∀ a ∈ A, τ a ∈ B)
    {y : F} (h : IsAlgebraic A y) : IsAlgebraic B (τ y) := by
  refine isAlgebraic_transfer τ ((τ.comp (A.val : A →+* F)).codRestrict B fun a => hAB a a.2)
    (fun a b hab => Subtype.ext (hτ (congrArg Subtype.val hab))) (fun r => rfl) h

variable {K F ι : Type*} [Field K] [Field F] [Algebra K F]

/-- A finite family each of whose members is transcendental over every subfamily of the others
is algebraically independent. -/
theorem indepOn_of_transcendental (x : ι → F) (V : Finset ι)
    (h : ∀ W ⊆ V, ∀ i ∈ W, Transcendental (Algebra.adjoin K (x '' ((W : Set ι) \ {i}))) (x i)) :
    AlgebraicIndepOn K x (V : Set ι) := by
  classical
  induction V using Finset.strongInduction with
  | H V ih =>
    rcases V.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
    · simp only [Finset.coe_empty]
      exact algebraicIndependent_empty_type
    · let y : ↥(V : Set ι) → F := fun j => x j
      rw [AlgebraicIndepOn, AlgebraicIndependent.iff_transcendental_adjoin_image (x := y) ⟨i, hi⟩]
      constructor
      · -- the remaining family
        have hsub : V.erase i ⊂ V := Finset.erase_ssubset hi
        have hrest := ih (V.erase i) hsub fun W hW j hj => h W (hW.trans hsub.subset) j hj
        let e : {j : (V : Set ι) // j ≠ ⟨i, hi⟩} ≃ ((V.erase i : Finset ι) : Set ι) :=
          { toFun := fun j => ⟨j.1.1, by
              simp only [Finset.coe_erase, Set.mem_sdiff, Finset.mem_coe, Set.mem_singleton_iff]
              exact ⟨j.1.2, fun h' => j.2 (Subtype.ext h')⟩⟩
            invFun := fun j => ⟨⟨j.1, (Finset.mem_erase.1 j.2).2⟩, fun h' =>
              (Finset.mem_erase.1 j.2).1 (congrArg Subtype.val h')⟩
            left_inv := fun j => rfl
            right_inv := fun j => rfl }
        have hrest' : AlgebraicIndependent K
            ((fun j : ↥((V.erase i : Finset ι) : Set ι) => x j) ∘ e) := hrest.comp e e.injective
        exact hrest'
      · have hT := h V subset_rfl i hi
        have himg : y '' {⟨i, hi⟩}ᶜ = x '' ((V : Set ι) \ {i}) := by
          ext z
          simp only [Set.mem_image, Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_sdiff,
            Finset.mem_coe, y]
          constructor
          · rintro ⟨⟨j, hj⟩, hne, rfl⟩
            exact ⟨j, ⟨hj, fun h' => hne (Subtype.ext h')⟩, rfl⟩
          · rintro ⟨j, ⟨hj, hne⟩, rfl⟩
            exact ⟨⟨j, hj⟩, fun h' => hne (congrArg Subtype.val h'), rfl⟩
        rw [himg]
        exact hT

end SemialgMoments.Shifts

end
