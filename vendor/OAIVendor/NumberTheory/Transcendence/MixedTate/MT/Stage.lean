module

public import OAIVendor.NumberTheory.Transcendence.MixedTate.MT.Effective
public import OAIVendor.NumberTheory.Transcendence.MixedTate.DA.Monoidal
public import OAIVendor.NumberTheory.Transcendence.MixedTate.MT.Stable

/-!
# Tate categories

Here are the motivic categories, effective and stable, using ordinary
triangulated stabilization.

* Finite smooth cells effective `DAgm`; inverted `InvStage`.
* Tate triangulated hulls `EffTate` and `InvTate`.
* Mixed Tate `EffMixed` and `InvMixed`.

The mixed Tate categories are defined as extension closures; once we
have `Range` we have the stronger positioning:

* The Tate hulls are idempotent complete (thus also thick).
* Mixed Tate is exactly the heart for the mixed t-structure on Tate.
* That t-structure uses ranges of shifts in extensions to characterize
  both halves (see `MT.OneRange.mixed`).

Tensor: On `EffMixed` we inherit the tensor product. For `InvMixed`
see `MT.TensorModel` (specification via symbolic formulas for formal
inversion).
-/

@[expose] public section
noncomputable section

open CategoryTheory Pretriangulated Triangulated Limits MonoidalCategory

namespace OAI.NumberTheory.Transcendence.MixedTate.MT

open DAgm

variable (k : Type) [Field k]

abbrev Qpos (a : ℕ) : DAgm k := (Q k).obj (tate k a)
abbrev twistFunctor : DAgm k ⥤ DAgm k := tensorRight (Qpos k 1)


abbrev EffMixed := ECat (Qpos k)


theorem tower : TensorTower (Qpos k) where
  unit := ⟨Iso.refl _⟩
  mul i j := by
    induction i with
    | zero => rw [zero_add]; exact ⟨λ_ _⟩
    | succ i ih =>
      rw [Nat.succ_add]
      exact ⟨(α_ ((Q k).obj (tateOne k)) (Qpos k i) (Qpos k j)) ≪≫ (tensorLeft _).mapIso ih.some⟩

instance : (Env (Qpos k)).IsMonoidal :=
  (tower k).isMonoidal (fun _ => triangulated_pairs _) (fun _ => triangulated_pairs _)

theorem stepping : Step (twistFunctor k) (Qpos k) := (tower k).step

namespace Range

variable {k}






end Range


end OAI.NumberTheory.Transcendence.MixedTate.MT

namespace OAI.NumberTheory.Transcendence.DAgm

open MixedTate.MT

variable {k : Type} [Field k] {M N P : DAgm k}

lemma coneVert {A B : Cell (SmFT k)} (f : A ⟶ B) :
    TVert ((Q k).obj A) ((Q k).obj B) ((Q k).obj (Cell.cone f)) :=
  ⟨_, _, _, triangle_distinguished f⟩

lemma IsMT.ext (x : M.IsMT) (z : P.IsMT) (t : TVert M N P) : N.IsMT := by
  obtain ⟨_, _, _, h⟩ := t
  obtain ⟨A, B, f, ⟨e⟩⟩ := (triangle_iff _).mp h
  exact (IsMT.extension f (x.iso (Triangle.π₁.mapIso e)) (z.iso (Triangle.π₃.mapIso e))).iso
    (Triangle.π₂.mapIso e.symm)

/-- Small syntax is exactly extension closure. -/
theorem isMT_iff : M.IsMT ↔ Heart (Qpos k) M := by
  constructor
  · intro h
    induction h with
    | zero h => exact .zero h
    | line a => exact .line a trivial
    | iso _ e ih => exact ih.iso e
    | extension f _ _ x z => exact .ext (coneVert f) x z
  · intro h
    induction h with
    | zero h => exact .zero h
    | line a => exact .line a
    | ext t _ _ x z => exact x.ext z t

lemma IsMT.tensor (x : M.IsMT) (y : N.IsMT) : (M ⊗ N).IsMT :=
  isMT_iff.mpr ((Env (Qpos k)).prop_tensor (P₂ := Env (Qpos k)) (Q := Env (Qpos k))
    (isMT_iff.mp x) (isMT_iff.mp y))

end OAI.NumberTheory.Transcendence.DAgm
