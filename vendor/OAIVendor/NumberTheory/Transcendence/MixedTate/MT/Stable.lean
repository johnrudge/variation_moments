module

public import Mathlib.CategoryTheory.Linear.LinearFunctor
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.CategoryTheory.Triangulated.Functor
public import OAIVendor.NumberTheory.Transcendence.MixedTate.MT.Tri
public import Mathlib.CategoryTheory.Triangulated.Subcategory
public import Mathlib.CategoryTheory.Triangulated.TStructure.Heart
public import Mathlib.CategoryTheory.Triangulated.TStructure.AbelianSubcategory
public import Mathlib.CategoryTheory.Idempotents.Basic
public import Mathlib.CategoryTheory.Monoidal.Subcategory

/-! # Formal stabilization and the mixed t-structure

Take an effective triangulated category C with objects Tₙ and
twist functor F carrying Tₙ to Tₙ₊₁. Pass to the stable category,
i.e. formally invert F, giving Tₙ for n ∈ ℤ.

* `OneRange` passes from effective to stable. Thus, under the
  concentration hypothesis, we have the mixed t-structure on
  the stable triangulated hull, with heart the extension closure
  of stable Tates (`Heart`), and likewise effectively.
* An object is in that heart iff represented, after clearing
  denominators, in the effective heart.
* If we have fully faithful realizations on the effective
  heart compatible with F-successor, they assemble to a fully
  faithful realization on the stable heart. Thus to identify
  the stable heart we only need effectively presented data;
  see `Window` and `realize`.

This uses `Tail` for formal stabilization (colimit over
iterations of F).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.MT

open CategoryTheory Category Limits Preadditive ZeroObject Triangulated Pretriangulated Filter

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

section

variable {I : Type*}

/-- The heart as a property. -/
def Env (T : I → C) : ObjectProperty C := Heart T

abbrev ECat (T : I → C) := (Env T).FullSubcategory

variable {T : I → C}

instance : (Env T).IsClosedUnderIsomorphisms := ⟨fun e h => Filt.iso h e⟩


variable [IsTriangulated C]



end

/-- The structure in C needed to express the inversion of a twist:
Tate objects T and an endofunctor F incrementing the index.
Used below with triangulated F. -/
def Step (F : C ⥤ C) (T : ℕ → C) : Prop :=
  ∀ n, Nonempty (F.obj (T n) ≅ T (n+1))


namespace Step

variable {T : ℕ → C} {F : C ⥤ C}


section
omit [HasZeroObject C] [HasShift C ℤ]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]




end

variable [F.CommShift ℤ] [F.IsTriangulated]





theorem env_step (s : Step F T) {x} (p : Env T x) : Env T (F.obj x) :=
  Filt.map p (triangulated_pairs _) fun i _ =>
    Filt.iso (Filt.line (i+1) trivial) (s i).some.symm


end Step

variable {T : ℕ → C} {F : C ⥤ C} [F.CommShift ℤ] [F.IsTriangulated]



def Step.advance (s : Step F T) : ECat T ⥤ ECat T :=
  (Env T).lift ((Env T).ι ⋙ F) fun x => s.env_step x.property



variable (s : Step F T) {n : ℕ}






variable {D : Type*} [Category* D]

/-- Realization data on the effective hearts (one copy for each
denominator), with a natural transition isomorphism. -/
structure Levels (s : Step F T) (D : Type*) [Category* D] where
  layer (n : ℕ) : ECat T ⥤ D
  next (n : ℕ) : layer n ≅ s.advance ⋙ layer (n+1)

variable {s} (L : Levels s D)



namespace Window

variable {L}









end Window

namespace Levels










end Levels



open MonoidalCategory

section

variable [MonoidalCategory C]

def pureObj (T : ℕ → C) (n : ℕ) : ECat T := ⟨T n, Filt.line n trivial⟩

/-- Standard Tate tower. -/
structure TensorTower (T : ℕ → C) : Prop where
  unit : Nonempty (T 0 ≅ 𝟙_ C)
  mul (i j : ℕ) : Nonempty (T i ⊗ T j ≅ T (i+j))

omit [Preadditive C] [HasShift C ℤ]
    [HasZeroObject C] [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C] in
theorem TensorTower.step (a : TensorTower T) : Step (tensorRight (T 1)) T :=
  fun _ => a.mul _ 1

theorem TensorTower.isMonoidal (a : TensorTower T) (l : ∀ x : C, Pairs (tensorLeft x))
    (r : ∀ x : C, Pairs (tensorRight x)) :
    (Env T).IsMonoidal where
  prop_unit := Filt.iso (Filt.line 0 trivial) a.unit.some
  prop_tensor _ _ x y := Filt.map x (r _) fun i _ =>
    Filt.map (F := tensorLeft (T i)) y (l _) fun j _ => Filt.iso (Filt.line _ trivial) (a.mul i j).some.symm

variable [(Env T).IsMonoidal]

def Step.tensorIso (s : Step F T) (a : tensorRight (T 1) ≅ F) :
    tensorRight (pureObj T 1) ≅ s.advance :=
  NatIso.ofComponents (fun x => (Env T).isoMk (a.app x.obj))
    fun f => (Env T).ι.map_injective (a.hom.naturality f.hom)

end

variable [MonoidalCategory D]

/-- Denominators in a tensor category: negative powers of U. -/
structure Denoms (U : D) where
  neg (n : ℕ) : D
  unit : neg 0 ≅ 𝟙_ D
  cancel (n : ℕ) : neg n ≅ U ⊗ neg (n+1)

namespace Denoms

variable {U : D} (N : Denoms U)

theorem splits (n : ℕ) : ∃ X, Nonempty (X ⊗ N.neg n ≅ 𝟙_ D) := by
  induction n with
  | zero => exact ⟨_, ⟨(λ_ _) ≪≫ N.unit⟩⟩
  | succ n ih =>
    obtain ⟨X, ⟨e⟩⟩ := ih
    exact ⟨X ⊗ U, ⟨(α_ _ _ _) ≪≫ (tensorLeft X).mapIso (N.cancel n).symm ≪≫ e⟩⟩

def tens {X Y : D} (e : X ≅ Y) : tensorRight X ≅ tensorRight Y :=
  (curriedTensor D).flip.mapIso e

def trivialize {X Y : D} (e : X ⊗ Y ≅ 𝟙_ D) :
    tensorRight X ⋙ tensorRight Y ≅ 𝟭 D :=
  (tensorRightTensor X Y).symm ≪≫ tens e ≪≫ rightUnitorNatIso D

instance [BraidedCategory D] (n : ℕ) : (tensorRight (N.neg n)).IsEquivalence := by
  obtain ⟨X, ⟨e⟩⟩ := N.splits n
  exact .mk' (tensorRight X) (trivialize ((β_ _ _) ≪≫ e)).symm (trivialize e)

end Denoms

variable [MonoidalCategory C] [(Env T).IsMonoidal]

/-- Given an effective tensor realization H into D, and negative powers N
of the Tate line H(1), compute the stable realization by clearing
denominators. -/
def tensorLevels (s : Step F T) (a : tensorRight (T 1) ≅ F)
    (H : ECat T ⥤ D) [H.Monoidal] (N : Denoms (H.obj (pureObj T 1))) :
    Levels s D where
  layer n := H ⋙ tensorRight (N.neg n)
  next n := Functor.isoWhiskerLeft H
      (Denoms.tens (N.cancel n) ≪≫ tensorRightTensor _ _) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (Functor.Monoidal.commTensorRight H (pureObj T 1) ≪≫
      Functor.isoWhiskerRight (s.tensorIso a) H) _ ≪≫
    Functor.associator _ _ _


variable [SymmetricCategory C] [SymmetricCategory D]



end OAI.NumberTheory.Transcendence.MixedTate.MT
