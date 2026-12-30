module

public import Mathlib.RingTheory.TensorProduct.IncludeLeftSubRight
public import OAI.NumberTheory.Transcendence.Geo.Point.SFT
public import Mathlib.CategoryTheory.Preadditive.Basic
public import OAI.NumberTheory.Transcendence.Geo.Point.Yoneda
public import OAI.NumberTheory.Transcendence.Geo.Proj.Defs
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Geometrically.Connected
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Sites.Fpqc

/-!
# Flat site lifting

For kernels having special fibers (`FF.Special`), exact left and
middle, and faithfully flat projection, obtain `Extension`.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory Limits
open scoped TensorProduct

namespace OAI.NumberTheory.Transcendence.FF

variable {R B : Type} [CommRing R] [CommRing B] [Algebra R B]

section

variable [Module.FaithfullyFlat R B] {X : Scheme.{0}}

private lemma eff : EffectiveEpi (Sp.map (algebraMap R B)) := by
  obtain ⟨_,_⟩ := (flat_and_surjective_SpecMap_iff (CommRingCat.ofHom (algebraMap R B))).mpr
    (RingHom.faithfullyFlat_algebraMap_iff.mpr inferInstance)
  exact inferInstanceAs (EffectiveEpi (Spec.map (CommRingCat.ofHom (algebraMap R B))))

lemma injective_map :
    Function.Injective (fun x : X.pt R => x.map (algebraMap R B)) := by
  have := eff (R := R) (B := B)
  intro x y h
  exact Scheme.pt.ext ((cancel_epi (Sp.map _)).mp (show _ from congrArg Scheme.pt.hom h))


end

set_option backward.isDefEq.respectTransparency.types false in
lemma liftFF {X Y : Scheme.{0}} (f : Y ⟶ X) [Flat f] [QuasiCompact f] [Surjective f]
    (x : X.pt R) :
    ∃ (B : Type) (_ : CommRing B) (_ : Algebra R B), Module.FaithfullyFlat R B ∧
      ∃ y, f.pt y = x.map (algebraMap R B) := by
  have := QuasiCompact.compactSpace_of_compactSpace (pullback.snd f x.hom)
  let U := (pullback f x.hom).affineCover.finiteSubcover
  let T := Γ(∐ U.X, ⊤)
  let g : Sp T ⟶ pullback f x.hom := (∐ U.X).isoSpec.inv ≫ Sigma.desc U.f
  have : Flat (Sigma.desc U.f) := IsZariskiLocalAtSource.sigmaDesc (fun _ => inferInstance)
  let t : (Sp R).pt T := ⟨g ≫ pullback.snd ..⟩
  let := t.toRingHom.toAlgebra
  have e : Sp.map (algebraMap R T) = g ≫ pullback.snd .. :=
    congrArg Scheme.pt.hom (Sp.pt_toRingHom t)
  refine ⟨T, _, this, ?_, ⟨g ≫ pullback.fst ..⟩, Scheme.pt.ext ?_⟩
  · apply RingHom.faithfullyFlat_algebraMap_iff.mp
    apply (flat_and_surjective_SpecMap_iff (CommRingCat.ofHom (algebraMap R T))).mp
    rw [← Sp.map, e]
    exact ⟨inferInstance, inferInstance⟩
  · change (g ≫ _) ≫ _ = Sp.map _ ≫ _
    rw [e, Category.assoc g, Category.assoc g, pullback.condition]

variable {S : Scheme.{0}} (s : S.pt R)

section
variable {B' B'' : Type} [CommRing B'] [CommRing B''] [Algebra R B'] [Algebra R B'']




variable {G s}


end



variable {G}



variable {s}











end OAI.NumberTheory.Transcendence.FF
