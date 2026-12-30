module

public import OAIVendor.NumberTheory.Transcendence.MixedTate.MT.Lens
public import OAIVendor.NumberTheory.Transcendence.MixedTate.MT.Stage
public import OAIVendor.NumberTheory.Transcendence.MixedTate.DA.Tate
public import OAIVendor.NumberTheory.Transcendence.MixedTate.DA.Triangulated
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
public import OAIVendor.NumberTheory.Transcendence.MixedTate.MT.Tri
public import Mathlib.CategoryTheory.Triangulated.Subcategory
public import Mathlib.CategoryTheory.Triangulated.TStructure.Heart
public import Mathlib.CategoryTheory.Triangulated.TStructure.AbelianSubcategory
public import Mathlib.CategoryTheory.Idempotents.Basic
public import Mathlib.CategoryTheory.Linear.Basic
public import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import OAI.NumberTheory.Transcendence.Groups.RationalPoint
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import OAI.NumberTheory.Transcendence.Groups.RSys.Matrix
public import OAI.NumberTheory.Transcendence.Groups.Affine.Twist
public import SemialgMoments.OAIExt.OAI.NumberTheory.Transcendence.Shared.Matrix.Shift
public import OAI.NumberTheory.Transcendence.Groups.RSys.Reindex
public import Mathlib.Algebra.Algebra.Hom.Rat
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import OAI.NumberTheory.Transcendence.Groups.RSys.Hom
public import OAIVendor.NumberTheory.Transcendence.Groups.RSys.Strict
public import OAI.NumberTheory.Transcendence.Groups.RSys.Biprod
public import OAI.NumberTheory.Transcendence.Groups.Hodge.Exhaust
public import OAI.NumberTheory.Transcendence.Groups.RSys.TateDefs
public import OAI.NumberTheory.Transcendence.Fields.Automorphism
public import SemialgMoments.OAIExt.OAI.NumberTheory.Transcendence.MixedTate.TMatrix.Sys
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
public import OAIVendor.NumberTheory.Transcendence.MixedTate.PathSpan.Spec
public import OAI.NumberTheory.Transcendence.Groups.RSys.Tate
public import OAI.NumberTheory.Transcendence.Groups.RSys.Generated
public import OAIVendor.NumberTheory.Transcendence.MixedTate.MT.KStage
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.ArchTate
public import Mathlib.AlgebraicGeometry.AlgClosed.Basic
public import OAI.NumberTheory.Transcendence.Geo.Point.Limits
public import OAI.NumberTheory.Transcendence.MixedTate.Cell.Ops
public import OAI.NumberTheory.Transcendence.Geo.Point.Yoneda
public import OAI.NumberTheory.Transcendence.Geo.An.Basic
public import OAI.NumberTheory.Transcendence.Geo.An.Separated
public import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.GmBetti
public import OAI.NumberTheory.Transcendence.Geo.Betti.Wrapper
public import OAI.NumberTheory.Transcendence.Geo.Betti.Path
public import OAI.NumberTheory.Transcendence.Geo.Betti.Relative
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.Arch
public import OAIVendor.NumberTheory.Transcendence.MixedTate.MT.API
import SemialgMoments.OAIExt.OAI.NumberTheory.Transcendence.MixedTate.MT.Pointed
import OAI.NumberTheory.Transcendence.MixedTate.Cell.CohOps
import OAI.NumberTheory.Transcendence.Geo.An.Coprod
import OAI.NumberTheory.Transcendence.Geo.Betti.CellCoprod

/-!
# Perform

The motivic score. Also: connecting Kummer and Tate frames.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.MixedTate.MT
open DAgm MumfordTate Groups

class Instruments : Prop extends BettiDescent, ArchTateTheory, Cell.KunB

theorem Instruments.assemblyStep [BettiDescent] [ArchTateTheory] [Cell.KunB] : Instruments where

variable {k : Type} [Field k]

/-- Cells linked for Betti homology. -/
inductive Link : Cell (SchFT k) → ℤ → Cell (SchFT k) → ℤ → Prop where
  | pull {X Y i} (f : X ⟶ Y)
      (bij : ∀s : k →+* ℂ, Function.Bijective (Cell.pullB (Sp.pt s) ℚ i f)) : Link X i Y i
  | shift (X) (d : ℤ) {i j : ℤ} (h : d+i=j) : Link X i (X.shift d) j
  | symm {X Y i j} : Link X i Y j → Link Y j X i
  | trans {X Y Z i j r} : Link X i Y j → Link Y j Z r → Link X i Z r

variable {X Y : Cell (SchFT k)} {i j : ℤ}

lemma Link.iso (e : X ≅ Y) (i : ℤ) : Link X i Y i :=
  .pull e.hom (fun s => (Cell.pullBIso (Sp.pt s) ℚ i e).bijective)

lemma Link.minus (A : Cell (SmFT k)) :
    Link ((Q k).obj (A.shift (-1))).stripped 0 ((Q k).obj A).stripped 1 :=
  (Link.iso (A.mapShiftIso (SmFT.forget k) _) _).trans (.symm (.shift _ _ (by decide)))

lemma link_tate :
    Link (Qpos k 1).stripped 0 (Cell.single (Gm k)) 1 :=
  (Link.iso ((Cell.mapFunctor (SmFT.forget k)).mapIso (tateOneIso k)) _).trans
    ((Link.minus (L k)).trans
      ((Link.iso (Cell.mapPairIso (SmFT.forget k) (SmFT.torusPt 1)) _).trans
        (Link.pull _ (fun s => Cell.bijective_pullB_inCone_point (Sp.pt s) ℚ
          (Gm.sectionOf 1) one_ne_zero)).symm))


variable [CharZero k] [Algebra.IsAlgebraic ℚ k]


namespace Arch

variable (s : k →+* ℂ)



variable [Instruments]



end Arch

variable (s : k →+* ℂ) [Instruments]





end OAI.NumberTheory.Transcendence.MixedTate.MT

namespace OAI.NumberTheory.Transcendence.MixedTate
open MT DAgm MumfordTate Groups

theorem MTGeo.assemblyStep [ArchTheory] : MTGeo := by
  refine RSys.Pred.generate_le ?_ (RSys.Pred.tensorClosed_generate _)
  rintro _ _ _ _ ⟨_, _, r, rfl⟩
  exact .dual (r.hsys_geometric .qbar_of_alg)



end OAI.NumberTheory.Transcendence.MixedTate
