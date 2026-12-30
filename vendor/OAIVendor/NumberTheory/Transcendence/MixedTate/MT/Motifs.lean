module

public import OAIVendor.NumberTheory.Transcendence.MixedTate.MT.Perform
public import OAIVendor.NumberTheory.Transcendence.MixedTate.MT.PathCell
public import OAIVendor.NumberTheory.Transcendence.MixedTate.MT.Lens
public import OAIVendor.NumberTheory.Transcendence.MixedTate.DA.Monoidal
public import OAIVendor.NumberTheory.Transcendence.MixedTate.DA.Cartesian
public import OAIVendor.NumberTheory.Transcendence.MixedTate.DA.Tate
public import OAIVendor.NumberTheory.Transcendence.MixedTate.MT.Betti
public import SemialgMoments.OAIExt.OAI.NumberTheory.Transcendence.MixedTate.MT.Pointed
public import OAI.NumberTheory.Transcendence.Geo.Gauge.Complex
public import OAI.NumberTheory.Transcendence.Geo.Along.Cross
public import Mathlib.CategoryTheory.Monoidal.NaturalTransformation
public import OAIVendor.NumberTheory.Transcendence.Curves.Cobar.ArchSpec
import OAIVendor.NumberTheory.Transcendence.Curves.PeriodDefs
import OAI.NumberTheory.Transcendence.Curves.Algebra
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.IsIntegral
import OAI.NumberTheory.Transcendence.MumfordTate.Realization.Arch
import OAI.NumberTheory.Transcendence.Groups.RSys.Hom
import OAI.NumberTheory.Transcendence.Groups.RSys.Sandwich
import OAI.NumberTheory.Transcendence.Groups.RationalPoint
import OAI.NumberTheory.Transcendence.Groups.BotTwist
import OAI.NumberTheory.Transcendence.Geo.Deligne.Mixed
import OAI.NumberTheory.Transcendence.Lefschetz.CoeffB
import OAI.NumberTheory.Transcendence.Geo.Analytic.Chart
import OAI.NumberTheory.Transcendence.Geo.Analytic.PlotCat
import OAI.NumberTheory.Transcendence.Geo.Analytic.Wirtinger
import OAI.NumberTheory.Transcendence.Geo.Analytic.SCV
import OAI.NumberTheory.Transcendence.Geo.An.HolSheaf
import OAI.NumberTheory.Transcendence.Geo.An.PlotFunctor
import OAI.NumberTheory.Transcendence.Geo.An.Sheaf
import OAI.NumberTheory.Transcendence.Geo.Log.HolSpace
import Mathlib.Analysis.Calculus.FDeriv.Star
import OAI.NumberTheory.Transcendence.Geo.Log.Constants
import OAI.NumberTheory.Transcendence.Geo.Topos.CxShConst
import OAI.NumberTheory.Transcendence.MumfordTate.Realization.PeriodPull
import OAI.NumberTheory.Transcendence.Groups.RSys.Generated

/-!
# Path motifs

Actual paths supply path richness. And conversely, once we have
generation by paths we can conclude containment in the curve period field.
We also treat complex conjugation directly on systems (not via paths).
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.MixedTate.MT

open PathSpan Curves MumfordTate Groups DAgm

variable {k : Type} [Field k]

abbrev pathObj (c : Config k) (n : ℕ) : DAgm k :=
  (Q k).obj (Cobar.path (poleSec c.p c.src c.src_ne) (poleSec c.p c.tgt c.tgt_ne) n)

lemma path_ok (c : Config k) (n : ℕ) : IsMT (pathObj c n) :=
  isMT_pole ..

variable (s : k →+* ℂ)

lemma systems_path (h : ArchPathRealization)
    (c : Config k) (n : ℕ) (P) (r : IsPathMatrix (c.poles s) (c.source s) (c.target s) n P) :
    Systems s P.toSys := by
  obtain ⟨_, a⟩ := h ⟨s⟩ c.p c.src c.tgt c.src_ne c.tgt_ne n
  obtain ⟨f, _, e⟩ := a s P r
  exact .of ⟨_, path_ok c n, f, e.symm⟩

variable [CharZero k] [Algebra.IsAlgebraic ℚ k]





end OAI.NumberTheory.Transcendence.MixedTate.MT
namespace OAI.NumberTheory.Transcendence.MixedTate
open MT PathSpan Curves MumfordTate Groups DAgm

theorem MTPaths.assemblyStep [FreeLine] (h : ArchPathRealization) : MTPaths := by
  intro _ _ _ _ _ _ hp hx hy
  refine pred_pathMatrix_tangent tensorClosed_isMixedTate ?_ hp hx hy
  intro α _ _ p x y hp hx hy dx dy ne n
  let c : Config qbar :=
    { α := α
      p := ⟨fun i => ⟨p i, hp i⟩, fun _ _ e => p.injective (congrArg Subtype.val e)⟩
      src := ⟨x.1, hx.1⟩
      tgt := ⟨y.1, hy.1⟩
      src_ne i e := (mem_poleDomain ..).mp dx i (congrArg Subtype.val e)
      tgt_ne i e := (mem_poleDomain ..).mp dy i (congrArg Subtype.val e)
      ne e := ne (congrArg Subtype.val e) }
  exact systems_path (algebraMap qbar ℂ) h c n _ (pathMatrix_isPathMatrix dx dy n)

open RSys



end OAI.NumberTheory.Transcendence.MixedTate
