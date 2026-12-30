module

public import OAI.NumberTheory.Transcendence.Geo.Point.SFT
public import Mathlib.CategoryTheory.Preadditive.Basic
public import OAI.NumberTheory.Transcendence.Geo.Point.Yoneda
public import OAI.NumberTheory.Transcendence.MixedTate.AV.Differential
public import OAI.NumberTheory.Transcendence.Geo.Smooth.Tangent
public import OAI.NumberTheory.Transcendence.Geo.Proj.Defs
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Geometrically.Connected
public import OAI.NumberTheory.Transcendence.Geo.Point.Local
public import Mathlib.RingTheory.Kaehler.Basic
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import OAI.NumberTheory.Transcendence.Geo.Log.Forms
public import OAI.NumberTheory.Transcendence.Geo.Log.Kaehler
public import OAI.NumberTheory.Transcendence.Geo.Log.Naive
public import OAI.NumberTheory.Transcendence.Geo.Log.RawForms
public import OAI.NumberTheory.Transcendence.Geo.Log.RingForms
public import OAI.NumberTheory.Transcendence.Geo.Point.AChart
public import OAI.NumberTheory.Transcendence.Deep.Leading.DlogD
public import OAI.NumberTheory.Transcendence.Geo.Cx.TermBC
public import OAI.NumberTheory.Transcendence.Geo.Affine.LowForms
public import OAI.NumberTheory.Transcendence.Geo.Smooth.Rdim
public import OAI.NumberTheory.Transcendence.Geo.Point.Limits
public import OAI.NumberTheory.Transcendence.MixedTate.Cell.Ops
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.AlgClosed.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import OAI.NumberTheory.Transcendence.Geo.Proj.Projective
public import OAI.NumberTheory.Transcendence.Geo.Log.StrictSmooth
public import OAI.NumberTheory.Transcendence.Geo.Smooth.DimensionSmooth
public import OAI.NumberTheory.Transcendence.Geo.Smooth.TangentDefs
public import OAI.NumberTheory.Transcendence.Geo.An.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.AlgebraicGeometry.Geometrically.Integral
public import Mathlib.AlgebraicGeometry.Morphisms.LocalFlatDescent
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import OAI.NumberTheory.Transcendence.Geo.Analytic.FormOfHol
public import OAI.NumberTheory.Transcendence.Geo.Log.Comparison
public import OAI.NumberTheory.Transcendence.Geo.An.Eval
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.Topology.Covering.Quotient
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Topology.Algebra.OpenSubgroup
public import OAI.NumberTheory.Transcendence.Geo.Analytic.ExtEval
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Analysis.Convex.Contractible
public import OAI.NumberTheory.Transcendence.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.RingTheory.Localization.Finiteness
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Algebra.Module.ZLattice.Basic
public import OAI.NumberTheory.Transcendence.Geo.Betti.Path
public import OAI.NumberTheory.Transcendence.Geo.An.Separated
public import OAI.NumberTheory.Transcendence.Geo.Betti.Relative
public import OAI.NumberTheory.Transcendence.Geo.Analytic.Integration
public import OAI.NumberTheory.Transcendence.Geo.Betti.Wrapper
public import OAI.NumberTheory.Transcendence.Deep.Leading.Criterion
public import Mathlib.Basic.Complex.Basic
public import OAI.NumberTheory.Transcendence.Geo.Analytic.PeriodIntegration
public import OAI.NumberTheory.Transcendence.Geo.Deligne.Hodge
public import OAI.NumberTheory.Transcendence.Geo.An.SFT
public import OAI.NumberTheory.Transcendence.Geo.PD.Smooth
public import Mathlib.Analysis.Calculus.MeanValue
public import OAI.NumberTheory.Transcendence.Shared.TatePeriod
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import OAI.NumberTheory.Transcendence.Geo.Deligne.CompareMaps
public import OAI.NumberTheory.Transcendence.Groups.Hodge.Defs
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.Arch
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.ArchTheory
public import SemialgMoments.OAIExt.OAI.NumberTheory.Transcendence.MumfordTate.Realization.ArchTheory
public import OAI.NumberTheory.Transcendence.Groups.RSys.RectField
import OAI.NumberTheory.Transcendence.Groups.Hodge.Dual

/-!
# Common steps in matching realizations

Generic comparison criterion: Model X (homology) coincides
with cell dual if P agrees and model filtrations are perpendicular
to the corresponding cell filtrations.

Lattice Betti coordinates `v x` are (complex) column vectors.
Dual cell comparison expression on such vectors.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence

open Groups AGp Geo Cell Module Matrix

attribute [local irreducible]
 DiffSpace.derived DiffSpace.sections DiffSpace.into
 DiffSpace.derivedF DiffSpace.sectionsF DiffSpace.incF DiffSpace.leF
 DiffSpace.intoF DiffSpace.incΓF DiffSpace.leΓF
 LogFam.space LogFam.Map.space LogFam.spaceScalar
 Deligne.extend Geo.dRforms


local notation "σ" => algebraMap qbar ℂ

variable {n : Type} [DecidableEq n] [Fintype n]

lemma Groups.RSys.IsMHS.eq_of_le {K : IntermediateField ℚ ℂ} {X Y : RSys K HT n}
    (hx : X.IsMHS id) (hy : Y.IsMHS id) (hp : X.P = Y.P)
    (hw : X.W id ≤ Y.W id) (hf : X.F id ≤ Y.F id) : X = Y := by
  have hm : hx.mhs.IsHom hy.mhs 1 :=
    ⟨(X.isHom_id).rat, fun w => by simpa using hw w, fun p => by simpa using hf p⟩
  refine RSys.ext hp (funext fun z => Units.ext ?_)
  simpa [hx.mhs_action, hy.mhs_action] using hm.comm z

variable {C : Cell (SchFT qbar)}

lemma Cell.Frames.eq_dual_of_le [MumfordTate.FrameMixed] (r : C.Frames σ 1 n)
    {X : HSys n} (hx : X.IsMHS id) (hp : X.P = r.hsys.dual.P)
    (hw : ∀ w, X.W id w ≤ dotPerp (r.W (-1-w)))
    (hf : ∀ p, X.F id p ≤ dotPerp (r.F (1-p))) : X = r.hsys.dual := by
  have hr := (r.hsys_hasMHS .val).isMHS
  refine hx.eq_of_le hr.dual hp (fun w => ?_) (fun p => ?_)
  · rw [hr.exhausts.dual_W, r.hsys_W]
    exact hw w
  · rw [hr.exhausts.dual_F, r.hsys_F]
    exact hf p

namespace AGp.BettiRule

variable {L V : Type*} [AddCommGroup L] [AddCommGroup V] [Module ℚ V] {j : L →ₗ[ℤ] V}


namespace Coord

variable {v : L → n → ℂ}
  {r : C.Frames (algebraMap qbar ℂ) 1 n}



variable [Comparison]





end Coord
end AGp.BettiRule


end OAI.NumberTheory.Transcendence
