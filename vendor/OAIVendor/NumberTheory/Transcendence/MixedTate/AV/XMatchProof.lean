module

public import OAIVendor.NumberTheory.Transcendence.MixedTate.AV.XMatchCore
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
public import OAI.NumberTheory.Transcendence.Geo.Deligne.WeightBounds
public import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.Gm
public import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.GmHB
public import OAI.NumberTheory.Transcendence.Groups.Hodge.Defs
public import OAI.NumberTheory.Transcendence.Groups.RSys.WeightDefs
public import OAI.NumberTheory.Transcendence.Groups.RSys.Hom
public import OAI.NumberTheory.Transcendence.Shared.Rank

/-!
# Matching realizations

We prove the explicit realization agrees with cell realization in
compatible frames (constructed by matching the two bases).
Consistency of periods is by calculation of the relevant integrals;
agreement of filtrations is by one inclusion and automatic strictness.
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

section
variable {n : Type} [DecidableEq n] [Fintype n]

namespace OneMotive.Frame



variable [Mixed] [Resolution]


variable [MumfordTate.FrameMixed]





end OneMotive.Frame

namespace AGp.Frame

variable [Mixed] [MumfordTate.FrameMixed]
  {A : AGp (Sp qbar)} (r : (single A.alg).Frames (algebraMap qbar ℂ) 1 n)






end AGp.Frame

end



end OAI.NumberTheory.Transcendence
