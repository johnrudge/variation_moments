module

public import OAI.NumberTheory.Transcendence.Geo.Point.SFT
public import Mathlib.CategoryTheory.Preadditive.Basic
public import OAI.NumberTheory.Transcendence.Geo.Proj.Defs
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Geometrically.Connected
public import OAI.NumberTheory.Transcendence.MixedTate.AV.Differential
public import OAI.NumberTheory.Transcendence.Geo.Smooth.Tangent
public import OAI.NumberTheory.Transcendence.Geo.Smooth.TangentDefs
public import OAI.NumberTheory.Transcendence.Geo.An.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import OAI.NumberTheory.Transcendence.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.RingTheory.Localization.Finiteness
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import OAI.NumberTheory.Transcendence.Groups.Hodge.Defs
public import OAI.NumberTheory.Transcendence.Geo.Point.Yoneda
public import OAI.NumberTheory.Transcendence.Geo.Point.Local
public import OAI.NumberTheory.Transcendence.Geo.Proj.Projective
public import OAI.NumberTheory.Transcendence.Geo.An.Eval
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.Topology.Covering.Quotient
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Topology.Algebra.OpenSubgroup
public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.Analysis.Calculus.MeanValue
public import OAI.NumberTheory.Transcendence.Shared.TatePeriod
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import OAI.NumberTheory.Transcendence.Groups.Hodge.OpposedDefs
public import OAI.NumberTheory.Transcendence.Groups.RSys.Rational

/-! Rationality on the de Rham side. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.OneMotive.Frame

open Matrix AGp Groups CategoryTheory

variable {n m : Type} [Fintype n] [Fintype m]
variable {σ : GalC}




variable [DecidableEq n] {X : HSys n}






end OAI.NumberTheory.Transcendence.OneMotive.Frame
