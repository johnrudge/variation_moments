module

public import OAIVendor.NumberTheory.Transcendence.MixedTate.MT.IsMixedTate
public import OAIVendor.NumberTheory.Transcendence.Curves.Integrals.PathOps
public import OAIVendor.NumberTheory.Transcendence.Curves.PeriodDefs
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import OAI.NumberTheory.Transcendence.Groups.RSys.Defs
public import OAI.NumberTheory.Transcendence.Groups.RationalPoint
public import OAI.NumberTheory.Transcendence.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-! # Mixed Tate inputs to transcendence arguments -/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.MixedTate

open Groups Curves
open scoped ComplexConjugate

def MTGeo : Prop := IsMixedTate ≤ MumfordTate.HGeometric

def MTTate : Prop := IsMixedTate hTate

def MTFrames : Prop :=
  ∀ {n : Type} [DecidableEq n] [Fintype n] {X : HSys n},
    IsMixedTate X → ∃ (i : FI) (P : TMatrix i), X.Isomorphic P.toSys



def MTPaths : Prop :=
  ∀ {α : Type} [Finite α] [DecidableEq α] {p : α ↪ ℂ} {x y : Endpoint ℂ},
    (∀ i, p i ∈ qbar) → x.Over qbar → y.Over qbar →
    ∀ n, IsMixedTate (pathMatrix p x y n).toSys



end OAI.NumberTheory.Transcendence.MixedTate
