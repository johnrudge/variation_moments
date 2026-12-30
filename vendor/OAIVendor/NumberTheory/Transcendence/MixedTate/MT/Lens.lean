module

public import OAI.NumberTheory.Transcendence.Groups.RSys.Reindex
public import Mathlib.Algebra.Algebra.Hom.Rat
public import Mathlib.CategoryTheory.Linear.Basic
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import OAI.NumberTheory.Transcendence.Groups.RSys.Hom
public import OAIVendor.NumberTheory.Transcendence.Groups.RSys.Strict
public import OAI.NumberTheory.Transcendence.Groups.RSys.Biprod
public import OAI.NumberTheory.Transcendence.Groups.Hodge.Exhaust
public import OAI.NumberTheory.Transcendence.Groups.RSys.TateDefs
public import OAI.NumberTheory.Transcendence.Fields.Automorphism
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.ArchTheory
public import SemialgMoments.OAIExt.OAI.NumberTheory.Transcendence.MumfordTate.Realization.ArchTheory
public import OAI.NumberTheory.Transcendence.MumfordTate.G.ArchTheorem
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.HConjugate
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.PeriodCross
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.Unit
public import OAI.NumberTheory.Transcendence.Groups.Hodge.Dual
public import OAI.NumberTheory.Transcendence.Groups.VecDescent
public import OAI.NumberTheory.Transcendence.Groups.Hodge.Action
public import OAI.NumberTheory.Transcendence.Groups.RSys.Rational
public import OAI.NumberTheory.Transcendence.Groups.RSys.Transport
public import OAI.NumberTheory.Transcendence.Groups.RSys.Invariants
public import OAIVendor.NumberTheory.Transcendence.MixedTate.DA.Triangulated
public import OAIVendor.NumberTheory.Transcendence.MixedTate.MT.Betti
public import SemialgMoments.OAIExt.OAI.NumberTheory.Transcendence.MixedTate.MT.Pointed
public import OAIVendor.NumberTheory.Transcendence.MixedTate.DA.Tate
public import OAI.NumberTheory.Transcendence.Geo.Gauge.Complex
public import OAIVendor.NumberTheory.Transcendence.MixedTate.DA.Cartesian
public import OAIVendor.NumberTheory.Transcendence.MixedTate.DA.Monoidal
public import OAI.NumberTheory.Transcendence.Geo.Betti.KunB
public import OAI.NumberTheory.Transcendence.Geo.Betti.CrossS
public import OAI.NumberTheory.Transcendence.Geo.Betti.CrossFlip
public import OAIVendor.NumberTheory.Transcendence.MixedTate.MT.Stage
public import OAIVendor.NumberTheory.Transcendence.MixedTate.MT.IsMixedTate
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.CategoryTheory.Monoidal.Linear

/-!
# Realization lens

From effective mixed Tate motives to systems as a symmetric monoidal
functor. Shared construction for Hodge and Nori realizations.
-/

@[expose] public section
noncomputable section

open CategoryTheory MonoidalCategory Module Matrix
open scoped Kronecker

namespace OAI.NumberTheory.Transcendence.MixedTate.MT

open Groups MatrixApprox RSys Pred DAgm

section

variable {a b c d M N P Q : Type} [AddCommGroup M] [Module ℚ M] [AddCommGroup N] [Module ℚ N]
  [AddCommGroup P] [Module ℚ P] [AddCommGroup Q] [Module ℚ Q]
  [Fintype a] [Fintype b] [DecidableEq b] [Fintype c] [Fintype d] [DecidableEq d]
  (x : Basis a ℚ M) (y : Basis b ℚ N) (z : Basis c ℚ P) (w : Basis d ℚ Q)
  (f : N →ₗ[ℚ] M) (g : Q →ₗ[ℚ] P)




end

variable {k : Type} [Field k]
variable [MumfordTate.ArchTheory] (s : k →+* ℂ)

namespace Arch



variable [BettiDescent]
variable (X Y Z : DAgm k)





variable {X Y Z}


end Arch


variable [CharZero k] [Algebra.IsAlgebraic ℚ k]

variable {I : Type*}


variable [BettiDescent]

namespace Lens

variable {s} {p : Pred qbar I}


variable (X Y : EffMixed k)



variable [Fact p.TensorClosed]







open Category

variable [Cell.KunB]




end Lens

def SystemsGen : Pred qbar HT :=
  fun {n} _ _ X => ∃ M : DAgm k, M.IsMT ∧
    ∃ r : M.stripped.Frames s 0 n, X = r.hsys.dual

/-- The mixed Tate system model, at a specified embedding.
Always de Rham coefficients in qbar, even for fields smaller than qbar. -/
abbrev Systems : Pred qbar HT := (SystemsGen s).Generate

omit [MumfordTate.ArchTheory] [BettiDescent] in
lemma systems_qbar : Systems (algebraMap qbar ℂ) = IsMixedTate := rfl

omit [MumfordTate.ArchTheory] [BettiDescent] in
instance {l : Type} [Field l] (t : l →+* ℂ) : Fact (Systems t).TensorClosed :=
  ⟨(SystemsGen t).tensorClosed_generate⟩




end OAI.NumberTheory.Transcendence.MixedTate.MT

namespace OAI.NumberTheory.Transcendence.MixedTate.MT

open Groups DAgm


end OAI.NumberTheory.Transcendence.MixedTate.MT
