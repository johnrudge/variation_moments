module

public import OAI.NumberTheory.Transcendence.Groups.RSys.Defs
public import OAI.NumberTheory.Transcendence.Groups.RSys.Matrix
import OAI.NumberTheory.Transcendence.Groups.RationalPoint

/-! # Strictness for systems with all slots present

Some classes of comparison systems have all slots present: every collection
of operators on their rational spaces (over ℂ) respecting the rational
linear and bilinear intertwiners of slots and slot-triviality, already comes
from a single slot.

* `StrictSlots`: such a class of systems. This notion ignores the periods.
* `StrictSlots.generate`: preserved under generation.
* See `StrictCompact` for consequences.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups.RSys.Pred

open Matrix
open scoped Kronecker

variable {K L : IntermediateField ℚ ℂ} {I : Type*}
variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
variable (p : Pred K I)

/-- Object belonging to predicate. -/
structure Obj where
  {idx : Type}
  [dec : DecidableEq idx]
  [fin : Fintype idx]
  sys : RSys K I idx
  prop : p sys

attribute [instance] Obj.dec Obj.fin

local notation "σ" => algebraMap ℚ ℂ




variable {p}

namespace StrictSlots

variable {q : Pred L I}


end StrictSlots


namespace Operator

variable {X : RSys K I n} {Y : RSys K I m}











end Operator


end OAI.NumberTheory.Transcendence.Groups.RSys.Pred
