module

public import SemialgMoments.OAIExt.Assembly

/-!
# The logarithm example, in usable form

`OAIExt.Assembly` establishes
`OAI.NumberTheory.Transcendence.MumfordTate.Example.LogExample`
as a closed theorem.  That statement is a bundle of ten fields; this file
unpacks the ones that matter for the moment problem and records what the
objects in it actually are.

The system `system logs23` is the dual relative `H¹` of `𝔾ₘ` marked at
`{2, 3}`.  It is a rank-three geometric system whose period row is

  `Example.row logs23 = (2πi, log 2, log 3)`

indexed by `Option (Fin 2)`.  The content extracted here is:

* `system_logs23_geometric` — the system is **geometric**, i.e. it is in the
  image of the realization functor on cells over a number field.  This is the
  hypothesis that the comparison/orbit machinery in `New/OrbitCriterion.lean`
  takes as input, and it is exactly what was missing before: the vendored OAI
  subset contained no explicitly constructed geometric system carrying a
  logarithm.
* `system_logs23_extension` — its shape as an extension in the Hodge category.
* `algIndep_row_logs23` — algebraic independence of `(2πi, log 2, log 3)`
  over `qbar`.

Note what is *not* claimed here.  This gives the Kummer-type data for the
specific marks `2` and `3`.  Instantiating the general `Choice`/`marks`
apparatus at a single arbitrary algebraic mark `α` is a separate step, done in
`OAIExt/KummerInstance.lean`; that is what discharges `IsKummerShape`
(`isKummerShape_kummerA`) and makes `log_not_piP_of_kummerShape` non-vacuous.
-/

@[expose] public section
noncomputable section

namespace SemialgMoments.OAIExt

open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.MumfordTate.Example
open Cell AlgebraicGeometry Groups Matrix MumfordTate

/-- The log example, as a closed theorem of this project. -/
theorem logExample : LogExample := LogExample.assembled

/-! ### What the period row is -/

theorem rowLogs23_none : Example.row logs23 none = 2 * (Real.pi : ℂ) * Complex.I := rfl

theorem rowLogs23_zero : Example.row logs23 (some 0) = (Real.log 2 : ℂ) := by
  simp [Example.row, logs23, real23]

theorem rowLogs23_one : Example.row logs23 (some 1) = (Real.log 3 : ℂ) := by
  simp [Example.row, logs23, real23]

theorem marks23_eq : (marks23 0 : ℚ) = 2 ∧ (marks23 1 : ℚ) = 3 := by
  constructor <;> rfl

/-! ### The content of the bundle -/

/-- The rank-three system carrying `log 2` and `log 3` is **geometric**. -/
theorem system_logs23_geometric : HGeometric (system logs23) :=
  logExample.geometric

/-- It is an extension of `ℚ(-1)` by the graded pieces, in the Hodge category. -/
theorem system_logs23_extension : ExtensionShape (system logs23) :=
  logExample.extension

/-- `2πi`, `log 2` and `log 3` are algebraically independent over `qbar`. -/
theorem algIndep_row_logs23 : AlgebraicIndependent qbar (Example.row logs23) :=
  logExample.independent

/-- Its Mumford–Tate group is the expected one. -/
theorem mt_logs23 : (system logs23).mt id = group (Fin 2) :=
  logExample.mt

/-- …of dimension three. -/
theorem zdim_mt_logs23 :
    zdim ((system logs23).mt id : Set (GL (Option (Fin 2)) ℂ)) = 3 :=
  logExample.dim_mt

/-- The realization: a `Cell.Frames` for the marked `𝔾ₘ` whose dual system is
`system logs23` and whose period matrix is the prescribed one. -/
theorem exists_frames_logs23 :
    ∃ r : (cell marks23).Frames (algebraMap ℚ ℂ) 1 (Option (Fin 2)),
      choice23.Witness r ∧
      r.hsys.dual = system logs23 ∧
      glDual r.period = element tatePeriodUnit logs23 :=
  logExample.realization

end SemialgMoments.OAIExt
