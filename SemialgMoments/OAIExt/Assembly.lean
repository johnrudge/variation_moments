module

public import OAI.NumberTheory.Transcendence.Proofs.GeometricPeriodFields
public import SemialgMoments.OAIExt.OAI.NumberTheory.Transcendence.Groups.RSys.Goursat
public import SemialgMoments.OAIExt.OAI.NumberTheory.Transcendence.Groups.RSys.Intersection
public import SemialgMoments.OAIExt.OAI.NumberTheory.Transcendence.Groups.RSys.Grade
public import SemialgMoments.OAIExt.OAI.NumberTheory.Transcendence.MumfordTate.K.Structure
public import SemialgMoments.OAIExt.OAI.NumberTheory.Transcendence.MumfordTate.Example.DlogProof
public import SemialgMoments.OAIExt.OAI.NumberTheory.Transcendence.MumfordTate.Example.Finish

/-!
# Assembly of `LogExample` from the OAIExt modules

The upstream OAI library discharges its `*.assembled` endpoints in
`OAI.NumberTheory.Transcendence.Proofs.*`.  The copy of that library vendored
in `cube_moments` was pruned: it keeps everything needed for `1/π ∉ 𝒫`, but
drops the grading / intersection / Goursat layer and the whole
`MumfordTate.Example` development above it.

The modules under `SemialgMoments.OAIExt` restore exactly the files carrying
the missing `assemblyStep` lemmas.  This file performs the six assembly steps
that the pruned `Proofs` files no longer contain, ending with

  `OAI.NumberTheory.Transcendence.MumfordTate.Example.LogExample.assembled`

a closed theorem: the rank-three geometric system `system logs23` with period
row `(2πi, log 2, log 3)`, its Mumford–Tate group, and the algebraic
independence of its entries over `qbar`.

The statements are transcribed verbatim from the unpruned upstream
`Proofs/PeriodComparison.lean`, `Proofs/GeometricPeriodSystems.lean` and
`Proofs/GeometricPeriodFields.lean`.
-/



public section

theorem OAI.NumberTheory.Transcendence.Groups.RSys.Goursat.assembled.{«u»} :
    OAI.NumberTheory.Transcendence.Groups.RSys.Goursat.{«u»} :=
  @OAI.NumberTheory.Transcendence.Groups.RSys.Goursat.assemblyStep.{«u»}
    (@OAI.NumberTheory.Transcendence.Groups.Chevalley.assembled)

theorem OAI.NumberTheory.Transcendence.Groups.RSys.IntersectionTheory.assembled.{«u»} :
    OAI.NumberTheory.Transcendence.Groups.RSys.IntersectionTheory.{«u»} :=
  @OAI.NumberTheory.Transcendence.Groups.RSys.IntersectionTheory.assemblyStep.{«u»}
    (@OAI.NumberTheory.Transcendence.Groups.RSys.Goursat.assembled.{«u»})

theorem OAI.NumberTheory.Transcendence.Groups.RSys.GradeTheory.assembled.{«u»} :
    OAI.NumberTheory.Transcendence.Groups.RSys.GradeTheory.{«u»} :=
  @OAI.NumberTheory.Transcendence.Groups.RSys.GradeTheory.assemblyStep.{«u»}
    (@OAI.NumberTheory.Transcendence.Groups.StructureTheory.assembled)

theorem OAI.NumberTheory.Transcendence.MumfordTate.K.GeometricTheory.assembled :
    OAI.NumberTheory.Transcendence.MumfordTate.K.GeometricTheory :=
  @OAI.NumberTheory.Transcendence.MumfordTate.K.GeometricTheory.assemblyStep
    (@OAI.NumberTheory.Transcendence.MumfordTate.ArchTheorem.assembled)
    (@OAI.NumberTheory.Transcendence.Groups.StructureTheory.assembled)

theorem OAI.NumberTheory.Transcendence.MumfordTate.Example.DlogTheory.assembled :
    OAI.NumberTheory.Transcendence.MumfordTate.Example.DlogTheory :=
  @OAI.NumberTheory.Transcendence.MumfordTate.Example.DlogTheory.assemblyStep
    (@OAI.NumberTheory.Transcendence.MumfordTate.ArchTheory.assembled)
    (@OAI.NumberTheory.Transcendence.Geo.LogComparison.assembled)
    (@OAI.NumberTheory.Transcendence.Geo.LogGammaInj.assembled)

theorem OAI.NumberTheory.Transcendence.MumfordTate.Example.LogExample.assembled :
    OAI.NumberTheory.Transcendence.MumfordTate.Example.LogExample :=
  @OAI.NumberTheory.Transcendence.MumfordTate.Example.LogExample.assemblyStep
    (@OAI.NumberTheory.Transcendence.MumfordTate.K.GeometricTheory.assembled)
    (@OAI.NumberTheory.Transcendence.MumfordTate.Example.DlogTheory.assembled)
    (@OAI.NumberTheory.Transcendence.Groups.RSys.GradeTheory.assembled.{0})
    (@OAI.NumberTheory.Transcendence.Groups.RSys.IntersectionTheory.assembled.{0})
    (@OAI.NumberTheory.Transcendence.GmPeriodDlog.assembled)