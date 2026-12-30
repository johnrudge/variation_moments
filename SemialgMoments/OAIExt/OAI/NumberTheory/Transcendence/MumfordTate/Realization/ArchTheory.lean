module

public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.ArchTheory
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.HodgeGauge
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.PeriodPull
public import SemialgMoments.OAIExt.OAI.NumberTheory.Transcendence.MumfordTate.Realization.Geometric
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.Empty
public import OAI.NumberTheory.Transcendence.Groups.VecSpan
import OAI.NumberTheory.Transcendence.Groups.VecDescent
import OAI.NumberTheory.Transcendence.Groups.Hodge.Action

/-!
# Archimedean realization theory

Basic facts on filtrations in coordinates and interface to mixed Hodge
structures on cell cohomology.

`MumfordTate.ArchTheory` is an assembly endpoint. Provides naturality
`archRule_natural K`, frame formulas including W and F, and applicability
of archimedean geometric results to cells over algebraic fields.
-/

@[expose] public section
noncomputable section

open Matrix AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence
open Groups MumfordTate

variable {k : Type} [Field k] {X : Cell (SchFT k)} {s : k →+* ℂ} {i : ℤ}
  {n : Type} [Fintype n] (r : X.Frames s i n)
  (K : IntermediateField ℚ ℂ)

namespace Cell.Frames









section
variable [Geo.Comparison] [DecidableEq n]



end
end Cell.Frames

namespace MumfordTate




end MumfordTate

namespace Cell.Frames

section
variable [FrameMixed]




variable [DecidableEq n]









end

variable {K} [DecidableEq n] [ArchTheory]

theorem arch_geometric (hK : K ≤ qbar) (hs : LandsIn s K) :
    ArchGeometric K (r.arch K) :=
  (archRule_natural K).geometric hK hs r

theorem hsys_geometric (hs : LandsIn s qbar) : HGeometric r.hsys :=
  r.arch_geometric le_rfl hs








end Cell.Frames
end OAI.NumberTheory.Transcendence
