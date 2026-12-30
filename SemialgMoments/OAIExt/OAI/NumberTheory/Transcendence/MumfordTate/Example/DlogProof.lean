module

import SemialgMoments.OAIExt.OAI.NumberTheory.Transcendence.MixedTate.Nori.MarkMore
public import SemialgMoments.OAIExt.OAI.NumberTheory.Transcendence.MumfordTate.Example.Frames
public import OAI.NumberTheory.Transcendence.Deep.Leading.LogGamma
import SemialgMoments.OAIExt.OAI.NumberTheory.Transcendence.MumfordTate.Example.Classes
import SemialgMoments.OAIExt.OAI.NumberTheory.Transcendence.Curves.Dlog
import SemialgMoments.OAIExt.OAI.NumberTheory.Transcendence.MixedTate.AV.XPairExtract

/-!
# Relative dlog evaluation and filtration degree
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.Example
open AlgebraicGeometry Cell Geo

theorem DlogTheory.assemblyStep [ArchTheory] [LogComparison] [LogGammaInj] : DlogTheory where
  dlog_F k _ _ _ marks := pairForm_mem_FD ((Gm k).extendsLog_dlog _) (cycle_dlogRel marks)
  dlog_period _ _ _ _ s marks L j :=
    Gm.relValue_period_pairForm s (cycle_dlogRel marks) (L.path j) _ (L.coord_path j)

end OAI.NumberTheory.Transcendence.MumfordTate.Example
