module

public import SemialgMoments.New.ArithVarNFibLocTriv
public import SemialgMoments.New.ArithVarNCombined
public import SemialgMoments.New.ArithVarNRayOneExample

/-!
# The main theorems without `FibLocSysHyp`

`fibLocSysHyp_of_locTriv` (`ArithVarNFibLocTriv`) derives the fibre local system `FibLocSysHyp`
from the local triviality input `LocTrivHyp`, which the main theorem already assumes (it gives
`LocSysHyp`).  So `FibLocSysHyp` disappears as an input:

* `fibLocSysHyp_line'`, `fibLocSysHyp_planeSum` (non-vacuity of the reduction): the line datum
  (`q = 0`) and the plane datum `Y = ℂ²`, `U = z₁ + z₂` (`q = 1`, exceptional set `{0, 1, 2}`),
  from `locTrivHyp_line`, `locTrivHyp_plane`;
* `transportHyp_two_of_planeRep'`: `TransportHyp 2` from `LocTrivHyp` and `PlaneRepHyp`
  (for the data of dimension `≤ 2`);
* `varInclusion_all_current'`: `∀ n, VarInclusion n` from `LiftHyp`, `LocTrivHyp`, `TubeHyp` and
  `RayFibHyp` for `q ≥ 1`;
* `varInclusion_all_current''`: the same with `RayFibHyp` only for `q ≥ 2`, and `PlaneRepHyp` for
  `q = 1`.
-/

@[expose] public section

namespace SemialgMoments.ArithVar.VarN

/-- Non-vacuity, `q = 0`. -/
theorem fibLocSysHyp_line' : FibLocSysHyp lineDatum :=
  fibLocSysHyp_of_locTriv TrivEx.locTrivHyp_line

/-- Non-vacuity, `q = 1`: the plane datum `Y = ℂ²`, `U = z₁ + z₂`, `b = 1` (fibres are lines
`z₁ + z₂ = s`, meeting the faces in the points with `z₁` or `z₂ ∈ {0, 1}`). -/
theorem fibLocSysHyp_planeSum : FibLocSysHyp TrivEx.planeDatum :=
  fibLocSysHyp_of_locTriv TrivEx.locTrivHyp_plane

theorem planeSum_q : TrivEx.planeDatum.q = 1 := rfl

/-- **`TransportHyp 2` from local triviality and plane models.** -/
theorem transportHyp_two_of_planeRep'
    (hLoc : ∀ 𝔇 : CubeDatum, 𝔇.q + 1 ≤ 2 → LocTrivHyp 𝔇)
    (hP : ∀ 𝔇 : CubeDatum, 𝔇.q = 1 → RayOne.PlaneRepHyp 𝔇) : TransportHyp 2 :=
  RayOne.transportHyp_two_of_planeRep (fun 𝔇 h => fibLocSysHyp_of_locTriv (hLoc 𝔇 h)) hP

/-- **`∀ n, VarInclusion n`** from Lemma lift, local triviality of `U : (Y, D) → ℂ`, chain-level
Leray tube exactness, and transport along clean rays for data with fibre dimension `q ≥ 1`
(no separate fibre local system input). -/
theorem varInclusion_all_current' (hL : ∀ n, LiftHyp n)
    (hLoc : ∀ 𝔇 : CubeDatum, LocTrivHyp 𝔇) (hTube : ∀ 𝔇 : CubeDatum, TubeHyp 𝔇)
    (hRF : ∀ 𝔇 : CubeDatum, 1 ≤ 𝔇.q → RayFibHyp 𝔇) :
    ∀ n, VarInclusion n :=
  varInclusion_all_current hL hLoc hTube (fun 𝔇 => fibLocSysHyp_of_locTriv (hLoc 𝔇)) hRF

/-- The same, with the transport lemma for `q = 1` replaced by the plane-model input
`PlaneRepHyp` (`RayOne.rayFibHyp_of_planeRep`). -/
theorem varInclusion_all_current'' (hL : ∀ n, LiftHyp n)
    (hLoc : ∀ 𝔇 : CubeDatum, LocTrivHyp 𝔇) (hTube : ∀ 𝔇 : CubeDatum, TubeHyp 𝔇)
    (hP : ∀ 𝔇 : CubeDatum, 𝔇.q = 1 → RayOne.PlaneRepHyp 𝔇)
    (hRF : ∀ 𝔇 : CubeDatum, 2 ≤ 𝔇.q → RayFibHyp 𝔇) :
    ∀ n, VarInclusion n :=
  varInclusion_all_current' hL hLoc hTube fun 𝔇 h1 => by
    rcases Nat.lt_or_ge 𝔇.q 2 with h | h
    · have hq : 𝔇.q = 1 := by omega
      exact RayOne.rayFibHyp_of_planeRep 𝔇 hq (fibLocSysHyp_of_locTriv (hLoc 𝔇)) (hP 𝔇 hq)
    · exact hRF 𝔇 h

end SemialgMoments.ArithVar.VarN
