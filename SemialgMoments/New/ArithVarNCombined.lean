module

public import SemialgMoments.New.ArithVarNTrivExamples
public import SemialgMoments.New.ArithVarNTransportChecks
public import SemialgMoments.New.ArithVarNTransportPlane

/-!
# `VarInclusion n` for all `n`: the current set of inputs

Combines the local-triviality reduction (`ArithVarNTriv*`: `LocTrivHyp → LocSysHyp`) with the
transport reduction (`ArithVarNTransport*`: `FibLocSysHyp` + `RayFibHyp` ⇒ `TransportHyp`, with
`RayFibHyp` proved for curve data `q = 0`).
-/

@[expose] public section

namespace SemialgMoments.ArithVar.VarN

/-- `∀ n, VarInclusion n` from: Lemma lift, local triviality of `U : (Y,D) → ℂ`, chain-level
Leray tube exactness, local triviality of the fibre periods, and transport along clean rays for
data with fibre dimension `q ≥ 1`. -/
theorem varInclusion_all_current (hL : ∀ n, LiftHyp n)
    (hLoc : ∀ 𝔇 : CubeDatum, LocTrivHyp 𝔇) (hTube : ∀ 𝔇 : CubeDatum, TubeHyp 𝔇)
    (hFL : ∀ 𝔇 : CubeDatum, FibLocSysHyp 𝔇) (hRF : ∀ 𝔇 : CubeDatum, 1 ≤ 𝔇.q → RayFibHyp 𝔇) :
    ∀ n, VarInclusion n :=
  varInclusion_all_of_fib' hL (fun 𝔇 => TrivHyp.locSysHyp_of_locTriv (hLoc 𝔇)) hTube hFL hRF

end SemialgMoments.ArithVar.VarN
