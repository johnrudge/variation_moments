module

public import SemialgMoments.New.ArithVarLerayGerm
public import SemialgMoments.New.ArithVarLerayAssembly
public import SemialgMoments.New.ArithVarLerayRay
public import SemialgMoments.New.ArithVarTwoFinal

/-!
# `Leray2` from the arc–period decomposition

`leray2_of_arcPerDecomp2 : ArcPerDecomp2 → Two.Leray2`, hence
`varInclusion_two_of_arcPerDecomp2 : ArcPerDecomp2 → VarInclusion 2`.

The hypothesis `ArcPerDecomp2` (Lemma lift + the coarea/Green formula in dimension two, in a
generic plane model) is the only unproved input; the continuation analysis of §4 (local system of
periods, admissible germs, propagation along the continuations, transport to the ray) is proved.
-/

@[expose] public section
noncomputable section

open Filter Topology Set Polynomial Problem26

namespace SemialgMoments.ArithVar.Leray

open SemialgMoments.OneVar SemialgMoments.ArithVar.Two

/-- **`Leray2` from the arc–period decomposition.** -/
theorem leray2_of_arcPerDecomp2 (H : ArcPerDecomp2) : Two.Leray2 := by
  rintro Δ ⟨M, ⟨P, hP, hM⟩, hV⟩
  have hM' : M = P.moment := funext fun m => (hM m).symm
  subst hM'
  obtain ⟨𝒟, r, K, φ, ρ, a, b, R, S₀, DQ⟩ := H P hP
  have hA := germSystem_perSys DQ.good
  obtain ⟨D, ε, hε, hDa, hsys, hΔ⟩ := perSys_ray_of_decomp DQ hA hV
  exact leray2Concl_of_perSys_ray DQ.good hε hDa hsys hΔ

/-- **`VarInclusion 2` from the arc–period decomposition.** -/
theorem varInclusion_two_of_arcPerDecomp2 (H : ArcPerDecomp2) : VarInclusion 2 :=
  varInclusion_two_of_leray2 (leray2_of_arcPerDecomp2 H)

end SemialgMoments.ArithVar.Leray
