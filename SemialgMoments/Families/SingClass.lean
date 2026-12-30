module

public import SemialgMoments.Families.SingSurj

/-!
# Smooth representatives of singular classes

**`surj_class`**: if `S ⊆ Y` has face-preserving retractions near every compact subset
(`RetrSupply`), every relative singular cycle `z` of `(S, D ∩ S)` differs by a relative boundary
from the restriction of a smooth concrete relative cycle (modulo degenerate chains).
-/

@[expose] public section
noncomputable section

open Set Filter Topology Metric
open scoped Classical

namespace SemialgMoments.ArithVar.VarN.RayTop.Sing

open CubeDatum TrivChains CubHom

variable {N q : ℕ} {S : Set (Fin N → ℂ)}

theorem resCuS_extCuS (c : Cu q ↥S) :
    resCuS (extCuS c) ⟨(continuous_extCuS c).continuousOn, fun x _ => extCuS_mem c x⟩ = c := by
  ext x
  simp only [resCuS, extCuS, ContinuousMap.coe_mk]
  rw [clampI_coe]

/-- **Restriction after extension is the identity.** -/
theorem ΦS_ExtS (w : Ch q ↥S) : ΦS S (ExtS w) = w := by
  induction w using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, ha, hb]
  | single c r =>
    have hg : GoodS S (extCuS c) := ⟨(continuous_extCuS c).continuousOn, fun x _ => extCuS_mem c x⟩
    rw [ExtS_single, ΦS_single, resQS, dite_eq_left hg, resCuS_extCuS, Finsupp.smul_single_one]

theorem suppInC_ExtS (w : Ch q ↥S) : SuppInC (ExtS w) S := by
  intro c hc
  obtain ⟨c', -, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hc)
  exact ⟨(continuous_extCuS c').continuousOn, fun x _ => extCuS_mem c' x⟩

theorem suppInC_ExtS_chA {T : Set (Fin N → ℂ)} (a : Ch q ↥(Tsub S T)) :
    SuppInC (ExtS (push (incl (Tsub S T)) a)) (T ∩ S) := by
  intro c hc
  obtain ⟨c', hc', rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hc)
  obtain ⟨c'', -, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hc')
  exact ⟨(continuous_extCuS _).continuousOn, fun x _ => ⟨(c'' (clampI x)).2, (c'' (clampI x)).1.2⟩⟩

theorem dgC_ExtS {δ : Ch q ↥S} (hδ : δ ∈ Dg q ↥S) : DgC S (ExtS δ) := by
  intro c hc
  obtain ⟨c', hc', rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hc)
  obtain ⟨j, hj⟩ := mem_Dg_iff.1 hδ c' hc'
  refine ⟨⟨(continuous_extCuS c').continuousOn, fun x _ => extCuS_mem c' x⟩, j, fun x t => ?_⟩
  simp only [extCuS]
  have : clampI (Function.update x j t) =
      Function.update (clampI x) j (clampI (fun _ => t) j) := by
    funext i
    by_cases hi : i = j
    · subst hi; simp [clampI]
    · simp [clampI, hi]
  rw [this, hj]

variable {𝔇 : CubeDatum} {S : Set (Fin 𝔇.N → ℂ)}

variable (𝔇) in
/-- **Face-preserving retractions onto `S` near every compact subset.** -/
def RetrSupply (S : Set (Fin 𝔇.N → ℂ)) : Prop :=
  ∀ K : Set (Fin 𝔇.N → ℂ), IsCompact K → K ⊆ S → ∃ V : Set (Fin 𝔇.N → ℂ), K ⊆ V ∧
    Nonempty (PRetr 𝔇 S V)

theorem chainImg_sub_of_suppInC {Z : Chain q 𝔇.N} {T : Set (Fin 𝔇.N → ℂ)} (h : SuppInC Z T) :
    chainImg Z ⊆ T := by
  intro y hy
  simp only [chainImg, mem_iUnion] at hy
  obtain ⟨c, hc, x, hx, rfl⟩ := hy
  exact (h c hc).2 x hx

/-- **Every relative singular cycle has a smooth representative.** -/
theorem surj_class (hSY : S ⊆ 𝔇.Y) (hR : RetrSupply 𝔇 S) {z : Ch q ↥S}
    (hz : z ∈ ZS S 𝔇.D q) : ∃ W' : Chain q 𝔇.N, SmoothRelD 𝔇 q W' S ∧
      z - ΦS S W' ∈ relBnd (Tsub S 𝔇.D) q := by
  cases q with
  | zero =>
    set Z := ExtS z
    have hZ : SuppInC Z S := suppInC_ExtS z
    obtain ⟨V, hKV, ⟨R⟩⟩ := hR _ (isCompact_chainImg hZ) (chainImg_sub_of_suppInC hZ)
    obtain ⟨W', hW', hrel⟩ := surj_zero R hZ hKV
    rw [ΦS_ExtS] at hrel
    exact ⟨W', hW', hrel⟩
  | succ p =>
    obtain ⟨a, ⟨a₀, rfl⟩, δ, hδ, he⟩ :=
      Submodule.mem_sup.1 (show bd z ∈ chA (Tsub S 𝔇.D) p ⊔ Dg p ↥S from hz)
    set Z := ExtS z
    set d := ExtS (push (incl (Tsub S 𝔇.D)) a₀)
    set δ' := ExtS δ
    have hZ : SuppInC Z S := suppInC_ExtS z
    have hbd : bdry Z = d + δ' := by rw [← ExtS_bd, ← he, map_add]
    have hd : SuppInC d (𝔇.D ∩ S) := suppInC_ExtS_chA a₀
    have hδ' : DgC S δ' := dgC_ExtS hδ
    have hδC := dgC_suppInC hδ'
    have hKc : IsCompact (chainImg Z ∪ chainImg d ∪ chainImg δ') :=
      ((isCompact_chainImg hZ).union (isCompact_chainImg hd)).union (isCompact_chainImg hδC)
    have hKS : chainImg Z ∪ chainImg d ∪ chainImg δ' ⊆ S :=
      union_subset (union_subset (chainImg_sub_of_suppInC hZ)
        ((chainImg_sub_of_suppInC hd).trans inter_subset_right)) (chainImg_sub_of_suppInC hδC)
    obtain ⟨V, hKV, ⟨R⟩⟩ := hR _ hKc hKS
    obtain ⟨W', hW', hrel⟩ := surj_succ R hSY hZ hbd hd hδ' hKV
    rw [ΦS_ExtS] at hrel
    exact ⟨W', hW', hrel⟩

/-- The class of a smooth representative. -/
theorem relD_smooth_mem {W' : Chain q 𝔇.N} (h : SmoothRelD 𝔇 q W' S) : ΦS S W' ∈ ZS S 𝔇.D q :=
  ΦS_relD h.relD

end SemialgMoments.ArithVar.VarN.RayTop.Sing
