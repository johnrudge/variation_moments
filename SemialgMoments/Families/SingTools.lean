module

public import SemialgMoments.Families.SingBridge
public import SemialgMoments.Families.CubeSd

/-!
# Singular homology of pairs: subdivision and concrete homologies

* **`sd_iter_sub_mem_relBnd`**: on relative cycles, `z - Sd^m z` is a relative boundary.
* **`ΦS_Sd_iter`**: restriction commutes with subdivision.
* **`ΦS_congr`**: restriction only sees the values on `[0,1]^q`.
* **`ΦS_homC`**: a concrete continuous homology `Z - Z' = ∂ e + d` in `(S, S ∩ T)` gives equal
  singular classes.
-/

@[expose] public section
noncomputable section

open Set unitInterval
open scoped Classical

namespace SemialgMoments.ArithVar.VarN.RayTop.Sing

open CubHom

/-! ## Relative subdivision in `CubHom` -/

section Abstract

variable {X : Type*} [TopologicalSpace X] {q : ℕ}

theorem Sd_mem_chA {A : Set X} {z : Ch q X} (hz : z ∈ chA A q) : CubHom.Sd z ∈ chA A q := by
  obtain ⟨a, rfl⟩ := hz
  exact ⟨CubHom.Sd a, CubHom.push_Sd _ a⟩

theorem Tq_mem_chA {A : Set X} (tq : Ch (q + 1) (Q q)) {z : Ch q X} (hz : z ∈ chA A q) :
    Tq tq z ∈ chA A (q + 1) := by
  obtain ⟨a, rfl⟩ := hz
  exact ⟨Tq tq a, push_Tq tq _ a⟩

theorem Sd_mem_relCyc {A : Set X} {z : Ch q X} (hz : z ∈ relCyc X A q) :
    CubHom.Sd z ∈ relCyc X A q := by
  cases q with
  | zero => exact Submodule.mem_top
  | succ q =>
    show bd (CubHom.Sd z) ∈ chA A q ⊔ Dg q X
    rw [bd_Sd]
    obtain ⟨a, ha, δ, hδ, he⟩ := Submodule.mem_sup.1 (show bd z ∈ chA A q ⊔ Dg q X from hz)
    rw [← he, map_add]
    exact Submodule.add_mem_sup (Sd_mem_chA ha) (Sd_Dg hδ)

theorem Sd_iter_mem_relCyc {A : Set X} (m : ℕ) {z : Ch q X} (hz : z ∈ relCyc X A q) :
    (CubHom.Sd)^[m] z ∈ relCyc X A q := by
  induction m with
  | zero => exact hz
  | succ m ih => rw [Function.iterate_succ_apply']; exact Sd_mem_relCyc ih

/-- **Subdivision is homotopic to the identity on relative cycles.** -/
theorem sd_sub_mem_relBnd {A : Set X} {z : Ch q X} (hz : z ∈ relCyc X A q) :
    z - CubHom.Sd z ∈ relBnd A q := by
  have h := spec_of_model (model q) z
  have hTb : Tb q z ∈ chA A q ⊔ Dg q X := by
    cases q with
    | zero => simp [Tb]
    | succ q =>
      obtain ⟨a, ha, δ, hδ, he⟩ := Submodule.mem_sup.1 (show bd z ∈ chA A q ⊔ Dg q X from hz)
      show Tq (tt q) (bd z) ∈ _
      rw [← he, map_add]
      exact Submodule.add_mem_sup (Tq_mem_chA _ ha) (Tq_Dg (dc q) hδ)
  obtain ⟨a, ha, δ, hδ, he⟩ := Submodule.mem_sup.1 hTb
  have : z - CubHom.Sd z = bd (Tq (tt q) z) + a +
      (δ - (bd (Tq (tt q) z) + Tb q z - (z - CubHom.Sd z))) := by
    rw [← he]; abel
  rw [this]
  refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.mem_sup_left (bd_mem_bnd _))
    (Submodule.mem_sup_right ha)) (Submodule.mem_sup_left (Submodule.mem_sup_right ?_))
  exact Submodule.sub_mem _ hδ h

theorem sd_iter_sub_mem_relBnd {A : Set X} (m : ℕ) {z : Ch q X} (hz : z ∈ relCyc X A q) :
    z - (CubHom.Sd)^[m] z ∈ relBnd A q := by
  induction m with
  | zero => simp only [Function.iterate_zero, id_eq, sub_self]; exact Submodule.zero_mem _
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    have := Submodule.add_mem _ ih (sd_sub_mem_relBnd (Sd_iter_mem_relCyc m hz))
    rwa [sub_add_sub_cancel] at this

end Abstract

/-! ## Restriction and subdivision -/

variable {N q : ℕ} {S T : Set (Fin N → ℂ)}

theorem coe_affI (ε : Fin q → Bool) (x : Fin q → I) :
    (fun i => ((affI ε x i : I) : ℝ)) = aff ε (fun i => (x i : ℝ)) := by
  funext i
  simp [aff, TrivChains.ev]

theorem goodS_comp_aff {c : Cub q N} (h : GoodS S c) (ε : Fin q → Bool) : GoodS S (c ∘ aff ε) :=
  ⟨h.1.comp (continuous_aff ε).continuousOn fun x hx => aff_mem_cube ε hx,
    fun x hx => h.2 _ (aff_mem_cube ε hx)⟩

theorem resCuS_comp_aff {c : Cub q N} (h : GoodS S c) (ε : Fin q → Bool) :
    resCuS (c ∘ aff ε) (goodS_comp_aff h ε) = (resCuS c h).comp (affI ε) := by
  ext x
  simp only [resCuS, ContinuousMap.coe_mk, ContinuousMap.comp_apply, Function.comp_apply]
  rw [coe_affI]

theorem allGoodS_Sd {Z : Chain q N} (h : AllGoodS S Z) : AllGoodS S (Sd Z) := by
  intro c' hc'
  obtain ⟨c, hc, ε, rfl⟩ := mem_support_Sd hc'
  exact goodS_comp_aff (h c hc) ε

theorem ΦS_Sd {Z : Chain q N} (hZ : AllGoodS S Z) : ΦS S (Sd Z) = CubHom.Sd (ΦS S Z) := by
  rw [show ΦS S (Sd Z) = ((ΦS S).comp Sd) Z from rfl,
    show CubHom.Sd (ΦS S Z) = ((CubHom.Sd.toAddMonoidHom).comp (ΦS S)) Z from rfl,
    sum_single_supportS Z, sum_single_supportS Z]
  refine Finset.sum_congr rfl fun c hc => ?_
  simp only [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, Sd_single, ΦS_single,
    map_zsmul, resQS, dite_eq_left (hZ c hc), CubHom.Sd_single, one_smul]
  congr 1
  simp only [sdCube, sdCu, map_sum, ΦS_single, one_smul]
  refine Finset.sum_congr rfl fun ε _ => ?_
  rw [resQS, dite_eq_left (goodS_comp_aff (hZ c hc) ε), resCuS_comp_aff]

theorem allGoodS_Sd_iter (m : ℕ) {Z : Chain q N} (h : AllGoodS S Z) : AllGoodS S (Sd^[m] Z) := by
  induction m with
  | zero => exact h
  | succ m ih => rw [Function.iterate_succ_apply']; exact allGoodS_Sd ih

theorem ΦS_Sd_iter (m : ℕ) {Z : Chain q N} (hZ : AllGoodS S Z) :
    ΦS S (Sd^[m] Z) = (CubHom.Sd)^[m] (ΦS S Z) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ΦS_Sd (allGoodS_Sd_iter m hZ),
      ih]

/-! ## Values on the cube -/

theorem resQS_congr {c c' : Cub q N} (he : EqOn c c' (cube q)) : resQS S c = resQS S c' := by
  have hg : GoodS S c ↔ GoodS S c' := by
    constructor
    · exact fun h => ⟨h.1.congr fun x hx => (he hx).symm, fun x hx => he hx ▸ h.2 x hx⟩
    · exact fun h => ⟨h.1.congr fun x hx => he hx, fun x hx => (he hx).symm ▸ h.2 x hx⟩
  by_cases h : GoodS S c
  · rw [resQS, dite_eq_left h, resQS, dite_eq_left (hg.1 h)]
    congr 1
    ext x
    simp only [resCuS, ContinuousMap.coe_mk]
    rw [he (coeI_mem_cube x)]
  · rw [resQS, dite_eq_right h, resQS, dite_eq_right (mt hg.2 h)]

/-- **Push-forward by a map which is the identity on `S`** does not change the restriction. -/
theorem ΦS_push_of_eqOn {Z : Chain q N} (hZ : AllGoodS S Z) {f : (Fin N → ℂ) → (Fin N → ℂ)}
    (hf : ∀ y ∈ S, f y = y) : ΦS S (TrivChains.push f Z) = ΦS S Z := by
  rw [show ΦS S (TrivChains.push f Z) = ((ΦS S).comp (TrivChains.push f)) Z from rfl,
    sum_single_supportS Z, sum_single_supportS Z (ΦS S)]
  refine Finset.sum_congr rfl fun c hc => ?_
  rw [AddMonoidHom.comp_apply, TrivChains.push_single, ΦS_single, ΦS_single]
  congr 1
  exact resQS_congr fun x hx => hf _ ((hZ c hc).2 x hx)

/-! ## Concrete homologies give equal classes -/

theorem goodS_of_suppInC {d : Chain q N} {S' : Set (Fin N → ℂ)} (h : SuppInC d S') :
    ∀ c ∈ d.support, GoodS S' c := h

/-- **A concrete continuous homology in `(S, S ∩ T)` gives a relative boundary.** -/
theorem ΦS_homC {Z Z' : Chain q N} (h : HomC S (S ∩ T) Z Z') :
    ΦS S Z - ΦS S Z' ∈ relBnd (Tsub S T) q := by
  obtain ⟨e, d, he, hd, heq⟩ := h
  rw [← map_sub, heq, show bdry e + d = bdry e + d + 0 by rw [add_zero]]
  exact ΦS_relBnd he hd (fun c hc => by simp at hc)

end SemialgMoments.ArithVar.VarN.RayTop.Sing
