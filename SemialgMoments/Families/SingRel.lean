module

public import SemialgMoments.Families.SingJ

/-!
# Equality of singular classes, concretely

`RelS S Z Z'`: the chains `Z, Z'` of `S` have the same class in `H_q(S, D ∩ S; ℤ)`.

* `relS_lift`: such an equality is a concrete relation `cl Z - cl Z' = ∂e + d + δ`;
* `relS_push`: it is carried by any continuous map of pairs defined on `S`;
* `relS_local`: it already holds in `S ∩ K` for a compact `K`;
* `relS_htpy`: a homotopy through maps of pairs gives it, in every degree.
-/

@[expose] public section
noncomputable section

open Set

namespace SemialgMoments.ArithVar.VarN.RayTop.Sing

open CubeDatum TrivChains CubHom

variable {𝔇 : CubeDatum} {q : ℕ}

/-- The chains `Z, Z'` of `S` have the same class in `H_q(S, D ∩ S; ℤ)`. -/
def RelS (S : Set (Fin 𝔇.N → ℂ)) (Z Z' : Chain q 𝔇.N) : Prop :=
  ΦS S Z - ΦS S Z' ∈ relBnd (Tsub S 𝔇.D) q

variable {S S' : Set (Fin 𝔇.N → ℂ)}

theorem RelS.refl (S : Set (Fin 𝔇.N → ℂ)) (Z : Chain q 𝔇.N) : RelS S Z Z := by
  rw [RelS, sub_self]; exact Submodule.zero_mem _

theorem RelS.symm {Z Z' : Chain q 𝔇.N} (h : RelS S Z Z') : RelS S Z' Z := by
  rw [RelS, ← neg_sub]; exact Submodule.neg_mem _ h

theorem RelS.trans {Z Z' Z'' : Chain q 𝔇.N} (h : RelS S Z Z') (h' : RelS S Z' Z'') :
    RelS S Z Z'' := by
  rw [RelS, ← sub_add_sub_cancel _ (ΦS S Z')]; exact Submodule.add_mem _ h h'

theorem relS_clsS_iff {Z Z' : Chain q 𝔇.N} (h : ΦS S Z ∈ ZS S 𝔇.D q)
    (h' : ΦS S Z' ∈ ZS S 𝔇.D q) : clsS 𝔇.D (ΦS S Z) h = clsS 𝔇.D (ΦS S Z') h' ↔ RelS S Z Z' :=
  clsS_eq_iff h h'

theorem suppInC_zero' (S : Set (Fin 𝔇.N → ℂ)) : SuppInC (0 : Chain q 𝔇.N) S := by
  intro c hc; simp at hc

/-- **From a class equality to a concrete relation.** -/
theorem relS_lift {Z Z' : Chain q 𝔇.N} (hZ : SuppInC Z S) (hZ' : SuppInC Z' S)
    (h : RelS S Z Z') : ∃ (e : Chain (q + 1) 𝔇.N) (d δ : Chain q 𝔇.N), SuppInC e S ∧
      SuppInC d (𝔇.D ∩ S) ∧ DgC S δ ∧ clS Z - clS Z' = bdry e + d + δ := by
  have hg : AllGoodS S (Z - Z') := allGoodS_of_suppInC (suppInC_sub hZ hZ')
  rw [RelS, ← map_sub] at h
  obtain ⟨e, d, δ, heq, he, hd, hδ⟩ := bridgeS_rel hg h
  refine ⟨e, d, δ, fun c hc => ⟨(he c hc).1.continuousOn, fun x _ => (he c hc).2 x⟩,
    fun c hc => ⟨(hd c hc).1.continuousOn, fun x _ => ⟨((hd c hc).2 x).2, ((hd c hc).2 x).1⟩⟩,
    fun c hc => ⟨⟨(hδ c hc).1.continuousOn, fun x _ => (hδ c hc).2.1 x⟩, (hδ c hc).2.2⟩, ?_⟩
  rw [← map_sub, heq]

/-- **From a concrete relation (after clamping) to a class equality.** -/
theorem relS_of_eq {Z Z' : Chain q 𝔇.N} {e : Chain (q + 1) 𝔇.N} {d δ : Chain q 𝔇.N}
    (he : SuppInC e S) (hd : SuppInC d (𝔇.D ∩ S)) (hδ : DgC S δ)
    (h : clS Z - clS Z' = bdry e + d + δ) : RelS S Z Z' := by
  rw [RelS, ← ΦS_clS Z, ← ΦS_clS Z', ← map_sub, h]
  exact ΦS_relBnd (allGoodS_of_suppInC he) (fun c hc => goodS_inter_comm (hd c hc)) hδ

/-- **From a concrete relation to a class equality.** -/
theorem relS_of_eq' {Z Z' : Chain q 𝔇.N} {e : Chain (q + 1) 𝔇.N} {d δ : Chain q 𝔇.N}
    (he : SuppInC e S) (hd : SuppInC d (𝔇.D ∩ S)) (hδ : DgC S δ)
    (h : Z - Z' = bdry e + d + δ) : RelS S Z Z' := by
  rw [RelS, ← map_sub, h]
  exact ΦS_relBnd (allGoodS_of_suppInC he) (fun c hc => goodS_inter_comm (hd c hc)) hδ

theorem relS_of_homC {Z Z' : Chain q 𝔇.N} (h : HomC S (𝔇.D ∩ S) Z Z') : RelS S Z Z' :=
  ΦS_homC (T := 𝔇.D) (h.mono subset_rfl fun _ hy => ⟨hy.2, hy.1⟩)

theorem clS_push (f : (Fin 𝔇.N → ℂ) → (Fin 𝔇.N → ℂ)) (Z : Chain q 𝔇.N) :
    clS (TrivChains.push f Z) = TrivChains.push f (clS Z) := by
  simp only [clS, TrivChains.push, Finsupp.mapDomain.addMonoidHom_apply]
  rw [← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]; rfl

theorem dgC_push {δ : Chain q 𝔇.N} (h : DgC S δ) {f : (Fin 𝔇.N → ℂ) → (Fin 𝔇.N → ℂ)}
    (hf : ContinuousOn f S) (hfS : ∀ y ∈ S, f y ∈ S') : DgC S' (TrivChains.push f δ) := by
  intro c' hc'
  obtain ⟨c, hc, rfl⟩ := mem_support_push hc'
  exact ⟨⟨hf.comp (h c hc).1.1 (h c hc).1.2, fun x hx => hfS _ ((h c hc).1.2 x hx)⟩,
    degen_comp f (h c hc).2⟩

/-- **Push-forward of a class equality** along a continuous map of pairs. -/
theorem relS_push {Z Z' : Chain q 𝔇.N} (hZ : SuppInC Z S) (hZ' : SuppInC Z' S)
    (h : RelS S Z Z') {f : (Fin 𝔇.N → ℂ) → (Fin 𝔇.N → ℂ)} (hf : ContinuousOn f S)
    (hfS : ∀ y ∈ S, f y ∈ S') (hfD : ∀ y ∈ 𝔇.D ∩ S, f y ∈ 𝔇.D ∩ S') :
    RelS S' (TrivChains.push f Z) (TrivChains.push f Z') := by
  obtain ⟨e, d, δ, he, hd, hδ, heq⟩ := relS_lift hZ hZ' h
  refine relS_of_eq (suppInC_push he hf hfS) (suppInC_push hd (hf.mono inter_subset_right) hfD)
    (dgC_push hδ hf hfS) ?_
  rw [clS_push, clS_push, ← map_sub, heq, map_add, map_add, push_bdry]

theorem relS_mono {Z Z' : Chain q 𝔇.N} (hZ : SuppInC Z S) (hZ' : SuppInC Z' S)
    (h : RelS S Z Z') (hSS' : S ⊆ S') : RelS S' Z Z' := by
  have := relS_push hZ hZ' h continuousOn_id (fun y hy => hSS' hy) fun y hy => ⟨hy.1, hSS' hy.2⟩
  rwa [push_id, push_id] at this

/-- **A class equality holds over a compact set.** -/
theorem relS_local {Z Z' : Chain q 𝔇.N} (hZ : SuppInC Z S) (hZ' : SuppInC Z' S)
    (h : RelS S Z Z') : ∃ K : Set (Fin 𝔇.N → ℂ), IsCompact K ∧ K ⊆ S ∧ chainImg Z ⊆ K ∧
      chainImg Z' ⊆ K ∧ RelS (S ∩ K) Z Z' := by
  obtain ⟨e, d, δ, he, hd, hδ, heq⟩ := relS_lift hZ hZ' h
  have hδC := dgC_suppInC hδ
  refine ⟨chainImg e ∪ chainImg d ∪ chainImg δ ∪ chainImg Z ∪ chainImg Z',
    ((((isCompact_chainImg he).union (isCompact_chainImg hd)).union
      (isCompact_chainImg hδC)).union (isCompact_chainImg hZ)).union (isCompact_chainImg hZ'),
    union_subset (union_subset (union_subset (union_subset (chainImg_sub he)
      ((chainImg_sub hd).trans inter_subset_right)) (chainImg_sub hδC)) (chainImg_sub hZ))
      (chainImg_sub hZ'),
    fun y hy => Or.inl (Or.inr hy), fun y hy => Or.inr hy, relS_of_eq ?_ ?_ ?_ heq⟩
  · exact fun c hc => ⟨(he c hc).1, fun x hx =>
      ⟨(he c hc).2 x hx, Or.inl (Or.inl (Or.inl (Or.inl (mem_chainImg hc hx))))⟩⟩
  · exact fun c hc => ⟨(hd c hc).1, fun x hx => ⟨((hd c hc).2 x hx).1,
      ((hd c hc).2 x hx).2, Or.inl (Or.inl (Or.inl (Or.inr (mem_chainImg hc hx))))⟩⟩
  · exact fun c hc => ⟨⟨(hδ c hc).1.1, fun x hx =>
      ⟨(hδ c hc).1.2 x hx, Or.inl (Or.inl (Or.inr (mem_chainImg hc hx)))⟩⟩, (hδ c hc).2⟩

/-! ## Relative cycles under maps -/

theorem relD_push {Z : Chain q 𝔇.N} (hZ : RelD 𝔇 q Z S) {f : (Fin 𝔇.N → ℂ) → (Fin 𝔇.N → ℂ)}
    (hf : ContinuousOn f S) (hfS : ∀ y ∈ S, f y ∈ S') (hfD : ∀ y ∈ 𝔇.D ∩ S, f y ∈ 𝔇.D ∩ S') :
    RelD 𝔇 q (TrivChains.push f Z) S' := by
  cases q with
  | zero => exact suppInC_push (show SuppInC Z S from hZ) hf hfS
  | succ p =>
    obtain ⟨hZs, d, δ, hbd, hd, hδ⟩ := hZ
    exact ⟨suppInC_push hZs hf hfS, TrivChains.push f d, TrivChains.push f δ,
      by rw [← push_bdry, hbd, map_add], suppInC_push hd (hf.mono inter_subset_right) hfD,
      dgC_push hδ hf hfS⟩

theorem relD_mono {Z : Chain q 𝔇.N} (hZ : RelD 𝔇 q Z S) (hSS' : S ⊆ S') : RelD 𝔇 q Z S' := by
  have := relD_push hZ continuousOn_id (fun y hy => hSS' hy) fun y hy => ⟨hy.1, hSS' hy.2⟩
  rwa [push_id] at this

theorem relD_of_relCycC {Z : Chain q 𝔇.N} (hZ : RelCycC q Z S (𝔇.D ∩ S)) : RelD 𝔇 q Z S := by
  cases q with
  | zero => exact hZ
  | succ p =>
    exact ⟨hZ.1, bdry Z, 0, (add_zero _).symm, hZ.2, dgC_zero S⟩

theorem ev_mem_Icc (b : Bool) : TrivChains.ev b ∈ Icc (0 : ℝ) 1 := by
  cases b <;> simp [TrivChains.ev]

/-- An exact relative cycle with cubes in `K` is one of `(S ∩ K, D ∩ S ∩ K)`. -/
theorem relCycC_inter {Z : Chain q 𝔇.N} (hZ : RelCycC q Z S (𝔇.D ∩ S))
    {K : Set (Fin 𝔇.N → ℂ)} (hK : ∀ c ∈ Z.support, ∀ x ∈ cube q, c x ∈ K) :
    RelCycC q Z (S ∩ K) (𝔇.D ∩ (S ∩ K)) := by
  cases q with
  | zero => exact fun c hc => ⟨(hZ c hc).1, fun x hx => ⟨(hZ c hc).2 x hx, hK c hc x hx⟩⟩
  | succ p =>
    refine ⟨fun c hc => ⟨(hZ.1 c hc).1, fun x hx => ⟨(hZ.1 c hc).2 x hx, hK c hc x hx⟩⟩,
      fun c' hc' => ⟨(hZ.2 c' hc').1, fun x hx => ⟨((hZ.2 c' hc').2 x hx).1,
        ((hZ.2 c' hc').2 x hx).2, ?_⟩⟩⟩
    obtain ⟨c, hc, i, b, rfl⟩ := mem_support_bdry hc'
    exact hK c hc _ (insertNth_mem_cube i (ev_mem_Icc b) hx)

/-- **Normalisation of a relative cycle**: `J Z` is an exact relative cycle. -/
theorem relCycC_J {Z : Chain q 𝔇.N} (hZ : RelD 𝔇 q Z S) : RelCycC q (J Z) S (𝔇.D ∩ S) := by
  cases q with
  | zero => exact suppInC_J (show SuppInC Z S from hZ)
  | succ p =>
    obtain ⟨hZs, d, δ, hbd, hd, hδ⟩ := hZ
    refine ⟨suppInC_J hZs, ?_⟩
    rw [bdry_J, hbd, map_add, J_degen fun c hc => (hδ c hc).2, add_zero]
    exact suppInC_J hd

theorem relS_J {Z : Chain q 𝔇.N} (hZ : SuppInC Z S) : RelS S (J Z) Z :=
  Submodule.mem_sup_left (Submodule.mem_sup_right (ΦS_J_sub hZ))

theorem relD_of_relCycC' {Z : Chain q 𝔇.N} {T : Set (Fin 𝔇.N → ℂ)}
    (hZ : RelCycC q Z S T) (hT : T ⊆ 𝔇.D ∩ S) : RelD 𝔇 q Z S := by
  cases q with
  | zero => exact hZ
  | succ p => exact ⟨hZ.1, bdry Z, 0, (add_zero _).symm, suppInC_mono hZ.2 hT, dgC_zero S⟩

/-! ## Homotopies -/

theorem bdry_prism_zero (H : ℝ → (Fin 𝔇.N → ℂ) → (Fin 𝔇.N → ℂ)) (Z : Chain 0 𝔇.N) :
    bdry (prism H Z) = TrivChains.push (H 0) Z - TrivChains.push (H 1) Z := by
  induction Z using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, map_add]; abel
  | single c n =>
    have hf : ∀ b : Bool, face 0 (TrivChains.ev b) (prismCube H c) =
        H (TrivChains.ev b) ∘ c := fun b => by
      funext x
      simp only [face, prismCube, Function.comp_apply, Fin.insertNth_apply_same]
      exact congrArg _ (congrArg c (Subsingleton.elim _ _))
    rw [prism_single, bdry_single', bdryCube_eq_sum, push_single, push_single,
      Fintype.sum_prod_type, Fin.sum_univ_one, Fintype.sum_bool, hf, hf]
    have e1 : TrivChains.ev true = 1 := rfl
    have e0 : TrivChains.ev false = 0 := rfl
    have s1 : TrivChains.sg true = -1 := rfl
    have s0 : TrivChains.sg false = 1 := rfl
    rw [e1, e0, s1, s0]
    simp only [Fin.val_zero, pow_zero, one_mul, neg_smul, one_smul, smul_add, smul_neg,
      Finsupp.smul_single_one]
    abel

/-- **A homotopy through maps of pairs gives equal classes**, in every degree. -/
theorem relS_htpy {S₀ : Set (Fin 𝔇.N → ℂ)} {Z : Chain q 𝔇.N} (hZ : RelD 𝔇 q Z S₀)
    {H : ℝ → (Fin 𝔇.N → ℂ) → (Fin 𝔇.N → ℂ)}
    (hH : ContinuousOn (fun p : ℝ × (Fin 𝔇.N → ℂ) => H p.1 p.2) (Icc (0 : ℝ) 1 ×ˢ S₀))
    (hS : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ S₀, H t y ∈ S')
    (hD : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ 𝔇.D ∩ S₀, H t y ∈ 𝔇.D ∩ S') :
    RelS S' (TrivChains.push (H 0) Z) (TrivChains.push (H 1) Z) := by
  cases q with
  | zero =>
    refine relS_of_eq' (e := prism H Z) (d := 0) (δ := 0)
      (suppInC_prism (show SuppInC Z S₀ from hZ) hH hS) (suppInC_zero' _) (dgC_zero _) ?_
    rw [bdry_prism_zero]; simp
  | succ p =>
    obtain ⟨hZs, d, δ, hbd, hd, hδ⟩ := hZ
    have hsub : Icc (0 : ℝ) 1 ×ˢ (𝔇.D ∩ S₀) ⊆ Icc (0 : ℝ) 1 ×ˢ S₀ :=
      prod_mono subset_rfl inter_subset_right
    refine relS_of_eq' (e := prism H Z) (d := prism H d) (δ := prism H δ)
      (suppInC_prism hZs hH hS) (suppInC_prism hd (hH.mono hsub) hD) ?_ ?_
    · intro c' hc'
      refine ⟨suppInC_prism (dgC_suppInC hδ) hH hS c' hc', ?_⟩
      obtain ⟨c, hc, rfl⟩ := mem_support_prism hc'
      exact degen_prismCube H (hδ c hc).2
    · rw [bdry_prism, hbd, map_add]; abel

end SemialgMoments.ArithVar.VarN.RayTop.Sing
