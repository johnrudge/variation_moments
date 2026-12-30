module

public import SemialgMoments.Families.SingPairing

/-!
# The normalisation operator

`J c = Σ_{A ⊆ {1..q}} (-1)^{|A|} c ∘ pr_A`, where `pr_A` sets the coordinates in `A` to `0`.

* `bdry_J`: `J` is a chain map;
* `J_degen`: `J` kills degenerate cubes;
* `J c - c` is a sum of degenerate cubes, so `J` does not change singular classes (`ΦS_J_sub`);
* `J` commutes with push-forwards and preserves supports and smoothness.

Hence every relative cycle modulo degenerate chains becomes an honest relative cycle
(`smoothRel_J`): `∂ (J W) = J d` lies in `D`.
-/

@[expose] public section
noncomputable section

open Set Finset

namespace SemialgMoments.ArithVar.VarN.RayTop.Sing

open CubeDatum TrivChains CubHom

variable {N q : ℕ}

/-- Set the coordinates in `A` to `0`. -/
def prA (A : Finset (Fin q)) (x : Fin q → ℝ) : Fin q → ℝ := fun i => if i ∈ A then 0 else x i

theorem prA_mem_cube (A : Finset (Fin q)) {x : Fin q → ℝ} (hx : x ∈ cube q) : prA A x ∈ cube q :=
  ⟨fun i => by unfold prA; split_ifs; exacts [le_rfl, hx.1 i], fun i => by
    unfold prA; split_ifs; exacts [zero_le_one, hx.2 i]⟩

theorem contDiff_prA (A : Finset (Fin q)) : ContDiff ℝ (⊤ : ℕ∞) (prA A) := by
  refine contDiff_pi.2 fun i => ?_
  unfold prA
  by_cases h : i ∈ A
  · simp only [h, ite_true]; exact contDiff_const
  · simp only [h, ite_false]; exact contDiff_apply ℝ ℝ i

theorem prA_insertNth_map (i : Fin (q + 1)) (A : Finset (Fin q)) (ε : ℝ) (x : Fin q → ℝ) :
    prA (A.map (Fin.succAboveEmb i)) (Fin.insertNth i ε x) = Fin.insertNth i ε (prA A x) := by
  funext m
  rcases Fin.eq_self_or_eq_succAbove i m with rfl | ⟨j, rfl⟩
  · have : m ∉ A.map (Fin.succAboveEmb m) := by
      simp only [Finset.mem_map, Fin.coe_succAboveEmb, not_exists, not_and]
      exact fun j _ => Fin.succAbove_ne m j
    simp [prA, this]
  · have : (i.succAbove j ∈ A.map (Fin.succAboveEmb i)) ↔ j ∈ A := by
      simp only [Finset.mem_map, Fin.coe_succAboveEmb]
      exact ⟨fun ⟨a, ha, h⟩ => Fin.succAbove_right_injective h ▸ ha, fun h => ⟨j, h, rfl⟩⟩
    simp only [prA, Fin.insertNth_apply_succAbove, this]

theorem prA_insertNth_mem {i : Fin (q + 1)} {A : Finset (Fin (q + 1))} (hi : i ∈ A) (ε ε' : ℝ)
    (x : Fin q → ℝ) : prA A (Fin.insertNth i ε x) = prA A (Fin.insertNth i ε' x) := by
  funext m
  rcases Fin.eq_self_or_eq_succAbove i m with rfl | ⟨j, rfl⟩
  · simp [prA, hi]
  · simp only [prA, Fin.insertNth_apply_succAbove]

/-- `J` on one cube. -/
def Jc (c : Cub q N) : Chain q N :=
  ∑ A : Finset (Fin q), ((-1 : ℤ) ^ A.card) • Finsupp.single (c ∘ prA A) 1

/-- **The normalisation operator.** -/
def J : Chain q N →+ Chain q N := Finsupp.liftAddHom fun c => zmultiplesHom (Chain q N) (Jc c)

theorem J_single (c : Cub q N) (n : ℤ) : J (Finsupp.single c n) = n • Jc c := by
  simp [J, Finsupp.liftAddHom_apply_single]

theorem face_comp_prA_map (i : Fin (q + 1)) (A : Finset (Fin q)) (ε : ℝ) (c : Cub (q + 1) N) :
    face i ε (c ∘ prA (A.map (Fin.succAboveEmb i))) = face i ε c ∘ prA A := by
  funext x
  simp only [face, Function.comp_apply, prA_insertNth_map]

theorem face_comp_prA_mem {i : Fin (q + 1)} {A : Finset (Fin (q + 1))} (hi : i ∈ A)
    (c : Cub (q + 1) N) (ε ε' : ℝ) : face i ε (c ∘ prA A) = face i ε' (c ∘ prA A) := by
  funext x
  simp only [face, Function.comp_apply, prA_insertNth_mem hi ε ε' x]

theorem sum_split_notMem {M : Type*} [AddCommMonoid M] (i : Fin (q + 1))
    (g : Finset (Fin (q + 1)) → M) :
    ∑ A ∈ (univ : Finset (Finset (Fin (q + 1)))).filter (fun A => i ∉ A), g A =
      ∑ A' : Finset (Fin q), g (A'.map (Fin.succAboveEmb i)) := by
  classical
  symm
  refine Finset.sum_nbij' (fun A' => A'.map (Fin.succAboveEmb i))
    (fun A => univ.filter fun j => i.succAbove j ∈ A) (fun A' _ => ?_) (fun _ _ => Finset.mem_univ _)
    (fun A' _ => ?_) (fun A hA => ?_) (fun _ _ => rfl)
  · simp only [mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Fin.coe_succAboveEmb, not_exists,
      not_and]
    exact fun j _ => Fin.succAbove_ne i j
  · ext j
    simp only [mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Fin.coe_succAboveEmb]
    exact ⟨fun ⟨a, ha, h⟩ => Fin.succAbove_right_injective h ▸ ha, fun h => ⟨j, h, rfl⟩⟩
  · simp only [mem_filter, Finset.mem_univ, true_and] at hA
    ext m
    simp only [Finset.mem_map, mem_filter, Finset.mem_univ, true_and, Fin.coe_succAboveEmb]
    constructor
    · rintro ⟨j, hj, rfl⟩; exact hj
    · intro hm
      rcases Fin.eq_self_or_eq_succAbove i m with rfl | ⟨j, rfl⟩
      · exact absurd hm hA
      · exact ⟨j, hm, rfl⟩

/-- **`J` is a chain map.** -/
theorem bdry_Jc (c : Cub (q + 1) N) : bdry (Jc c) = J (bdryCube c) := by
  classical
  set co : Fin (q + 1) × Bool → ℤ := fun p => (-1 : ℤ) ^ (p.1 : ℕ) * TrivChains.sg p.2 with hco
  have hL : bdry (Jc c) = ∑ p : Fin (q + 1) × Bool, ∑ A : Finset (Fin (q + 1)),
      ((-1 : ℤ) ^ A.card * co p) • Finsupp.single (face p.1 (TrivChains.ev p.2) (c ∘ prA A)) (1 : ℤ) := by
    simp only [Jc, map_sum, map_zsmul, bdry_single', bdryCube_eq_sum, smul_sum,
      smul_smul, hco]
    rw [Finset.sum_comm]; simp only [one_mul]
  have hR : J (bdryCube c) = ∑ p : Fin (q + 1) × Bool, ∑ A' : Finset (Fin q),
      ((-1 : ℤ) ^ A'.card * co p) • Finsupp.single (face p.1 (TrivChains.ev p.2) c ∘ prA A') (1 : ℤ) := by
    simp only [bdryCube_eq_sum, map_sum, map_zsmul, J_single, one_smul, Jc, smul_sum, smul_smul,
      hco]
    exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun A _ => by congr 1; ring
  rw [hL, hR]
  have hsplit : ∀ p : Fin (q + 1) × Bool, ∑ A : Finset (Fin (q + 1)),
      ((-1 : ℤ) ^ A.card * co p) • Finsupp.single (face p.1 (TrivChains.ev p.2) (c ∘ prA A)) (1 : ℤ) =
      (∑ A ∈ (univ : Finset (Finset (Fin (q + 1)))).filter (fun A => p.1 ∈ A),
        ((-1 : ℤ) ^ A.card * co p) • Finsupp.single (face p.1 0 (c ∘ prA A)) (1 : ℤ)) +
      ∑ A' : Finset (Fin q),
        ((-1 : ℤ) ^ A'.card * co p) • Finsupp.single (face p.1 (TrivChains.ev p.2) c ∘ prA A') (1 : ℤ) := by
    intro p
    rw [← Finset.sum_filter_add_sum_filter_not univ (fun A => p.1 ∈ A), sum_split_notMem]
    congr 1
    · exact Finset.sum_congr rfl fun A hA => by
        rw [face_comp_prA_mem (mem_filter.1 hA).2 c (TrivChains.ev p.2) 0]
    · exact Finset.sum_congr rfl fun A' _ => by rw [Finset.card_map, face_comp_prA_map]
  rw [Finset.sum_congr rfl fun p _ => hsplit p, Finset.sum_add_distrib]
  convert zero_add _
  rw [Fintype.sum_prod_type]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [Fintype.sum_bool, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun A _ => ?_
  rw [← add_smul]
  simp [hco, TrivChains.sg]

theorem bdry_J (Z : Chain (q + 1) N) : bdry (J Z) = J (bdry Z) := by
  induction Z using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, map_add]
  | single c n => rw [J_single, map_zsmul, bdry_Jc, bdry_single', map_zsmul]

/-- **`J` kills degenerate cubes.** -/
theorem Jc_degen {c : Cub q N} (h : Degen c) : Jc c = 0 := by
  classical
  obtain ⟨j, hj⟩ := h
  have hpr : ∀ A : Finset (Fin q), c ∘ prA (insert j A) = c ∘ prA A := fun A => by
    funext x
    simp only [Function.comp_apply]
    have : prA (insert j A) x = Function.update (prA A x) j 0 := by
      funext i
      by_cases hi : i = j
      · subst hi; simp [prA]
      · simp [prA, hi, Finset.mem_insert]
    rw [this, hj]
  unfold Jc
  refine Finset.sum_involution (fun A _ => if j ∈ A then A.erase j else insert j A)
    (fun A _ => ?_) (fun A _ _ => ?_) (fun A _ => Finset.mem_univ _) (fun A _ => ?_)
  · by_cases hA : j ∈ A
    · simp only [hA, ite_true]
      have h2 := hpr (A.erase j)
      rw [Finset.insert_erase hA] at h2
      have hc : A.card = (A.erase j).card + 1 := (Finset.card_erase_add_one hA).symm
      rw [h2, ← add_smul, hc, pow_succ]
      simp
    · simp only [hA, ite_false]
      rw [hpr A, ← add_smul, Finset.card_insert_of_notMem hA, pow_succ]
      simp
  · by_cases hA : j ∈ A
    · simp only [hA, ite_true]; exact fun h => Finset.notMem_erase j A (by rw [h]; exact hA)
    · simp only [hA, ite_false]; exact fun h => hA (h ▸ Finset.mem_insert_self j A)
  · by_cases hA : j ∈ A
    · simp [hA, Finset.insert_erase hA]
    · simp [hA, Finset.erase_insert hA]

theorem J_degen {δ : Chain q N} (h : ∀ c ∈ δ.support, Degen c) : J δ = 0 := by
  classical
  rw [sum_single_supportS δ J]
  exact Finset.sum_eq_zero fun c hc => by rw [J_single, Jc_degen (h c hc), smul_zero]

theorem degen_comp_prA {c : Cub q N} {A : Finset (Fin q)} (hA : A.Nonempty) :
    Degen (c ∘ prA A) := by
  obtain ⟨a, ha⟩ := hA
  refine ⟨a, fun x t => ?_⟩
  simp only [Function.comp_apply]
  congr 1
  funext i
  by_cases hi : i ∈ A
  · simp [prA, hi]
  · have : i ≠ a := fun h => hi (h ▸ ha)
    simp [prA, hi, Function.update_of_ne this]

theorem prA_empty : prA (∅ : Finset (Fin q)) = id := by
  funext x i; simp [prA]

/-- `J c - c` is a combination of degenerate cubes. -/
theorem Jc_sub (c : Cub q N) : Jc c - Finsupp.single c 1 =
    ∑ A ∈ (univ : Finset (Finset (Fin q))).filter (fun A => A.Nonempty),
      ((-1 : ℤ) ^ A.card) • Finsupp.single (c ∘ prA A) 1 := by
  classical
  unfold Jc
  rw [← Finset.sum_filter_add_sum_filter_not univ (fun A : Finset (Fin q) => A.Nonempty)]
  have : (univ : Finset (Finset (Fin q))).filter (fun A => ¬ A.Nonempty) = {∅} := by
    ext A; simp [Finset.not_nonempty_iff_eq_empty]
  rw [this, Finset.sum_singleton, prA_empty, Finset.card_empty, pow_zero, one_smul,
    Function.comp_id, add_sub_cancel_right]

theorem mem_support_Jc {c c' : Cub q N} (h : c' ∈ (Jc c).support) :
    ∃ A : Finset (Fin q), c' = c ∘ prA A := by
  classical
  obtain ⟨A, -, hA⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum h)
  exact ⟨A, Finset.mem_singleton.1 (Finsupp.support_single_subset (Finsupp.support_smul hA))⟩

theorem mem_support_J {Z : Chain q N} {c' : Cub q N} (h : c' ∈ (J Z).support) :
    ∃ c ∈ Z.support, ∃ A : Finset (Fin q), c' = c ∘ prA A := by
  classical
  rw [sum_single_supportS Z J] at h
  obtain ⟨c, hc, h'⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum h)
  rw [J_single] at h'
  obtain ⟨A, rfl⟩ := mem_support_Jc (Finsupp.support_smul h')
  exact ⟨c, hc, A, rfl⟩

theorem push_Jc (f : (Fin N → ℂ) → (Fin N → ℂ)) (c : Cub q N) :
    TrivChains.push f (Jc c) = Jc (f ∘ c) := by
  simp only [Jc, map_sum, map_zsmul, push_single]
  rfl

theorem push_J (f : (Fin N → ℂ) → (Fin N → ℂ)) (Z : Chain q N) :
    TrivChains.push f (J Z) = J (TrivChains.push f Z) := by
  induction Z using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, map_add]
  | single c n => rw [J_single, map_zsmul, push_Jc, push_single, J_single]

theorem suppIn_J {Z : Chain q N} {T : Set (Fin N → ℂ)} (h : SuppIn Z T) : SuppIn (J Z) T := by
  intro c' hc'
  obtain ⟨c, hc, A, rfl⟩ := mem_support_J hc'
  exact ⟨(h c hc).1.comp (contDiff_prA A), fun x hx => (h c hc).2 _ (prA_mem_cube A hx)⟩

theorem suppInC_J {Z : Chain q N} {T : Set (Fin N → ℂ)} (h : SuppInC Z T) : SuppInC (J Z) T := by
  intro c' hc'
  obtain ⟨c, hc, A, rfl⟩ := mem_support_J hc'
  exact ⟨(h c hc).1.comp (contDiff_prA A).continuous.continuousOn
    fun x hx => prA_mem_cube A hx, fun x hx => (h c hc).2 _ (prA_mem_cube A hx)⟩

/-- **`J` does not change singular classes.** -/
theorem ΦS_J_sub {S : Set (Fin N → ℂ)} {Z : Chain q N} (h : SuppInC Z S) :
    ΦS S (J Z) - ΦS S Z ∈ Dg q ↥S := by
  classical
  have e : J Z - Z = ∑ c ∈ Z.support, Z c • (Jc c - Finsupp.single c 1) := by
    have := sum_single_supportS Z (J - AddMonoidHom.id _)
    simp only [AddMonoidHom.sub_apply, AddMonoidHom.id_apply] at this
    rw [this]
    exact Finset.sum_congr rfl fun c _ => by
      rw [J_single, smul_sub, Finsupp.smul_single_one]
  rw [← map_sub, e, map_sum]
  refine Submodule.sum_mem _ fun c hc => ?_
  rw [map_zsmul, Jc_sub, map_sum]
  refine Submodule.smul_of_tower_mem _ _ (Submodule.sum_mem _ fun A hA => ?_)
  rw [map_zsmul]
  refine Submodule.smul_of_tower_mem _ _ (ΦS_mem_Dg fun c' hc' => ?_)
  rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hc')]
  exact ⟨⟨(h c hc).1.comp (contDiff_prA A).continuous.continuousOn fun x hx => prA_mem_cube A hx,
    fun x hx => (h c hc).2 _ (prA_mem_cube A hx)⟩, degen_comp_prA (mem_filter.1 hA).2⟩

end SemialgMoments.ArithVar.VarN.RayTop.Sing
