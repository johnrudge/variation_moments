module

public import SemialgMoments.Families.RayTopF

/-!
# Dyadic subdivision of cubical chains

* `aff ε x = (x + ε) / 2`, `ε ∈ {0,1}^q`: the `2^q` half-size subcubes.
* `Sd`: the subdivision `c ↦ Σ_ε c ∘ aff ε`, a chain map (`bdry_Sd`) commuting with
  push-forward (`push_Sd`).
* `cell k j x = (j + x) / 2^k`: the cubes of `Sd^[k] c` are the `c ∘ cell k j`
  (`mem_support_Sd_iter`).
* Subdivision preserves supports, continuity, smoothness, lying in one face, and relative
  cycles.
-/

@[expose] public section
noncomputable section

open Set Filter Topology Metric

namespace SemialgMoments.ArithVar.VarN.RayTop

open CubeDatum TrivChains TrivHyp

variable {q N : ℕ}

/-- The half-size subcube with corner `ε / 2`. -/
def aff (ε : Fin q → Bool) (x : Fin q → ℝ) : Fin q → ℝ := fun i => (x i + ev (ε i)) / 2

theorem aff_insertNth (i : Fin (q + 1)) (β : Bool) (ε : Fin q → Bool) (u : ℝ)
    (y : Fin q → ℝ) :
    aff (Fin.insertNth i β ε) (Fin.insertNth i u y) =
      Fin.insertNth i ((u + ev β) / 2) (aff ε y) := by
  funext m
  rcases Fin.eq_self_or_eq_succAbove i m with rfl | ⟨m', rfl⟩
  · simp [aff]
  · simp [aff]

theorem aff_mem_cube (ε : Fin q → Bool) {x : Fin q → ℝ} (hx : x ∈ cube q) : aff ε x ∈ cube q := by
  refine ⟨fun i => ?_, fun i => ?_⟩
  · have := hx.1 i; have := (ev_mem (ε i)).1
    simp only [aff, Pi.zero_apply] at *; linarith
  · have := hx.2 i; have := (ev_mem (ε i)).2
    simp only [aff, Pi.one_apply] at *; linarith

theorem continuous_aff (ε : Fin q → Bool) : Continuous (aff ε) :=
  continuous_pi fun i => ((continuous_apply i).add continuous_const).div_const _

theorem contDiff_aff (ε : Fin q → Bool) : ContDiff ℝ (⊤ : ℕ∞) (aff ε) := by
  unfold aff
  exact contDiff_pi.2 fun i => ((contDiff_apply ℝ ℝ i).add contDiff_const).div_const _

/-- The subdivision of one cube. -/
def sdCube (c : Cub q N) : Chain q N := ∑ ε : Fin q → Bool, Finsupp.single (c ∘ aff ε) 1

/-- **Dyadic subdivision.** -/
def Sd : Chain q N →+ Chain q N := Finsupp.liftAddHom fun c => zmultiplesHom (Chain q N) (sdCube c)

theorem Sd_single (c : Cub q N) (n : ℤ) : Sd (Finsupp.single c n) = n • sdCube c := by
  simp [Sd, Finsupp.liftAddHom_apply_single]

theorem mem_support_sdCube {c : Cub q N} {c' : Cub q N} (h : c' ∈ (sdCube c).support) :
    ∃ ε, c' = c ∘ aff ε := by
  classical
  obtain ⟨ε, -, hε⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum h)
  exact ⟨ε, Finset.mem_singleton.1 (Finsupp.support_single_subset hε)⟩

theorem mem_support_Sd {Z : Chain q N} {c' : Cub q N} (h : c' ∈ (Sd Z).support) :
    ∃ c ∈ Z.support, ∃ ε, c' = c ∘ aff ε := by
  classical
  have hZ : Sd Z = ∑ c ∈ Z.support, Z c • sdCube c := by
    simp [Sd, Finsupp.liftAddHom_apply, Finsupp.sum]
  rw [hZ] at h
  obtain ⟨c, hc, hc'⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum h)
  exact ⟨c, hc, mem_support_sdCube (Finsupp.support_smul hc')⟩

theorem push_sdCube (f : (Fin N → ℂ) → (Fin N → ℂ)) (c : Cub q N) :
    TrivChains.push f (sdCube c) = sdCube (f ∘ c) := by
  simp only [sdCube, map_sum, push_single]
  rfl

theorem push_Sd (f : (Fin N → ℂ) → (Fin N → ℂ)) (Z : Chain q N) :
    TrivChains.push f (Sd Z) = Sd (TrivChains.push f Z) := by
  induction Z using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, map_add]
  | single c n => rw [Sd_single, map_zsmul, push_sdCube, push_single, Sd_single]

/-- The two halves along the `i`-th coordinate. -/
theorem sum_insertNth_bool {M : Type*} [AddCommMonoid M] (i : Fin (q + 1))
    (F : (Fin (q + 1) → Bool) → M) :
    ∑ ε : Fin (q + 1) → Bool, F ε =
      ∑ ε' : Fin q → Bool, (F (Fin.insertNth i false ε') + F (Fin.insertNth i true ε')) := by
  rw [← (Fin.insertNthEquiv (fun _ => Bool) i).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun ε' _ => ?_
  rw [Fintype.sum_bool, add_comm]
  rfl

theorem face_comp_aff (c : Cub (q + 1) N) (i : Fin (q + 1)) (β : Bool) (ε' : Fin q → Bool)
    (u : ℝ) : face i u (c ∘ aff (Fin.insertNth i β ε')) =
      face i ((u + ev β) / 2) c ∘ aff ε' := by
  funext y
  simp only [face, Function.comp_apply, aff_insertNth]

theorem bdry_sdCube (c : Cub (q + 1) N) : bdry (sdCube c) = Sd (bdryCube c) := by
  have hL : bdry (sdCube c) = ∑ ε : Fin (q + 1) → Bool, bdryCube (c ∘ aff ε) := by
    simp only [sdCube, map_sum, bdry_single', one_smul]
  have hR : Sd (bdryCube c) = ∑ i : Fin (q + 1), ((-1 : ℤ) ^ (i : ℕ)) •
      (sdCube (face i 0 c) - sdCube (face i 1 c)) := by
    simp only [bdryCube, map_sum, map_zsmul, map_sub, Sd_single, one_smul]
  rw [hL, hR]
  simp only [bdryCube]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.smul_sum, sum_insertNth_bool i]
  congr 1
  simp only [face_comp_aff, sdCube, ev, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun ε' _ => ?_
  norm_num

/-- **Subdivision is a chain map.** -/
theorem bdry_Sd (Z : Chain (q + 1) N) : bdry (Sd Z) = Sd (bdry Z) := by
  induction Z using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, map_add]
  | single c n => rw [Sd_single, map_zsmul, bdry_sdCube, bdry_single', map_zsmul]

theorem bdry_Sd_iter (k : ℕ) (Z : Chain (q + 1) N) : bdry (Sd^[k] Z) = Sd^[k] (bdry Z) := by
  induction k generalizing Z with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, bdry_Sd]

theorem push_Sd_iter (f : (Fin N → ℂ) → (Fin N → ℂ)) (k : ℕ) (Z : Chain q N) :
    TrivChains.push f (Sd^[k] Z) = Sd^[k] (TrivChains.push f Z) := by
  induction k generalizing Z with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, push_Sd]

theorem Sd_iter_sub (k : ℕ) (Z Z' : Chain q N) : Sd^[k] (Z - Z') = Sd^[k] Z - Sd^[k] Z' := by
  induction k generalizing Z Z' with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, map_sub, ih]; rfl

theorem Sd_iter_add (k : ℕ) (Z Z' : Chain q N) : Sd^[k] (Z + Z') = Sd^[k] Z + Sd^[k] Z' := by
  induction k generalizing Z Z' with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, map_add, ih]; rfl

/-! ## Cells of the iterated subdivision -/

/-- The cell `(j + x) / 2^k`. -/
def cell (k : ℕ) (j : Fin q → ℕ) (x : Fin q → ℝ) : Fin q → ℝ :=
  fun i => ((j i : ℝ) + x i) / 2 ^ k

theorem cell_mem_cube {k : ℕ} {j : Fin q → ℕ} (hj : ∀ i, j i < 2 ^ k) {x : Fin q → ℝ}
    (hx : x ∈ cube q) : cell k j x ∈ cube q := by
  have h2 : (0 : ℝ) < 2 ^ k := by positivity
  refine ⟨fun i => ?_, fun i => ?_⟩
  · have := hx.1 i
    simp only [cell, Pi.zero_apply] at *
    positivity
  · have h1 := hx.2 i
    have hj' : (j i : ℝ) + 1 ≤ 2 ^ k := by exact_mod_cast hj i
    simp only [cell, Pi.one_apply] at *
    rw [div_le_one h2]; linarith

theorem mem_support_Sd_iter (k : ℕ) {Z : Chain q N} {c' : Cub q N}
    (h : c' ∈ (Sd^[k] Z).support) :
    ∃ c ∈ Z.support, ∃ j : Fin q → ℕ, (∀ i, j i < 2 ^ k) ∧ c' = c ∘ cell k j := by
  induction k generalizing c' Z with
  | zero =>
    refine ⟨c', h, fun _ => 0, fun _ => by simp, ?_⟩
    funext x; simp only [Function.comp_apply]; congr 1; funext i; simp [cell]
  | succ k ih =>
    rw [Function.iterate_succ_apply] at h
    obtain ⟨c₁, hc₁, j, hj, rfl⟩ := ih h
    obtain ⟨c, hc, ε, rfl⟩ := mem_support_Sd hc₁
    refine ⟨c, hc, fun i => j i + (if ε i then 1 else 0) * 2 ^ k, fun i => ?_, ?_⟩
    · have := hj i
      by_cases he : ε i <;> simp [he, pow_succ] <;> omega
    · funext x
      simp only [Function.comp_apply]
      congr 1
      funext i
      simp only [aff, cell, ev]
      by_cases he : ε i <;> simp [he, pow_succ] <;> field_simp <;> ring

/-! ## Preservation properties -/

theorem suppInC_Sd {Z : Chain q N} {S : Set (Fin N → ℂ)} (h : SuppInC Z S) :
    SuppInC (Sd Z) S := by
  intro c' hc'
  obtain ⟨c, hc, ε, rfl⟩ := mem_support_Sd hc'
  exact ⟨(h c hc).1.comp (continuous_aff ε).continuousOn fun x hx => aff_mem_cube ε hx,
    fun x hx => (h c hc).2 _ (aff_mem_cube ε hx)⟩

theorem suppIn_Sd {Z : Chain q N} {S : Set (Fin N → ℂ)} (h : SuppIn Z S) : SuppIn (Sd Z) S := by
  intro c' hc'
  obtain ⟨c, hc, ε, rfl⟩ := mem_support_Sd hc'
  exact ⟨(h c hc).1.comp (contDiff_aff ε), fun x hx => (h c hc).2 _ (aff_mem_cube ε hx)⟩

theorem suppInC_Sd_iter (k : ℕ) {Z : Chain q N} {S : Set (Fin N → ℂ)} (h : SuppInC Z S) :
    SuppInC (Sd^[k] Z) S := by
  induction k generalizing Z with
  | zero => exact h
  | succ k ih => rw [Function.iterate_succ_apply]; exact ih (suppInC_Sd h)

theorem suppIn_Sd_iter (k : ℕ) {Z : Chain q N} {S : Set (Fin N → ℂ)} (h : SuppIn Z S) :
    SuppIn (Sd^[k] Z) S := by
  induction k generalizing Z with
  | zero => exact h
  | succ k ih => rw [Function.iterate_succ_apply]; exact ih (suppIn_Sd h)

theorem relCycle_Sd_iter (k : ℕ) {Z : Chain q N} {S : Set (Fin N → ℂ)} (h : RelCycle q Z S) :
    RelCycle q (Sd^[k] Z) S := by
  cases q with
  | zero => trivial
  | succ p =>
    show SuppIn (bdry (Sd^[k] Z)) S
    rw [bdry_Sd_iter]; exact suppIn_Sd_iter k h

theorem relCycC_Sd_iter (k : ℕ) {Z : Chain q N} {S T : Set (Fin N → ℂ)}
    (h : RelCycC q Z S T) : RelCycC q (Sd^[k] Z) S T := by
  cases q with
  | zero => exact suppInC_Sd_iter k h
  | succ p =>
    refine ⟨suppInC_Sd_iter k h.1, ?_⟩
    rw [bdry_Sd_iter]; exact suppInC_Sd_iter k h.2

variable {𝔇 : CubeDatum}

theorem allGood_Sd {d : Chain q 𝔇.N} (h : AllGood 𝔇 d) : AllGood 𝔇 (Sd d) := by
  intro c' hc'
  obtain ⟨c, hc, ε, rfl⟩ := mem_support_Sd hc'
  rcases h c hc with ⟨j, e, he, hj⟩ | hs
  · exact Or.inl ⟨j, e, he, fun x hx => hj _ (aff_mem_cube ε hx)⟩
  · obtain ⟨c'', hs, he⟩ := hs
    exact Or.inr ⟨c'' ∘ aff ε, hs.comp (contDiff_aff ε), fun x hx => by
      simp [he (aff_mem_cube ε hx)]⟩

theorem allGood_Sd_iter (k : ℕ) {d : Chain q 𝔇.N} (h : AllGood 𝔇 d) :
    AllGood 𝔇 (Sd^[k] d) := by
  induction k generalizing d with
  | zero => exact h
  | succ k ih => rw [Function.iterate_succ_apply]; exact ih (allGood_Sd h)

/-- Subdivision carries a face-adapted homology to a face-adapted homology. -/
theorem HomCF.Sd_iter (k : ℕ) {S T : Set (Fin 𝔇.N → ℂ)} {Z Z' : Chain q 𝔇.N}
    (h : HomCF 𝔇 S T Z Z') : HomCF 𝔇 S T (Sd^[k] Z) (Sd^[k] Z') := by
  obtain ⟨e, d, he, hd, hg, h⟩ := h
  refine ⟨Sd^[k] e, Sd^[k] d, suppInC_Sd_iter k he, suppInC_Sd_iter k hd,
    allGood_Sd_iter k hg, ?_⟩
  rw [← Sd_iter_sub, h, Sd_iter_add, bdry_Sd_iter]

end SemialgMoments.ArithVar.VarN.RayTop
