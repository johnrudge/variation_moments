module

public import SemialgMoments.Families.Cells

/-!
# Cylindrical cell decomposition: the inductive step for sets

* `IsDecomp n 𝒟`: `𝒟` is a finite partition of `ℝⁿ` into cells.
* `PC n`: every finite family of semialgebraic sets and functions on `ℝⁿ` has a cell
  decomposition adapted to the sets, on whose cells the functions are continuous.
* `CD n`: the same for sets only.
* **`cd_succ`**: `PC n → CD (n + 1)`.

For the step, the frontier points of the fibres of all the sets form a semialgebraic family of
finite sets. Their ordered points `fr R i` are semialgebraic functions on `ℝⁿ`, with a uniform bound
`N` on their number. A decomposition of `ℝⁿ` adapted to the finitely many sets describing which
points and bands lie in each set, on whose cells the `fr R i` are continuous, lifts to `ℝⁿ⁺¹`
by taking the graphs and bands over each cell.
-/

@[expose] public section
noncomputable section

open Set Topology

namespace SemialgMoments.Families.OMin

open OAI.NumberTheory.Transcendence.Geo

local notation "U" => (Set.univ : Set ℝ)

/-- `𝒟` is adapted to `S`: each member lies in `S` or is disjoint from it. -/
def Adapted {X : Type*} (𝒟 : Set (Set X)) (S : Set X) : Prop := ∀ C ∈ 𝒟, C ⊆ S ∨ Disjoint C S

/-- A cell decomposition of `ℝⁿ`. -/
structure IsDecomp (n : ℕ) (𝒟 : Set (Set (Fin n → ℝ))) : Prop where
  finite : 𝒟.Finite
  cell : ∀ C ∈ 𝒟, ∃ d, IsCell n d C
  disj : ∀ C ∈ 𝒟, ∀ C' ∈ 𝒟, (C ∩ C').Nonempty → C = C'
  cover : ∀ x, ∃ C ∈ 𝒟, x ∈ C

/-- Piecewise continuity in `ℝⁿ`. -/
def PC (n : ℕ) : Prop :=
  ∀ (𝒮 : Set (Set (Fin n → ℝ))) (ℱ : Set ((Fin n → ℝ) → ℝ)), 𝒮.Finite → ℱ.Finite →
    (∀ S ∈ 𝒮, SA U fun x => x ∈ S) → (∀ f ∈ ℱ, SA U f) →
    ∃ 𝒟, IsDecomp n 𝒟 ∧ (∀ S ∈ 𝒮, Adapted 𝒟 S) ∧ ∀ C ∈ 𝒟, ∀ f ∈ ℱ, ContinuousOn f C

/-- Cell decomposition in `ℝⁿ`. -/
def CD (n : ℕ) : Prop :=
  ∀ 𝒮 : Set (Set (Fin n → ℝ)), 𝒮.Finite → (∀ S ∈ 𝒮, SA U fun x => x ∈ S) →
    ∃ 𝒟, IsDecomp n 𝒟 ∧ ∀ S ∈ 𝒮, Adapted 𝒟 S

theorem Adapted.subset_of_mem {X : Type*} {𝒟 : Set (Set X)} {S C : Set X} (h : Adapted 𝒟 S)
    (hC : C ∈ 𝒟) {x : X} (hxC : x ∈ C) (hxS : x ∈ S) : C ⊆ S :=
  (h C hC).resolve_right fun hd => hd.notMem_of_mem_left hxC hxS

/-! ## Order lemmas for the points of a fibre -/

section Order

variable {X : Type*} {R : X → ℝ → Prop} (hfin : ∀ x, (Fb R x).Finite)
include hfin

theorem fr_strictMono {k : ℕ} {x : X} (hk : KEq (P := R) k x) {a b : ℕ} (hab : a < b)
    (hb : b < k) : fr R a x < fr R b x := by
  induction b with
  | zero => omega
  | succ b ih =>
    have h1 := fr_lt_succ hfin (hk.2 (b + 1) hb)
    rcases Nat.lt_succ_iff_lt_or_eq.1 hab with h | h
    · exact (ih h (by omega)).trans h1
    · subst h; exact h1

theorem fr_lt_iff {k : ℕ} {x : X} (hk : KEq (P := R) k x) {a b : ℕ} (ha : a < k) (hb : b < k) :
    fr R a x < fr R b x ↔ a < b := by
  constructor
  · intro h
    by_contra hba; push Not at hba
    rcases hba.lt_or_eq with hlt | rfl
    · exact lt_asymm h (fr_strictMono hfin hk hlt ha)
    · exact lt_irrefl _ h
  · intro h; exact fr_strictMono hfin hk h hb

theorem KEq.unique {k k' : ℕ} {x : X} (hk : KEq (P := R) k x) (hk' : KEq (P := R) k' x) :
    k = k' := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · obtain ⟨w, hw⟩ := hk'.2 k h; rw [hk.1] at hw; exact hw
  · obtain ⟨w, hw⟩ := hk.2 k' h; rw [hk'.1] at hw; exact hw

end Order

variable {X : Type*}

/-- The lower bound of the `i`-th band. -/
def loF (R : X → ℝ → Prop) (i : ℕ) : Option (X → ℝ) := if i = 0 then none else some (fr R (i - 1))

/-- The upper bound of the `i`-th band among `k` points. -/
def hiF (R : X → ℝ → Prop) (k i : ℕ) : Option (X → ℝ) := if i = k then none else some (fr R i)

/-- The fibre of the `i`-th band. -/
def Bnd (R : X → ℝ → Prop) (k i : ℕ) (x : X) : Set ℝ :=
  {y | (∀ l ∈ loF R i, l x < y) ∧ (∀ h ∈ hiF R k i, y < h x)}

/-- A point of the `i`-th band. -/
def midk (R : X → ℝ → Prop) (k i : ℕ) (x : X) : ℝ :=
  if k = 0 then 0 else if i = 0 then fr R 0 x - 1 else if i = k then fr R (k - 1) x + 1
  else (fr R (i - 1) x + fr R i x) / 2

theorem bnd_ordConnected (R : X → ℝ → Prop) (k i : ℕ) (x : X) : (Bnd R k i x).OrdConnected := by
  refine ⟨fun a ha b hb y hy => ⟨fun l hl => ?_, fun h hh => ?_⟩⟩
  · exact lt_of_lt_of_le (ha.1 l hl) hy.1
  · exact lt_of_le_of_lt hy.2 (hb.2 h hh)

section Order2

variable {R : X → ℝ → Prop} (hfin : ∀ x, (Fb R x).Finite)
include hfin

theorem midk_mem {k i : ℕ} {x : X} (hk : KEq (P := R) k x) (hi : i ≤ k) :
    midk R k i x ∈ Bnd R k i x := by
  unfold midk Bnd loF hiF
  by_cases hk0 : k = 0
  · subst hk0; have : i = 0 := by omega
    subst this; simp
  by_cases hi0 : i = 0
  · subst hi0
    simp only [hk0, ite_false, ite_true, Ne.symm hk0, Set.mem_ofPred_eq, Option.mem_def,
      reduceCtorEq, false_imp_iff, implies_true, true_and, Option.some.injEq, forall_eq']
    linarith
  by_cases hik : i = k
  · subst hik
    simp only [hk0, hi0, ite_false, ite_true, Set.mem_ofPred_eq, Option.mem_def, reduceCtorEq,
      false_imp_iff, implies_true, and_true, Option.some.injEq, forall_eq']
    linarith
  · have := fr_strictMono hfin hk (show i - 1 < i by omega) (by omega)
    simp only [hk0, hi0, hik, ite_false, Set.mem_ofPred_eq, Option.mem_def, Option.some.injEq,
      forall_eq']
    constructor <;> linarith

/-- Each point of a fibre lies in a band or is a frontier point. -/
theorem locate {k : ℕ} {x : X} (hk : KEq (P := R) k x) (y : ℝ) :
    (∃ i < k, y = fr R i x) ∨ ∃ i ≤ k, y ∈ Bnd R k i x := by
  classical
  have hex : ∃ i, i = k ∨ (i < k ∧ y ≤ fr R i x) := ⟨k, Or.inl rfl⟩
  set i₀ := Nat.find hex
  have hspec := Nat.find_spec hex
  have hmin : ∀ i < i₀, i < k ∧ fr R i x < y := fun i hi => by
    have := Nat.find_min hex hi
    push Not at this
    have hik : i < k := by
      rcases hspec with h | h
      · have : i ≠ k := this.1; omega
      · omega
    exact ⟨hik, this.2 hik⟩
  have hi₀ : i₀ ≤ k := by rcases hspec with h | h <;> omega
  by_cases hg : i₀ < k ∧ y = fr R i₀ x
  · exact Or.inl ⟨i₀, hg.1, hg.2⟩
  refine Or.inr ⟨i₀, hi₀, fun l hl => ?_, fun h hh => ?_⟩
  · unfold loF at hl
    split_ifs at hl with h0
    · simp at hl
    · rw [Option.mem_def, Option.some.injEq] at hl
      subst hl
      exact (hmin (i₀ - 1) (by omega)).2
  · unfold hiF at hh
    split_ifs at hh with h0
    · simp at hh
    · rw [Option.mem_def, Option.some.injEq] at hh
      subst hh
      rcases hspec with h | h
      · exact absurd h h0
      · exact lt_of_le_of_ne h.2 fun he => hg ⟨h.1, he⟩

/-- Bands contain no frontier points. -/
theorem bnd_notMem {k i : ℕ} {x : X} (hk : KEq (P := R) k x) (hi : i ≤ k) {w : ℝ}
    (hw : w ∈ Bnd R k i x) : w ∉ Fb R x := by
  intro hwF
  have hAb : w ∈ Ab R i x := by
    cases i with
    | zero => exact hwF
    | succ i =>
      refine ⟨hwF, ?_⟩
      have := hw.1 (fr R i) (by simp [loF])
      simpa using this
  by_cases hik : i = k
  · subst hik; rw [hk.1] at hAb; exact hAb
  · have h1 := fr_le hfin hAb
    have h2 := hw.2 (fr R i) (by simp [hiF, hik])
    linarith

theorem frontier_points {k : ℕ} {x : X} (hk : KEq (P := R) k x) {w : ℝ} (hw : w ∈ Fb R x) :
    ∃ i < k, w = fr R i x := by
  rcases locate hfin hk w with h | ⟨i, hi, hb⟩
  · exact h
  · exact absurd hw (bnd_notMem hfin hk hi hb)

theorem graph_notMem_bnd {k i i' : ℕ} {x : X} (hk : KEq (P := R) k x) (hi : i < k)
    (hi' : i' ≤ k) : fr R i x ∉ Bnd R k i' x := by
  intro hb
  have h1 : i' ≤ i := by
    by_cases h0 : i' = 0
    · omega
    · have := hb.1 (fr R (i' - 1)) (by simp [loF, h0])
      have := (fr_lt_iff hfin hk (by omega) hi).1 this
      omega
  have h2 : i < i' := by
    by_cases h0 : i' = k
    · omega
    · have := hb.2 (fr R i') (by simp [hiF, h0])
      exact (fr_lt_iff hfin hk hi (by omega)).1 this
  omega

theorem bnd_unique {k i i' : ℕ} {x : X} (hk : KEq (P := R) k x) (hi : i ≤ k) (hi' : i' ≤ k)
    {y : ℝ} (hy : y ∈ Bnd R k i x) (hy' : y ∈ Bnd R k i' x) : i = i' := by
  by_contra hne
  wlog hlt : i < i' generalizing i i'
  · exact this hi' hi hy' hy (Ne.symm hne) (by omega)
  have h1 := hy.2 (fr R i) (by simp [hiF, show i ≠ k by omega])
  have h2 := hy'.1 (fr R (i' - 1)) (by simp [loF, show i' ≠ 0 by omega])
  have h3 : fr R i x ≤ fr R (i' - 1) x := by
    rcases (show i ≤ i' - 1 by omega).lt_or_eq with h | h
    · exact (fr_strictMono hfin hk h (by omega)).le
    · rw [h]
  linarith

end Order2

/-! ## The step -/

theorem sa_snoc_mem {n : ℕ} {S : Set (Fin (n + 1) → ℝ)} (hS : SA U fun z => z ∈ S) :
    SA U fun p : (Fin n → ℝ) × ℝ => (Fin.snoc p.1 p.2 : Fin (n + 1) → ℝ) ∈ S :=
  hS.comp (sa_snoc (by sadef) (by sadef))

/-- **The inductive step for sets.** -/
theorem cd_succ {n : ℕ} (hPC : PC n) : CD (n + 1) := by
  intro 𝒮 h𝒮f h𝒮sa
  obtain ⟨m, Sf, -, rfl⟩ := h𝒮f.fin_param
  -- the fibres
  set P : Fin m → (Fin n → ℝ) → ℝ → Prop := fun j x y => (Fin.snoc x y : Fin (n + 1) → ℝ) ∈ Sf j
  have hP : ∀ j, SA U fun p : (Fin n → ℝ) × ℝ => P j p.1 p.2 := fun j =>
    sa_snoc_mem (h𝒮sa _ (mem_range_self j))
  have hPF : ∀ j, SA U fun p : (Fin n → ℝ) × ℝ => FrF (P := P j) p.1 p.2 := fun j => sa_FrFN (hP j)
  set R : (Fin n → ℝ) → ℝ → Prop := fun x y => ∃ j, FrF (P := P j) x y
  have hR : SA U fun p : (Fin n → ℝ) × ℝ => R p.1 p.2 := by simp only [R]; sadef
  have hRset : ∀ x, {y | R x y} = ⋃ j, Fb (P j) x := fun x => by
    ext y; simp [R, FrF_iff]
  have hRfin : ∀ x, {y | R x y}.Finite := fun x => by
    rw [hRset]; exact finite_iUnion fun j => Fb_finiteN (hP j) x
  have hfin : ∀ x, (Fb R x).Finite := Fb_finiteN hR
  have hsub : ∀ j x, Fb (P j) x ⊆ Fb R x := fun j x y hy =>
    subset_frontier_of_finite (hRfin x) (show y ∈ {y | R x y} by rw [hRset]; exact mem_iUnion.2 ⟨j, hy⟩)
  -- the uniform bound
  obtain ⟨N, hN⟩ := uniform_finite (P := fun x z => FrF (P := R) x z) (sa_FrFN hR)
  have hcard : ∀ x, (Fb R x).ncard ≤ N := fun x => by
    have he : {t | FrF (P := R) x t} = Fb R x := Set.ext fun _ => FrF_iff
    have := hN x (by rw [he]; exact hfin x)
    rwa [he] at this
  have hfr : ∀ i, SA U (fr R i) := sa_frN hR
  -- the sets on `ℝⁿ`
  set Kset : ℕ → Set (Fin n → ℝ) := fun c => {x | KEq (P := R) c x}
  set Tset : Fin m → ℕ → Set (Fin n → ℝ) := fun j i => {x | P j x (fr R i x)}
  set Wset : Fin m → ℕ → ℕ → Set (Fin n → ℝ) := fun j k i => {x | P j x (midk R k i x)}
  have hAb : ∀ j, SA U fun p : (Fin n → ℝ) × ℝ => p.2 ∈ Ab R j p.1 := fun j => by
    have hF := sa_FrFN hR
    cases j with
    | zero => simp only [Ab]; simp only [← FrF_iff]; sadef
    | succ j =>
      have := hfr j
      simp only [Ab, mem_inter_iff, mem_Ioi, ← FrF_iff]; sadef
  have hK : ∀ c, SA U fun x : Fin n → ℝ => x ∈ Kset c := fun c => by
    have h1 := hAb c
    have h2 : ∀ j, SA U fun p : (Fin n → ℝ) × ℝ => p.2 ∈ Ab R j p.1 := hAb
    simp only [Kset, mem_ofPred_eq, KEq, eq_empty_iff_forall_notMem, Set.Nonempty]
    have : SA U fun x : Fin n → ℝ => ∀ j : Fin c, ∃ y, y ∈ Ab R j x := by sadef
    refine (SA.and (show SA U fun x : Fin n → ℝ => ∀ y, y ∉ Ab R c x by sadef) this).congr'
      fun x => ?_
    exact and_congr Iff.rfl ⟨fun h j hj => h ⟨j, hj⟩, fun h j => h j j.2⟩
  have hT : ∀ j i, SA U fun x : Fin n → ℝ => x ∈ Tset j i := fun j i => by
    have h1 := hP j; have h2 := hfr i
    simp only [Tset, mem_ofPred_eq]
    exact h1.comp (SA.prod_mk SA.self h2)
  have hmidk : ∀ k i, SA U (midk R k i) := fun k i => by
    have h0 := hfr 0; have h1 := hfr (k - 1); have h2 := hfr (i - 1); have h3 := hfr i
    unfold midk
    by_cases hk : k = 0
    · simp only [hk, ite_true]; exact SA.const_univ
    by_cases hi0 : i = 0
    · simp only [hk, hi0, ite_false, ite_true]; sadef
    by_cases hik : i = k
    · simp only [hk, hi0, hik, ite_false, ite_true]; sadef
    · simp only [hk, hi0, hik, ite_false]; sadef
  have hW : ∀ j k i, SA U fun x : Fin n → ℝ => x ∈ Wset j k i := fun j k i => by
    simp only [Wset, mem_ofPred_eq]
    exact (hP j).comp (SA.prod_mk SA.self (hmidk k i))
  -- the decomposition of the base
  set 𝒮₀ : Set (Set (Fin n → ℝ)) :=
    range (fun c : Fin (N + 1) => Kset c) ∪ range (fun p : Fin m × Fin (N + 1) => Tset p.1 p.2) ∪
      range (fun p : Fin m × Fin (N + 1) × Fin (N + 1) => Wset p.1 p.2.1 p.2.2)
  set ℱ₀ : Set ((Fin n → ℝ) → ℝ) := range (fun i : Fin (N + 1) => fr R i)
  obtain ⟨𝒟₀, h𝒟₀, had₀, hcont₀⟩ := hPC 𝒮₀ ℱ₀
    (((finite_range _).union (finite_range _)).union (finite_range _)) (finite_range _)
    (by
      rintro S ((⟨c, rfl⟩ | ⟨p, rfl⟩) | ⟨p, rfl⟩)
      · exact hK c
      · exact hT p.1 p.2
      · exact hW p.1 p.2.1 p.2.2)
    (by rintro f ⟨i, rfl⟩; exact hfr i)
  have hadK : ∀ c ≤ N, Adapted 𝒟₀ (Kset c) := fun c hc =>
    had₀ _ (Or.inl (Or.inl ⟨⟨c, by omega⟩, rfl⟩))
  have hadT : ∀ j, ∀ i ≤ N, Adapted 𝒟₀ (Tset j i) := fun j i hi =>
    had₀ _ (Or.inl (Or.inr ⟨(j, ⟨i, by omega⟩), rfl⟩))
  have hadW : ∀ j, ∀ k ≤ N, ∀ i ≤ N, Adapted 𝒟₀ (Wset j k i) := fun j k hk i hi =>
    had₀ _ (Or.inr ⟨(j, ⟨k, by omega⟩, ⟨i, by omega⟩), rfl⟩)
  have hcont : ∀ C ∈ 𝒟₀, ∀ i ≤ N, ContinuousOn (fr R i) C := fun C hC i hi =>
    hcont₀ C hC _ ⟨⟨i, by omega⟩, rfl⟩
  -- the count over each base cell
  have hKx : ∀ x, ∃ k ≤ N, KEq (P := R) k x := fun x => by
    obtain ⟨k, hk1, hk2⟩ := exists_KEq hfin x
    exact ⟨k, hk1.trans (hcard x), hk2⟩
  -- the lifted decomposition
  set 𝒟 : Set (Set (Fin (n + 1) → ℝ)) := {E | ∃ C ∈ 𝒟₀, ∃ k ≤ N, C ⊆ Kset k ∧
    ((∃ i < k, E = graphSet C (fr R i)) ∨ (∃ i ≤ k, E = bandSet C (loF R i) (hiF R k i)))}
  refine ⟨𝒟, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · -- finiteness
    refine (Set.Finite.biUnion h𝒟₀.finite fun C _ =>
      Set.Finite.biUnion (finite_lt_nat (N + 1)) fun k _ =>
        Set.Finite.biUnion (finite_lt_nat (N + 1)) fun i _ =>
          (finite_singleton (graphSet C (fr R i))).insert
            (bandSet C (loF R i) (hiF R k i))).subset ?_
    rintro E ⟨C, hC, k, hk, -, (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)⟩
    · exact mem_biUnion hC (mem_biUnion (show k < N + 1 by omega)
        (mem_biUnion (show i < N + 1 by omega) (Or.inr rfl)))
    · exact mem_biUnion hC (mem_biUnion (show k < N + 1 by omega)
        (mem_biUnion (show i < N + 1 by omega) (Or.inl rfl)))
  · -- cells
    rintro E ⟨C, hC, k, hk, hCK, (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)⟩
    · obtain ⟨d, hd⟩ := h𝒟₀.cell C hC
      exact ⟨d, IsCell.graph _ hd (hfr i) (hcont C hC i (by omega))⟩
    · obtain ⟨d, hd⟩ := h𝒟₀.cell C hC
      refine ⟨d + 1, IsCell.band _ _ hd ?_ ?_ ?_⟩
      · intro l hl
        unfold loF at hl
        split_ifs at hl with h0
        · simp at hl
        · rw [Option.mem_def, Option.some.injEq] at hl; subst hl
          exact ⟨hfr _, hcont C hC _ (by omega)⟩
      · intro h hh
        unfold hiF at hh
        split_ifs at hh with h0
        · simp at hh
        · rw [Option.mem_def, Option.some.injEq] at hh; subst hh
          exact ⟨hfr _, hcont C hC _ (by omega)⟩
      · intro l hl h hh x hx
        by_cases h0 : i = 0
        · simp [loF, h0] at hl
        by_cases h1 : i = k
        · simp [hiF, h1] at hh
        simp only [loF, hiF, h0, h1, ite_false, Option.mem_def, Option.some.injEq] at hl hh
        subst hl hh
        exact fr_strictMono hfin (hCK hx) (by omega) (by omega)
  · -- disjointness
    rintro E ⟨C, hC, k, hk, hCK, hE⟩ E' ⟨C', hC', k', hk', hCK', hE'⟩ ⟨z, hz, hz'⟩
    have hx : Fin.init z ∈ C := by
      rcases hE with ⟨i, -, rfl⟩ | ⟨i, -, rfl⟩
      · exact hz.1
      · exact hz.1
    have hx' : Fin.init z ∈ C' := by
      rcases hE' with ⟨i, -, rfl⟩ | ⟨i, -, rfl⟩
      · exact hz'.1
      · exact hz'.1
    have hCC := h𝒟₀.disj C hC C' hC' ⟨_, hx, hx'⟩
    subst hCC
    have hkk := KEq.unique hfin (hCK hx) (hCK' hx)
    subst hkk
    have hkx := hCK hx
    rcases hE with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ <;> rcases hE' with ⟨i', hi', rfl⟩ | ⟨i', hi', rfl⟩
    · have := hz.2.symm.trans hz'.2
      rcases lt_trichotomy i i' with h | h | h
      · exact absurd this (fr_strictMono hfin hkx h hi').ne
      · rw [h]
      · exact absurd this.symm (fr_strictMono hfin hkx h hi).ne
    · exact absurd (hz.2 ▸ hz'.2) (graph_notMem_bnd hfin hkx hi hi')
    · exact absurd (hz'.2 ▸ hz.2) (graph_notMem_bnd hfin hkx hi' hi)
    · rw [bnd_unique hfin hkx hi hi' hz.2 hz'.2]
  · -- covering
    intro z
    obtain ⟨C, hC, hxC⟩ := h𝒟₀.cover (Fin.init z)
    obtain ⟨k, hk, hkx⟩ := hKx (Fin.init z)
    have hCK : C ⊆ Kset k := (hadK k hk).subset_of_mem hC hxC hkx
    rcases locate hfin hkx (z (Fin.last n)) with ⟨i, hi, he⟩ | ⟨i, hi, hb⟩
    · exact ⟨_, ⟨C, hC, k, hk, hCK, Or.inl ⟨i, hi, rfl⟩⟩, hxC, he⟩
    · exact ⟨_, ⟨C, hC, k, hk, hCK, Or.inr ⟨i, hi, rfl⟩⟩, hxC, hb⟩
  · -- adaptedness
    rintro S ⟨j, rfl⟩ E ⟨C, hC, k, hk, hCK, (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)⟩
    · rcases hadT j i (by omega) C hC with h | h
      · left; rintro z ⟨hz, he⟩
        have := h hz
        simp only [Tset, mem_ofPred_eq, P] at this
        rw [← he, Fin.snoc_init_self] at this; exact this
      · right
        refine Set.disjoint_left.2 fun z ⟨hz, he⟩ hzS => h.notMem_of_mem_left hz ?_
        show P j (Fin.init z) (fr R i (Fin.init z))
        simp only [P]; rw [← he, Fin.snoc_init_self]; exact hzS
    · -- membership is constant on the fibre of the band
      have hconst : ∀ z ∈ bandSet C (loF R i) (hiF R k i),
          (z ∈ Sf j ↔ Fin.init z ∈ Wset j k i) := fun z hz => by
        have hkx := hCK hz.1
        have hJ : IsPreconnected (Bnd R k i (Fin.init z)) :=
          (bnd_ordConnected R k i _).isPreconnected
        have hF : ∀ w ∈ Bnd R k i (Fin.init z), w ∉ frontier {y | P j (Fin.init z) y} :=
          fun w hw hwF => bnd_notMem hfin hkx hi hw (hsub j _ hwF)
        have := mem_iff_of_preconnected hJ hF hz.2 (midk_mem hfin hkx hi)
        simp only [mem_ofPred_eq, P, Fin.snoc_init_self] at this
        exact this
      rcases hadW j k hk i (by omega) C hC with h | h
      · left; intro z hz; exact (hconst z hz).2 (h hz.1)
      · right
        exact Set.disjoint_left.2 fun z hz hzS =>
          h.notMem_of_mem_left hz.1 ((hconst z hz).1 hzS)

end SemialgMoments.Families.OMin
