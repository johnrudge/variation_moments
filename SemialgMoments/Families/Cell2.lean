module

public import SemialgMoments.Families.Uniform

/-!
# Cylindrical decomposition of semialgebraic subsets of `ℝ²`

For a semialgebraic `S = {(x, y) | P x y} ⊆ ℝ²`:

* `fr P j x`: the `j`-th frontier point of the fibre `S_x`, in increasing order. It is defined by
  iterated minima and is semialgebraic in `x` (`sa_fr`).
* `discont_finite`: a semialgebraic function `ℝ → ℝ` is continuous off a finite set.
* **`cell2`**: there is a finite set `E ⊆ ℝ` such that over every open interval `I` avoiding `E`,
  the number `k` of frontier points of `S_x` is constant. The functions `fr P j`, `j < k`, are
  continuous and strictly increasing in `j`. Membership in `S` is constant on each graph
  `y = fr P j x`, each band `fr P j x < y < fr P (j+1) x`, the band below `fr P 0`, the band above
  `fr P (k-1)`, and on `I × ℝ` when `k = 0`. So `S ∩ (I × ℝ)` is a finite union of graphs and
  bands of continuous semialgebraic functions.
-/

@[expose] public section
noncomputable section

open Set Topology

namespace SemialgMoments.Families.OMin

open OAI.NumberTheory.Transcendence.Geo

local notation "U" => (Set.univ : Set ℝ)

/-! ## Discontinuities -/

/-- Continuity at a point, as a first-order formula. -/
def CA (f : ℝ → ℝ) (x : ℝ) : Prop := ∀ ε > 0, ∃ δ > 0, ∀ y, |y - x| < δ → |f y - f x| < ε

theorem continuousAt_iff_CA {f : ℝ → ℝ} {x : ℝ} : ContinuousAt f x ↔ CA f x := by
  rw [Metric.continuousAt_iff]; simp [CA, Real.dist_eq]

/-- **A semialgebraic function is continuous off a finite set.** -/
theorem discont_finite {f : ℝ → ℝ} (hf : SA U f) : {x | ¬ ContinuousAt f x}.Finite := by
  have hsa : SA U fun x : ℝ => x ∈ {x | ¬ ContinuousAt f x} := by
    simp only [mem_ofPred_eq, continuousAt_iff_CA, CA]; sadef
  refine finite_of_interior_empty hsa ?_
  by_contra hne
  obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.2 hne
  obtain ⟨c, d, hxcd, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.1 (mem_interior_iff_mem_nhds.1 hx)
  have hfin := nondiff_finite hf c d
  exact Ioo_infinite (hxcd.1.trans hxcd.2) (hfin.subset fun y hy =>
    ⟨hy, fun hd => hsub hy hd.continuousAt⟩)

/-! ## Frontier points of the fibres -/

variable {X : Type*} (P : X → ℝ → Prop)

/-- The frontier of the fibre. -/
def Fb (x : X) : Set ℝ := frontier {y | P x y}

/-- The frontier points of the fibre in increasing order. -/
def fr : ℕ → X → ℝ
  | 0, x => sInf (Fb P x)
  | j + 1, x => sInf (Fb P x ∩ Ioi (fr j x))

/-- The frontier points above the previous one. -/
def Ab : ℕ → X → Set ℝ
  | 0, x => Fb P x
  | j + 1, x => Fb P x ∩ Ioi (fr P j x)

theorem fr_eq (j : ℕ) (x : X) : fr P j x = sInf (Ab P j x) := by cases j <;> rfl

variable {P}

theorem Fb_finite {P : ℝ → ℝ → Prop} (hP : SA U fun p : ℝ × ℝ => P p.1 p.2) (x : ℝ) : (Fb P x).Finite :=
  frontier_finite (hP.comp (SA.prod_mk SA.const_univ SA.self) : _)

theorem Ab_subset (j : ℕ) (x : X) : Ab P j x ⊆ Fb P x := by
  cases j
  · exact subset_rfl
  · exact inter_subset_left

theorem Ab_finite (hfin : ∀ x, (Fb P x).Finite) (j : ℕ) (x : X) : (Ab P j x).Finite :=
  (hfin x).subset (Ab_subset j x)

theorem fr_mem (hfin : ∀ x, (Fb P x).Finite) {j : ℕ} {x : X} (h : (Ab P j x).Nonempty) :
    fr P j x ∈ Ab P j x := by
  rw [fr_eq]; exact h.csInf_mem (Ab_finite hfin j x)

theorem fr_le (hfin : ∀ x, (Fb P x).Finite) {j : ℕ} {x : X} {w : ℝ} (hw : w ∈ Ab P j x) :
    fr P j x ≤ w := by
  rw [fr_eq]; exact csInf_le (Ab_finite hfin j x).bddBelow hw

theorem fr_lt_succ (hfin : ∀ x, (Fb P x).Finite) {j : ℕ} {x : X}
    (h : (Ab P (j + 1) x).Nonempty) : fr P j x < fr P (j + 1) x :=
  (fr_mem hfin h).2

theorem Ab_succ_subset (hfin : ∀ x, (Fb P x).Finite) {j : ℕ} {x : X}
    (h : (Ab P j x).Nonempty) : Ab P (j + 1) x ⊆ Ab P j x := by
  cases j with
  | zero => exact inter_subset_left
  | succ j =>
    intro w hw
    exact ⟨hw.1, lt_trans (fr_mem hfin h).2 hw.2⟩

theorem fr_notMem_succ {j : ℕ} {x : X} : fr P j x ∉ Ab P (j + 1) x := fun h => lt_irrefl _ h.2

/-- The frontier formula. -/
def FrF (x : X) (z : ℝ) : Prop :=
  ∀ ε > 0, (∃ y, P x y ∧ |y - z| < ε) ∧ (∃ y, ¬ P x y ∧ |y - z| < ε)

theorem FrF_iff {x : X} {z : ℝ} : FrF (P := P) x z ↔ z ∈ Fb P x := by
  rw [Fb, mem_frontier_iff_real]; simp [FrF]

theorem sa_FrF {P : ℝ → ℝ → Prop} (hP : SA U fun p : ℝ × ℝ => P p.1 p.2) :
    SA U fun p : ℝ × ℝ => FrF (P := P) p.1 p.2 := by simp only [FrF]; sadef

/-- The graph of `sInf` on finite sets. -/
theorem eq_sInf_iff {S : Set ℝ} (hS : S.Finite) {y : ℝ} :
    sInf S = y ↔ (S = ∅ ∧ y = 0) ∨ (y ∈ S ∧ ∀ w ∈ S, y ≤ w) := by
  constructor
  · rintro rfl
    rcases S.eq_empty_or_nonempty with he | hne
    · exact Or.inl ⟨he, by rw [he, Real.sInf_empty]⟩
    · exact Or.inr ⟨hne.csInf_mem hS, fun w hw => csInf_le hS.bddBelow hw⟩
  · rintro (⟨rfl, rfl⟩ | ⟨hy, hmin⟩)
    · exact Real.sInf_empty
    · exact le_antisymm (csInf_le hS.bddBelow hy) (le_csInf ⟨y, hy⟩ hmin)

theorem sa_fr {P : ℝ → ℝ → Prop} (hP : SA U fun p : ℝ × ℝ => P p.1 p.2) (j : ℕ) : SA U (fr P j) := by
  have hF := sa_FrF hP
  induction j with
  | zero =>
    refine SA.of_iff (fun x y => (¬ ∃ z, FrF (P := P) x z) ∧ y = 0 ∨
      (FrF (P := P) x y ∧ ∀ w, FrF (P := P) x w → y ≤ w)) (by sadef) fun x y => ?_
    show sInf (Fb P x) = y ↔ _
    rw [eq_sInf_iff (Fb_finite hP x)]
    simp only [FrF_iff, eq_empty_iff_forall_notMem, not_exists]
  | succ j ih =>
    refine SA.of_iff (fun x y => (¬ ∃ z, FrF (P := P) x z ∧ fr P j x < z) ∧ y = 0 ∨
      (FrF (P := P) x y ∧ fr P j x < y ∧ ∀ w, FrF (P := P) x w → fr P j x < w → y ≤ w))
      (by sadef) fun x y => ?_
    show sInf (Fb P x ∩ Ioi (fr P j x)) = y ↔ _
    rw [eq_sInf_iff ((Fb_finite hP x).subset inter_subset_left)]
    simp only [FrF_iff, eq_empty_iff_forall_notMem, not_exists, mem_inter_iff, mem_Ioi,
      not_and, and_imp, and_assoc]

/-! ## The number of frontier points -/

/-- `x` has exactly `c` frontier points in its fibre. -/
def KEq (c : ℕ) (x : X) : Prop := Ab P c x = ∅ ∧ ∀ j < c, (Ab P j x).Nonempty

theorem ncard_Ab_le (hfin : ∀ x, (Fb P x).Finite) (x : X) :
    ∀ j, (∀ i ≤ j, (Ab P i x).Nonempty) → (Ab P j x).ncard + j ≤ (Fb P x).ncard := by
  intro j
  induction j with
  | zero => intro _; simp [Ab]
  | succ j ih =>
    intro h
    have h1 := ih fun i hi => h i (hi.trans (Nat.le_succ j))
    have hsub : Ab P (j + 1) x ⊆ Ab P j x \ {fr P j x} := fun w hw =>
      ⟨Ab_succ_subset hfin (h j (Nat.le_succ j)) hw, fun he => fr_notMem_succ (he ▸ hw)⟩
    have h2 := ncard_le_ncard hsub ((Ab_finite hfin j x).sdiff)
    rw [ncard_sdiff (singleton_subset_iff.2 (fr_mem hfin (h j (Nat.le_succ j)))), ncard_singleton] at h2
    have h3 : 1 ≤ (Ab P j x).ncard :=
      Nat.one_le_iff_ne_zero.2 ((ncard_pos (Ab_finite hfin j x)).2 (h j (Nat.le_succ j))).ne'
    omega

theorem exists_KEq (hfin : ∀ x, (Fb P x).Finite) (x : X) :
    ∃ c ≤ (Fb P x).ncard, KEq (P := P) c x := by
  classical
  have hex : ∃ c, Ab P c x = ∅ := by
    by_contra hall
    push Not at hall
    have := ncard_Ab_le hfin x ((Fb P x).ncard + 1) fun i _ => hall i
    omega
  set c := Nat.find hex
  refine ⟨c, ?_, Nat.find_spec hex, fun j hj => nonempty_iff_ne_empty.2 (Nat.find_min hex hj)⟩
  by_contra hlt
  push Not at hlt
  have h1 := ncard_Ab_le hfin x (Fb P x).ncard fun i hi =>
    nonempty_iff_ne_empty.2 (Nat.find_min hex (by omega))
  have h2 := (ncard_pos (Ab_finite hfin (Fb P x).ncard x)).2
    (nonempty_iff_ne_empty.2 (Nat.find_min hex (by omega)))
  omega

/-! ## The decomposition -/

/-- A semialgebraic subset of `ℝ` without frontier points in a preconnected set is constant on it. -/
theorem mem_iff_of_preconnected {S J : Set ℝ} (hJ : IsPreconnected J)
    (hF : ∀ z ∈ J, z ∉ frontier S) {x x' : ℝ} (hx : x ∈ J) (hx' : x' ∈ J) : x ∈ S ↔ x' ∈ S := by
  constructor
  · intro h; exact subset_of_preconnected hJ hF hx h hx'
  · intro h; exact subset_of_preconnected hJ hF hx' h hx

/-- **Cylindrical decomposition of `ℝ²`.** -/
theorem cell2 {P : ℝ → ℝ → Prop} (hP : SA U fun p : ℝ × ℝ => P p.1 p.2) :
    ∃ E : Set ℝ, E.Finite ∧ ∀ a b : ℝ, (∀ x ∈ Ioo a b, x ∉ E) → ∃ k : ℕ,
      (∀ j < k, ContinuousOn (fr P j) (Ioo a b)) ∧
      (∀ x ∈ Ioo a b, ∀ j, j + 1 < k → fr P j x < fr P (j + 1) x) ∧
      (∀ j < k, ∀ x ∈ Ioo a b, ∀ x' ∈ Ioo a b, P x (fr P j x) ↔ P x' (fr P j x')) ∧
      (∀ j, j + 1 < k → ∀ x ∈ Ioo a b, ∀ x' ∈ Ioo a b, ∀ y y', fr P j x < y → y < fr P (j + 1) x →
        fr P j x' < y' → y' < fr P (j + 1) x' → (P x y ↔ P x' y')) ∧
      (0 < k → ∀ x ∈ Ioo a b, ∀ x' ∈ Ioo a b, ∀ y y', y < fr P 0 x → y' < fr P 0 x' →
        (P x y ↔ P x' y')) ∧
      (0 < k → ∀ x ∈ Ioo a b, ∀ x' ∈ Ioo a b, ∀ y y', fr P (k - 1) x < y →
        fr P (k - 1) x' < y' → (P x y ↔ P x' y')) ∧
      (k = 0 → ∀ x ∈ Ioo a b, ∀ x' ∈ Ioo a b, ∀ y y', P x y ↔ P x' y') := by
  -- the uniform bound
  have hF := sa_FrF hP
  have hfin := Fb_finite hP
  obtain ⟨N, hN⟩ := uniform_finite (n := 1) (P := fun x z => FrF (P := P) (x 0) z) (by sadef)
  have hcard : ∀ x, (Fb P x).ncard ≤ N := fun x => by
    have := hN (fun _ => x) (by simpa [FrF_iff] using Fb_finite hP x)
    simpa [FrF_iff] using this
  have hfr := sa_fr hP
  -- the finitely many semialgebraic sets whose frontiers make up `E`
  let Kset : ℕ → Set ℝ := fun c => {x | KEq (P := P) c x}
  let Tset : ℕ → Set ℝ := fun j => {x | P x (fr P j x)}
  let Mset : ℕ → Set ℝ := fun j => {x | P x ((fr P j x + fr P (j + 1) x) / 2)}
  let Aset : ℕ → Set ℝ := fun j => {x | P x (fr P j x + 1)}
  let Bset : Set ℝ := {x | P x (fr P 0 x - 1)}
  let Zset : Set ℝ := {x | P x 0}
  have hAb : ∀ j, SA U fun p : ℝ × ℝ => p.2 ∈ Ab P j p.1 := fun j => by
    cases j with
    | zero => simp only [Ab]; simp only [← FrF_iff]; sadef
    | succ j =>
      have := hfr j
      simp only [Ab, mem_inter_iff, mem_Ioi, ← FrF_iff]; sadef
  have hK : ∀ c, SA U fun x : ℝ => x ∈ Kset c := fun c => by
    have h1 := hAb c
    have h2 : ∀ j, SA U fun p : ℝ × ℝ => p.2 ∈ Ab P j p.1 := hAb
    simp only [Kset, mem_ofPred_eq, KEq, eq_empty_iff_forall_notMem, Set.Nonempty]
    have : SA U fun x : ℝ => ∀ j : Fin c, ∃ y, y ∈ Ab P j x := by sadef
    refine (SA.and (show SA U fun x : ℝ => ∀ y, y ∉ Ab P c x by sadef) this).congr' fun x => ?_
    exact and_congr Iff.rfl ⟨fun h j hj => h ⟨j, hj⟩, fun h j => h j j.2⟩
  have hT : ∀ j, SA U fun x : ℝ => x ∈ Tset j := fun j => by
    have := hfr j; simp only [Tset, mem_ofPred_eq]; sadef
  have hM : ∀ j, SA U fun x : ℝ => x ∈ Mset j := fun j => by
    have := hfr j; have := hfr (j + 1); simp only [Mset, mem_ofPred_eq]; sadef
  have hA : ∀ j, SA U fun x : ℝ => x ∈ Aset j := fun j => by
    have := hfr j; simp only [Aset, mem_ofPred_eq]; sadef
  have hB : SA U fun x : ℝ => x ∈ Bset := by
    have := hfr 0; simp only [Bset, mem_ofPred_eq]; sadef
  have hZ : SA U fun x : ℝ => x ∈ Zset := by simp only [Zset, mem_ofPred_eq]; sadef
  set E : Set ℝ := (⋃ j ∈ Finset.range (N + 2), ({x | ¬ ContinuousAt (fr P j) x} ∪
    frontier (Kset j) ∪ frontier (Tset j) ∪ frontier (Mset j) ∪ frontier (Aset j))) ∪
    frontier Bset ∪ frontier Zset with hE
  have hEf : E.Finite := by
    refine ((Set.Finite.biUnion (Finset.range (N + 2)).finite_toSet fun j _ => ?_).union
      (frontier_finite hB)).union (frontier_finite hZ)
    exact ((((discont_finite (hfr j)).union (frontier_finite (hK j))).union
      (frontier_finite (hT j))).union (frontier_finite (hM j))).union (frontier_finite (hA j))
  refine ⟨E, hEf, fun a b hab => ?_⟩
  -- notation for "no frontier point of `E`-type in `I`"
  have hnoF : ∀ {S : Set ℝ}, (∀ x, x ∈ frontier S → x ∈ E) → ∀ x ∈ Ioo a b, x ∉ frontier S :=
    fun hS x hx hxF => hab x hx (hS x hxF)
  have hmemE : ∀ j < N + 2, ∀ x, (x ∈ {x | ¬ ContinuousAt (fr P j) x} ∨ x ∈ frontier (Kset j) ∨
      x ∈ frontier (Tset j) ∨ x ∈ frontier (Mset j) ∨ x ∈ frontier (Aset j)) → x ∈ E :=
    fun j hj x hx => by
      refine Or.inl (Or.inl (mem_biUnion (Finset.mem_coe.2 (Finset.mem_range.2 hj)) ?_))
      rcases hx with h | h | h | h | h
      · exact Or.inl (Or.inl (Or.inl (Or.inl h)))
      · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
      · exact Or.inl (Or.inl (Or.inr h))
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
  -- trivial case: the interval is empty
  by_cases hab' : ¬ a < b
  · refine ⟨0, by simp, by simp, by simp, by simp, by simp, by simp, fun _ x hx => ?_⟩
    exact absurd (hx.1.trans hx.2) hab'
  push Not at hab'
  set x₀ := (a + b) / 2
  have hx₀ : x₀ ∈ Ioo a b := ⟨by simp only [x₀]; linarith, by simp only [x₀]; linarith⟩
  obtain ⟨k, hkN, hk⟩ := exists_KEq hfin x₀
  have hkN' : k ≤ N := hkN.trans (hcard x₀)
  have hKI : ∀ x ∈ Ioo a b, KEq (P := P) k x := fun x hx =>
    (mem_iff_of_preconnected (S := Kset k) isPreconnected_Ioo
      (hnoF fun z hz => hmemE k (by omega) z (Or.inr (Or.inl hz))) hx₀ hx).1 hk
  have hconst : ∀ {S : Set ℝ}, (∀ x, x ∈ frontier S → x ∈ E) → ∀ x ∈ Ioo a b, ∀ x' ∈ Ioo a b,
      (x ∈ S ↔ x' ∈ S) := fun hS x hx x' hx' =>
    mem_iff_of_preconnected isPreconnected_Ioo (hnoF hS) hx hx'
  -- membership of a whole band of the fibre
  have hband : ∀ x (J : Set ℝ), IsPreconnected J → (∀ z ∈ J, z ∉ Fb P x) →
      ∀ y ∈ J, ∀ y' ∈ J, (P x y ↔ P x y') := fun x J hJ hJF y hy y' hy' =>
    mem_iff_of_preconnected (S := {y | P x y}) hJ hJF hy hy'
  refine ⟨k, fun j hj => fun x hx => (?_ : ContinuousAt (fr P j) x).continuousWithinAt,
    fun x hx j hj => ?_, fun j hj x hx x' hx' => ?_, fun j hj x hx x' hx' y y' h1 h2 h3 h4 => ?_,
    fun hk0 x hx x' hx' y y' h1 h2 => ?_, fun hk0 x hx x' hx' y y' h1 h2 => ?_,
    fun hk0 x hx x' hx' y y' => ?_⟩
  · by_contra h
    exact hab x hx (hmemE j (by omega) x (Or.inl h))
  · exact fr_lt_succ hfin ((hKI x hx).2 (j + 1) hj)
  · exact hconst (S := Tset j) (fun z hz => hmemE j (by omega) z (Or.inr (Or.inr (Or.inl hz))))
      x hx x' hx'
  · -- bands between consecutive frontier points
    have hne : ∀ x ∈ Ioo a b, ∀ z ∈ Ioo (fr P j x) (fr P (j + 1) x), z ∉ Fb P x := by
      intro x hx z hz hzF
      have := fr_le hfin (j := j + 1) (x := x) ⟨hzF, hz.1⟩
      linarith [hz.2]
    have hlt : ∀ x ∈ Ioo a b, fr P j x < fr P (j + 1) x := fun x hx =>
      fr_lt_succ hfin ((hKI x hx).2 (j + 1) hj)
    have hmid : ∀ x ∈ Ioo a b, (fr P j x + fr P (j + 1) x) / 2 ∈ Ioo (fr P j x) (fr P (j + 1) x) :=
      fun x hx => ⟨by linarith [hlt x hx], by linarith [hlt x hx]⟩
    rw [hband x _ isPreconnected_Ioo (hne x hx) y ⟨h1, h2⟩ _ (hmid x hx),
      hband x' _ isPreconnected_Ioo (hne x' hx') y' ⟨h3, h4⟩ _ (hmid x' hx')]
    exact hconst (S := Mset j)
      (fun z hz => hmemE j (by omega) z (Or.inr (Or.inr (Or.inr (Or.inl hz))))) x hx x' hx'
  · -- below the first frontier point
    have hne : ∀ x ∈ Ioo a b, ∀ z ∈ Iio (fr P 0 x), z ∉ Fb P x := fun x hx z hz hzF => by
      have := fr_le hfin (j := 0) (x := x) hzF
      exact absurd hz (not_lt.2 this)
    rw [hband x _ isPreconnected_Iio (hne x hx) y h1 (fr P 0 x - 1) (by simp),
      hband x' _ isPreconnected_Iio (hne x' hx') y' h2 (fr P 0 x' - 1) (by simp)]
    exact hconst (S := Bset) (fun z hz => Or.inl (Or.inr hz)) x hx x' hx'
  · -- above the last frontier point
    have hne : ∀ x ∈ Ioo a b, ∀ z ∈ Ioi (fr P (k - 1) x), z ∉ Fb P x := fun x hx z hz hzF => by
      have hkk : k - 1 + 1 = k := by omega
      have : z ∈ Ab P k x := by rw [← hkk]; exact ⟨hzF, hz⟩
      rw [(hKI x hx).1] at this
      exact this
    rw [hband x _ isPreconnected_Ioi (hne x hx) y h1 (fr P (k - 1) x + 1) (by simp),
      hband x' _ isPreconnected_Ioi (hne x' hx') y' h2 (fr P (k - 1) x' + 1) (by simp)]
    exact hconst (S := Aset (k - 1))
      (fun z hz => hmemE (k - 1) (by omega) z (Or.inr (Or.inr (Or.inr (Or.inr hz))))) x hx x' hx'
  · -- no frontier points at all
    subst hk0
    have hne : ∀ x ∈ Ioo a b, ∀ z ∈ (univ : Set ℝ), z ∉ Fb P x := fun x hx z _ hzF => by
      have := (hKI x hx).1
      simp only [Ab] at this
      rw [this] at hzF; exact hzF
    rw [hband x _ isPreconnected_univ (hne x hx) y trivial 0 trivial,
      hband x' _ isPreconnected_univ (hne x' hx') y' trivial 0 trivial]
    exact hconst (S := Zset) (fun z hz => Or.inr hz) x hx x' hx'

end SemialgMoments.Families.OMin
