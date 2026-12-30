module

public import SemialgMoments.Families.LevelPoly

/-!
# Base cells for the cylindrical step

Hardt over `(0, ε)`, stage H13.

* `sa_Zrel`: the finite-fibre part of a semialgebraic `Z` is semialgebraic.
* **`base_cells`**: a finite semialgebraic decomposition of the base. On each cell the number of
  points of `Z` over `x` is constant and the `j`-th point is continuous. Membership of the graph
  points and of the band midpoints in each of finitely many semialgebraic sets is also constant.
-/

@[expose] public section
noncomputable section

open Set Topology

namespace SemialgMoments.Families.OMin

open OAI.NumberTheory.Transcendence.Geo

local notation "U" => (Set.univ : Set ℝ)

variable {m : ℕ}

theorem finite_iff_no_interval {s : Set ℝ} (hs : SA U fun y : ℝ => y ∈ s) :
    s.Finite ↔ ¬ ∃ a c : ℝ, a < c ∧ ∀ y, a < y → y < c → y ∈ s := by
  constructor
  · rintro hf ⟨a, c, hac, h⟩
    exact Ioo_infinite hac (hf.subset fun y hy => h y hy.1 hy.2)
  · intro h
    refine finite_of_interior_empty hs (eq_empty_iff_forall_notMem.2 fun x hx => h ?_)
    obtain ⟨a, c, hxac, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.1 (mem_interior_iff_mem_nhds.1 hx)
    exact ⟨a, c, hxac.1.trans hxac.2, fun y h1 h2 => hsub ⟨h1, h2⟩⟩

theorem sa_Zrel {Z : Set ((Fin m → ℝ) × ℝ)} (hZ : SA U fun p => p ∈ Z) :
    SA U fun p : (Fin m → ℝ) × ℝ => Zrel Z p.1 p.2 := by
  have h : (fun p : (Fin m → ℝ) × ℝ => Zrel Z p.1 p.2) = fun p => p ∈ Z ∧
      ¬ ∃ a c : ℝ, a < c ∧ ∀ y, a < y → y < c → (p.1, y) ∈ Z := by
    funext p
    have hs : SA U fun y : ℝ => y ∈ {y | (p.1, y) ∈ Z} := by
      show SA U fun y : ℝ => (p.1, y) ∈ Z; sadef
    rw [Zrel, finite_iff_no_interval hs]; rfl
  rw [h]; sadef

theorem mem_Ab_Zrel (Z : Set ((Fin m → ℝ) × ℝ)) (j : ℕ) (x : Fin m → ℝ) (y : ℝ) :
    y ∈ Ab (Zrel Z) j x ↔ Zrel Z x y ∧ (j = 0 ∨ fr (Zrel Z) (j - 1) x < y) := by
  cases j with
  | zero => simp [Ab, Fb_Zrel]
  | succ j => simp [Ab, Fb_Zrel]

theorem sa_KEq {Z : Set ((Fin m → ℝ) × ℝ)} (hZ : SA U fun p => p ∈ Z) (c : ℕ) :
    SA U fun x => KEq (P := Zrel Z) c x := by
  have hZr := sa_Zrel hZ
  have hfr : ∀ j, SA U (fr (Zrel Z) j) := sa_frN hZr
  have hne : ∀ j, SA U fun x : Fin m → ℝ => (Ab (Zrel Z) j x).Nonempty := by
    intro j
    have hf := hfr (j - 1)
    have h : (fun x : Fin m → ℝ => (Ab (Zrel Z) j x).Nonempty) =
        fun x => ∃ y, Zrel Z x y ∧ (j = 0 ∨ fr (Zrel Z) (j - 1) x < y) := by
      funext x; simp only [Set.Nonempty, mem_Ab_Zrel]
    rw [h]
    have hZr' : SA U fun p : (Fin m → ℝ) × ℝ => Zrel Z p.1 p.2 ∧
        (j = 0 ∨ fr (Zrel Z) (j - 1) p.1 < p.2) := by sadef
    exact SA.real_exists hZr'
  have h : (fun x => KEq (P := Zrel Z) c x) =
      fun x => ¬ (Ab (Zrel Z) c x).Nonempty ∧ ∀ j ∈ Finset.range c, (Ab (Zrel Z) j x).Nonempty := by
    funext x; simp [KEq, not_nonempty_iff_eq_empty]
  rw [h]
  exact SA.and (SA.not (hne c)) (SA.forall_mem_finset fun j _ => hne j)

theorem sa_midb {Z : Set ((Fin m → ℝ) × ℝ)} (hZ : SA U fun p => p ∈ Z) (k : ℕ) (B : ℝ) (c : ℕ) :
    SA U (midb Z k B c) := by
  have hfr : ∀ j, SA U (fr (Zrel Z) j) := sa_frN (sa_Zrel hZ)
  have hxb : ∀ c, SA U (xb Z k B c) := by
    intro c
    unfold xb
    split_ifs
    · sadef
    · exact hfr _
    · sadef
  have h1 := hxb (c - 1)
  have h2 := hxb c
  unfold midb; sadef

theorem Adapted.mem_iff {X : Type*} {𝒟 : Set (Set X)} {A D : Set X} (h : Adapted 𝒟 A)
    (hD : D ∈ 𝒟) {x x' : X} (hx : x ∈ D) (hx' : x' ∈ D) : x ∈ A ↔ x' ∈ A := by
  rcases h D hD with h | h
  · exact iff_of_true (h hx) (h hx')
  · exact iff_of_false (Set.disjoint_left.1 h hx) (Set.disjoint_left.1 h hx')

/-- **Base cells.** -/
theorem base_cells {Z : Set ((Fin m → ℝ) × ℝ)} (hZ : SA U fun p => p ∈ Z)
    (𝒜 : Set (Set ((Fin m → ℝ) × ℝ))) (h𝒜 : 𝒜.Finite) (hA : ∀ A ∈ 𝒜, SA U fun p => p ∈ A)
    (B : ℝ) :
    ∃ 𝒟 : Set (Set (Fin m → ℝ)), 𝒟.Finite ∧ (∀ D ∈ 𝒟, SA U fun x => x ∈ D) ∧
      (∀ x, ∃ D ∈ 𝒟, x ∈ D) ∧ ∃ kD : Set (Fin m → ℝ) → ℕ,
      (∀ D ∈ 𝒟, ∀ x ∈ D, KEq (P := Zrel Z) (kD D) x) ∧
      (∀ D ∈ 𝒟, ∀ j < kD D, ContinuousOn (fr (Zrel Z) j) D) ∧
      (∀ A ∈ 𝒜, ∀ D ∈ 𝒟, ∀ j < kD D, ∀ x ∈ D, ∀ x' ∈ D,
        ((x, fr (Zrel Z) j x) ∈ A ↔ (x', fr (Zrel Z) j x') ∈ A)) ∧
      (∀ A ∈ 𝒜, ∀ D ∈ 𝒟, ∀ c ∈ Finset.Icc 1 (kD D + 1), ∀ x ∈ D, ∀ x' ∈ D,
        ((x, midb Z (kD D) B c x) ∈ A ↔ (x', midb Z (kD D) B c x') ∈ A)) := by
  classical
  have hZr := sa_Zrel hZ
  have hfr : ∀ j, SA U (fr (Zrel Z) j) := sa_frN hZr
  obtain ⟨N, hN⟩ := uniform_finite hZr
  have hK : ∀ x, ∃ c ≤ N, KEq (P := Zrel Z) c x := by
    intro x
    obtain ⟨c, hc, hk⟩ := exists_KEq (Fb_Zrel_finite Z) x
    refine ⟨c, hc.trans ?_, hk⟩
    rw [Fb_Zrel]; exact hN x (finite_Zrel Z x)
  set 𝒮1 : Set (Set (Fin m → ℝ)) := (fun c => {x | KEq (P := Zrel Z) c x}) '' Iic N
  set 𝒮2 : Set (Set (Fin m → ℝ)) :=
    (fun p : Set ((Fin m → ℝ) × ℝ) × ℕ => {x | (x, fr (Zrel Z) p.2 x) ∈ p.1}) '' (𝒜 ×ˢ Iio N)
  set 𝒮3 : Set (Set (Fin m → ℝ)) :=
    (fun q : Set ((Fin m → ℝ) × ℝ) × ℕ × ℕ => {x | (x, midb Z q.2.1 B q.2.2 x) ∈ q.1}) ''
      (𝒜 ×ˢ (Iic N ×ˢ Iic (N + 1)))
  set ℱ : Set ((Fin m → ℝ) → ℝ) := (fun j => fr (Zrel Z) j) '' Iio N
  have h𝒮f : (𝒮1 ∪ 𝒮2 ∪ 𝒮3).Finite :=
    (((finite_Iic N).image _).union ((h𝒜.prod (finite_Iio N)).image _)).union
      ((h𝒜.prod ((finite_Iic N).prod (finite_Iic (N + 1)))).image _)
  have h𝒮sa : ∀ S ∈ 𝒮1 ∪ 𝒮2 ∪ 𝒮3, SA U fun x => x ∈ S := by
    rintro S ((⟨c, -, rfl⟩ | ⟨⟨A, j⟩, ⟨hA', -⟩, rfl⟩) | ⟨⟨A, k, c⟩, ⟨hA', -⟩, rfl⟩)
    · exact sa_KEq hZ c
    · have h1 := hA A hA'; have h2 := hfr j
      show SA U fun x => (x, fr (Zrel Z) j x) ∈ A; sadef
    · have h1 := hA A hA'; have h2 := sa_midb hZ k B c
      show SA U fun x => (x, midb Z k B c x) ∈ A; sadef
  obtain ⟨𝒟, h𝒟, had, hcont⟩ := pc_all m (𝒮1 ∪ 𝒮2 ∪ 𝒮3) ℱ h𝒮f ((finite_Iio N).image _)
    h𝒮sa (by rintro f ⟨j, -, rfl⟩; exact hfr j)
  set kD : Set (Fin m → ℝ) → ℕ := fun D =>
    if h : D.Nonempty then Classical.choose (hK h.some) else 0
  have hkD : ∀ D ∈ 𝒟, ∀ x ∈ D, kD D ≤ N ∧ KEq (P := Zrel Z) (kD D) x := by
    intro D hD x hx
    have hne : D.Nonempty := ⟨x, hx⟩
    have hspec := Classical.choose_spec (hK hne.some)
    have hkd : kD D = Classical.choose (hK hne.some) := dite_eq_left hne
    rw [hkd]
    refine ⟨hspec.1, ?_⟩
    have hmem : {x | KEq (P := Zrel Z) (Classical.choose (hK hne.some)) x} ∈ 𝒮1 ∪ 𝒮2 ∪ 𝒮3 :=
      Or.inl (Or.inl ⟨_, hspec.1, rfl⟩)
    exact ((had _ hmem).mem_iff hD hne.some_mem hx).1 hspec.2
  refine ⟨𝒟, h𝒟.finite, fun D hD => ?_, h𝒟.cover, kD, fun D hD x hx => (hkD D hD x hx).2,
    fun D hD j hj => ?_, fun A hA' D hD j hj x hx x' hx' => ?_,
    fun A hA' D hD c hc x hx x' hx' => ?_⟩
  · obtain ⟨d, hd⟩ := h𝒟.cell D hD; exact hd.sa
  · by_cases hne : D.Nonempty
    · exact hcont D hD _ ⟨j, lt_of_lt_of_le hj (hkD D hD _ hne.some_mem).1, rfl⟩
    · rw [not_nonempty_iff_eq_empty.1 hne]; exact continuousOn_empty _
  · have hmem : {x | (x, fr (Zrel Z) j x) ∈ A} ∈ 𝒮1 ∪ 𝒮2 ∪ 𝒮3 :=
      Or.inl (Or.inr ⟨(A, j), ⟨hA', lt_of_lt_of_le hj (hkD D hD x hx).1⟩, rfl⟩)
    exact (had _ hmem).mem_iff hD hx hx'
  · have hc' := Finset.mem_Icc.1 hc
    have hmem : {x | (x, midb Z (kD D) B c x) ∈ A} ∈ 𝒮1 ∪ 𝒮2 ∪ 𝒮3 :=
      Or.inr ⟨(A, kD D, c), ⟨hA', (hkD D hD x hx).1, by
        have := (hkD D hD x hx).1; simp only [mem_Iic]; omega⟩, rfl⟩
    exact (had _ hmem).mem_iff hD hx hx'

end SemialgMoments.Families.OMin
