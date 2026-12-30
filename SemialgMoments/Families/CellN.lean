module

public import SemialgMoments.Families.Generic

/-!
# Cylindrical decomposition over `ℝⁿ`

**`cellN`**: let `S = {(x, y) | P x y} ⊆ ℝⁿ × ℝ` be semialgebraic. There is a nonzero polynomial
`g` on `ℝⁿ` such that over every preconnected `V ⊆ {g ≠ 0}`:

* the number `k` of frontier points of the fibre `S_x` is constant;
* the ordered frontier points `fr P j`, `j < k`, are continuous and strictly increasing in `j`;
* membership in `S` is constant on each graph `y = fr P j x` and on each band between consecutive
  graphs, below the first graph and above the last.

So `S ∩ (V × ℝ)` is a finite union of graphs and bands of continuous semialgebraic functions on `V`.
Together with generic continuity, this is the inductive step of cell decomposition.
-/

@[expose] public section
noncomputable section

open Set Topology

namespace SemialgMoments.Families.OMin

open OAI.NumberTheory.Transcendence.Geo

local notation "U" => (Set.univ : Set ℝ)

/-- A set without frontier points in a preconnected set has constant membership on it. -/
theorem mem_iff_of_preconnected' {Y : Type*} [TopologicalSpace Y] {S J : Set Y}
    (hJ : IsPreconnected J) (hF : ∀ z ∈ J, z ∉ frontier S) {x x' : Y} (hx : x ∈ J)
    (hx' : x' ∈ J) : x ∈ S ↔ x' ∈ S := by
  have hcov : J ⊆ interior S ∪ interior Sᶜ := fun z hz => by
    have := hF z hz
    rw [frontier, Set.mem_sdiff, not_and_or, not_not] at this
    rcases this with h | h
    · right; rw [interior_compl]; exact h
    · left; exact h
  rcases hJ.subset_or_subset isOpen_interior isOpen_interior
    ((disjoint_compl_right (a := S)).mono interior_subset interior_subset) hcov with h | h
  · exact ⟨fun _ => interior_subset (h hx'), fun _ => interior_subset (h hx)⟩
  · exact ⟨fun hs => absurd hs (interior_subset (h hx) : x ∈ Sᶜ),
      fun hs => absurd hs (interior_subset (h hx') : x' ∈ Sᶜ)⟩

variable {n : ℕ} {P : (Fin n → ℝ) → ℝ → Prop}

theorem Fb_finiteN (hP : SA U fun p : (Fin n → ℝ) × ℝ => P p.1 p.2) (x : Fin n → ℝ) :
    (Fb P x).Finite :=
  frontier_finite (hP.comp (SA.prod_mk SA.const_univ SA.self) : _)

theorem sa_FrFN (hP : SA U fun p : (Fin n → ℝ) × ℝ => P p.1 p.2) :
    SA U fun p : (Fin n → ℝ) × ℝ => FrF (P := P) p.1 p.2 := by simp only [FrF]; sadef

theorem sa_frN (hP : SA U fun p : (Fin n → ℝ) × ℝ => P p.1 p.2) (j : ℕ) : SA U (fr P j) := by
  have hF := sa_FrFN hP
  induction j with
  | zero =>
    refine SA.of_iff (fun x y => (¬ ∃ z, FrF (P := P) x z) ∧ y = 0 ∨
      (FrF (P := P) x y ∧ ∀ w, FrF (P := P) x w → y ≤ w)) (by sadef) fun x y => ?_
    show sInf (Fb P x) = y ↔ _
    rw [eq_sInf_iff (Fb_finiteN hP x)]
    simp only [FrF_iff, eq_empty_iff_forall_notMem, not_exists]
  | succ j ih =>
    refine SA.of_iff (fun x y => (¬ ∃ z, FrF (P := P) x z ∧ fr P j x < z) ∧ y = 0 ∨
      (FrF (P := P) x y ∧ fr P j x < y ∧ ∀ w, FrF (P := P) x w → fr P j x < w → y ≤ w))
      (by sadef) fun x y => ?_
    show sInf (Fb P x ∩ Ioi (fr P j x)) = y ↔ _
    rw [eq_sInf_iff ((Fb_finiteN hP x).subset inter_subset_left)]
    simp only [FrF_iff, eq_empty_iff_forall_notMem, not_exists, mem_inter_iff, mem_Ioi,
      not_and, and_imp, and_assoc]

/-- **Cylindrical decomposition over `ℝⁿ`.** -/
theorem cellN (hP : SA U fun p : (Fin n → ℝ) × ℝ => P p.1 p.2) :
    ∃ g : MvPolynomial (Fin n) ℝ, g ≠ 0 ∧ ∀ V : Set (Fin n → ℝ), IsPreconnected V →
      (∀ x ∈ V, MvPolynomial.eval x g ≠ 0) → ∃ k : ℕ,
      (∀ j < k, ContinuousOn (fr P j) V) ∧
      (∀ x ∈ V, ∀ j, j + 1 < k → fr P j x < fr P (j + 1) x) ∧
      (∀ j < k, ∀ x ∈ V, ∀ x' ∈ V, P x (fr P j x) ↔ P x' (fr P j x')) ∧
      (∀ j, j + 1 < k → ∀ x ∈ V, ∀ x' ∈ V, ∀ y y', fr P j x < y → y < fr P (j + 1) x →
        fr P j x' < y' → y' < fr P (j + 1) x' → (P x y ↔ P x' y')) ∧
      (0 < k → ∀ x ∈ V, ∀ x' ∈ V, ∀ y y', y < fr P 0 x → y' < fr P 0 x' →
        (P x y ↔ P x' y')) ∧
      (0 < k → ∀ x ∈ V, ∀ x' ∈ V, ∀ y y', fr P (k - 1) x < y →
        fr P (k - 1) x' < y' → (P x y ↔ P x' y')) ∧
      (k = 0 → ∀ x ∈ V, ∀ x' ∈ V, ∀ y y', P x y ↔ P x' y') := by
  have hF := sa_FrFN hP
  have hfin := Fb_finiteN hP
  obtain ⟨N, hN⟩ := uniform_finite (P := fun x z => FrF (P := P) x z) hF
  have hcard : ∀ x, (Fb P x).ncard ≤ N := fun x => by
    have he : {t | FrF (P := P) x t} = Fb P x := Set.ext fun _ => FrF_iff
    have := hN x (by rw [he]; exact hfin x)
    rwa [he] at this
  have hfr := sa_frN hP
  let Kset : ℕ → Set (Fin n → ℝ) := fun c => {x | KEq (P := P) c x}
  let Tset : ℕ → Set (Fin n → ℝ) := fun j => {x | P x (fr P j x)}
  let Mset : ℕ → Set (Fin n → ℝ) := fun j => {x | P x ((fr P j x + fr P (j + 1) x) / 2)}
  let Aset : ℕ → Set (Fin n → ℝ) := fun j => {x | P x (fr P j x + 1)}
  let Bset : Set (Fin n → ℝ) := {x | P x (fr P 0 x - 1)}
  let Zset : Set (Fin n → ℝ) := {x | P x 0}
  have hAb : ∀ j, SA U fun p : (Fin n → ℝ) × ℝ => p.2 ∈ Ab P j p.1 := fun j => by
    cases j with
    | zero => simp only [Ab]; simp only [← FrF_iff]; sadef
    | succ j =>
      have := hfr j
      simp only [Ab, mem_inter_iff, mem_Ioi, ← FrF_iff]; sadef
  have hK : ∀ c, SA U fun x : Fin n → ℝ => x ∈ Kset c := fun c => by
    have h1 := hAb c
    have h2 : ∀ j, SA U fun p : (Fin n → ℝ) × ℝ => p.2 ∈ Ab P j p.1 := hAb
    simp only [Kset, mem_ofPred_eq, KEq, eq_empty_iff_forall_notMem, Set.Nonempty]
    have : SA U fun x : Fin n → ℝ => ∀ j : Fin c, ∃ y, y ∈ Ab P j x := by sadef
    refine (SA.and (show SA U fun x : Fin n → ℝ => ∀ y, y ∉ Ab P c x by sadef) this).congr'
      fun x => ?_
    exact and_congr Iff.rfl ⟨fun h j hj => h ⟨j, hj⟩, fun h j => h j j.2⟩
  have hT : ∀ j, SA U fun x : Fin n → ℝ => x ∈ Tset j := fun j => by
    have := hfr j; simp only [Tset, mem_ofPred_eq]; sadef
  have hM : ∀ j, SA U fun x : Fin n → ℝ => x ∈ Mset j := fun j => by
    have := hfr j; have := hfr (j + 1); simp only [Mset, mem_ofPred_eq]; sadef
  have hA : ∀ j, SA U fun x : Fin n → ℝ => x ∈ Aset j := fun j => by
    have := hfr j; simp only [Aset, mem_ofPred_eq]; sadef
  have hB : SA U fun x : Fin n → ℝ => x ∈ Bset := by
    have := hfr 0; simp only [Bset, mem_ofPred_eq]; sadef
  have hZ : SA U fun x : Fin n → ℝ => x ∈ Zset := by simp only [Zset, mem_ofPred_eq]; sadef
  -- the polynomials
  choose gc hgc0 hgc using fun j => generic_continuity (hfr j)
  choose gK hgK0 hgK using fun j => frontier_subset_zeroSet (hK j)
  choose gT hgT0 hgT using fun j => frontier_subset_zeroSet (hT j)
  choose gM hgM0 hgM using fun j => frontier_subset_zeroSet (hM j)
  choose gA hgA0 hgA using fun j => frontier_subset_zeroSet (hA j)
  obtain ⟨gB, hgB0, hgB⟩ := frontier_subset_zeroSet hB
  obtain ⟨gZ, hgZ0, hgZ⟩ := frontier_subset_zeroSet hZ
  set g : MvPolynomial (Fin n) ℝ :=
    (∏ j ∈ Finset.range (N + 2), (gc j * gK j * gT j * gM j * gA j)) * gB * gZ with hg
  have hg0 : g ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (Finset.prod_ne_zero_iff.2 fun j _ => ?_) hgB0) hgZ0
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hgc0 j) (hgK0 j)) (hgT0 j))
      (hgM0 j)) (hgA0 j)
  refine ⟨g, hg0, fun V hV hgood => ?_⟩
  -- the factors do not vanish on `V`
  have hfac : ∀ x ∈ V, (∀ j < N + 2, MvPolynomial.eval x (gc j) ≠ 0 ∧
      MvPolynomial.eval x (gK j) ≠ 0 ∧ MvPolynomial.eval x (gT j) ≠ 0 ∧
      MvPolynomial.eval x (gM j) ≠ 0 ∧ MvPolynomial.eval x (gA j) ≠ 0) ∧
      MvPolynomial.eval x gB ≠ 0 ∧ MvPolynomial.eval x gZ ≠ 0 := fun x hx => by
    have h := hgood x hx
    simp only [hg, map_mul, map_prod, mul_ne_zero_iff, Finset.prod_ne_zero_iff,
      Finset.mem_range] at h
    obtain ⟨⟨hp, hB'⟩, hZ'⟩ := h
    exact ⟨fun j hj => by
      obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hp j hj
      exact ⟨h1, h2, h3, h4, h5⟩, hB', hZ'⟩
  have hnoF : ∀ {S : Set (Fin n → ℝ)} {q : MvPolynomial (Fin n) ℝ},
      frontier S ⊆ {x | MvPolynomial.eval x q = 0} → (∀ x ∈ V, MvPolynomial.eval x q ≠ 0) →
      ∀ x ∈ V, ∀ x' ∈ V, (x ∈ S ↔ x' ∈ S) := fun hS hq x hx x' hx' =>
    mem_iff_of_preconnected' hV (fun z hz hzF => hq z hz (hS hzF)) hx hx'
  rcases V.eq_empty_or_nonempty with hVe | ⟨x₀, hx₀⟩
  · subst hVe
    exact ⟨0, by simp, by simp, by simp, by simp, by simp, by simp, by simp⟩
  obtain ⟨k, hkN, hk⟩ := exists_KEq hfin x₀
  have hkN' : k ≤ N := hkN.trans (hcard x₀)
  have hKI : ∀ x ∈ V, KEq (P := P) k x := fun x hx =>
    (hnoF (S := Kset k) (hgK k) (fun z hz => ((hfac z hz).1 k (by omega)).2.1) x₀ hx₀ x hx).1 hk
  have hband : ∀ x (J : Set ℝ), IsPreconnected J → (∀ z ∈ J, z ∉ Fb P x) →
      ∀ y ∈ J, ∀ y' ∈ J, (P x y ↔ P x y') := fun x J hJ hJF y hy y' hy' =>
    mem_iff_of_preconnected (S := {y | P x y}) hJ hJF hy hy'
  refine ⟨k, fun j hj => fun x hx => (hgc j x ((hfac x hx).1 j (by omega)).1).continuousWithinAt,
    fun x hx j hj => ?_, fun j hj x hx x' hx' => ?_, fun j hj x hx x' hx' y y' h1 h2 h3 h4 => ?_,
    fun hk0 x hx x' hx' y y' h1 h2 => ?_, fun hk0 x hx x' hx' y y' h1 h2 => ?_,
    fun hk0 x hx x' hx' y y' => ?_⟩
  · exact fr_lt_succ hfin ((hKI x hx).2 (j + 1) hj)
  · exact hnoF (S := Tset j) (hgT j) (fun z hz => ((hfac z hz).1 j (by omega)).2.2.1) x hx x' hx'
  · have hne : ∀ x ∈ V, ∀ z ∈ Ioo (fr P j x) (fr P (j + 1) x), z ∉ Fb P x := by
      intro x hx z hz hzF
      have := fr_le hfin (j := j + 1) (x := x) ⟨hzF, hz.1⟩
      linarith [hz.2]
    have hlt : ∀ x ∈ V, fr P j x < fr P (j + 1) x := fun x hx =>
      fr_lt_succ hfin ((hKI x hx).2 (j + 1) hj)
    have hmid : ∀ x ∈ V, (fr P j x + fr P (j + 1) x) / 2 ∈ Ioo (fr P j x) (fr P (j + 1) x) :=
      fun x hx => ⟨by linarith [hlt x hx], by linarith [hlt x hx]⟩
    rw [hband x _ isPreconnected_Ioo (hne x hx) y ⟨h1, h2⟩ _ (hmid x hx),
      hband x' _ isPreconnected_Ioo (hne x' hx') y' ⟨h3, h4⟩ _ (hmid x' hx')]
    exact hnoF (S := Mset j) (hgM j) (fun z hz => ((hfac z hz).1 j (by omega)).2.2.2.1)
      x hx x' hx'
  · have hne : ∀ x ∈ V, ∀ z ∈ Iio (fr P 0 x), z ∉ Fb P x := fun x hx z hz hzF => by
      have := fr_le hfin (j := 0) (x := x) hzF
      exact absurd hz (not_lt.2 this)
    rw [hband x _ isPreconnected_Iio (hne x hx) y h1 (fr P 0 x - 1) (by simp),
      hband x' _ isPreconnected_Iio (hne x' hx') y' h2 (fr P 0 x' - 1) (by simp)]
    exact hnoF (S := Bset) hgB (fun z hz => (hfac z hz).2.1) x hx x' hx'
  · have hne : ∀ x ∈ V, ∀ z ∈ Ioi (fr P (k - 1) x), z ∉ Fb P x := fun x hx z hz hzF => by
      have hkk : k - 1 + 1 = k := by omega
      have : z ∈ Ab P k x := by rw [← hkk]; exact ⟨hzF, hz⟩
      rw [(hKI x hx).1] at this
      exact this
    rw [hband x _ isPreconnected_Ioi (hne x hx) y h1 (fr P (k - 1) x + 1) (by simp),
      hband x' _ isPreconnected_Ioi (hne x' hx') y' h2 (fr P (k - 1) x' + 1) (by simp)]
    exact hnoF (S := Aset (k - 1)) (hgA (k - 1))
      (fun z hz => ((hfac z hz).1 (k - 1) (by omega)).2.2.2.2) x hx x' hx'
  · subst hk0
    have hne : ∀ x ∈ V, ∀ z ∈ (univ : Set ℝ), z ∉ Fb P x := fun x hx z _ hzF => by
      have := (hKI x hx).1
      simp only [Ab] at this
      rw [this] at hzF; exact hzF
    rw [hband x _ isPreconnected_univ (hne x hx) y trivial 0 trivial,
      hband x' _ isPreconnected_univ (hne x' hx') y' trivial 0 trivial]
    exact hnoF (S := Zset) hgZ (fun z hz => (hfac z hz).2.2) x hx x' hx'

end SemialgMoments.Families.OMin
