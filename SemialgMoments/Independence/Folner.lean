module

public import Mathlib.Combinatorics.Matroid.Rank.ENat
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Algebra.Order.Group.Defs
public import Mathlib.Algebra.BigOperators.Pi

/-!
# Shift-invariant families in a matroid

The combinatorial core of the "overlap" half of the dilation independence theorem (positive
dilations), in a form with no analysis in it.

* `exists_folner`: a finitely generated commutative group has finite sets that are almost
  invariant under finitely many translations (polynomial growth of boxes).
* `exists_separated_subset`: a greedy choice of a large subset avoiding a finite set of ratios.
* `Matroid.indep_range_of_shift`: let `x : Λ → α` be a family in a finitary matroid indexed by a
  linearly ordered commutative group, whose closure relation is invariant under translation of
  the index.  If every finite subfamily whose pairwise ratios avoid a fixed finite set `C` is
  independent, then the whole family is independent.

In the application `Λ` is the group of positive reals, `x a = G(at)`, the matroid is algebraic
independence over `ℂ[t]`, and `C` is the finite set of ratios `p/q` of singular points of `G`:
two dilates whose scales have ratio outside `C` have disjoint singular sets.
-/

@[expose] public section

open Finset

namespace SemialgMoments.Independence

variable {Λ : Type*} [CommGroup Λ] [DecidableEq Λ]

/-- The image of the box `{0, …, N-1}^E` under `n ↦ ∏ e ^ n e`. -/
def boxImage (E : Finset Λ) (N : ℕ) : Finset Λ :=
  (Fintype.piFinset fun _ : E => Finset.range N).image fun n => ∏ e : E, (e : Λ) ^ n e

lemma card_boxImage_le (E : Finset Λ) (N : ℕ) : (boxImage E N).card ≤ N ^ E.card := by
  refine Finset.card_image_le.trans ?_
  simp [Fintype.card_piFinset]

lemma boxImage_mono (E : Finset Λ) (N : ℕ) : boxImage E N ⊆ boxImage E (N + 1) := by
  refine Finset.image_subset_image fun n hn => ?_
  simp only [Fintype.mem_piFinset, Finset.mem_range] at hn ⊢
  exact fun e => (hn e).trans (Nat.lt_succ_self N)

lemma one_mem_boxImage (E : Finset Λ) (N : ℕ) : 1 ∈ boxImage E (N + 1) := by
  refine Finset.mem_image.mpr ⟨fun _ => 0, ?_, by simp⟩
  simp [Fintype.mem_piFinset]

lemma mul_mem_boxImage {E : Finset Λ} {N : ℕ} {v e : Λ} (hv : v ∈ boxImage E N) (he : e ∈ E) :
    v * e ∈ boxImage E (N + 1) := by
  obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hv
  simp only [Fintype.mem_piFinset, Finset.mem_range] at hn
  refine Finset.mem_image.mpr ⟨n + Pi.single ⟨e, he⟩ 1, ?_, ?_⟩
  · simp only [Fintype.mem_piFinset, Finset.mem_range, Pi.add_apply]
    intro a
    by_cases h : a = ⟨e, he⟩
    · subst h; simpa using hn _
    · simpa [Pi.single_eq_of_ne h] using (hn a).trans (Nat.lt_succ_self N)
  · simp only [Pi.add_apply, pow_add, Finset.prod_mul_distrib]
    congr 1
    rw [Finset.prod_eq_single (⟨e, he⟩ : E)]
    · simp
    · intro b _ hb; simp [Pi.single_eq_of_ne hb]
    · intro h; exact absurd (Finset.mem_univ _) h

/-- **Almost invariant sets.**  For a finite set `E` of translations in a commutative group and
any `K`, there is a finite nonempty `B` whose `E`-boundary is smaller than `|B| / K`. -/
theorem exists_folner (E : Finset Λ) (K : ℕ) :
    ∃ B : Finset Λ, B.Nonempty ∧
      (B.filter fun v => ¬ ∀ e ∈ E, v * e ∈ B).card * K < B.card := by
  classical
  by_contra hcon0
  have hcon : ∀ B : Finset Λ, B.Nonempty →
      B.card ≤ (B.filter fun v => ¬ ∀ e ∈ E, v * e ∈ B).card * K :=
    fun B hB => not_lt.mp fun h => hcon0 ⟨B, hB, h⟩
  set c : ℕ → ℕ := fun N => (boxImage E N).card with hc
  set q := E.card * K with hq
  have hmono : ∀ N, c N ≤ c (N + 1) := fun N => Finset.card_le_card (boxImage_mono E N)
  -- the boundary of a box is covered by translates of the next shell
  have hbd : ∀ N, ((boxImage E N).filter fun v => ¬ ∀ e ∈ E, v * e ∈ boxImage E N).card ≤
      E.card * (c (N + 1) - c N) := by
    intro N
    have hsub : ((boxImage E N).filter fun v => ¬ ∀ e ∈ E, v * e ∈ boxImage E N) ⊆
        (E ×ˢ (boxImage E (N + 1) \ boxImage E N)).image fun p => p.2 * p.1⁻¹ := by
      intro v hv
      rw [Finset.mem_filter] at hv
      obtain ⟨hvB, hv'⟩ := hv
      push Not at hv'
      obtain ⟨e, he, hve⟩ := hv'
      refine Finset.mem_image.mpr ⟨(e, v * e), ?_, by simp⟩
      exact Finset.mem_product.mpr ⟨he, Finset.mem_sdiff.mpr ⟨mul_mem_boxImage hvB he, hve⟩⟩
    refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans ?_)
    rw [Finset.card_product, Finset.card_sdiff_of_subset (boxImage_mono E N)]
  have hstep : ∀ N, (q + 1) * c (N + 1) ≤ q * c (N + 2) := by
    intro N
    have h1 := hcon (boxImage E (N + 1)) ⟨1, one_mem_boxImage E N⟩
    have h2 := Nat.mul_le_mul_right K (hbd (N + 1))
    have h3 : c (N + 1) ≤ q * (c (N + 2) - c (N + 1)) := by
      calc c (N + 1) ≤ _ := h1
        _ ≤ E.card * (c (N + 1 + 1) - c (N + 1)) * K := h2
        _ = q * (c (N + 2) - c (N + 1)) := by rw [hq]; ring
    have h4 := hmono (N + 1)
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le h4
    have hd' : c (N + 2) = c (N + 1) + d := hd
    rw [hd', Nat.add_sub_cancel_left] at h3
    rw [hd']; nlinarith
  have hc1 : 1 ≤ c 1 := Finset.card_pos.mpr ⟨1, one_mem_boxImage E 0⟩
  have hpow : ∀ n, (q + 1) ^ n ≤ q ^ n * c (n + 1) := by
    intro n
    induction n with
    | zero => simpa using hc1
    | succ n ih =>
      calc (q + 1) ^ (n + 1) = (q + 1) * (q + 1) ^ n := by ring
        _ ≤ (q + 1) * (q ^ n * c (n + 1)) := Nat.mul_le_mul_left _ ih
        _ = q ^ n * ((q + 1) * c (n + 1)) := by ring
        _ ≤ q ^ n * (q * c (n + 2)) := Nat.mul_le_mul_left _ (hstep n)
        _ = q ^ (n + 1) * c (n + 1 + 1) := by ring
  have hq0 : 0 < q := by
    rcases Nat.eq_zero_or_pos q with h | h
    · have := hpow 1; rw [h] at this; simp at this
    · exact h
  -- exponential beats polynomial
  set r : ℝ := ((q : ℝ) + 1) / q with hr
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq0
  have hr1 : 1 < r := by rw [hr, lt_div_iff₀ hqR]; linarith
  have hlim := tendsto_pow_const_div_const_pow_of_one_lt E.card hr1
  have hev : ∀ᶠ n : ℕ in Filter.atTop, (n : ℝ) ^ E.card / r ^ n < 1 / r :=
    hlim.eventually (gt_mem_nhds (by positivity))
  obtain ⟨n, hn, hn1⟩ := (hev.and (Filter.eventually_ge_atTop 1)).exists
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn1
  have hrpos : 0 < r := by positivity
  have h5 : ((1 + m : ℕ) : ℝ) ^ E.card < r ^ m := by
    rw [div_lt_iff₀ (by positivity)] at hn
    have : r ^ (1 + m) = r * r ^ m := by ring
    rw [this] at hn
    field_simp at hn
    linarith
  have h6 : (q + 1) ^ m ≤ q ^ m * (m + 1) ^ E.card :=
    (hpow m).trans (Nat.mul_le_mul_left _ (card_boxImage_le E (m + 1)))
  have h7 : r ^ m ≤ ((1 + m : ℕ) : ℝ) ^ E.card := by
    rw [hr, div_pow, div_le_iff₀ (by positivity)]
    have : (((q + 1) ^ m : ℕ) : ℝ) ≤ ((q ^ m * (m + 1) ^ E.card : ℕ) : ℝ) := by exact_mod_cast h6
    push_cast at this ⊢
    rw [add_comm (1 : ℝ) (m : ℝ)]; linarith
  linarith

/-- **Greedy separation.**  Every finite subset `B` of a group contains a subset `W`, of size at
least `|B| / (1 + 2|C|)`, no two of whose elements have ratio in `C`. -/
theorem exists_separated_subset (C : Finset Λ) (B : Finset Λ) :
    ∃ W ⊆ B, (∀ w ∈ W, ∀ w' ∈ W, w ≠ w' → w / w' ∉ C) ∧ B.card ≤ W.card * (1 + 2 * C.card) := by
  classical
  induction B using Finset.strongInduction with
  | H B ih =>
    rcases B.eq_empty_or_nonempty with rfl | ⟨b, hb⟩
    · exact ⟨∅, by simp⟩
    set B' := B.filter fun u => u ≠ b ∧ u / b ∉ C ∧ b / u ∉ C with hB'
    have hss : B' ⊂ B := by
      refine Finset.filter_ssubset.mpr ⟨b, hb, by simp⟩
    obtain ⟨W, hWB, hsep, hcard⟩ := ih B' hss
    have hbW : b ∉ W := fun h => by
      have := hWB h
      rw [hB', Finset.mem_filter] at this
      exact this.2.1 rfl
    refine ⟨insert b W, ?_, ?_, ?_⟩
    · exact Finset.insert_subset hb (hWB.trans hss.subset)
    · intro w hw w' hw' hne
      rcases Finset.mem_insert.mp hw with h1 | h1 <;>
        rcases Finset.mem_insert.mp hw' with h2 | h2
      · exact absurd (h1.trans h2.symm) hne
      · have := hWB h2; rw [hB', Finset.mem_filter] at this; rw [h1]; exact this.2.2.2
      · have := hWB h1; rw [hB', Finset.mem_filter] at this; rw [h2]; exact this.2.2.1
      · exact hsep w h1 w' h2 hne
    · have hcov : B ⊆ B' ∪ ({b} ∪ (C.image (· * b) ∪ C.image (b / ·))) := by
        intro u hu
        by_cases h : u ≠ b ∧ u / b ∉ C ∧ b / u ∉ C
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hu, h⟩)
        · refine Finset.mem_union_right _ ?_
          simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_image]
          by_cases h1 : u = b
          · exact Or.inl h1
          by_cases h2 : u / b ∈ C
          · exact Or.inr (Or.inl ⟨u / b, h2, by simp⟩)
          · have h3 : b / u ∈ C := by
              by_contra h3; exact h ⟨h1, h2, h3⟩
            exact Or.inr (Or.inr ⟨b / u, h3, by simp⟩)
      have h1 := Finset.card_le_card hcov
      have h2 : (B' ∪ ({b} ∪ (C.image (· * b) ∪ C.image (b / ·)))).card ≤
          B'.card + (1 + (C.card + C.card)) := by
        refine (Finset.card_union_le _ _).trans (Nat.add_le_add_left ?_ _)
        refine (Finset.card_union_le _ _).trans ?_
        rw [Finset.card_singleton]
        refine Nat.add_le_add_left ((Finset.card_union_le _ _).trans ?_) _
        exact Nat.add_le_add Finset.card_image_le Finset.card_image_le
      rw [Finset.card_insert_of_notMem hbW]
      nlinarith

end SemialgMoments.Independence

namespace Matroid

open SemialgMoments.Independence

variable {α Λ : Type*} [CommGroup Λ] [LinearOrder Λ] [IsOrderedMonoid Λ]

/-- The contradiction at the heart of `indep_range_of_shift`: a member of the family cannot lie
in the closure of finitely many strictly earlier members. -/
theorem not_mem_closure_of_shift (M : Matroid α) (hE : M.E = Set.univ) (x : Λ → α)
    (hshift : ∀ (g v : Λ) (S : Set Λ), x v ∈ M.closure (x '' S) →
      x (g * v) ∈ M.closure (x '' ((g * ·) '' S)))
    (C : Finset Λ)
    (hsep : ∀ W : Finset Λ, (∀ w ∈ W, ∀ w' ∈ W, w ≠ w' → w / w' ∉ C) →
      Set.InjOn x W ∧ M.Indep (x '' W))
    (s : Finset Λ) (b : Λ) (hlt : ∀ u ∈ s, u < b) : x b ∉ M.closure (x '' (s : Set Λ)) := by
  classical
  intro hcl
  -- normalise the relation: `x v` is in the closure of `x (v * e)`, `e ∈ E`, all `e < 1`
  set E : Finset Λ := s.image (b⁻¹ * ·) with hEdef
  have hE1 : ∀ e ∈ E, e < 1 := by
    intro e he
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp he
    have := hlt u hu
    calc b⁻¹ * u < b⁻¹ * b := mul_lt_mul_right this _
      _ = 1 := inv_mul_cancel b
  have hrel : ∀ v, x v ∈ M.closure (x '' ((v * ·) '' (E : Set Λ))) := by
    intro v
    have h := hshift (v * b⁻¹) b s hcl
    have e1 : v * b⁻¹ * b = v := by simp
    have e2 : ((v * b⁻¹ * ·) '' (s : Set Λ)) = (v * ·) '' (E : Set Λ) := by
      rw [hEdef, Finset.coe_image, Set.image_image]
      exact Set.image_congr fun u _ => by simp [mul_assoc]
    rwa [e1, e2] at h
  obtain ⟨B, hBne, hB⟩ := exists_folner E (1 + 2 * C.card)
  obtain ⟨W, hWB, hWsep, hWcard⟩ := exists_separated_subset C B
  set D := B.filter fun v => ¬ ∀ e ∈ E, v * e ∈ B with hD
  -- everything in the box is in the closure of the boundary
  have hall : ∀ v ∈ B, x v ∈ M.closure (x '' (D : Set Λ)) := by
    by_contra hbad
    push Not at hbad
    have hne : (B.filter fun v => x v ∉ M.closure (x '' (D : Set Λ))).Nonempty := by
      obtain ⟨v, hv, hv'⟩ := hbad
      exact ⟨v, Finset.mem_filter.mpr ⟨hv, hv'⟩⟩
    set v := (B.filter fun v => x v ∉ M.closure (x '' (D : Set Λ))).min' hne with hv
    have hvmem := Finset.min'_mem _ hne
    rw [← hv, Finset.mem_filter] at hvmem
    obtain ⟨hvB, hvcl⟩ := hvmem
    have hvD : v ∉ D := fun h =>
      hvcl (M.subset_closure _ (by rw [hE]; exact Set.subset_univ _) ⟨v, h, rfl⟩)
    have hin : ∀ e ∈ E, v * e ∈ B := by
      by_contra h
      exact hvD (Finset.mem_filter.mpr ⟨hvB, h⟩)
    have hsub : x '' ((v * ·) '' (E : Set Λ)) ⊆ M.closure (x '' (D : Set Λ)) := by
      rintro _ ⟨_, ⟨e, he, rfl⟩, rfl⟩
      by_contra hcon
      have hmem : v * e ∈ B.filter fun v => x v ∉ M.closure (x '' (D : Set Λ)) :=
        Finset.mem_filter.mpr ⟨hin e he, hcon⟩
      have hle := Finset.min'_le _ _ hmem
      have hlt' : v * e < v := by
        calc v * e < v * 1 := mul_lt_mul_right (hE1 e he) _
          _ = v := mul_one v
      exact absurd (hv ▸ hle) (not_le.mpr hlt')
    exact hvcl (M.closure_subset_closure_of_subset_closure hsub (hrel v))
  -- count
  obtain ⟨hinj, hind⟩ := hsep W hWsep
  have hsubW : x '' (W : Set Λ) ⊆ M.closure (x '' (D : Set Λ)) := by
    rintro _ ⟨w, hw, rfl⟩
    exact hall w (hWB hw)
  have h1 : (x '' (W : Set Λ)).encard ≤ (D : Set Λ).encard :=
    calc (x '' (W : Set Λ)).encard ≤ M.eRk (M.closure (x '' (D : Set Λ))) :=
          hind.encard_le_eRk_of_subset hsubW
      _ = M.eRk (x '' (D : Set Λ)) := M.eRk_closure_eq _
      _ ≤ (x '' (D : Set Λ)).encard := M.eRk_le_encard _
      _ ≤ (D : Set Λ).encard := Set.encard_image_le _ _
  rw [hinj.encard_image, Set.encard_coe_eq_coe_finsetCard, Set.encard_coe_eq_coe_finsetCard] at h1
  have h2 : W.card ≤ D.card := by exact_mod_cast h1
  have h3 : B.card ≤ D.card * (1 + 2 * C.card) := hWcard.trans (Nat.mul_le_mul_right _ h2)
  exact absurd hB (not_lt.mpr h3)

/-- **Independence of a shift-invariant family from independence of separated subfamilies.**

Let `x : Λ → α` be indexed by a linearly ordered commutative group, with closure in the finitary
matroid `M` invariant under translation of the index.  If every finite subfamily with pairwise
ratios outside the finite set `C` is injective and independent, then so is the whole family. -/
theorem indep_range_of_shift (M : Matroid α) [M.Finitary] (hE : M.E = Set.univ) (x : Λ → α)
    (hshift : ∀ (g v : Λ) (S : Set Λ), x v ∈ M.closure (x '' S) →
      x (g * v) ∈ M.closure (x '' ((g * ·) '' S)))
    (C : Finset Λ)
    (hsep : ∀ W : Finset Λ, (∀ w ∈ W, ∀ w' ∈ W, w ≠ w' → w / w' ∉ C) →
      Set.InjOn x W ∧ M.Indep (x '' W)) :
    Function.Injective x ∧ M.Indep (Set.range x) := by
  classical
  have key : ∀ F : Finset Λ, Set.InjOn x F ∧ M.Indep (x '' (F : Set Λ)) := by
    intro F
    induction F using Finset.induction_on_max with
    | empty => simp
    | insert b s hlt ih =>
      have hnot := not_mem_closure_of_shift M hE x hshift C hsep s b hlt
      have hbs : b ∉ s := fun h => lt_irrefl b (hlt b h)
      have hxE : x b ∈ M.E := by rw [hE]; exact Set.mem_univ _
      obtain ⟨h1, h2⟩ := (ih.2.notMem_closure_iff hxE).mp hnot
      refine ⟨?_, ?_⟩
      · rw [Finset.coe_insert, Set.injOn_insert (by simpa using hbs)]
        exact ⟨ih.1, h2⟩
      · rw [Finset.coe_insert, Set.image_insert_eq]
        exact h1
  refine ⟨fun a b hab => ?_, ?_⟩
  · have := (key {a, b}).1
    exact this (by simp) (by simp) hab
  · refine indep_of_forall_finite_subset_indep _ fun J hJ hJfin => ?_
    obtain ⟨F, -, hF⟩ := Finset.subset_set_image_iff.mp
      (show ((hJfin.toFinset : Finset α) : Set α) ⊆ x '' Set.univ by
        rw [Set.Finite.coe_toFinset, Set.image_univ]; exact hJ)
    have := (key F).2
    rw [← Finset.coe_image, hF, Set.Finite.coe_toFinset] at this
    exact this

end Matroid
