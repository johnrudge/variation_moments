module

public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
public import Mathlib.Combinatorics.Matroid.Circuit
public import Mathlib.Combinatorics.Matroid.Rank.ENat
public import Mathlib.Combinatorics.Matroid.Map
public import Mathlib.Algebra.Order.Group.PiLex
public import Mathlib.Data.Int.Interval
public import Mathlib.RingTheory.Algebraic.Integral

/-!
# Theorem shifts: the counting step

Let `Y : ℤⁿ → F` be a family in a field extension `F / K`, and `R` a symmetric relation on `ℤⁿ`
in which every index is related to at most `c` others. Suppose

* (`hdisj`) every finite family `Y_v`, `v ∈ V`, with `V` pairwise unrelated is algebraically
  independent over `K`, and
* (`hshift`) algebraic relations are invariant under translation: if `Y_v` is algebraic over
  `K(Y_j : j ∈ J)`, then `Y_{v+w}` is algebraic over `K(Y_{j+w} : j ∈ J)`.

Then the whole family is algebraically independent (`algebraicIndependent_of_disjoint`).

The proof is the one of Theorem `shifts`. A dependence gives a circuit with a lexicographically
largest element `v_*`, which is algebraic over the others. Translating, inside the box
`B_N = {0, …, N-1}ⁿ` every `Y_u` is algebraic over the `Y_b` with `b` near the boundary, of which
there are `O(N^{n-1})`. But `B_N` contains `≥ N^n/(c+1)` pairwise unrelated indices (greedy).
-/

@[expose] public section
noncomputable section

open Set Algebra

namespace SemialgMoments.Shifts

/-! ### Greedy independent sets -/

theorem exists_unrelated {α : Type*} [DecidableEq α] (R : α → α → Prop) (hR : Symmetric R)
    (c : ℕ) (hc : ∀ v, ∃ T : Finset α, T.card ≤ c ∧ ∀ v', v' ≠ v → R v v' → v' ∈ T)
    (U : Finset α) :
    ∃ V ⊆ U, U.card ≤ (c + 1) * V.card ∧ ∀ v ∈ V, ∀ v' ∈ V, v ≠ v' → ¬ R v v' := by
  induction U using Finset.strongInduction with
  | H U ih =>
    rcases U.eq_empty_or_nonempty with rfl | ⟨u, hu⟩
    · exact ⟨∅, subset_rfl, by simp, by simp⟩
    obtain ⟨T, hT, hTu⟩ := hc u
    set U' := U \ insert u T with hU'
    have hsub : U' ⊂ U := by
      refine ⟨Finset.sdiff_subset, fun h => ?_⟩
      have := h hu
      simp [hU'] at this
    obtain ⟨V', hV'U, hcard, hpair⟩ := ih U' hsub
    have huV' : u ∉ V' := fun h => by
      have := hV'U h
      simp [hU'] at this
    refine ⟨insert u V', Finset.insert_subset hu (hV'U.trans Finset.sdiff_subset), ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem huV']
      have h1 : U.card ≤ U'.card + (insert u T).card := by
        have := Finset.card_le_card_sdiff_add_card (s := U) (t := insert u T)
        simpa [hU'] using this
      have h2 : (insert u T).card ≤ c + 1 := (Finset.card_insert_le _ _).trans (by omega)
      nlinarith
    · have key : ∀ v' ∈ V', v' ≠ u → ¬ R u v' := fun v' hv' hne hR' => by
        have := hV'U hv'
        simp only [hU', Finset.mem_sdiff, Finset.mem_insert, not_or] at this
        exact this.2.2 (hTu v' hne hR')
      intro v hv v' hv' hne
      rw [Finset.mem_insert] at hv hv'
      rcases hv with rfl | hv <;> rcases hv' with rfl | hv'
      · exact absurd rfl hne
      · exact key v' hv' (Ne.symm hne)
      · exact fun h => key v hv hne (hR h)
      · exact hpair v hv v' hv' hne

/-! ### The matroid of the family -/

section Matroid

variable {K F ι : Type*} [Field K] [Field F] [Algebra K F] (Y : ι → F)

/-- The algebraic matroid pulled back to the index set. -/
abbrev Mt : Matroid ι := (AlgebraicIndependent.matroid K F).comap Y

theorem mt_indep_iff {I : Set ι} : (Mt (K := K) Y).Indep I ↔ AlgebraicIndepOn K Y I := by
  rw [Matroid.comap_indep_iff, AlgebraicIndependent.matroid_indep_iff]
  constructor
  · rintro ⟨h, hinj⟩
    have : AlgebraicIndependent K fun x : Y '' I => (x : F) := by
      simpa [AlgebraicIndepOn] using h
    exact (algebraicIndependent_image hinj).2 this
  · intro h
    have hinj : InjOn Y I := injOn_iff_injective.2 h.injective
    refine ⟨?_, hinj⟩
    have := (algebraicIndependent_image hinj).1 h
    simpa [AlgebraicIndepOn] using this

theorem mt_mem_closure_iff {X : Set ι} {i : ι} :
    i ∈ (Mt (K := K) Y).closure X ↔ IsAlgebraic (adjoin K (Y '' X)) (Y i) := by
  rw [Matroid.comap_closure_eq, mem_preimage, AlgebraicIndependent.matroid_closure_eq]
  exact Subalgebra.mem_algebraicClosure _ _

end Matroid

/-! ### Counting in boxes -/

theorem card_filter_coord {n N : ℕ} (i : Fin n) (p : ℤ → Prop) [DecidablePred p] :
    ((Fintype.piFinset fun _ : Fin n => Finset.Ico (0 : ℤ) N).filter fun u => p (u i)).card * N =
      ((Finset.Ico (0 : ℤ) N).filter p).card * N ^ n := by
  classical
  have e : ((Fintype.piFinset fun _ : Fin n => Finset.Ico (0 : ℤ) N).filter fun u => p (u i)) =
      Fintype.piFinset (Function.update (fun _ : Fin n => Finset.Ico (0 : ℤ) N) i
        ((Finset.Ico (0 : ℤ) N).filter p)) := by
    ext u
    simp only [Finset.mem_filter, Fintype.mem_piFinset]
    constructor
    · rintro ⟨h, hp⟩ j
      by_cases hj : j = i
      · subst hj; simp [h j, hp]
      · simp [Function.update_of_ne hj, h j]
    · intro h
      refine ⟨fun j => ?_, ?_⟩
      · by_cases hj : j = i
        · subst hj; have := h j; simp at this; simp [this.1]
        · have := h j; rwa [Function.update_of_ne hj] at this
      · have := h i; simp at this; exact this.2
  rw [e, Fintype.card_piFinset, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    Function.update_self]
  rw [Finset.prod_congr rfl (fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)])]
  simp only [Int.card_Ico, sub_zero, Int.toNat_natCast, Finset.prod_const]
  rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
  have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.2 fun h => (h ▸ i).elim0
  rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel hn]

/-! ### The main lemma -/

variable {K F : Type*} [Field K] [Field F] [Algebra K F] {n : ℕ}

theorem lex_lt_shift {u v w : Fin n → ℤ} (h : toLex v < toLex w) :
    toLex (u + (v - w)) < toLex u := by
  have h' : toLex v - toLex w < 0 := sub_neg.2 h
  have := add_lt_add_left h' (toLex u)
  rw [zero_add, add_comm] at this
  exact this

/-- **The counting step of Theorem `shifts`.** -/
theorem algebraicIndependent_of_disjoint (Y : (Fin n → ℤ) → F)
    (R : (Fin n → ℤ) → (Fin n → ℤ) → Prop) (hR : Symmetric R) (c : ℕ)
    (hc : ∀ v, ∃ T : Finset (Fin n → ℤ), T.card ≤ c ∧ ∀ v', v' ≠ v → R v v' → v' ∈ T)
    (hdisj : ∀ V : Finset (Fin n → ℤ), (∀ v ∈ V, ∀ v' ∈ V, v ≠ v' → ¬ R v v') →
      AlgebraicIndepOn K Y (V : Set (Fin n → ℤ)))
    (hshift : ∀ (J : Finset (Fin n → ℤ)) (v w : Fin n → ℤ),
      IsAlgebraic (adjoin K (Y '' (J : Set (Fin n → ℤ)))) (Y v) →
      IsAlgebraic (adjoin K (Y '' ((fun x => x + w) '' (J : Set (Fin n → ℤ))))) (Y (v + w))) :
    AlgebraicIndependent K Y := by
  classical
  set M := Mt (K := K) Y with hM
  by_contra hY
  -- a dependence
  have hdep : ∃ (t : Set (Fin n → ℤ)) (i : Fin n → ℤ), t.Finite ∧ M.Indep t ∧ i ∉ t ∧
      i ∈ M.closure t := by
    by_contra hno
    push Not at hno
    refine hY (algebraicIndependent_of_finite_type' (algebraMap K F).injective
      fun t ht hind i hi => ?_)
    intro halg
    exact hno t i ht ((mt_indep_iff Y).2 hind) hi ((mt_mem_closure_iff Y).2 halg)
  obtain ⟨t, i, htf, hti, hit, hic⟩ := hdep
  have hD : M.Dep (insert i t) := hti.insert_dep_iff.2 ⟨hic, hit⟩
  obtain ⟨C, hCsub, hCirc⟩ := hD.exists_isCircuit_subset
  have hCf : C.Finite := (htf.insert i).subset hCsub
  have hCne : hCf.toFinset.Nonempty := by
    rw [Set.Finite.toFinset_nonempty]; exact hCirc.nonempty
  -- the lexicographically largest element
  obtain ⟨vs, hvsC, hvsmax⟩ := Finset.exists_max_image hCf.toFinset (fun v => toLex v) hCne
  rw [Set.Finite.mem_toFinset] at hvsC
  set J : Finset (Fin n → ℤ) := hCf.toFinset.erase vs with hJ
  have hJC : (J : Set (Fin n → ℤ)) = C \ {vs} := by
    ext x; simp [hJ, and_comm]
  have halg : IsAlgebraic (adjoin K (Y '' (J : Set (Fin n → ℤ)))) (Y vs) := by
    rw [hJC]
    exact (mt_mem_closure_iff Y).1 (hCirc.mem_closure_sdiff_singleton_of_mem hvsC)
  have hJlt : ∀ v ∈ J, toLex v < toLex vs := by
    intro v hv
    rw [hJ, Finset.mem_erase, Set.Finite.mem_toFinset] at hv
    exact lt_of_le_of_ne (hvsmax v (by simpa using hv.2)) (fun h => hv.1 (toLex.injective h))
  -- the box
  set D : Finset (Fin n → ℤ) := J.image fun v => v - vs with hDdef
  set d : ℕ := D.sup fun δ => Finset.univ.sup fun j => (δ j).natAbs with hd
  have hδd : ∀ δ ∈ D, ∀ j, |δ j| ≤ d := by
    intro δ hδ j
    have h1 : (δ j).natAbs ≤ Finset.univ.sup fun j => (δ j).natAbs :=
      Finset.le_sup (f := fun j => (δ j).natAbs) (Finset.mem_univ j)
    have h2 := Finset.le_sup (f := fun δ => Finset.univ.sup fun j => (δ j).natAbs) hδ
    rw [Int.abs_eq_natAbs]
    exact_mod_cast h1.trans h2
  set N : ℕ := (c + 1) * (2 * d * n) + 1 with hN
  set B : Finset (Fin n → ℤ) := Fintype.piFinset fun _ => Finset.Ico (0 : ℤ) N with hB
  set G : Finset (Fin n → ℤ) := B.filter fun u => ∀ j, (d : ℤ) ≤ u j ∧ u j < (N : ℤ) - d with hG
  -- every index of the box lies in the closure of the boundary
  have hstep : ∀ u ∈ G, ∀ δ ∈ D, u + δ ∈ B ∧ toLex (u + δ) < toLex u := by
    intro u hu δ hδ
    rw [hG, Finset.mem_filter] at hu
    refine ⟨?_, ?_⟩
    · rw [hB, Fintype.mem_piFinset]
      intro j
      have h1 := hδd δ hδ j
      have h2 := hu.2 j
      rw [abs_le] at h1
      simp only [Pi.add_apply, Finset.mem_Ico]
      constructor <;> linarith [h2.1, h2.2, h1.1, h1.2]
    · rw [hDdef, Finset.mem_image] at hδ
      obtain ⟨v, hv, rfl⟩ := hδ
      exact lex_lt_shift (hJlt v hv)
  have hclos : ∀ u ∈ B, u ∈ M.closure ((B \ G : Finset _) : Set (Fin n → ℤ)) := by
    suffices H : ∀ k, ∀ u ∈ B, (B.filter fun b => toLex b < toLex u).card = k →
        u ∈ M.closure ((B \ G : Finset _) : Set (Fin n → ℤ)) from
      fun u hu => H _ u hu rfl
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro u hu hk
      by_cases huG : u ∈ G
      · -- `Y u` is algebraic over the `Y (u + δ)`
        have h1 := hshift J vs (u - vs) halg
        rw [show vs + (u - vs) = u by abel] at h1
        have himg : (fun x => x + (u - vs)) '' (J : Set (Fin n → ℤ)) =
            (fun δ => u + δ) '' (D : Set (Fin n → ℤ)) := by
          ext x
          simp only [mem_image, Finset.mem_coe, hDdef, Finset.coe_image]
          constructor
          · rintro ⟨v, hv, rfl⟩; exact ⟨v - vs, ⟨v, hv, rfl⟩, by abel⟩
          · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩; exact ⟨v, hv, by abel⟩
        rw [himg] at h1
        have h2 : u ∈ M.closure ((fun δ => u + δ) '' (D : Set (Fin n → ℤ))) :=
          (mt_mem_closure_iff Y).2 h1
        refine M.closure_subset_closure_of_subset_closure ?_ h2
        rintro _ ⟨δ, hδ, rfl⟩
        obtain ⟨hB', hlt⟩ := hstep u huG δ hδ
        refine ih _ ?_ (u + δ) hB' rfl
        rw [← hk]
        refine Finset.card_lt_card ⟨fun b hb => ?_, fun h => ?_⟩
        · rw [Finset.mem_filter] at hb ⊢; exact ⟨hb.1, hb.2.trans hlt⟩
        · have := h (Finset.mem_filter.2 ⟨hB', hlt⟩)
          rw [Finset.mem_filter] at this
          exact lt_irrefl _ this.2
      · exact M.subset_closure _ (by simp [hM]) (Finset.mem_coe.2 (Finset.mem_sdiff.2 ⟨hu, huG⟩))
  -- a large unrelated subset of the box
  obtain ⟨V, hVB, hVcard, hVpair⟩ := exists_unrelated R hR c hc B
  have hVind : M.Indep (V : Set (Fin n → ℤ)) := (mt_indep_iff Y).2 (hdisj V hVpair)
  have hVle : V.card ≤ (B \ G).card := by
    have h1 : (V : Set (Fin n → ℤ)) ⊆ M.closure ((B \ G : Finset _) : Set (Fin n → ℤ)) :=
      fun u hu => hclos u (hVB hu)
    have h2 := hVind.eRk_eq_encard
    have h3 : M.eRk (V : Set (Fin n → ℤ)) ≤ M.eRk ((B \ G : Finset _) : Set (Fin n → ℤ)) := by
      have := M.eRk_mono h1
      rwa [M.eRk_closure_eq] at this
    have h4 := M.eRk_le_encard ((B \ G : Finset _) : Set (Fin n → ℤ))
    have := h2.symm.le.trans (h3.trans h4)
    rwa [Set.encard_coe_eq_coe_finsetCard, Set.encard_coe_eq_coe_finsetCard, Nat.cast_le] at this
  -- the boundary is small
  have hBG : (B \ G).card * N ≤ 2 * d * n * N ^ n := by
    have hsub : B \ G ⊆ Finset.univ.biUnion fun j : Fin n =>
        B.filter fun u => ¬ ((d : ℤ) ≤ u j ∧ u j < (N : ℤ) - d) := by
      intro u hu
      rw [Finset.mem_sdiff, hG, Finset.mem_filter] at hu
      push Not at hu
      obtain ⟨j, hj⟩ := hu.2 hu.1
      rw [Finset.mem_biUnion]
      refine ⟨j, Finset.mem_univ _, Finset.mem_filter.2 ⟨hu.1, fun h => ?_⟩⟩
      exact absurd (hj h.1) (not_le.2 h.2)
    have hj : ∀ j : Fin n, (B.filter fun u => ¬ ((d : ℤ) ≤ u j ∧ u j < (N : ℤ) - d)).card * N ≤
        2 * d * N ^ n := by
      intro j
      rw [hB, card_filter_coord j (fun x => ¬ ((d : ℤ) ≤ x ∧ x < N - d))]
      refine Nat.mul_le_mul_right _ ?_
      have : (Finset.Ico (0 : ℤ) N).filter (fun x => ¬ ((d : ℤ) ≤ x ∧ x < N - d)) ⊆
          Finset.Ico (0 : ℤ) d ∪ Finset.Ico ((N : ℤ) - d) N := by
        intro x hx
        simp only [Finset.mem_filter, Finset.mem_Ico, not_and_or, not_le, not_lt] at hx
        simp only [Finset.mem_union, Finset.mem_Ico]
        omega
      refine (Finset.card_le_card this).trans ((Finset.card_union_le _ _).trans ?_)
      simp only [Int.card_Ico]
      omega
    calc (B \ G).card * N ≤ (Finset.univ.biUnion fun j : Fin n =>
          B.filter fun u => ¬ ((d : ℤ) ≤ u j ∧ u j < (N : ℤ) - d)).card * N :=
          Nat.mul_le_mul_right _ (Finset.card_le_card hsub)
      _ ≤ (∑ j : Fin n, (B.filter fun u => ¬ ((d : ℤ) ≤ u j ∧ u j < (N : ℤ) - d)).card) * N :=
          Nat.mul_le_mul_right _ Finset.card_biUnion_le
      _ = ∑ j : Fin n, (B.filter fun u => ¬ ((d : ℤ) ≤ u j ∧ u j < (N : ℤ) - d)).card * N :=
          Finset.sum_mul _ _ _
      _ ≤ ∑ _j : Fin n, 2 * d * N ^ n := Finset.sum_le_sum fun j _ => hj j
      _ = 2 * d * n * N ^ n := by simp; ring
  have hBcard : B.card = N ^ n := by
    simp [hB, Fintype.card_piFinset, Int.card_Ico]
  -- the contradiction
  have hNpos : 0 < N ^ n := pow_pos (by omega) _
  have : N ^ n * N ≤ (c + 1) * (2 * d * n) * N ^ n := by
    calc N ^ n * N = B.card * N := by rw [hBcard]
      _ ≤ (c + 1) * V.card * N := Nat.mul_le_mul_right _ hVcard
      _ ≤ (c + 1) * (B \ G).card * N := by gcongr
      _ = (c + 1) * ((B \ G).card * N) := by ring
      _ ≤ (c + 1) * (2 * d * n * N ^ n) := Nat.mul_le_mul_left _ hBG
      _ = (c + 1) * (2 * d * n) * N ^ n := by ring
  have h2 : N ^ n * N ≤ N ^ n * ((c + 1) * (2 * d * n)) := by linarith
  have h3 := Nat.le_of_mul_le_mul_left h2 hNpos
  omega

end SemialgMoments.Shifts

end
