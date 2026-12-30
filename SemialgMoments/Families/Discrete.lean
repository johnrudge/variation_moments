module

public import SemialgMoments.Families.Choice
public import SemialgMoments.Families.Monotone
public import SemialgMoments.Families.Uniform
public import SemialgMoments.Families.SADeriv

/-!
# Discrete semialgebraic sets are finite, uniformly in families

* `finite_of_isolated`: a semialgebraic subset of `ℝⁿ` all of whose points are isolated is finite
  (induction on `n`: an infinite projection to the first coordinate contains an interval, over which
  a semialgebraic section is continuous somewhere, contradicting isolation).
* `uniform_finite_pi`: in a semialgebraic family of finite subsets of `ℝⁿ` the cardinalities are
  bounded (bound the projections to each coordinate by `uniform_finite`).
-/

@[expose] public section
noncomputable section

open Set Filter Topology Metric

namespace SemialgMoments.Families.OMin

open OAI.NumberTheory.Transcendence.Geo OAI.NumberTheory.Transcendence.Geo.SA

local notation "U" => (Set.univ : Set ℝ)

theorem dist_cons_cons {n : ℕ} (a : ℝ) (y y' : Fin n → ℝ) :
    dist (Fin.cons a y : Fin (n + 1) → ℝ) (Fin.cons a y') ≤ dist y y' := by
  refine (dist_pi_le_iff dist_nonneg).2 fun i => ?_
  refine Fin.cases ?_ (fun j => ?_) i
  · simp
  · simpa using dist_le_pi_dist y y' j

/-- **Discrete semialgebraic sets are finite.** -/
theorem finite_of_isolated : ∀ {n : ℕ} {S : Set (Fin n → ℝ)}, SA U (fun x => x ∈ S) →
    (∀ x ∈ S, ∃ ε > 0, ∀ y ∈ S, dist y x < ε → y = x) → S.Finite
  | 0, S, _, _ => Set.toFinite S
  | n + 1, S, hS, hiso => by
    set P : Set ℝ := {t | ∃ x ∈ S, x 0 = t} with hP
    have hPsa : SA U fun t => t ∈ P := by simp only [hP, Set.mem_ofPred_eq]; sadef
    by_cases hPf : P.Finite
    · have hfib : ∀ a ∈ P, {y : Fin n → ℝ | (Fin.cons a y : Fin (n + 1) → ℝ) ∈ S}.Finite :=
        fun a _ => by
          refine finite_of_isolated (by sadef) fun y hy => ?_
          obtain ⟨ε, hε, h⟩ := hiso _ hy
          refine ⟨ε, hε, fun y' hy' hd => ?_⟩
          have := h _ hy' (lt_of_le_of_lt (dist_cons_cons a y' y) hd)
          have := congrArg Fin.tail this
          simpa using this
      refine ((hPf.biUnion (t := fun a => (fun y : Fin n → ℝ => (Fin.cons a y : Fin (n + 1) → ℝ)) ''
        {y : Fin n → ℝ | (Fin.cons a y : Fin (n + 1) → ℝ) ∈ S})
        fun a ha => (hfib a ha).image _)).subset fun x hx => ?_
      refine mem_iUnion₂.2 ⟨x 0, ⟨x, hx, rfl⟩, Fin.tail x, ?_, Fin.cons_self_tail x⟩
      show (Fin.cons (x 0) (Fin.tail x) : Fin (n + 1) → ℝ) ∈ S
      rw [Fin.cons_self_tail]; exact hx
    · exfalso
      obtain ⟨c, d, hcd, hsub⟩ := exists_Ioo_subset_of_infinite hPsa hPf
      obtain ⟨s, hs, hspec⟩ := choice_fin (X := ℝ) (n + 1)
        (P := fun t x => x ∈ S ∧ x 0 = t) (by sadef)
      have hsP : ∀ t ∈ Ioo c d, s t ∈ S ∧ s t 0 = t := fun t ht => by
        obtain ⟨x, hx, hx0⟩ := hsub ht
        exact hspec t ⟨x, hx, hx0⟩
      obtain ⟨t₁, ht₁, hdiff⟩ := exists_differentiableAt (γ := s)
        (fun i => by have := hs; sadef) hcd
      obtain ⟨ε, hε, hεS⟩ := hiso _ (hsP t₁ ht₁).1
      obtain ⟨δ, hδ, hδc⟩ := Metric.continuousAt_iff.1 hdiff.continuousAt ε hε
      set t := t₁ + min δ (d - t₁) / 2 with ht
      have hm : 0 < min δ (d - t₁) := lt_min hδ (by linarith [ht₁.2])
      have htI : t ∈ Ioo c d := ⟨by linarith [ht₁.1], by linarith [min_le_right δ (d - t₁)]⟩
      have hdt : dist t t₁ < δ := by
        rw [Real.dist_eq, ht, add_sub_cancel_left, abs_of_pos (by positivity)]
        linarith [min_le_left δ (d - t₁)]
      have heq := hεS _ (hsP t htI).1 (hδc hdt)
      have h0 := congrFun heq 0
      rw [(hsP t htI).2, (hsP t₁ ht₁).2] at h0
      linarith

theorem ncard_le_prod_proj {n : ℕ} {F : Set (Fin n → ℝ)} (hF : F.Finite) :
    F.ncard ≤ ∏ i, ((fun x : Fin n → ℝ => x i) '' F).ncard := by
  classical
  have hpi : F ⊆ Set.pi univ fun i => (fun x : Fin n → ℝ => x i) '' F :=
    fun x hx i _ => ⟨x, hx, rfl⟩
  have hfin : ∀ i, ((fun x : Fin n → ℝ => x i) '' F).Finite := fun i => hF.image _
  have hT : Set.pi univ (fun i => (fun x : Fin n → ℝ => x i) '' F) =
      ((Fintype.piFinset fun i => (hfin i).toFinset : Finset (Fin n → ℝ)) : Set (Fin n → ℝ)) := by
    ext x; simp [Fintype.mem_piFinset]
  calc F.ncard ≤ (Set.pi univ fun i => (fun x : Fin n → ℝ => x i) '' F).ncard :=
        ncard_le_ncard hpi (by rw [hT]; exact Finset.finite_toSet _)
    _ = ∏ i, ((fun x : Fin n → ℝ => x i) '' F).ncard := by
        rw [hT, ncard_coe_finset, Fintype.card_piFinset]
        exact Finset.prod_congr rfl fun i _ => (ncard_eq_toFinset_card _ (hfin i)).symm

/-- **Uniform finiteness in `ℝⁿ`.** -/
theorem uniform_finite_pi {m n : ℕ} {R : (Fin m → ℝ) → (Fin n → ℝ) → Prop}
    (hR : SA U fun p : (Fin m → ℝ) × (Fin n → ℝ) => R p.1 p.2) :
    ∃ B : ℕ, ∀ v, {x | R v x}.Finite → {x | R v x}.ncard ≤ B := by
  have hb : ∀ i : Fin n, ∃ B : ℕ, ∀ v, {t | ∃ x, R v x ∧ x i = t}.Finite →
      {t | ∃ x, R v x ∧ x i = t}.ncard ≤ B := fun i =>
    uniform_finite (P := fun v t => ∃ x, R v x ∧ x i = t) (by sadef)
  choose B hB using hb
  refine ⟨∏ i, B i, fun v hv => (ncard_le_prod_proj hv).trans (Finset.prod_le_prod fun i _ => ?_)⟩
  have himg : (fun x : Fin n → ℝ => x i) '' {x | R v x} = {t | ∃ x, R v x ∧ x i = t} := by
    ext t; simp
  rw [himg]
  exact hB i v (by rw [← himg]; exact hv.image _)

end SemialgMoments.Families.OMin
