module

public import SemialgMoments.Families.HardtLocalSA

/-!
# From real parameters to the real algebraic numbers

Stage S10. **`Raw.param`**: a predicate definable with real parameters is a fibre of a predicate
definable without parameters (over the real algebraic numbers). With OAI's definable points
(`tuple_point`) this gives the transfer of the semialgebraic Hardt theorem to `𝕜 = ℝ ∩ ℚ̄`.
-/

@[expose] public section
noncomputable section

open Set Topology

namespace SemialgMoments.Families.OMin

open OAI.NumberTheory.Transcendence.Geo OAI.NumberTheory.Transcendence.Geo.SA

universe u

/-- **Parameter extraction.** -/
theorem Raw.param {k : Set ℝ} {X : Type u} [SACoord X] {p : X → Prop} (hp : Raw k p) :
    ∃ (N : ℕ) (c : Fin N → ℝ) (P : X × (Fin N → ℝ) → Prop), SA ∅ P ∧ ∀ x, p x ↔ P (x, c) := by
  induction hp with
  | @atom X _ r a b c hr ha hb hc =>
    cases hr with
    | param t ht =>
      refine ⟨1, fun _ => t, fun z => a z.1 = z.2 0, ?_, fun x => Iff.rfl⟩
      exact SA.real_eq (SA.pre_fst (SA.of_coord ha)) (by sadef)
    | eq => exact ⟨0, Fin.elim0, _, SA.pre_fst (Raw.atom .eq ha hb hc).sa, fun x => Iff.rfl⟩
    | lt => exact ⟨0, Fin.elim0, _, SA.pre_fst (Raw.atom .lt ha hb hc).sa, fun x => Iff.rfl⟩
    | add => exact ⟨0, Fin.elim0, _, SA.pre_fst (Raw.atom .add ha hb hc).sa, fun x => Iff.rfl⟩
    | mul => exact ⟨0, Fin.elim0, _, SA.pre_fst (Raw.atom .mul ha hb hc).sa, fun x => Iff.rfl⟩
    | zero => exact ⟨0, Fin.elim0, _, SA.pre_fst (Raw.atom .zero ha hb hc).sa, fun x => Iff.rfl⟩
    | one => exact ⟨0, Fin.elim0, _, SA.pre_fst (Raw.atom .one ha hb hc).sa, fun x => Iff.rfl⟩
  | @and X _ p q _ _ ih ij =>
    obtain ⟨N₁, c₁, P₁, hP₁, he₁⟩ := ih
    obtain ⟨N₂, c₂, P₂, hP₂, he₂⟩ := ij
    refine ⟨N₁ + N₂, Fin.append c₁ c₂, fun z => P₁ (z.1, fun i => z.2 (Fin.castAdd N₂ i)) ∧
      P₂ (z.1, fun i => z.2 (Fin.natAdd N₁ i)), by sadef, fun x => ?_⟩
    simp only [Fin.append_left, Fin.append_right]
    exact and_congr (he₁ x) (he₂ x)
  | @not X _ p _ ih =>
    obtain ⟨N, c, P, hP, he⟩ := ih
    exact ⟨N, c, fun z => ¬ P z, by sadef, fun x => (he x).not⟩
  | @ex X _ p _ ih =>
    obtain ⟨N, c, P, hP, he⟩ := ih
    refine ⟨N, c, fun z => ∃ y, P ((z.1, y), z.2), by sadef, fun x => ?_⟩
    exact exists_congr fun y => he (x, y)

theorem SA.param {k : Set ℝ} {X : Type u} [SACoord X] {p : X → Prop} (hp : SA k p) :
    ∃ (N : ℕ) (c : Fin N → ℝ) (P : X × (Fin N → ℝ) → Prop), SA ∅ P ∧ ∀ x, p x ↔ P (x, c) :=
  Raw.param hp.raw

variable {n : ℕ}

theorem continuousOn_iff_box {H : ℝ → (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ)}
    {D : Set (ℝ × (Fin (n + 1) → ℝ))} :
    ContinuousOn (fun z : ℝ × (Fin (n + 1) → ℝ) => H z.1 z.2) D ↔
      ∀ z ∈ D, ∀ ε : ℝ, ε > 0 → ∃ δ : ℝ, δ > 0 ∧ ∀ z' ∈ D, |z'.1 - z.1| < δ →
        (∀ i, |z'.2 i - z.2 i| < δ) → ∀ i, |H z'.1 z'.2 i - H z.1 z.2 i| < ε := by
  rw [Metric.continuousOn_iff]
  refine forall₂_congr fun z hz => forall₂_congr fun ε hε => ?_
  constructor
  · rintro ⟨δ, hδ, h⟩
    refine ⟨δ, hδ, fun z' hz' h1 h2 i => ?_⟩
    have hd : dist z' z < δ := by
      rw [Prod.dist_eq, max_lt_iff, Real.dist_eq]
      exact ⟨h1, (dist_pi_lt_iff hδ).2 fun i => by rw [Real.dist_eq]; exact h2 i⟩
    have := (dist_pi_lt_iff hε).1 (h z' hz' hd) i
    rwa [Real.dist_eq] at this
  · rintro ⟨δ, hδ, h⟩
    refine ⟨δ, hδ, fun z' hz' hd => ?_⟩
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq] at hd
    refine (dist_pi_lt_iff hε).2 fun i => ?_
    rw [Real.dist_eq]
    exact h z' hz' hd.1 (fun i => by
      have := (dist_pi_lt_iff hδ).1 hd.2 i; rwa [Real.dist_eq] at this) i

/-- **Hardt triviality over a set of parameters `k`.** If `S` and the `T i` are semialgebraic
over `k`, the trivialisation over `(0, b)` can be taken with `b` rational and semialgebraic
over `k`. -/
theorem hardt_k {k : Set ℝ} {S : Set (Fin (n + 1) → ℝ)} {ι : Type} [Finite ι]
    {T : ι → Set (Fin (n + 1) → ℝ)} (hS : IsCompact S) (hSsa : SA k fun x => x ∈ S)
    (hT : ∀ i, SA k fun x => x ∈ T i) :
    ∃ q : ℚ, 0 < q ∧ ∃ H : ℝ → (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ),
      TrivOn S T 0 q H ∧
        SA k fun p : (ℝ × (Fin (n + 1) → ℝ)) × (Fin (n + 1) → ℝ) =>
          p.1 ∈ dTr S 0 q ∧ H p.1.1 p.1.2 = p.2 := by
  classical
  obtain ⟨b₀, hb₀, H₀, hsa₀, hc₀, hH₀⟩ := hardt_sa hS hSsa.to_univ fun i => (hT i).to_univ
  obtain ⟨q, hq0, hqb⟩ := exists_rat_btwn hb₀
  set b : ℝ := (q : ℝ) with hbq
  have hT₀ : TrivOnSA S T 0 b₀ H₀ := by
    refine ⟨⟨hc₀, fun y hy h1 h2 => (hH₀ y hy h1 h2).1, ?_, ?_, ?_, ?_⟩, hsa₀⟩
    · exact fun y hy h1 h2 t ht1 ht2 => ((hH₀ y hy h1 h2).2 t ht1 ht2).1
    · exact fun y hy h1 h2 t ht1 ht2 => ((hH₀ y hy h1 h2).2 t ht1 ht2).2.1
    · exact fun y hy h1 h2 t ht1 ht2 => ((hH₀ y hy h1 h2).2 t ht1 ht2).2.2.1
    · exact fun y hy h1 h2 t ht1 ht2 => ((hH₀ y hy h1 h2).2 t ht1 ht2).2.2.2
  obtain ⟨hTr, hG⟩ := hT₀.mono hSsa.to_univ le_rfl hqb.le
  set D := dTr S 0 b
  obtain ⟨N, c, P, hP₀, he⟩ := SA.param hG
  have hP : SA k P := hP₀.of_empty
  have hD : SA k fun z => z ∈ D := by
    have hq : SA k fun _ : ℝ × (Fin (n + 1) → ℝ) => b := by sadef
    unfold D dTr; sadef
  -- the first-order conditions on the parameters
  set Good : (Fin N → ℝ) → Prop := fun d =>
    (∀ z : ℝ × (Fin (n + 1) → ℝ), z ∈ D → ∃ w, P ((z, w), d)) ∧
    (∀ z w, P ((z, w), d) → z ∈ D) ∧
    (∀ z w w', P ((z, w), d) → P ((z, w'), d) → w = w') ∧
    (∀ z, z ∈ D → ∀ ε : ℝ, ε > 0 → ∃ δ : ℝ, δ > 0 ∧ ∀ z', z' ∈ D → |z'.1 - z.1| < δ →
      (∀ i, |z'.2 i - z.2 i| < δ) → ∀ w w', P ((z, w), d) → P ((z', w'), d) →
        ∀ i, |w' i - w i| < ε) ∧
    (∀ y, y ∈ S → 0 < y 0 → y 0 < b → P (((y 0, y), y), d)) ∧
    (∀ y, y ∈ S → 0 < y 0 → y 0 < b → ∀ t : ℝ, 0 < t → t < b → ∀ w, P (((t, y), w), d) →
      w ∈ S ∧ w 0 = t ∧ P (((y 0, w), y), d) ∧ ∀ i, (w ∈ T i ↔ y ∈ T i)) with hGood
  have hGsa : SA k Good := by
    have hb : SA k fun _ : Fin N → ℝ => b := by sadef
    rw [hGood]; sadef
  have hR : ∀ z w, P ((z, w), c) ↔ z ∈ D ∧ H₀ z.1 z.2 = w := fun z w => (he (z, w)).symm
  have hDmem : ∀ y ∈ S, 0 < y 0 → y 0 < b → ∀ t : ℝ, 0 < t → t < b → (t, y) ∈ D :=
    fun y hy h1 h2 t ht1 ht2 => ⟨ht1, ht2, hy, h1, h2⟩
  have hc : Good c := by
    refine ⟨fun z hz => ⟨_, (hR z _).2 ⟨hz, rfl⟩⟩, fun z w h => ((hR z w).1 h).1,
      fun z w w' h h' => ((hR z w).1 h).2.symm.trans ((hR z w').1 h').2, fun z hz ε hε => ?_,
      fun y hy h1 h2 => (hR _ _).2 ⟨hDmem y hy h1 h2 _ h1 h2, hTr.self y hy h1 h2⟩,
      fun y hy h1 h2 t ht1 ht2 w hw => ?_⟩
    · obtain ⟨δ, hδ, h⟩ := continuousOn_iff_box.1 hTr.cont z hz ε hε
      refine ⟨δ, hδ, fun z' hz' h1 h2 w w' hw hw' i => ?_⟩
      rw [← ((hR z w).1 hw).2, ← ((hR z' w').1 hw').2]
      exact h z' hz' h1 h2 i
    · obtain ⟨-, rfl⟩ := (hR _ _).1 hw
      refine ⟨hTr.mem y hy h1 h2 t ht1 ht2, hTr.lev y hy h1 h2 t ht1 ht2, (hR _ _).2 ⟨?_,
        hTr.inv y hy h1 h2 t ht1 ht2⟩, hTr.pres y hy h1 h2 t ht1 ht2⟩
      have hl := hTr.lev y hy h1 h2 t ht1 ht2
      exact ⟨h1, h2, hTr.mem y hy h1 h2 t ht1 ht2, by simp only [hl]; exact ht1,
        by simp only [hl]; exact ht2⟩
  -- a parameter-free solution
  haveI : SA.QE := SA.QE.assembled
  obtain ⟨d, hd, hdc⟩ := tuple_point hGsa ⟨c, hc⟩
  obtain ⟨hex, hin, huniq, hcont, hself, hprop⟩ := hd
  set H : ℝ → (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) := fun t y =>
    if h : ∃ w, P (((t, y), w), d) then h.choose else y with hHdef
  have hHR : ∀ z ∈ D, P ((z, H z.1 z.2), d) := fun z hz => by
    have h : ∃ w, P (((z.1, z.2), w), d) := hex z hz
    simp only [hHdef, dite_eq_left h]; exact h.choose_spec
  have hHeq : ∀ z w, P ((z, w), d) → H z.1 z.2 = w := fun z w h =>
    huniq z _ _ (hHR z (hin z w h)) h
  have hq0' : (0 : ℝ) < q := hq0
  refine ⟨q, by exact_mod_cast hq0', H, ⟨?_, fun y hy h1 h2 => hHeq _ _ (hself y hy h1 h2), ?_, ?_, ?_, ?_⟩, ?_⟩
  · refine continuousOn_iff_box.2 fun z hz ε hε => ?_
    obtain ⟨δ, hδ, h⟩ := hcont z hz ε hε
    exact ⟨δ, hδ, fun z' hz' h1 h2 i => h z' hz' h1 h2 _ _ (hHR z hz) (hHR z' hz') i⟩
  · exact fun y hy h1 h2 t ht1 ht2 =>
      (hprop y hy h1 h2 t ht1 ht2 _ (hHR _ (hDmem y hy h1 h2 t ht1 ht2))).1
  · exact fun y hy h1 h2 t ht1 ht2 =>
      (hprop y hy h1 h2 t ht1 ht2 _ (hHR _ (hDmem y hy h1 h2 t ht1 ht2))).2.1
  · exact fun y hy h1 h2 t ht1 ht2 =>
      hHeq _ _ (hprop y hy h1 h2 t ht1 ht2 _ (hHR _ (hDmem y hy h1 h2 t ht1 ht2))).2.2.1
  · exact fun y hy h1 h2 t ht1 ht2 =>
      (hprop y hy h1 h2 t ht1 ht2 _ (hHR _ (hDmem y hy h1 h2 t ht1 ht2))).2.2.2
  · have hdd : SA k fun _ : (ℝ × (Fin (n + 1) → ℝ)) × (Fin (n + 1) → ℝ) => d := SA.const hdc
    have h1 := hP.comp (SA.prod_mk SA.self hdd)
    refine h1.congr' fun p => ?_
    constructor
    · intro h; exact ⟨hin _ _ h, hHeq _ _ h⟩
    · rintro ⟨hp, he'⟩
      have h2 := hHR _ hp
      rw [he'] at h2
      exact h2


/-- **Hardt triviality over the real algebraic numbers.** If `S` and the `T i` are semialgebraic
without parameters, the trivialisation over `(0, b)` can be taken with `b` rational and
semialgebraic without parameters. -/
theorem hardt_alg {S : Set (Fin (n + 1) → ℝ)} {ι : Type} [Finite ι]
    {T : ι → Set (Fin (n + 1) → ℝ)} (hS : IsCompact S) (hSsa : SA ∅ fun x => x ∈ S)
    (hT : ∀ i, SA ∅ fun x => x ∈ T i) :
    ∃ q : ℚ, 0 < q ∧ ∃ H : ℝ → (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ),
      TrivOn S T 0 q H ∧
        SA ∅ fun p : (ℝ × (Fin (n + 1) → ℝ)) × (Fin (n + 1) → ℝ) =>
          p.1 ∈ dTr S 0 q ∧ H p.1.1 p.1.2 = p.2 :=
  hardt_k hS hSsa hT

end SemialgMoments.Families.OMin
