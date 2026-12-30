module

public import SemialgMoments.New.PlanarGreenRep
public import SemialgMoments.New.PlanarGreenRank
public import SemialgMoments.New.PlanarGreenFTC

/-!
# Fibrewise integration over a bounded planar semialgebraic set

For a bounded semialgebraic `S ⊆ ℝ²` the fibres `S_x` are locally constant off a finite set of
"break points", of cardinality bounded uniformly in `x` (`exists_brk_bound`); the break point of
rank `k` is a semialgebraic function `yk S k` of `x` (`sa_yk`).  Hence, by Fubini and the
fundamental theorem of calculus on the fibres, for semialgebraic continuous `φ, q`,
`m ↦ ∫_S ∂_t (φ^m q)` is the moment sequence of a one-variable semialgebraic pair
(`oneVarRep_fiber`, `oneVarRep_fiber_swap`).
-/

open MeasureTheory Set Filter Topology
open OAI.NumberTheory.Transcendence

@[expose] public section
noncomputable section

namespace SemialgMoments.Planar

open Problem26

/-- The fibre of a planar set over `x`. -/
def fib (S : Set (ℝ × ℝ)) (x : ℝ) : Set ℝ := {t | (x, t) ∈ S}

theorem jump_norm_le (A : Set ℝ) (t : ℝ) : ‖jump A t‖ ≤ 1 := by
  unfold jump; split_ifs <;> simp

theorem brk_bound {A : Set ℝ} {R : ℝ} (hA : ∀ u ∈ A, |u| ≤ R) {t : ℝ} (h : Brk A t) :
    |t| ≤ R ∧ A.Nonempty := by
  constructor
  · by_contra hlt
    rw [not_le] at hlt
    apply h
    refine ⟨|t| - R, by linarith, fun u hu => ?_⟩
    have hu' : R < |u| := by
      have := abs_sub_abs_le_abs_sub t u
      rw [abs_sub_comm] at this
      linarith
    exact iff_of_false (fun hm => absurd (hA u hm) (not_le.2 hu'))
      (fun hm => absurd (hA t hm) (not_le.2 hlt))
  · by_contra hne
    rw [Set.not_nonempty_iff_eq_empty] at hne
    apply h
    exact ⟨1, one_pos, fun u _ => by simp [hne]⟩

/-! ## Uniform finiteness of the break points of the fibres -/

theorem exists_brk_bound {S : Set (ℝ × ℝ)} (hS : Geo.SA ∅ (fun p : ℝ × ℝ => p ∈ S)) :
    ∃ K : ℕ, ∀ x : ℝ, ∃ D : Finset ℝ, D.card ≤ K ∧ ∀ t, Brk (fib S x) t ↔ t ∈ D := by
  classical
  have h : Geo.SA ∅ (fun v : Fin 2 → ℝ => (v 0, v 1) ∈ S) := by sadef
  obtain ⟨tests, ht⟩ := (h.qf_empty (Int.castRingHom ℝ)).curve
    (Polynomial.C : ℤ →+* Polynomial ℤ) ![Polynomial.C Polynomial.X, Polynomial.X]
  refine ⟨∑ f ∈ tests, f.natDegree, fun x => ?_⟩
  set g : Polynomial ℤ →+* ℝ := Polynomial.eval₂RingHom (Int.castRingHom ℝ) x with hg
  have hgC : ∀ r : ℤ, g (Polynomial.C r) = Int.castRingHom ℝ r := fun r => by simp [g]
  set D0 : Finset ℝ := tests.biUnion fun f => (f.map g).roots.toFinset with hD0
  have hcard : D0.card ≤ ∑ f ∈ tests, f.natDegree :=
    Finset.card_biUnion_le.trans (Finset.sum_le_sum fun f _ =>
      (Multiset.toFinset_card_le _).trans
        ((Polynomial.card_roots' _).trans Polynomial.natDegree_map_le))
  refine ⟨D0.filter (fun t => Brk (fib S x) t), (Finset.card_filter_le _ _).trans hcard,
    fun t => ?_⟩
  simp only [Finset.mem_filter]
  refine ⟨fun hb => ⟨?_, hb⟩, fun h => h.2⟩
  rcases ht g hgC t with h1 | ⟨f, hf, hne, hroot⟩
  · exfalso
    apply hb
    have h2 : ∀ᶠ y in 𝓝 t, ((x, t) ∈ S ↔ (x, y) ∈ S) := by
      refine h1.mono fun y hy => ?_
      simpa [g] using hy
    obtain ⟨ε, hε, h3⟩ := Metric.eventually_nhds_iff.1 h2
    exact ⟨ε, hε, fun u hu => (h3 (by rwa [Real.dist_eq])).symm⟩
  · refine Finset.mem_biUnion.2 ⟨f, hf, ?_⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot, Polynomial.eval_map]
    exact hroot

/-! ## Definability -/

section SA

variable {S : Set (ℝ × ℝ)}

theorem sa_brk (hS : Geo.SA ∅ (fun p : ℝ × ℝ => p ∈ S)) :
    Geo.SA ∅ (fun p : ℝ × ℝ => Brk (fib S p.1) p.2) := by
  simp only [Brk, fib, Set.mem_ofPred_eq]
  sadef

theorem sa_jump (hS : Geo.SA ∅ (fun p : ℝ × ℝ => p ∈ S)) :
    Geo.SA ∅ (fun p : ℝ × ℝ => jump (fib S p.1) p.2) := by
  have hL : Geo.SA ∅ (fun p : ℝ × ℝ => LeftFull (fib S p.1) p.2) := by
    simp only [LeftFull, fib, Set.mem_ofPred_eq]
    sadef
  have hR : Geo.SA ∅ (fun p : ℝ × ℝ => RightFull (fib S p.1) p.2) := by
    simp only [RightFull, fib, Set.mem_ofPred_eq]
    sadef
  have h1 : Geo.SA ∅ (fun _ : ℝ × ℝ => (1 : ℂ)) := sa_qbar (one_mem _)
  have h0 : Geo.SA ∅ (fun _ : ℝ × ℝ => (0 : ℂ)) := sa_qbar (zero_mem _)
  unfold jump
  sadef

theorem sa_rk {T : ℝ × ℝ → Prop} (hT : Geo.SA ∅ T) (k : ℕ) :
    Geo.SA ∅ (fun p : ℝ × ℝ => Rk (fun t => T (p.1, t)) k p.2) := by
  induction k with
  | zero => simp only [Rk]; sadef
  | succ k ih =>
    simp only [Rk]
    sadef

/-- there is a break point of rank `k` in the fibre over `x`. -/
def exk (S : Set (ℝ × ℝ)) (k : ℕ) (x : ℝ) : Prop := ∃ t, Rk (Brk (fib S x)) k t

open Classical in
/-- the break point of rank `k` of the fibre over `x` (or `0`). -/
def yk (S : Set (ℝ × ℝ)) (k : ℕ) (x : ℝ) : ℝ := if h : exk S k x then Classical.choose h else 0

theorem sa_rkS (hS : Geo.SA ∅ (fun p : ℝ × ℝ => p ∈ S)) (k : ℕ) :
    Geo.SA ∅ (fun p : ℝ × ℝ => Rk (Brk (fib S p.1)) k p.2) :=
  sa_rk (sa_brk hS) k

theorem sa_exk (hS : Geo.SA ∅ (fun p : ℝ × ℝ => p ∈ S)) (k : ℕ) : Geo.SA ∅ (exk S k) := by
  have := sa_rkS hS k
  unfold exk
  sadef

theorem rk_imp {T : ℝ → Prop} {k : ℕ} {t : ℝ} (h : Rk T k t) : T t := by
  cases k with
  | zero => exact h.1
  | succ k => exact h.1

theorem sa_yk (hS : Geo.SA ∅ (fun p : ℝ × ℝ => p ∈ S)) (k : ℕ) : Geo.SA ∅ (yk S k) := by
  have h1 := sa_rkS hS k
  have h2 := sa_exk hS k
  refine Geo.SA.of_iff (fun x y => Rk (Brk (fib S x)) k y ∨ (¬ exk S k x ∧ y = 0)) (by sadef)
    fun x y => ?_
  obtain ⟨K, hK⟩ := exists_brk_bound hS
  obtain ⟨D, -, hD⟩ := hK x
  unfold yk
  by_cases h : exk S k x
  · rw [dite_eq_left h]
    have hc := Classical.choose_spec h
    constructor
    · rintro rfl; exact Or.inl hc
    · rintro (h' | ⟨h', -⟩)
      · exact rk_unique hD hc h'
      · exact absurd h h'
  · rw [dite_eq_right h]
    constructor
    · rintro rfl; exact Or.inr ⟨h, rfl⟩
    · rintro (h' | ⟨-, rfl⟩)
      · exact absurd ⟨y, h'⟩ h
      · rfl

theorem measurable_of_sa_real {h : ℝ → ℂ} (hh : Geo.SA ∅ h) : Measurable h := by
  have h1 : Geo.SA ∅ (fun v : Fin 1 → ℝ => h (v 0)) := hh.comp (Geo.SA.self.app _)
  have h2 := measurable_of_sa h1
  have : h = (fun v : Fin 1 → ℝ => h (v 0)) ∘ (fun x _ => x) := rfl
  rw [this]
  exact h2.comp (measurable_pi_iff.2 fun _ => measurable_id)

theorem measurableSet_of_sa (hS : Geo.SA ∅ (fun p : ℝ × ℝ => p ∈ S)) : MeasurableSet S := by
  have h : Geo.SA ∅ (fun v : Fin 2 → ℝ => (v 0, v 1) ∈ S) := by sadef
  have h1 : MeasurableSet {v : Fin 2 → ℝ | (v 0, v 1) ∈ S} := h.qf.measurableSet
  have h2 : S = (fun p : ℝ × ℝ => ![p.1, p.2]) ⁻¹' {v : Fin 2 → ℝ | (v 0, v 1) ∈ S} := by
    ext p; simp
  rw [h2]
  refine h1.preimage (measurable_pi_iff.2 fun i => ?_)
  fin_cases i
  · exact measurable_fst
  · exact measurable_snd

end SA

/-! ## The fibre lemma -/

/-- **Fibrewise FTC.**  For a bounded semialgebraic `S ⊆ ℝ²` and semialgebraic continuous
`φ, q`, the sequence `m ↦ ∫_S ∂_t (φ^m q)` is the moment sequence of a one-variable pair. -/
theorem oneVarRep_fiber {S : Set (ℝ × ℝ)} (hS : Geo.SA ∅ (fun p : ℝ × ℝ => p ∈ S))
    {R : ℝ} (hR : ∀ x t, (x, t) ∈ S → |x| ≤ R ∧ |t| ≤ R) {φ q : ℝ × ℝ → ℂ}
    (hφ : Geo.SA ∅ φ) (hq : Geo.SA ∅ q) (hφc : Continuous φ) (hqc : Continuous q)
    {G' : ℕ → ℝ × ℝ → ℂ} (hG' : ∀ m, Continuous (G' m))
    (hd : ∀ m x t, HasDerivAt (fun t => φ (x, t) ^ m * q (x, t)) (G' m (x, t)) t) :
    OneVarRep (fun m => ∫ p in S, G' m p) := by
  classical
  have hSm := measurableSet_of_sa hS
  have hball : S ⊆ Metric.closedBall (0 : ℝ × ℝ) R := by
    rintro ⟨x, t⟩ h
    rw [mem_closedBall_zero_iff, Prod.norm_def]
    exact max_le (hR x t h).1 (hR x t h).2
  obtain ⟨K, hK⟩ := exists_brk_bound hS
  choose D hDc hD using hK
  set fk : ℕ → ℝ → ℂ := fun k x => φ (x, yk S k x) with hfk
  set gk : ℕ → ℝ → ℂ := fun k x =>
    if exk S k x then jump (fib S x) (yk S k x) * q (x, yk S k x) else 0 with hgk
  have hfib_meas : ∀ x, MeasurableSet (fib S x) := fun x =>
    hSm.preimage (measurable_prodMk_left (x := x))
  have hfib_bdd : ∀ x, Bornology.IsBounded (fib S x) := fun x =>
    (Metric.isBounded_closedBall (x := (0 : ℝ)) (r := R)).subset fun t ht => by
      rw [mem_closedBall_zero_iff]; exact (hR x t ht).2
  have key : ∀ m x, ∫ t in fib S x, G' m (x, t) = ∑ k ∈ Finset.range K, fk k x ^ m * gk k x := by
    intro m x
    rw [integral_deriv_eq_sum_jump (hfib_meas x) (hfib_bdd x) (fun t ht => (hD x t).1 ht)
      (hd m x) ((hG' m).comp (Continuous.prodMk_right x)), sum_eq_sum_rk (hD x) (hDc x)]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [hfk, hgk]
    by_cases h : exk S k x
    · have h' : ∃ t, Rk (Brk (fib S x)) k t := h
      rw [dite_eq_left h', ite_eq_left h]
      have : yk S k x = Classical.choose h' := by unfold yk; rw [dite_eq_left h]
      rw [this]; ring
    · have h' : ¬ ∃ t, Rk (Brk (fib S x)) k t := h
      rw [dite_eq_right h', ite_eq_right h, mul_zero]
  have hex : ∀ k x, exk S k x → |x| ≤ R ∧ |yk S k x| ≤ R := by
    intro k x h
    have hy : yk S k x = Classical.choose h := by unfold yk; rw [dite_eq_left h]
    have hb := rk_imp (Classical.choose_spec h)
    rw [← hy] at hb
    obtain ⟨h1, ⟨u, hu⟩⟩ := brk_bound (fun u hu => (hR x u hu).2) hb
    exact ⟨(hR x u hu).1, h1⟩
  have sfk : ∀ k, Geo.SA ∅ (fk k) := fun k => by
    have hy := sa_yk hS k
    simp only [hfk]; sadef
  have sgk : ∀ k, Geo.SA ∅ (gk k) := fun k => by
    have hy := sa_yk hS k
    have he := sa_exk hS k
    have hj : Geo.SA ∅ (fun x => jump (fib S x) (yk S k x)) :=
      (sa_jump hS).comp (Geo.SA.prod_mk Geo.SA.self hy)
    simp only [hgk]; sadef
  have hint : ∀ k m, Integrable (fun x => fk k x ^ m * gk k x) := by
    intro k m
    have hsa : Geo.SA ∅ (fun x => fk k x ^ m * gk k x) := by
      have h1 := sfk k
      have h2 := sgk k
      sadef
    obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℝ × ℝ) R).exists_bound_of_continuousOn
      (f := fun p => φ p ^ m * q p) ((hφc.pow m).mul hqc).continuousOn
    have hbd : Integrable ((Icc (-R) R).indicator fun _ : ℝ => |C|) :=
      (continuous_const.integrableOn_Icc).integrable_indicator measurableSet_Icc
    refine hbd.mono' (measurable_of_sa_real hsa).aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    by_cases h : exk S k x
    · obtain ⟨h1, h2⟩ := hex k x h
      have hx : x ∈ Icc (-R) R := abs_le.1 h1
      have hp : (x, yk S k x) ∈ Metric.closedBall (0 : ℝ × ℝ) R := by
        rw [mem_closedBall_zero_iff, Prod.norm_def]; exact max_le h1 h2
      rw [Set.indicator_of_mem hx]
      simp only [hfk, hgk, ite_eq_left h]
      calc ‖φ (x, yk S k x) ^ m * (jump (fib S x) (yk S k x) * q (x, yk S k x))‖
          = ‖jump (fib S x) (yk S k x)‖ * ‖φ (x, yk S k x) ^ m * q (x, yk S k x)‖ := by
            simp only [norm_mul]; ring
        _ ≤ 1 * C := mul_le_mul (jump_norm_le _ _) (hC _ hp) (norm_nonneg _) zero_le_one
        _ ≤ |C| := by rw [one_mul]; exact le_abs_self C
    · simp only [hgk, ite_eq_right h, mul_zero, norm_zero]
      exact Set.indicator_nonneg (fun _ _ => abs_nonneg C) x
  have fub : ∀ m, ∫ p in S, G' m p = ∫ x, ∫ t in fib S x, G' m (x, t) := by
    intro m
    have hint : Integrable (S.indicator (G' m)) := by
      rw [integrable_indicator_iff hSm]
      exact ((hG' m).continuousOn.integrableOn_compact (isCompact_closedBall 0 R)).mono_set hball
    rw [← integral_indicator hSm, Measure.volume_eq_prod, integral_prod _ hint]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only
    rw [← integral_indicator (hfib_meas x)]
    rfl
  refine (OneVarRep.sum (Finset.range K) fun k _ =>
    OneVarRep.real (sfk k) (sgk k) (hint k)).congr fun m => ?_
  rw [fub m, ← integral_finsetSum _ fun k _ => hint k m]
  exact integral_congr_ae (Eventually.of_forall fun x => (key m x).symm)

/-- The same with the roles of the two coordinates exchanged. -/
theorem oneVarRep_fiber_swap {S : Set (ℝ × ℝ)} (hS : Geo.SA ∅ (fun p : ℝ × ℝ => p ∈ S))
    {R : ℝ} (hR : ∀ x t, (x, t) ∈ S → |x| ≤ R ∧ |t| ≤ R) {φ q : ℝ × ℝ → ℂ}
    (hφ : Geo.SA ∅ φ) (hq : Geo.SA ∅ q) (hφc : Continuous φ) (hqc : Continuous q)
    {G' : ℕ → ℝ × ℝ → ℂ} (hG' : ∀ m, Continuous (G' m))
    (hd : ∀ m x t, HasDerivAt (fun x => φ (x, t) ^ m * q (x, t)) (G' m (x, t)) x) :
    OneVarRep (fun m => ∫ p in S, G' m p) := by
  have h := oneVarRep_fiber (S := Prod.swap ⁻¹' S) (R := R)
    (φ := fun p => φ p.swap) (q := fun p => q p.swap) (G' := fun m p => G' m p.swap)
    (by simp only [Set.mem_preimage]; sadef) (fun x t h => (hR t x h).symm)
    (by sadef) (by sadef) (hφc.comp continuous_swap) (hqc.comp continuous_swap)
    (fun m => (hG' m).comp continuous_swap) (fun m x t => hd m t x)
  refine h.congr fun m => ?_
  exact (Measure.measurePreserving_swap (μ := (volume : Measure ℝ))
    (ν := (volume : Measure ℝ))).setIntegral_preimage_emb
    MeasurableEquiv.prodComm.measurableEmbedding (G' m) S

end SemialgMoments.Planar

end
end
