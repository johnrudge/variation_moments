module

public import SemialgMoments.Families.LiftProof
public import SemialgMoments.New.AlgGen1

/-!
# Lemma lift with an algebraic rational part

`liftHypQ n`: the moment series of a presentation of dimension at most `n` is, near `t = 0`,
`Σ_k c_k / (1 - u_k t) + Σ_j t⁻¹ ∫_{σ_j} ω_{1/t}` with `c_k, u_k ∈ ℚ̄` (the terms of dimension
`0`, whose data are semialgebraic constants over `∅`, hence algebraic) and cube data of dimension
at most `n`.  (`LiftHyp` forgets that the rational part has algebraic coefficients.)
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Topology Set Metric
open OAI.NumberTheory.Transcendence Geo Rect Problem26

namespace SemialgMoments.LiftProof

open SemialgMoments.ArithVar SemialgMoments.ArithVar.VarN SemialgMoments.LiftCube

/-- The target form, with an algebraic rational part. -/
def LiftFormQ (n : ℕ) (F : ℂ → ℂ) : Prop :=
  ∃ (J : ℕ) (𝔇 : Fin J → CubeDatum) (K : ℕ) (c u : Fin K → ℂ), (∀ k, c k ∈ KZ.Qbar) ∧
    (∀ k, u k ∈ KZ.Qbar) ∧ (∀ j, (𝔇 j).q + 1 ≤ n) ∧ (∀ j, (𝔇 j).Alg) ∧
    ∀ᶠ t in 𝓝[≠] (0 : ℂ), F t = (∑ k, c k / (1 - u k * t)) + ∑ j, tper t (𝔇 j)

theorem LiftFormQ.congr {n : ℕ} {F F' : ℂ → ℂ} (h : LiftFormQ n F) (he : F =ᶠ[𝓝[≠] 0] F') :
    LiftFormQ n F' := by
  obtain ⟨J, 𝔇, K, c, u, hc, hu, hq, ha, hF⟩ := h
  exact ⟨J, 𝔇, K, c, u, hc, hu, hq, ha, by filter_upwards [hF, he] with t h1 h2; rw [← h2, h1]⟩

theorem liftFormQ_zero (n : ℕ) : LiftFormQ n fun _ => 0 :=
  ⟨0, Fin.elim0, 0, Fin.elim0, Fin.elim0, fun k => k.elim0, fun k => k.elim0, fun j => j.elim0,
    fun j => j.elim0, Eventually.of_forall fun t => by simp⟩

theorem LiftFormQ.add {n : ℕ} {F F' : ℂ → ℂ} (h : LiftFormQ n F) (h' : LiftFormQ n F') :
    LiftFormQ n fun t => F t + F' t := by
  obtain ⟨J, 𝔇, K, c, u, hc, hu, hq, ha, hF⟩ := h
  obtain ⟨J', 𝔇', K', c', u', hc', hu', hq', ha', hF'⟩ := h'
  refine ⟨J + J', Fin.append 𝔇 𝔇', K + K', Fin.append c c', Fin.append u u', fun k => ?_,
    fun k => ?_, fun j => ?_, fun j => ?_, ?_⟩
  · induction k using Fin.addCases with
    | left k => simp only [Fin.append_left]; exact hc k
    | right k => simp only [Fin.append_right]; exact hc' k
  · induction k using Fin.addCases with
    | left k => simp only [Fin.append_left]; exact hu k
    | right k => simp only [Fin.append_right]; exact hu' k
  · induction j using Fin.addCases with
    | left j => simp only [Fin.append_left]; exact hq j
    | right j => simp only [Fin.append_right]; exact hq' j
  · induction j using Fin.addCases with
    | left j => simp only [Fin.append_left]; exact ha j
    | right j => simp only [Fin.append_right]; exact ha' j
  · filter_upwards [hF, hF'] with t h1 h2
    rw [h1, h2, Fin.sum_univ_add, Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right]
    ring

theorem liftFormQ_sum {n : ℕ} {ι : Type*} (s : Finset ι) {F : ι → ℂ → ℂ}
    (h : ∀ i ∈ s, LiftFormQ n (F i)) : LiftFormQ n fun t => ∑ i ∈ s, F i t := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (liftFormQ_zero n).congr (Eventually.of_forall fun t => by simp)
  | insert a s ha ih =>
    have := (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
    exact this.congr (Eventually.of_forall fun t => by simp [Finset.sum_insert ha])

theorem liftFormQ_piece {n q : ℕ} (hN : q + 1 ≤ n) (G : Fin 4 → BoxSpace (q + 1) → ℝ)
    (hG : ∀ i, Gate (G i)) : LiftFormQ n (pF G) := by
  obtain ⟨L⟩ := exists_gateLift q G hG
  refine ⟨1, fun _ => L.datum, 0, Fin.elim0, Fin.elim0, fun k => k.elim0, fun k => k.elim0,
    fun _ => hN, fun _ => L.datum_alg, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with t ht
  simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add, Finset.univ_unique,
    Finset.sum_singleton, tper]
  rw [L.per_eq, ← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Icc fun x _ =>
    (inv_mul_div_inv_sub ht _ _).symm

theorem integral_fin_zero' (h : (Fin 0 → ℝ) → ℂ) : ∫ x, h x = h 0 := by
  rw [MeasureTheory.volume_pi, Measure.pi_of_empty _ 0, integral_dirac]

theorem qbar_of_fin_zero {f : (Fin 0 → ℝ) → ℂ} (hf : Geo.SA ∅ f) : f 0 ∈ KZ.Qbar := by
  obtain ⟨y, -, hy⟩ := (Geo.SA.dense_const ∅ (Fin 0 → ℝ)).inter_open_nonempty univ isOpen_univ
    ⟨0, trivial⟩
  have e : f 0 = f y := congrArg f (Subsingleton.elim _ _)
  rw [e]
  exact mem_algebraicClosure_iff.mpr (Geo.SA.const_complex_empty_iff.mp (hf.comp hy))

/-- **One term.** -/
theorem term_liftQ {N n : ℕ} (hN : N ≤ n) (f g : (Fin N → ℝ) → ℂ) (hf : Geo.SA ∅ f)
    (hg : Geo.SA ∅ g) (hint : ∀ m : ℕ, Integrable fun x => f x ^ m * g x) :
    ∃ F : ℂ → ℂ, LiftFormQ n F ∧
      ∀ᶠ t in 𝓝 (0 : ℂ), HasSum (fun m : ℕ => (∫ x, f x ^ m * g x) * t ^ m) (F t) := by
  cases N with
  | zero =>
    refine ⟨fun t => g 0 / (1 - f 0 * t), ⟨0, Fin.elim0, 1, fun _ => g 0, fun _ => f 0,
      fun _ => qbar_of_fin_zero hg, fun _ => qbar_of_fin_zero hf, fun j => j.elim0,
      fun j => j.elim0, Eventually.of_forall fun t => by simp⟩, ?_⟩
    have hc : ContinuousAt (fun t : ℂ => ‖f 0 * t‖) 0 := by fun_prop
    filter_upwards [hc.eventually_lt continuousAt_const (by simp : ‖f 0 * (0 : ℂ)‖ < 1)]
      with t ht
    have := (hasSum_geometric_of_norm_lt_one ht).mul_left (g 0)
    convert this using 1
    · funext m
      simp only [integral_fin_zero']
      ring
    · rw [div_eq_mul_inv]
  | succ q =>
    obtain ⟨r, G, hG, hX⟩ := LiftGate.gateDecomp (q + 1) f g hf hg hint
    have hm : ∀ m : ℕ, ∫ x, f x ^ m * g x =
        ∑ k, ∫ x in Icc (0 : Fin (q + 1) → ℝ) 1, pu (G k) x ^ m * pb (G k) x := fun m =>
      (hX (· ^ m) (continuous_pow m).measurable fun R => ⟨max R 0 ^ m, fun s hs => by
        rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hs.trans (le_max_left _ _)) m⟩).2
    refine ⟨fun t => ∑ k, pF (G k) t, liftFormQ_sum _ fun k _ => liftFormQ_piece hN (G k) (hG k),
      ?_⟩
    have hev : ∀ᶠ t in 𝓝 (0 : ℂ), ∀ k, HasSum
        (fun m : ℕ => (∫ x in Icc (0 : Fin (q + 1) → ℝ) 1, pu (G k) x ^ m * pb (G k) x) * t ^ m)
        (pF (G k) t) := by
      rw [eventually_all]; intro k
      exact hasSum_piece (G k) (hG k)
    filter_upwards [hev] with t ht
    simp only [hm, Finset.sum_mul]
    exact hasSum_sum fun k _ => ht k

/-- Lemma lift with an algebraic rational part. -/
def LiftHypQ (n : ℕ) : Prop :=
  ∀ M : ℕ → ℂ, HasPres n M →
    ∃ (J : ℕ) (𝔇 : Fin J → CubeDatum) (K : ℕ) (c u : Fin K → ℂ), (∀ k, c k ∈ KZ.Qbar) ∧
      (∀ k, u k ∈ KZ.Qbar) ∧ (∀ j, (𝔇 j).q + 1 ≤ n) ∧ (∀ j, (𝔇 j).Alg) ∧
      ∀ᶠ t in 𝓝[≠] (0 : ℂ), ∑' m, M m * t ^ m =
        (∑ k, c k / (1 - u k * t)) + ∑ j, t⁻¹ * (𝔇 j).per (𝔇 j).σc t⁻¹

/-- **Lemma lift with an algebraic rational part**, unconditionally. -/
theorem liftHypQ (n : ℕ) : LiftHypQ n := by
  intro M ⟨P, hPN, hPM⟩
  have hterm := fun i => term_liftQ (hPN i) (P.f i) (P.g i)
    (semialgFun_iff.1 (P.semialg_f i)) (semialgFun_iff.1 (P.semialg_g i)) (P.integrable i)
  choose F hF hS using hterm
  have hLF : LiftFormQ n fun t => ∑ i, F i t := liftFormQ_sum _ fun i _ => hF i
  obtain ⟨J, 𝔇, K, c, u, hc, hu, hq, ha, hFe⟩ := hLF
  refine ⟨J, 𝔇, K, c, u, hc, hu, hq, ha, ?_⟩
  have hev : ∀ᶠ t in 𝓝 (0 : ℂ), ∀ i, HasSum
      (fun m : ℕ => (∫ x, P.f i x ^ m * P.g i x) * t ^ m) (F i t) := by
    rw [eventually_all]; exact hS
  filter_upwards [hFe, hev.filter_mono nhdsWithin_le_nhds] with t h1 h2
  have hs : HasSum (fun m => M m * t ^ m) (∑ i, F i t) := by
    have e : ∀ m, M m * t ^ m = ∑ i, (∫ x, P.f i x ^ m * P.g i x) * t ^ m := fun m => by
      rw [← hPM m, SemialgPair.moment, Finset.sum_mul]
    simp only [e]
    exact hasSum_sum fun i _ => h2 i
  rw [hs.tsum_eq, h1]
  simp only [tper]

end SemialgMoments.LiftProof
