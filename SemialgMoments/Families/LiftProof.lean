module

public import SemialgMoments.Families.LiftCube

/-!
# `LiftHyp`, unconditionally

**`liftHyp n : LiftHyp n`** for every `n`, hence (with `TubeOps.varInclusion_all_of_lift`)
**`varInclusion_all : ∀ n, VarInclusion n`**.

The moment series of a presentation is a finite sum of `∫_{[0,1]^N} b / (1 - t u)` over gate
pieces (`LiftGate.gateDecomp`); pieces of dimension `0` give rational functions, and pieces of
positive dimension give `t⁻¹ ∫_σ ω_{1/t}` for a cube datum (`LiftCube.GateLift.per_eq`).
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Topology Set Metric
open OAI.NumberTheory.Transcendence Geo Rect

namespace SemialgMoments.LiftProof

open SemialgMoments.ArithVar SemialgMoments.ArithVar.VarN SemialgMoments.LiftCube

/-! ## The target form -/

/-- One term `t⁻¹ ∫_σ ω_{1/t}`. -/
def tper (t : ℂ) (D : CubeDatum) : ℂ := t⁻¹ * D.per D.σc t⁻¹

/-- The form required by `LiftHyp`, with the denominator nonzero at `0`. -/
def LiftForm (n : ℕ) (F : ℂ → ℂ) : Prop :=
  ∃ (J : ℕ) (𝔇 : Fin J → CubeDatum) (Pn Pd : Polynomial ℂ), Pd.eval 0 ≠ 0 ∧
    (∀ j, (𝔇 j).q + 1 ≤ n) ∧ (∀ j, (𝔇 j).Alg) ∧
    ∀ᶠ t in 𝓝[≠] (0 : ℂ), F t = Pn.eval t / Pd.eval t + ∑ j, tper t (𝔇 j)

theorem LiftForm.congr {n : ℕ} {F F' : ℂ → ℂ} (h : LiftForm n F) (he : F =ᶠ[𝓝[≠] 0] F') :
    LiftForm n F' := by
  obtain ⟨J, 𝔇, Pn, Pd, h0, hq, ha, hF⟩ := h
  exact ⟨J, 𝔇, Pn, Pd, h0, hq, ha, by filter_upwards [hF, he] with t h1 h2; rw [← h2, h1]⟩

theorem liftForm_zero (n : ℕ) : LiftForm n fun _ => 0 :=
  ⟨0, Fin.elim0, 0, 1, by simp, fun j => j.elim0, fun j => j.elim0, Eventually.of_forall fun t => by simp⟩

theorem LiftForm.add {n : ℕ} {F F' : ℂ → ℂ} (h : LiftForm n F) (h' : LiftForm n F') :
    LiftForm n fun t => F t + F' t := by
  obtain ⟨J, 𝔇, Pn, Pd, h0, hq, ha, hF⟩ := h
  obtain ⟨J', 𝔇', Pn', Pd', h0', hq', ha', hF'⟩ := h'
  have hne : ∀ᶠ t in 𝓝[≠] (0 : ℂ), Pd.eval t ≠ 0 ∧ Pd'.eval t ≠ 0 := by
    have h1 : ∀ᶠ t in 𝓝 (0 : ℂ), Pd.eval t ≠ 0 :=
      (Polynomial.continuous Pd).continuousAt.eventually_ne h0
    have h2 : ∀ᶠ t in 𝓝 (0 : ℂ), Pd'.eval t ≠ 0 :=
      (Polynomial.continuous Pd').continuousAt.eventually_ne h0'
    exact (h1.and h2).filter_mono nhdsWithin_le_nhds
  refine ⟨J + J', Fin.append 𝔇 𝔇', Pn * Pd' + Pn' * Pd, Pd * Pd', by simp [h0, h0'], ?_, ?_, ?_⟩
  · intro j
    induction j using Fin.addCases with
    | left j => simp only [Fin.append_left]; exact hq j
    | right j => simp only [Fin.append_right]; exact hq' j
  · intro j
    induction j using Fin.addCases with
    | left j => simp only [Fin.append_left]; exact ha j
    | right j => simp only [Fin.append_right]; exact ha' j
  · filter_upwards [hF, hF', hne] with t h1 h2 h3
    rw [h1, h2, Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right, Polynomial.eval_add, Polynomial.eval_mul]
    field_simp [h3.1, h3.2]
    ring

theorem liftForm_sum {n : ℕ} {ι : Type*} (s : Finset ι) {F : ι → ℂ → ℂ}
    (h : ∀ i ∈ s, LiftForm n (F i)) : LiftForm n fun t => ∑ i ∈ s, F i t := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (liftForm_zero n).congr (Eventually.of_forall fun t => by simp)
  | insert a s ha ih =>
    have := (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
    exact this.congr (Eventually.of_forall fun t => by simp [Finset.sum_insert ha])

/-! ## Gate pieces -/

variable {N : ℕ}

/-- The observable of a gate piece. -/
def pu (G : Fin 4 → BoxSpace N → ℝ) (x : Fin N → ℝ) : ℂ := (G 0 x : ℂ) + Complex.I * G 1 x

/-- The density of a gate piece. -/
def pb (G : Fin 4 → BoxSpace N → ℝ) (x : Fin N → ℝ) : ℂ := (G 2 x : ℂ) + Complex.I * G 3 x

/-- The moment generating function of a gate piece. -/
def pF (G : Fin 4 → BoxSpace N → ℝ) (t : ℂ) : ℂ :=
  ∫ x in Icc (0 : Fin N → ℝ) 1, pb G x / (1 - t * pu G x)

theorem integral_fin_zero (h : (Fin 0 → ℝ) → ℂ) : ∫ x in Icc (0 : Fin 0 → ℝ) 1, h x = h 0 := by
  have hu : Icc (0 : Fin 0 → ℝ) 1 = univ :=
    eq_univ_of_forall fun x => ⟨fun i => i.elim0, fun i => i.elim0⟩
  rw [hu, Measure.restrict_univ, MeasureTheory.volume_pi, Measure.pi_of_empty _ 0, integral_dirac]

theorem inv_mul_div_inv_sub {t : ℂ} (ht : t ≠ 0) (b u : ℂ) :
    t⁻¹ * (b / (t⁻¹ - u)) = b / (1 - t * u) := by
  rw [show 1 - t * u = t * (t⁻¹ - u) by rw [mul_sub, mul_inv_cancel₀ ht], div_eq_mul_inv,
    div_eq_mul_inv, mul_inv]
  ring

theorem liftForm_piece {n : ℕ} (hN : N ≤ n) (G : Fin 4 → BoxSpace N → ℝ) (hG : ∀ i, Gate (G i)) :
    LiftForm n (pF G) := by
  cases N with
  | zero =>
    refine ⟨0, Fin.elim0, Polynomial.C (pb G 0), 1 - Polynomial.C (pu G 0) * Polynomial.X,
      by simp, fun j => j.elim0, fun j => j.elim0, Eventually.of_forall fun t => ?_⟩
    simp only [pF, integral_fin_zero, Finset.univ_eq_empty, Finset.sum_empty, add_zero,
      Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul,
      Polynomial.eval_X]
    ring_nf
  | succ q =>
    obtain ⟨L⟩ := exists_gateLift q G hG
    refine ⟨1, fun _ => L.datum, 0, 1, by simp, fun _ => hN, fun _ => L.datum_alg, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with t ht
    simp only [Polynomial.eval_zero, Polynomial.eval_one, zero_div, zero_add, Finset.univ_unique,
      Finset.sum_singleton, tper]
    rw [L.per_eq, ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Icc fun x _ =>
      (inv_mul_div_inv_sub ht _ _).symm

theorem hasSum_piece (G : Fin 4 → BoxSpace N → ℝ) (hG : ∀ i, Gate (G i)) :
    ∀ᶠ t in 𝓝 (0 : ℂ), HasSum
      (fun m : ℕ => (∫ x in Icc (0 : Fin N → ℝ) 1, pu G x ^ m * pb G x) * t ^ m) (pF G t) := by
  have hc : ∀ i, ContinuousOn (G i) (Icc 0 1) := fun i => tile_eq ▸ (hG i).cont
  have hu : ContinuousOn (pu G) (Icc 0 1) :=
    (Complex.continuous_ofReal.comp_continuousOn (hc 0)).add
      (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn (hc 1)))
  have hb : ContinuousOn (pb G) (Icc 0 1) :=
    (Complex.continuous_ofReal.comp_continuousOn (hc 2)).add
      (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn (hc 3)))
  obtain ⟨R, hR⟩ := isCompact_Icc.exists_bound_of_continuousOn hu
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hb
  set R' := max R 0 + 1 with hR'
  have hR'0 : 0 < R' := by positivity
  have hRu : ∀ x ∈ Icc (0 : Fin N → ℝ) 1, ‖pu G x‖ ≤ R' := fun x hx =>
    (hR x hx).trans ((le_max_left _ _).trans (by linarith))
  have hBb : ∀ x ∈ Icc (0 : Fin N → ℝ) 1, ‖pb G x‖ ≤ max B 0 := fun x hx =>
    (hB x hx).trans (le_max_left _ _)
  filter_upwards [ball_mem_nhds (0 : ℂ) (inv_pos.2 hR'0)] with t ht
  rw [mem_ball_zero_iff] at ht
  set r := ‖t‖ * R' with hr
  have hr1 : r < 1 := by
    rw [hr]; calc ‖t‖ * R' < R'⁻¹ * R' := by gcongr
      _ = 1 := inv_mul_cancel₀ hR'0.ne'
  have hr0 : 0 ≤ r := by positivity
  set F : ℕ → (Fin N → ℝ) → ℂ := fun m x => pu G x ^ m * pb G x * t ^ m with hF
  have hFi : ∀ m, Integrable (F m) (volume.restrict (Icc (0 : Fin N → ℝ) 1)) := fun m =>
    (((hu.pow m).mul hb).mul continuousOn_const).integrableOn_compact isCompact_Icc
  set V := ∫ x in Icc (0 : Fin N → ℝ) 1, (1 : ℝ) with hV
  have hbound : ∀ m, ∫ x in Icc (0 : Fin N → ℝ) 1, ‖F m x‖ ≤ r ^ m * (max B 0 * V) := by
    intro m
    calc ∫ x in Icc (0 : Fin N → ℝ) 1, ‖F m x‖
        ≤ ∫ x in Icc (0 : Fin N → ℝ) 1, (r ^ m * max B 0) * 1 := by
          refine setIntegral_mono_on (hFi m).norm
            (continuousOn_const.integrableOn_compact isCompact_Icc) measurableSet_Icc
            fun x hx => ?_
          simp only [hF, norm_mul, norm_pow, mul_one]
          calc ‖pu G x‖ ^ m * ‖pb G x‖ * ‖t‖ ^ m ≤ R' ^ m * max B 0 * ‖t‖ ^ m := by
                gcongr
                · exact hRu x hx
                · exact hBb x hx
            _ = r ^ m * max B 0 := by rw [hr, mul_pow]; ring
      _ = r ^ m * (max B 0 * V) := by rw [integral_const_mul, hV]; ring
  have hsum : Summable fun m => ∫ x in Icc (0 : Fin N → ℝ) 1, ‖F m x‖ :=
    Summable.of_nonneg_of_le (fun m => integral_nonneg fun x => norm_nonneg _) hbound
      ((summable_geometric_of_lt_one hr0 hr1).mul_right _)
  have h := hasSum_integral_of_summable_integral_norm hFi hsum
  have e1 : (fun m => ∫ x in Icc (0 : Fin N → ℝ) 1, F m x) =
      fun m => (∫ x in Icc (0 : Fin N → ℝ) 1, pu G x ^ m * pb G x) * t ^ m := by
    funext m; exact integral_mul_const _ _
  have e2 : ∫ x in Icc (0 : Fin N → ℝ) 1, ∑' m, F m x = pF G t := by
    refine setIntegral_congr_fun measurableSet_Icc fun x hx => ?_
    have hlt : ‖t * pu G x‖ < 1 := by
      rw [norm_mul]
      calc ‖t‖ * ‖pu G x‖ ≤ ‖t‖ * R' := by gcongr; exact hRu x hx
        _ < 1 := hr1
    have : (fun m => F m x) = fun m => (t * pu G x) ^ m * pb G x := by
      funext m; simp only [hF]; rw [mul_pow]; ring
    simp only [this, tsum_mul_right, tsum_geometric_of_norm_lt_one hlt]
    rw [div_eq_inv_mul]
  rw [e1, e2] at h
  exact h

/-! ## The theorem -/

/-- **Lift** (rectilinearisation + Lemma lift), unconditionally. -/
theorem liftHyp (n : ℕ) : LiftHyp n := by
  intro M ⟨P, hPN, hPM⟩
  have hdec : ∀ i : Fin P.r, ∃ (r : ℕ) (G : Fin r → Fin 4 → BoxSpace (P.N i) → ℝ),
      (∀ k j, Gate (G k j)) ∧ ∀ m : ℕ, ∫ x, P.f i x ^ m * P.g i x =
        ∑ k, ∫ x in Icc (0 : Fin (P.N i) → ℝ) 1, pu (G k) x ^ m * pb (G k) x := by
    intro i
    obtain ⟨r, G, hG, hX⟩ := LiftGate.gateDecomp (P.N i) (P.f i) (P.g i)
      (semialgFun_iff.1 (P.semialg_f i)) (semialgFun_iff.1 (P.semialg_g i)) (P.integrable i)
    refine ⟨r, G, hG, fun m => ?_⟩
    exact (hX (· ^ m) (continuous_pow m).measurable fun R => ⟨max R 0 ^ m, fun s hs => by
      rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hs.trans (le_max_left _ _)) m⟩).2
  choose r G hG hm using hdec
  have hM : ∀ m, M m = ∑ i, ∑ k, ∫ x in Icc (0 : Fin (P.N i) → ℝ) 1,
      pu (G i k) x ^ m * pb (G i k) x := fun m => by
    rw [← hPM m, SemialgPair.moment]
    exact Finset.sum_congr rfl fun i _ => hm i m
  have hev : ∀ᶠ t in 𝓝 (0 : ℂ), ∀ i, ∀ k, HasSum
      (fun m : ℕ => (∫ x in Icc (0 : Fin (P.N i) → ℝ) 1, pu (G i k) x ^ m * pb (G i k) x) * t ^ m)
      (pF (G i k) t) := by
    rw [eventually_all]; intro i
    rw [eventually_all]; intro k
    exact hasSum_piece (G i k) (hG i k)
  have hLF : LiftForm n fun t => ∑ i, ∑ k, pF (G i k) t :=
    liftForm_sum _ fun i _ => liftForm_sum _ fun k _ => liftForm_piece (hPN i) (G i k) (hG i k)
  obtain ⟨J, 𝔇, Pn, Pd, h0, hq, ha, hF⟩ := hLF
  refine ⟨J, 𝔇, Pn, Pd, fun h => h0 (by simp [h]), hq, ha, ?_⟩
  filter_upwards [hF, hev.filter_mono nhdsWithin_le_nhds] with t h1 h2
  have hs : HasSum (fun m => M m * t ^ m) (∑ i, ∑ k, pF (G i k) t) := by
    simp only [hM, Finset.sum_mul]
    exact hasSum_sum fun i _ => hasSum_sum fun k _ => h2 i k
  exact hs.tsum_eq.trans h1

/-- **The variation inclusion, unconditionally:** `𝒱_n ⊆ 2πi 𝓘_{n-1}` for every `n`. -/
theorem varInclusion_all : ∀ n, VarInclusion n :=
  TubeOps.varInclusion_all_of_lift liftHyp

end SemialgMoments.LiftProof
