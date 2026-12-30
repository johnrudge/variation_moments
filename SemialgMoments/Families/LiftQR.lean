module

public import SemialgMoments.Families.LiftQ
public import SemialgMoments.Families.LiftCubeR
public import SemialgMoments.R.LiftGate
public import SemialgMoments.R.Pair

/-!
# Lemma lift over `ℝ`

Real-parameter version of `Families/LiftQ.lean`, for presentations `SemialgPairR` (data
semialgebraic over `ℝ`).

* `HasPresR n M`: `M` is the moment sequence of a pair over `ℝ` of dimension at most `n`.
* `liftHypR n`: the moment series of such a presentation is, near `t = 0`,
  `Σ_k c_k / (1 - u_k t) + Σ_j t⁻¹ ∫_{σ_j} ω_{1/t}` with `c_k, u_k ∈ ℂ` and cube data of
  dimension at most `n` (with complex coefficients).
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Topology Set Metric
open OAI.NumberTheory.Transcendence Geo Rect Problem26

namespace SemialgMoments.ArithVar

/-- `M` has a presentation over `ℝ` of dimension at most `n`. -/
def HasPresR (n : ℕ) (M : ℕ → ℂ) : Prop :=
  ∃ P : SemialgPairR, (∀ i, P.N i ≤ n) ∧ ∀ m, P.moment m = M m

end SemialgMoments.ArithVar

namespace SemialgMoments.LiftProof

open SemialgMoments.ArithVar SemialgMoments.ArithVar.VarN SemialgMoments.LiftCube

variable {N : ℕ}

/-- `F` is near `0` a rational part plus a sum of cube periods of dimension at most `n`. -/
def LiftFormR (n : ℕ) (F : ℂ → ℂ) : Prop :=
  ∃ (J : ℕ) (𝔇 : Fin J → CubeDatum) (K : ℕ) (c u : Fin K → ℂ), (∀ j, (𝔇 j).q + 1 ≤ n) ∧
    ∀ᶠ t in 𝓝[≠] (0 : ℂ), F t = (∑ k, c k / (1 - u k * t)) + ∑ j, tper t (𝔇 j)

theorem LiftFormR.congr {n : ℕ} {F F' : ℂ → ℂ} (h : LiftFormR n F) (he : F =ᶠ[𝓝[≠] 0] F') :
    LiftFormR n F' := by
  obtain ⟨J, 𝔇, K, c, u, hq, hF⟩ := h
  exact ⟨J, 𝔇, K, c, u, hq, by filter_upwards [hF, he] with t h1 h2; rw [← h2, h1]⟩

theorem liftFormR_zero (n : ℕ) : LiftFormR n fun _ => 0 :=
  ⟨0, Fin.elim0, 0, Fin.elim0, Fin.elim0, fun j => j.elim0, Eventually.of_forall fun t => by simp⟩

theorem LiftFormR.add {n : ℕ} {F F' : ℂ → ℂ} (h : LiftFormR n F) (h' : LiftFormR n F') :
    LiftFormR n fun t => F t + F' t := by
  obtain ⟨J, 𝔇, K, c, u, hq, hF⟩ := h
  obtain ⟨J', 𝔇', K', c', u', hq', hF'⟩ := h'
  refine ⟨J + J', Fin.append 𝔇 𝔇', K + K', Fin.append c c', Fin.append u u', fun j => ?_, ?_⟩
  · induction j using Fin.addCases with
    | left j => simp only [Fin.append_left]; exact hq j
    | right j => simp only [Fin.append_right]; exact hq' j
  · filter_upwards [hF, hF'] with t h1 h2
    rw [h1, h2, Fin.sum_univ_add, Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right]
    ring

theorem liftFormR_sum {n : ℕ} {ι : Type*} (s : Finset ι) {F : ι → ℂ → ℂ}
    (h : ∀ i ∈ s, LiftFormR n (F i)) : LiftFormR n fun t => ∑ i ∈ s, F i t := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (liftFormR_zero n).congr (Eventually.of_forall fun t => by simp)
  | insert a s ha ih =>
    have := (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
    exact this.congr (Eventually.of_forall fun t => by simp [Finset.sum_insert ha])

theorem liftFormR_piece {n q : ℕ} (hN : q + 1 ≤ n) (G : Fin 4 → BoxSpace (q + 1) → ℝ)
    (hG : ∀ i, R.Rect.Gate (G i)) : LiftFormR n (pF G) := by
  obtain ⟨L⟩ := exists_gateLiftR q G hG
  refine ⟨1, fun _ => L.datum, 0, Fin.elim0, Fin.elim0, fun _ => hN, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with t ht
  simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add, Finset.univ_unique,
    Finset.sum_singleton, tper]
  rw [L.per_eq, ← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Icc fun x _ =>
    (inv_mul_div_inv_sub ht _ _).symm

theorem hasSum_pieceC (G : Fin 4 → BoxSpace N → ℝ) (hG : ∀ i, ContinuousOn (G i) tile) :
    ∀ᶠ t in 𝓝 (0 : ℂ), HasSum
      (fun m : ℕ => (∫ x in Icc (0 : Fin N → ℝ) 1, pu G x ^ m * pb G x) * t ^ m) (pF G t) := by
  have hc : ∀ i, ContinuousOn (G i) (Icc 0 1) := fun i => tile_eq ▸ hG i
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


/-- **One term.** -/
theorem term_liftR {N n : ℕ} (hN : N ≤ n) (f g : (Fin N → ℝ) → ℂ) (hf : Geo.SA Set.univ f)
    (hg : Geo.SA Set.univ g) (hint : ∀ m : ℕ, Integrable fun x => f x ^ m * g x) :
    ∃ F : ℂ → ℂ, LiftFormR n F ∧
      ∀ᶠ t in 𝓝 (0 : ℂ), HasSum (fun m : ℕ => (∫ x, f x ^ m * g x) * t ^ m) (F t) := by
  cases N with
  | zero =>
    refine ⟨fun t => g 0 / (1 - f 0 * t), ⟨0, Fin.elim0, 1, fun _ => g 0, fun _ => f 0,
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
    obtain ⟨r, G, hG, hX⟩ := R.LiftGate.gateDecomp (q + 1) f g hf hg hint
    have hm : ∀ m : ℕ, ∫ x, f x ^ m * g x =
        ∑ k, ∫ x in Icc (0 : Fin (q + 1) → ℝ) 1, pu (G k) x ^ m * pb (G k) x := fun m =>
      (hX (· ^ m) (continuous_pow m).measurable fun R => ⟨max R 0 ^ m, fun s hs => by
        rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hs.trans (le_max_left _ _)) m⟩).2
    refine ⟨fun t => ∑ k, pF (G k) t, liftFormR_sum _ fun k _ => liftFormR_piece hN (G k) (hG k),
      ?_⟩
    have hev : ∀ᶠ t in 𝓝 (0 : ℂ), ∀ k, HasSum
        (fun m : ℕ => (∫ x in Icc (0 : Fin (q + 1) → ℝ) 1, pu (G k) x ^ m * pb (G k) x) * t ^ m)
        (pF (G k) t) := by
      rw [eventually_all]; intro k
      exact hasSum_pieceC (G k) fun i => (hG k i).cont
    filter_upwards [hev] with t ht
    simp only [hm, Finset.sum_mul]
    exact hasSum_sum fun k _ => ht k

/-- Lemma lift over `ℝ`. -/
def LiftHypR (n : ℕ) : Prop :=
  ∀ M : ℕ → ℂ, HasPresR n M →
    ∃ (J : ℕ) (𝔇 : Fin J → CubeDatum) (K : ℕ) (c u : Fin K → ℂ), (∀ j, (𝔇 j).q + 1 ≤ n) ∧
      ∀ᶠ t in 𝓝[≠] (0 : ℂ), ∑' m, M m * t ^ m =
        (∑ k, c k / (1 - u k * t)) + ∑ j, t⁻¹ * (𝔇 j).per (𝔇 j).σc t⁻¹

/-- **Lemma lift over `ℝ`**, unconditionally. -/
theorem liftHypR (n : ℕ) : LiftHypR n := by
  intro M ⟨P, hPN, hPM⟩
  have hterm := fun i => term_liftR (hPN i) (P.f i) (P.g i)
    (semialgFunR_iff.1 (P.semialg_f i)) (semialgFunR_iff.1 (P.semialg_g i)) (P.integrable i)
  choose F hF hS using hterm
  have hLF : LiftFormR n fun t => ∑ i, F i t := liftFormR_sum _ fun i _ => hF i
  obtain ⟨J, 𝔇, K, c, u, hq, hFe⟩ := hLF
  refine ⟨J, 𝔇, K, c, u, hq, ?_⟩
  have hev : ∀ᶠ t in 𝓝 (0 : ℂ), ∀ i, HasSum
      (fun m : ℕ => (∫ x, P.f i x ^ m * P.g i x) * t ^ m) (F i t) := by
    rw [eventually_all]; exact hS
  filter_upwards [hFe, hev.filter_mono nhdsWithin_le_nhds] with t h1 h2
  have hs : HasSum (fun m => M m * t ^ m) (∑ i, F i t) := by
    have e : ∀ m, M m * t ^ m = ∑ i, (∫ x, P.f i x ^ m * P.g i x) * t ^ m := fun m => by
      rw [← hPM m, SemialgPairR.moment, Finset.sum_mul]
    simp only [e]
    exact hasSum_sum fun i _ => h2 i
  rw [hs.tsum_eq, h1]
  simp only [tper]

end SemialgMoments.LiftProof

end
