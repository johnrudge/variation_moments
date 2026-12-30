module

public import SemialgMoments.Families.AnaFun

/-!
# Monomial expansions of analytic functions on `ℝ^N`

An analytic function at `p` is a sum `Σ_γ a_γ y^γ` of monomials in `y = x - p`, absolutely
convergent on a small polydisc.
-/

@[expose] public section
noncomputable section

open Set Filter Topology Finset
open scoped NNReal ENNReal
open OAI.NumberTheory.Transcendence Rect

namespace SemialgMoments.Ana

variable {N : ℕ}

/-- The multi-index of a word. -/
def wt {n : ℕ} (σ : Fin n → Fin N) : Fin N → ℕ := fun i => (univ.filter (fun j => σ j = i)).card

theorem wt_sum {n : ℕ} (σ : Fin n → Fin N) : ∑ i, wt σ i = n := by
  unfold wt
  rw [← Finset.card_eq_sum_card_fiberwise (fun j _ => mem_univ (σ j))]
  simp

theorem prod_word {R : Type*} [CommMonoid R] {n : ℕ} (σ : Fin n → Fin N) (y : Fin N → R) :
    ∏ j, y (σ j) = ∏ i, y i ^ wt σ i := by
  rw [← Finset.prod_fiberwise_of_maps_to (g := σ) (t := univ) (fun j _ => mem_univ _)
    (fun j => y (σ j))]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Finset.prod_congr rfl (fun j hj => congrArg y (Finset.mem_filter.1 hj).2), prod_const]
  rfl

theorem pexp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ}
    (P : ContinuousMultilinearMap ℝ (fun _ : Fin n => BoxSpace N) F) (y : BoxSpace N) :
    P (fun _ => y) = ∑ σ : Fin n → Fin N, (∏ j, y (σ j)) • P (fun j => Pi.single (σ j) 1) := by
  classical
  have hy : y = ∑ i, y i • (Pi.single i (1 : ℝ) : BoxSpace N) := by
    ext k; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hy]
  rw [ContinuousMultilinearMap.map_sum (f := P)
    (g := fun _ i => y i • (Pi.single i (1 : ℝ) : BoxSpace N))]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [ContinuousMultilinearMap.map_smul_univ (f := P) (fun j => y (σ j))
    (fun j => (Pi.single (σ j) (1 : ℝ) : BoxSpace N))]

theorem norm_single_one (i : Fin N) : ‖(Pi.single i (1 : ℝ) : BoxSpace N)‖ = 1 := by
  have := Pi.nnnorm_single (G := fun _ : Fin N => ℝ) (i := i) (1 : ℝ)
  rw [← coe_nnnorm, this]; simp

/-- **Quantitative monomial expansion**: radius `r' / (N + 1)` for any `r' < r`. -/
theorem hasFPS_monomial {f : BoxSpace N → ℂ} {p : BoxSpace N}
    {P : FormalMultilinearSeries ℝ (BoxSpace N) ℂ} {r : ℝ≥0∞}
    (hP : HasFPowerSeriesOnBall f P p r) {r' : ℝ≥0} (hr'0 : 0 < (r' : ℝ≥0∞))
    (hr'r : (r' : ℝ≥0∞) < r) :
    ∃ a : (Fin N → ℕ) → ℂ, Summable (fun γ => ‖a γ‖ * ((r' : ℝ) / (N + 1)) ^ (∑ i, γ i)) ∧
      ∀ y : BoxSpace N, ‖y‖ < (r' : ℝ) / (N + 1) →
        HasSum (fun γ => a γ * ∏ i, ((y i : ℂ)) ^ γ i) (f (p + y)) := by
  have hr'0' : (0 : ℝ) < r' := by exact_mod_cast hr'0
  have hsum := P.summable_norm_mul_pow (hr'r.trans_le hP.r_le)
  set s : ℝ := r' / (N + 1) with hs
  have hs0 : 0 < s := by positivity
  have hNs : (N : ℝ) * s ≤ r' := by
    rw [hs, mul_div_assoc']
    exact div_le_of_le_mul₀ (by positivity) hr'0'.le (by nlinarith)
  let I := Σ n : ℕ, Fin n → Fin N
  let cf : I → ℂ := fun x => P x.1 (fun j => Pi.single (x.2 j) 1)
  have hcf : ∀ x : I, ‖cf x‖ ≤ ‖P x.1‖ := fun x => by
    have := (P x.1).le_opNorm (fun j => (Pi.single (x.2 j) (1 : ℝ) : BoxSpace N))
    simpa [norm_single_one] using this
  have hS : ∀ t : ℝ, 0 ≤ t → (N : ℝ) * t ≤ r' → Summable (fun x : I => ‖P x.1‖ * t ^ x.1) := by
    intro t ht0 htr
    refine (summable_sigma_of_nonneg fun x => by positivity).2 ⟨fun n => Summable.of_finite, ?_⟩
    refine Summable.of_nonneg_of_le (fun n => tsum_nonneg fun _ => by positivity) (fun n => ?_)
      hsum
    show ∑' _σ : Fin n → Fin N, ‖P n‖ * t ^ n ≤ ‖P n‖ * (r' : ℝ) ^ n
    rw [tsum_const, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_fin, nsmul_eq_mul]
    calc ((N ^ n : ℕ) : ℝ) * (‖P n‖ * t ^ n) = ‖P n‖ * (N * t) ^ n := by push_cast; ring
      _ ≤ ‖P n‖ * (r' : ℝ) ^ n := by gcongr
  have hwt : ∀ x : I, ∑ i, wt x.2 i = x.1 := fun x => wt_sum x.2
  let a : (Fin N → ℕ) → ℂ := fun γ => ∑' x : (fun x : I => wt x.2) ⁻¹' {γ}, cf x
  refine ⟨a, ?_, ?_⟩
  · -- coefficient bound
    have hR : Summable (fun x : I => ‖cf x‖ * s ^ x.1) :=
      Summable.of_nonneg_of_le (fun x => by positivity)
        (fun x => mul_le_mul_of_nonneg_right (hcf x) (by positivity)) (hS s hs0.le hNs)
    have hF := hR.hasSum.tsum_fiberwise (fun x : I => wt x.2)
    refine Summable.of_nonneg_of_le (fun γ => by positivity) (fun γ => ?_) hF.summable
    have hfib : ∀ x : (fun x : I => wt x.2) ⁻¹' {γ}, ∑ i, γ i = x.1.1 := fun x => by
      rw [← hwt x.1, show wt x.1.2 = γ from x.2]
    calc ‖a γ‖ * s ^ (∑ i, γ i) = ‖∑' x : (fun x : I => wt x.2) ⁻¹' {γ},
          cf x * ((s : ℂ) ^ (∑ i, γ i))‖ := by
          rw [tsum_mul_right, norm_mul, norm_pow, Complex.norm_real,
            Real.norm_of_nonneg hs0.le]
      _ ≤ ∑' x : (fun x : I => wt x.2) ⁻¹' {γ}, ‖cf x * ((s : ℂ) ^ (∑ i, γ i))‖ := by
          refine norm_tsum_le_tsum_norm ?_
          refine (hR.subtype ((fun x : I => wt x.2) ⁻¹' {γ})).congr fun x => ?_
          simp only [Function.comp_apply, norm_mul, norm_pow, Complex.norm_real,
            Real.norm_of_nonneg hs0.le, hfib x]
      _ = ∑' x : (fun x : I => wt x.2) ⁻¹' {γ}, ‖cf x‖ * s ^ (x : I).1 := by
          refine tsum_congr fun x => ?_
          rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hs0.le, hfib x]
  · intro y hy
    have hyr : (N : ℝ) * ‖y‖ ≤ r' :=
      (mul_le_mul_of_nonneg_left hy.le (Nat.cast_nonneg _)).trans hNs
    let T : I → ℂ := fun x => cf x * ∏ j, ((y (x.2 j) : ℝ) : ℂ)
    have hTn : ∀ x : I, ‖T x‖ ≤ ‖P x.1‖ * ‖y‖ ^ x.1 := fun x => by
      simp only [T, norm_mul, norm_prod, Complex.norm_real]
      refine mul_le_mul (hcf x) ?_ (by positivity) (norm_nonneg _)
      calc ∏ j, ‖y (x.2 j)‖ ≤ ∏ _j : Fin x.1, ‖y‖ :=
            Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j _ => norm_le_pi_norm y _
        _ = ‖y‖ ^ x.1 := by simp
    have hT : Summable T := Summable.of_norm_bounded (hS ‖y‖ (norm_nonneg _) hyr) hTn
    have hmem : y ∈ Metric.eball (0 : BoxSpace N) r := by
      rw [Metric.mem_eball, edist_zero_right]
      refine lt_of_lt_of_le ?_ hr'r.le
      rw [← ofReal_norm, ← ENNReal.ofReal_coe_nnreal]
      exact (ENNReal.ofReal_lt_ofReal_iff hr'0').2 (hy.trans_le (by
        rw [hs]; exact div_le_self hr'0'.le (by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)])))
    have hTsum : HasSum T (f (p + y)) := by
      have h1 := hT.hasSum.sigma (fun n => hasSum_fintype (fun σ => T ⟨n, σ⟩))
      have h2 := hP.hasSum hmem
      have he : (fun n => ∑ σ : Fin n → Fin N, T ⟨n, σ⟩) = fun n => P n fun _ => y := by
        funext n
        rw [pexp]
        refine Finset.sum_congr rfl fun σ _ => ?_
        simp only [T, cf, Complex.real_smul]
        push_cast
        ring
      rw [he] at h1
      rw [h2.unique h1]
      exact hT.hasSum
    have hF := hTsum.tsum_fiberwise (fun x : I => wt x.2)
    refine hF.congr_fun fun γ => ?_
    simp only [T, a]
    rw [← tsum_mul_right]
    refine tsum_congr fun x => ?_
    rw [prod_word x.1.2 (fun i => ((y i : ℝ) : ℂ)), show wt x.1.2 = γ from x.2]

/-- **Monomial expansion** of an analytic function. -/
theorem analyticAt_monomial {f : BoxSpace N → ℂ} {p : BoxSpace N} (hf : AnalyticAt ℝ f p) :
    ∃ s > 0, ∃ a : (Fin N → ℕ) → ℂ, Summable (fun γ => ‖a γ‖ * s ^ (∑ i, γ i)) ∧
      ∀ y : BoxSpace N, ‖y‖ < s →
        HasSum (fun γ => a γ * ∏ i, ((y i : ℂ)) ^ γ i) (f (p + y)) := by
  obtain ⟨P, r, hP⟩ := hf
  obtain ⟨r', hr'0, hr'r⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hP.r_pos
  have hr'0' : (0 : ℝ) < r' := by exact_mod_cast hr'0
  obtain ⟨a, ha, hh⟩ := hasFPS_monomial hP hr'0 hr'r
  exact ⟨(r' : ℝ) / (N + 1), by positivity, a, ha, hh⟩

end SemialgMoments.Ana
