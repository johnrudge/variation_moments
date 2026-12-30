module

public import SemialgMoments.New.SASpan
public import Problem26.ThmZ.Main

/-!
# Graded jets: Laurent coefficients in the filtration `𝒮_d` (the filtered principal parts lemma)

The cube paper's Theorem 6.5 is formalised in `Problem26.ThmZ` through the predicate
`PeriodRep w₀ I`: `D(w) I(w) = F(w)` for `w ≥ w₀`, with `D ∈ ℚ[w]` and `F` analytic on `(0,∞)`
with an asymptotic expansion at `0+` whose coefficients are periods.  The filtered principal parts
lemma refines "period" to "an element of `𝒮_{N-j}`" for the coefficient of `w^{-j}`.  This file sets
up the graded analogue.

* `SAPoly p`: the coefficient of `w^i` lies in `𝒮_i` (`saSpan i`).
* `FiltJets G`: `G` has an asymptotic expansion at `0+` by `SAPoly` polynomials, to every order.
* `FiltRep d w₀ I`: `D(w) I(w) = F(w)` for `w ≥ w₀`, with `D ∈ ℚ[w]`, `D(0) ≠ 0`, `F` analytic
  on `(0,∞)` and `FiltJets (w^d F)`.  So the continuation `F/D` of `I` has a pole of order at
  most `d` at `0`, and its coefficient of `w^k` lies in `𝒮_{d+k}` for every `k ≥ -d`
  (`FiltRep.laurent`).  With `d = N` and `k = -j` this is `[w^{-j}] ∈ 𝒮_{N-j}`.
-/

@[expose] public section
noncomputable section

namespace SemialgMoments

open Polynomial Asymptotics Filter Topology Set MeasureTheory
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Geo
open Problem26.ThmZ

/-! ## Elements of `𝒮_d` -/

theorem isSARealIn_zero_one : IsSARealIn 0 1 := by
  refine ⟨fun _ => 1, by sadef, ?_, ?_⟩
  · exact integrable_const _
  · have h : (volume : Measure (Fin 0 → ℝ)) Set.univ = 1 := by
      rw [← Set.pi_univ (Set.univ : Set (Fin 0)), volume_pi, Measure.pi_pi]
      simp
    simp [Measure.real, h]

theorem one_mem_saSpan (d : ℕ) : (1 : ℂ) ∈ saSpan d :=
  saSpan_mono (Nat.zero_le d)
    (Submodule.subset_span ⟨1, ⟨0, le_refl _, isSARealIn_zero_one⟩, by simp⟩)

theorem qbar_mul_mem_saSpan {d : ℕ} {c z : ℂ} (hc : c ∈ Problem26.KZ.Qbar) (hz : z ∈ saSpan d) :
    c * z ∈ saSpan d :=
  (saSpan d).smul_mem (⟨c, hc⟩ : Problem26.KZ.Qbar) hz

theorem qbar_mem_saSpan {c : ℂ} (hc : c ∈ Problem26.KZ.Qbar) (d : ℕ) : c ∈ saSpan d := by
  have := qbar_mul_mem_saSpan hc (one_mem_saSpan d)
  rwa [mul_one] at this

theorem ratCast_mem_Qbar (q : ℚ) : (q : ℂ) ∈ Problem26.KZ.Qbar := by
  simp

theorem ratCast_mem_saSpan (q : ℚ) (d : ℕ) : (q : ℂ) ∈ saSpan d :=
  qbar_mem_saSpan (ratCast_mem_Qbar q) d

theorem mul_mem_saSpan {i j : ℕ} {x y : ℂ} (hx : x ∈ saSpan i) (hy : y ∈ saSpan j) :
    x * y ∈ saSpan (i + j) :=
  saSpan_mul_le i j (Submodule.mul_mem_mul hx hy)

/-- A semialgebraic integral in `n` variables, as a complex number, lies in `𝒮_n`. -/
theorem ofReal_mem_saSpan {n : ℕ} {r : ℝ} (h : IsSARealIn n r) : (r : ℂ) ∈ saSpan n :=
  Submodule.subset_span ⟨r, ⟨n, le_refl _, h⟩, rfl⟩

/-! ## Graded polynomials -/

/-- The coefficient of `w^i` lies in `𝒮_i`. -/
def SAPoly (p : ℂ[X]) : Prop := ∀ i, p.coeff i ∈ saSpan i

namespace SAPoly

variable {p q : ℂ[X]}

lemma zero : SAPoly (0 : ℂ[X]) := fun i => by simp

lemma add (hp : SAPoly p) (hq : SAPoly q) : SAPoly (p + q) := fun i => by
  rw [coeff_add]; exact add_mem (hp i) (hq i)

lemma neg (hp : SAPoly p) : SAPoly (-p) := fun i => by
  rw [coeff_neg]; exact neg_mem (hp i)

lemma sub (hp : SAPoly p) (hq : SAPoly q) : SAPoly (p - q) := by
  simpa [sub_eq_add_neg] using hp.add hq.neg

lemma mul (hp : SAPoly p) (hq : SAPoly q) : SAPoly (p * q) := fun n => by
  rw [coeff_mul]
  refine Submodule.sum_mem _ fun x hx => ?_
  have := mul_mem_saSpan (hp x.1) (hq x.2)
  rwa [Finset.HasAntidiagonal.mem_antidiagonal.mp hx] at this

lemma sum {ι : Type*} (s : Finset ι) {p : ι → ℂ[X]} (h : ∀ i ∈ s, SAPoly (p i)) :
    SAPoly (∑ i ∈ s, p i) := fun k => by
  rw [finsetSum_coeff]
  exact Submodule.sum_mem _ fun i hi => h i hi k

/-- `c · w^k` with `c ∈ 𝒮_k`. -/
lemma monomial {c : ℂ} {k : ℕ} (hc : c ∈ saSpan k) : SAPoly (Polynomial.C c * X ^ k) := fun i => by
  rw [coeff_C_mul_X_pow]
  split_ifs with h
  · subst h; exact hc
  · exact zero_mem _

lemma C {c : ℂ} (hc : c ∈ saSpan 0) : SAPoly (Polynomial.C c) := by
  simpa using monomial (k := 0) hc

lemma X : SAPoly (Polynomial.X : ℂ[X]) := by
  simpa using monomial (k := 1) (one_mem_saSpan 1)

lemma map_rat (D : ℚ[X]) : SAPoly (D.map (algebraMap ℚ ℂ)) := fun k => by
  rw [coeff_map]; exact ratCast_mem_saSpan _ _

end SAPoly

/-! ## Graded jets -/

/-- `G = q + O(w^K)` at `0+` for every `K`, with graded polynomials `q`. -/
def FiltJets (G : ℝ → ℂ) : Prop :=
  ∀ K : ℕ, ∃ q : ℂ[X], SAPoly q ∧
    (fun w : ℝ => G w - q.eval (w : ℂ)) =O[𝓝[>] 0] (fun w : ℝ => w ^ K)

namespace FiltJets

variable {F G : ℝ → ℂ}

lemma congr (hF : FiltJets F) (h : F =ᶠ[𝓝[>] 0] G) : FiltJets G := by
  intro K
  obtain ⟨q, hq, h'⟩ := hF K
  exact ⟨q, hq, h'.congr' (h.mono fun w hw => by simp [hw]) EventuallyEq.rfl⟩

lemma add (hF : FiltJets F) (hG : FiltJets G) : FiltJets (fun w => F w + G w) := by
  intro K
  obtain ⟨q, hq, h⟩ := hF K
  obtain ⟨q', hq', h'⟩ := hG K
  refine ⟨q + q', hq.add hq', ?_⟩
  have := h.add h'
  refine this.congr' (Eventually.of_forall fun w => ?_) EventuallyEq.rfl
  simp only [eval_add]; ring

lemma mul_poly {P : ℂ[X]} (hP : SAPoly P) (hF : FiltJets F) :
    FiltJets (fun w => P.eval (w : ℂ) * F w) := by
  intro K
  obtain ⟨q, hq, h⟩ := hF K
  refine ⟨P * q, hP.mul hq, ?_⟩
  have := (poly_isBigO_one P).mul h
  simp only [one_mul] at this
  refine this.congr' (Eventually.of_forall fun w => ?_) EventuallyEq.rfl
  simp only [eval_mul]; ring

lemma zero : FiltJets (fun _ => 0) := fun K =>
  ⟨0, SAPoly.zero, by simpa using (isBigO_zero (fun w : ℝ => w ^ K) (𝓝[>] (0:ℝ)))⟩

lemma isBigO_one (hF : FiltJets F) : F =O[𝓝[>] 0] (fun _ => (1 : ℝ)) := by
  obtain ⟨q, _, h⟩ := hF 0
  simp only [pow_zero] at h
  have := h.add (poly_isBigO_one q)
  simpa using this

/-- Multiplication by `w`. -/
lemma mul_X (hF : FiltJets F) : FiltJets (fun w => (w : ℂ) * F w) := by
  simpa using hF.mul_poly SAPoly.X

/-- Multiplication by an algebraic constant. -/
lemma const_mul {c : ℂ} (hc : c ∈ Problem26.KZ.Qbar) (hF : FiltJets F) :
    FiltJets (fun w => c * F w) := by
  simpa using hF.mul_poly (SAPoly.C (qbar_mem_saSpan hc 0))

/-- Division by a rational polynomial with nonzero constant term. -/
lemma div_rat {D : ℚ[X]} (hd : D.coeff 0 ≠ 0) (hF : FiltJets F)
    (hDG : ∀ᶠ w : ℝ in 𝓝[>] (0:ℝ), (D.map (algebraMap ℚ ℂ)).eval (w : ℂ) * G w = F w) :
    FiltJets G := by
  set Dc := D.map (algebraMap ℚ ℂ) with hDc
  set d : ℂ := Dc.coeff 0 with hd_def
  have hdq : d = ((D.coeff 0 : ℚ) : ℂ) := by simp [d, Dc]
  have hd0 : d ≠ 0 := by rw [hdq]; exact_mod_cast hd
  set E := Dc.divX
  have hE : SAPoly E := by
    have : E = (D.divX).map (algebraMap ℚ ℂ) := by
      ext k; simp [E, Dc, coeff_divX]
    rw [this]; exact SAPoly.map_rat _
  have hdinv : SAPoly (Polynomial.C d⁻¹) := by
    refine SAPoly.C ?_
    rw [hdq, ← Rat.cast_inv]; exact ratCast_mem_saSpan _ _
  have hDE : ∀ z : ℂ, Dc.eval z = z * E.eval z + d := by
    intro z
    have h := congrArg (eval z) (X_mul_divX_add Dc)
    rw [eval_add, eval_mul, eval_X, eval_C] at h
    exact h.symm
  have hGb : G =O[𝓝[>] 0] (fun _ => (1 : ℝ)) := by
    obtain ⟨C, hC⟩ := hF.isBigO_one.bound
    have hlim : Tendsto (fun w : ℝ => ‖Dc.eval (w : ℂ)‖) (𝓝[>] 0) (𝓝 ‖d‖) := by
      have : Tendsto (fun w : ℝ => Dc.eval (w : ℂ)) (𝓝 0) (𝓝 (Dc.eval ((0:ℝ):ℂ))) :=
        (Dc.continuous.comp Complex.continuous_ofReal).tendsto 0
      have h0 : Dc.eval ((0:ℝ):ℂ) = d := by simp [d, coeff_zero_eq_eval_zero]
      rw [h0] at this
      exact (this.mono_left nhdsWithin_le_nhds).norm
    have hpos : 0 < ‖d‖ := norm_pos_iff.mpr hd0
    have hev : ∀ᶠ w : ℝ in 𝓝[>] (0:ℝ), ‖d‖ / 2 < ‖Dc.eval (w : ℂ)‖ :=
      hlim.eventually (lt_mem_nhds (by linarith))
    refine IsBigO.of_bound (2 * C / ‖d‖) ?_
    filter_upwards [hC, hev, hDG] with w h1 h2 h3
    have hDw : 0 < ‖Dc.eval (w : ℂ)‖ := by linarith
    have : ‖G w‖ = ‖F w‖ / ‖Dc.eval (w : ℂ)‖ := by
      rw [← h3, norm_mul, mul_div_cancel_left₀ _ hDw.ne']
    rw [this, norm_one, mul_one] at *
    rw [div_le_div_iff₀ hDw hpos]
    have hC0 : 0 ≤ C := by
      by_contra hc
      push Not at hc
      have := (norm_nonneg (F w)).trans h1
      linarith
    nlinarith
  intro K
  induction K with
  | zero => exact ⟨0, SAPoly.zero, by simpa using hGb⟩
  | succ K ih =>
    obtain ⟨q, hq, h⟩ := ih
    obtain ⟨qF, hqF, hF'⟩ := hF (K+1)
    refine ⟨Polynomial.C d⁻¹ * (qF - Polynomial.X * E * q),
      hdinv.mul (hqF.sub ((SAPoly.X.mul hE).mul hq)), ?_⟩
    have hwE : (fun w : ℝ => (w : ℂ) * E.eval (w : ℂ)) =O[𝓝[>] 0] (fun w : ℝ => w ^ 1) := by
      simpa using (pow_isBigO_pow (le_refl 1)).mul (poly_isBigO_one E)
    have h2 := hwE.mul h
    simp only [← pow_add] at h2
    rw [add_comm 1 K] at h2
    have h3 := (hF'.sub h2).const_mul_left d⁻¹
    refine h3.congr' ?_ EventuallyEq.rfl
    filter_upwards [hDG] with w hw
    rw [hDE] at hw
    simp only [eval_mul, eval_C, eval_sub, eval_X]
    field_simp
    linear_combination (-1 : ℂ) * hw

/-- Graded jets from a convergent power series: if `F(w) = Σ c_k w^k` near `0+` with
`c_k ∈ 𝒮_{d+k}`, then `w^d F` has graded jets. -/
lemma of_hasSum {F : ℝ → ℂ} {c : ℕ → ℂ} {r : ℝ} (d : ℕ) (hr : 0 < r)
    (hF : ∀ w : ℝ, 0 < w → w < r → HasSum (fun k => c k * (w:ℂ) ^ k) (F w))
    (hs : Summable (fun k => ‖c k‖ * r ^ k))
    (hc : ∀ k, c k ∈ saSpan (d + k)) : FiltJets (fun w => (w : ℂ) ^ d * F w) := by
  intro K
  refine ⟨∑ k ∈ Finset.range K, Polynomial.C (c k) * X ^ (d + k),
    SAPoly.sum _ fun k _ => SAPoly.monomial (hc k), ?_⟩
  have hs' : Summable (fun j => ‖c (j + K)‖ * r ^ j) := by
    have := (summable_nat_add_iff K).mpr hs
    refine (this.mul_right (r ^ K)⁻¹).congr fun j => ?_
    have hrK : r ^ K ≠ 0 := pow_ne_zero _ hr.ne'
    rw [pow_add, mul_assoc, mul_assoc, mul_inv_cancel₀ hrK, mul_one]
  set S := ∑' j, ‖c (j + K)‖ * r ^ j
  refine IsBigO.of_bound S ?_
  filter_upwards [Ioo_mem_nhdsGT (lt_min hr one_pos)] with w hw
  have hw1 : w < 1 := hw.2.trans_le (min_le_right _ _)
  have hwr : w < r := hw.2.trans_le (min_le_left _ _)
  have h1 := (hasSum_nat_add_iff' K).mpr (hF w hw.1 hwr)
  have h2 : HasSum (fun j => ‖c (j + K)‖ * r ^ j * w ^ K) (S * w ^ K) :=
    hs'.hasSum.mul_right _
  have heval : (∑ k ∈ Finset.range K, Polynomial.C (c k) * X ^ (d + k)).eval (w:ℂ) =
      (w:ℂ) ^ d * ∑ k ∈ Finset.range K, c k * (w:ℂ) ^ k := by
    simp only [eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [pow_add]; ring
  rw [heval, ← mul_sub, norm_mul, Real.norm_eq_abs (w ^ K), abs_of_pos (pow_pos hw.1 K)]
  have hb : ‖F w - ∑ k ∈ Finset.range K, c k * (w:ℂ) ^ k‖ ≤ S * w ^ K := by
    refine h1.norm_le_of_bounded h2 fun j => ?_
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hw.1, pow_add,
      ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hw.1.le hwr.le j) (norm_nonneg _)) (pow_nonneg hw.1.le K)
  have hwd : ‖(w:ℂ) ^ d‖ ≤ 1 := by
    rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hw.1]
    exact pow_le_one₀ hw.1.le hw1.le
  calc ‖(w:ℂ) ^ d‖ * ‖F w - ∑ k ∈ Finset.range K, c k * (w:ℂ) ^ k‖
      ≤ 1 * (S * w ^ K) := mul_le_mul hwd hb (norm_nonneg _) zero_le_one
    _ = S * w ^ K := one_mul _

/-- Pointwise equal functions have the same jets. -/
lemma of_eq (hF : FiltJets F) (h : ∀ w, F w = G w) : FiltJets G :=
  hF.congr (Eventually.of_forall h)

end FiltJets

/-! ## Filtered representations -/

/-- `D(w) I(w) = F(w)` for `w ≥ w₀`, with `D ∈ ℚ[w]`, `D(0) ≠ 0`, `F` analytic on `(0,∞)`, and
`w^d F` with graded jets at `0+`.  The function `F/D` is then the continuation of `I` towards
`0`; it has a pole of order at most `d` there, and its coefficient of `w^k` lies in `𝒮_{d+k}`. -/
def FiltRep (d : ℕ) (w₀ : ℝ) (I : ℝ → ℂ) : Prop :=
  ∃ (D : ℚ[X]) (F : ℝ → ℂ), D.coeff 0 ≠ 0 ∧ AnalyticOnNhd ℝ F (Ioi 0) ∧
    FiltJets (fun w => (w : ℂ) ^ d * F w) ∧
    ∀ w, w₀ ≤ w → (D.map (algebraMap ℚ ℂ)).eval (w : ℂ) * I w = F w

namespace FiltRep

variable {d : ℕ} {w₀ : ℝ} {I J : ℝ → ℂ}

lemma congr (hI : FiltRep d w₀ I) (h : ∀ w, w₀ ≤ w → I w = J w) : FiltRep d w₀ J := by
  obtain ⟨D, F, hD, hFa, hFj, hDF⟩ := hI
  exact ⟨D, F, hD, hFa, hFj, fun w hw => by rw [← h w hw]; exact hDF w hw⟩

lemma zero : FiltRep d w₀ (fun _ => 0) :=
  ⟨1, fun _ => 0, by simp, analyticOnNhd_const, by simpa using FiltJets.zero, fun w _ => by simp⟩

lemma add (hI : FiltRep d w₀ I) (hJ : FiltRep d w₀ J) : FiltRep d w₀ (fun w => I w + J w) := by
  obtain ⟨D, F, hD, hFa, hFj, hDF⟩ := hI
  obtain ⟨D', F', hD', hFa', hFj', hDF'⟩ := hJ
  refine ⟨D * D', fun w => (D'.map (algebraMap ℚ ℂ)).eval (w : ℂ) * F w +
      (D.map (algebraMap ℚ ℂ)).eval (w : ℂ) * F' w, ?_,
    ((analyticOnNhd_poly _ _).mul hFa).add ((analyticOnNhd_poly _ _).mul hFa'), ?_,
    fun w hw => ?_⟩
  · rw [mul_coeff_zero]; exact mul_ne_zero hD hD'
  · refine ((hFj.mul_poly (SAPoly.map_rat D')).add (hFj'.mul_poly (SAPoly.map_rat D))).of_eq
      fun w => ?_
    ring
  · simp only [Polynomial.map_mul, eval_mul]
    rw [← hDF w hw, ← hDF' w hw]
    ring

lemma const_mul {c : ℂ} (hc : c ∈ Problem26.KZ.Qbar) (hI : FiltRep d w₀ I) :
    FiltRep d w₀ (fun w => c * I w) := by
  obtain ⟨D, F, hD, hFa, hFj, hDF⟩ := hI
  refine ⟨D, fun w => c * F w, hD, analyticOnNhd_const.mul hFa,
    (hFj.const_mul hc).of_eq fun w => by ring, fun w hw => ?_⟩
  simp only
  rw [← hDF w hw]; ring

lemma neg (hI : FiltRep d w₀ I) : FiltRep d w₀ (fun w => -I w) := by
  have := hI.const_mul (c := -1) (neg_mem (one_mem _))
  simpa using this

lemma sub (hI : FiltRep d w₀ I) (hJ : FiltRep d w₀ J) : FiltRep d w₀ (fun w => I w - J w) := by
  simpa [sub_eq_add_neg] using hI.add hJ.neg

lemma sum {ι : Type*} (s : Finset ι) {I : ι → ℝ → ℂ} (h : ∀ i ∈ s, FiltRep d w₀ (I i)) :
    FiltRep d w₀ (fun w => ∑ i ∈ s, I i w) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero
  | @insert i s hi ih =>
    simp only [Finset.forall_mem_insert] at h
    simpa only [Finset.sum_insert hi] using h.1.add (ih h.2)

/-- The level may be raised: `𝒮_{d+k} ⊆ 𝒮_{d+1+k}`. -/
lemma succ (hI : FiltRep d w₀ I) : FiltRep (d + 1) w₀ I := by
  obtain ⟨D, F, hD, hFa, hFj, hDF⟩ := hI
  exact ⟨D, F, hD, hFa, hFj.mul_X.of_eq fun w => by ring, hDF⟩

lemma mono {e : ℕ} (hI : FiltRep d w₀ I) (h : d ≤ e) : FiltRep e w₀ I := by
  induction e, h using Nat.le_induction with
  | base => exact hI
  | succ e _ ih => exact ih.succ

/-- **A factor `w` buys one variable**: an integral in `d + 1` variables multiplied by `w`
counts as level `d`. -/
lemma mul_X (hI : FiltRep (d + 1) w₀ I) : FiltRep d w₀ (fun w => (w : ℂ) * I w) := by
  obtain ⟨D, F, hD, hFa, hFj, hDF⟩ := hI
  refine ⟨D, fun w => (w : ℂ) * F w, hD,
    (Complex.ofRealCLM.analyticOnNhd _).mul hFa, hFj.of_eq fun w => by ring, fun w hw => ?_⟩
  simp only
  rw [← hDF w hw]; ring

/-- Division by a rational linear factor that does not vanish at `0` keeps the level. -/
lemma div_lin (a b : ℚ) (hb : b ≠ 0) (hab : ∀ w : ℝ, w₀ ≤ w → (a : ℝ) * w + b ≠ 0)
    (hI : FiltRep d w₀ I) :
    FiltRep d w₀ (fun w => I w / (((a : ℝ) * w + b : ℝ) : ℂ)) := by
  obtain ⟨D, F, hD, hFa, hFj, hDF⟩ := hI
  refine ⟨(Polynomial.C a * X + Polynomial.C b) * D, F, ?_, hFa, hFj, fun w hw => ?_⟩
  · rw [mul_coeff_zero]; exact mul_ne_zero (by simpa using hb) hD
  · have h0 : (((a : ℝ) * w + b : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hab w hw
    rw [← hDF w hw]
    simp only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_C, Polynomial.map_X,
      eval_mul, eval_add, eval_C, eval_X]
    push_cast at h0 ⊢
    simp only [eq_ratCast]
    rw [mul_assoc, mul_div_assoc', mul_div_assoc', div_eq_iff h0]
    ring

/-- **A pole factor costs one level**: division by `a w` raises the level by one. -/
lemma div_X (a : ℚ) (ha : a ≠ 0) (hI : FiltRep d w₀ I) :
    FiltRep (d + 1) w₀ (fun w => I w / (((a : ℝ) * w : ℝ) : ℂ)) := by
  obtain ⟨D, F, hD, hFa, hFj, hDF⟩ := hI
  have han : AnalyticOnNhd ℝ (fun w : ℝ => (((a : ℝ) * w : ℝ) : ℂ)) (Ioi 0) := by
    have : (fun w : ℝ => (((a : ℝ) * w : ℝ) : ℂ)) = fun w : ℝ => ((a : ℝ) : ℂ) * (w : ℂ) := by
      funext w; push_cast; ring
    rw [this]
    exact analyticOnNhd_const.mul (Complex.ofRealCLM.analyticOnNhd _)
  refine ⟨D, fun w => F w / (((a : ℝ) * w : ℝ) : ℂ), hD, hFa.div han ?_, ?_, fun w hw => ?_⟩
  · intro w hw
    have : (a : ℝ) * w ≠ 0 := mul_ne_zero (by exact_mod_cast ha) (ne_of_gt hw)
    exact_mod_cast this
  · have hc : ((a⁻¹ : ℚ) : ℂ) ∈ Problem26.KZ.Qbar := ratCast_mem_Qbar _
    refine (hFj.const_mul hc).congr ?_
    filter_upwards [self_mem_nhdsWithin] with w hw
    have hw' : (w : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt (show (0:ℝ) < w from hw))
    have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha
    push_cast
    field_simp
    ring
  · simp only
    rw [← hDF w hw]; ring

end FiltRep

end SemialgMoments

end
end
