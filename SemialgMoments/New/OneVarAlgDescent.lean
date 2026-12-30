module

public import SemialgMoments.New.OneVarAlgQbar

/-!
# Descent: a rational function algebraic over `ℚ̄(t)` is in `ℚ̄(t)`

`exists_qbar_rational`: if `E'/B'` (`E', B' ∈ ℂ[t]`) is algebraic over `ℚ̄[t]` then
`E'/B' = E/B` with `E, B ∈ ℚ̄[t]`.  Proof: the Taylor coefficients at `0` of `t^k E'/B'` are
algebraic (`taylorCoeff_mem_qbar_of_bev`), and applying a `ℚ̄`-linear form `ℂ → ℚ̄` to the
coefficients of the relation `B'' · G = E'` gives a relation over `ℚ̄`.
-/

@[expose] public section
noncomputable section

open Filter Topology Polynomial Problem26

namespace SemialgMoments.OneVar

open Monodromy BranchClaim PSEval

/-- Scaling the unknown by `z^k`. -/
theorem exists_bev_pow_mul {P : KZ.Qbar[X][X]} (hP : P ≠ 0) (k : ℕ) :
    ∃ P₂ : KZ.Qbar[X][X], P₂ ≠ 0 ∧
      ∀ z w : ℂ, bev P₂ z (z ^ k * w) = z ^ (k * P.natDegree) * bev P z w := by
  set d := P.natDegree with hd
  let P₂ : KZ.Qbar[X][X] := ∑ i ∈ Finset.range (d + 1),
    C (X ^ (k * (d - i)) * P.coeff i) * X ^ i
  have hP₂c : P₂.coeff d = P.coeff d := by
    simp only [P₂, finsetSum_coeff, coeff_C_mul, coeff_X_pow]
    rw [Finset.sum_eq_single d]
    · simp
    · intro i _ hi
      simp [hi.symm]
    · intro h; simp at h
  refine ⟨P₂, fun h0 => ?_, fun z w => ?_⟩
  · have h1 : P.coeff d = 0 := by rw [← hP₂c, h0, coeff_zero]
    exact hP (leadingCoeff_eq_zero.1 h1)
  · rw [bev_eq_sum P, Finset.mul_sum]
    simp only [P₂, bev, eval₂_finsetSum, eval₂_mul, eval₂_C, eval₂_pow, eval₂_X,
      coe_eval₂RingHom]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i ≤ d := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    have e : k * d = k * (d - i) + k * i := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hi']
    rw [e, pow_add, mul_pow, ← pow_mul]
    ring

/-- Apply a `ℚ̄`-linear form to the coefficients of a polynomial. -/
def lmapPoly (l : ℂ →ₗ[KZ.Qbar] KZ.Qbar) (p : ℂ[X]) : KZ.Qbar[X] :=
  ∑ i ∈ Finset.range (p.natDegree + 1), C (l (p.coeff i)) * X ^ i

theorem coeff_lmapPoly (l : ℂ →ₗ[KZ.Qbar] KZ.Qbar) (p : ℂ[X]) (n : ℕ) :
    (lmapPoly l p).coeff n = l (p.coeff n) := by
  simp only [lmapPoly, finsetSum_coeff, coeff_C_mul, coeff_X_pow]
  by_cases hn : n ∈ Finset.range (p.natDegree + 1)
  · rw [Finset.sum_eq_single n]
    · simp
    · intro i _ hi
      simp [hi.symm]
    · intro h; exact absurd hn h
  · rw [Finset.sum_eq_zero]
    · have : p.coeff n = 0 := coeff_eq_zero_of_natDegree_lt (by
        simpa using hn)
      rw [this, map_zero]
    · intro i hi
      have : n ≠ i := fun h => hn (h ▸ hi)
      simp [this]

/-- **Descent.** -/
theorem exists_qbar_rational {z₀ : ℂ} {E' B' : ℂ[X]} (hB' : B' ≠ 0)
    (h : AlgAt z₀ (fun z => E'.eval z / B'.eval z)) :
    ∃ E B : ℂ[X], (∀ i, E.coeff i ∈ KZ.Qbar) ∧ (∀ i, B.coeff i ∈ KZ.Qbar) ∧ B ≠ 0 ∧
      E' * B = E * B' := by
  classical
  let a := algebraMap KZ.Qbar ℂ
  obtain ⟨P, hP0, hP⟩ := algAt_iff.1 h
  set d := P.natDegree with hd
  -- the relation holds wherever `B' ≠ 0`
  let N : ℂ[X] := ∑ i ∈ Finset.range (d + 1), (P.coeff i).map a * E' ^ i * B' ^ (d - i)
  have hNev : ∀ z, B'.eval z ≠ 0 →
      N.eval z = B'.eval z ^ d * bev P z (E'.eval z / B'.eval z) := by
    intro z hz
    rw [bev_eq_sum, Finset.mul_sum]
    simp only [N, eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_pow, eval_map]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i ≤ d := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    have e : d = (d - i) + i := (Nat.sub_add_cancel hi').symm
    conv_rhs => rw [e, pow_add, div_pow]
    field_simp
    exact mul_comm _ _
  have hBne : ∀ w : ℂ, ∀ᶠ z in 𝓝[≠] w, B'.eval z ≠ 0 := by
    intro w
    have han : AnalyticAt ℂ (fun z => B'.eval z) w := B'.differentiable.analyticAt w
    rcases han.eventually_eq_zero_or_eventually_ne_zero with h1 | h1
    · exact absurd (Polynomial.eq_zero_of_infinite_isRoot B' (infinite_of_mem_nhds w h1)) hB'
    · exact h1
  have hN0 : N = 0 := by
    have han : AnalyticAt ℂ (fun z => N.eval z) z₀ := N.differentiable.analyticAt z₀
    have h1 : ∀ᶠ z in 𝓝[≠] z₀, N.eval z = 0 := by
      filter_upwards [hP, hBne z₀] with z hz hz'
      rw [hNev z hz', hz, mul_zero]
    have h2 := han.frequently_zero_iff_eventually_zero.1 h1.frequently
    exact Polynomial.eq_zero_of_infinite_isRoot N (infinite_of_mem_nhds z₀ h2)
  have hglob : ∀ z, B'.eval z ≠ 0 → bev P z (E'.eval z / B'.eval z) = 0 := by
    intro z hz
    have := hNev z hz
    rw [hN0, Polynomial.eval_zero] at this
    rcases mul_eq_zero.1 this.symm with h3 | h3
    · exact absurd h3 (pow_ne_zero _ hz)
    · exact h3
  -- split off the power of `X`
  obtain ⟨B'', hBB, hndvd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd B' hB' 0
  set k := rootMultiplicity 0 B' with hk
  rw [C_0, sub_zero] at hBB hndvd
  have hB''0 : B''.eval 0 ≠ 0 := by
    intro h0
    apply hndvd
    have := dvd_iff_isRoot.2 (show IsRoot B'' 0 from h0)
    rwa [C_0, sub_zero] at this
  let h₂ : ℂ → ℂ := fun z => E'.eval z / B''.eval z
  have hB''an : AnalyticAt ℂ (fun z => B''.eval z) 0 := B''.differentiable.analyticAt 0
  have hB''ne : ∀ᶠ z in 𝓝 (0 : ℂ), B''.eval z ≠ 0 :=
    hB''an.continuousAt.eventually_ne hB''0
  have hh₂ : AnalyticAt ℂ h₂ 0 := (E'.differentiable.analyticAt 0).div hB''an hB''0
  obtain ⟨P₂, hP₂0, hP₂⟩ := exists_bev_pow_mul hP0 k
  have hrel₂ : ∀ᶠ z in 𝓝 (0 : ℂ), bev P₂ z (h₂ z) = 0 := by
    refine (analyticAt_bev P₂ hh₂).frequently_zero_iff_eventually_zero.1 (Eventually.frequently ?_)
    filter_upwards [hB''ne.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with z hz hz0
    have hz0' : z ≠ 0 := hz0
    have hB'z : B'.eval z = z ^ k * B''.eval z := by rw [hBB]; simp
    have hB'ne : B'.eval z ≠ 0 := by rw [hB'z]; exact mul_ne_zero (pow_ne_zero _ hz0') hz
    have e : h₂ z = z ^ k * (E'.eval z / B'.eval z) := by
      simp only [h₂]
      rw [hB'z]
      field_simp
    rw [e, hP₂, hglob z hB'ne, mul_zero]
  have hcoef : ∀ m, taylorCoeff h₂ m ∈ KZ.Qbar := taylorCoeff_mem_qbar_of_bev hh₂ hP₂0 hrel₂
  -- the power series identity `B'' G = E'`
  obtain ⟨ρ, hρ, hG, hev⟩ := taylor_represents hh₂
  set G : PowerSeries ℂ := PowerSeries.mk fun n => iteratedDeriv n h₂ 0 / (n.factorial : ℂ)
    with hGdef
  let g₀ : ℕ → KZ.Qbar := fun m => ⟨taylorCoeff h₂ m, hcoef m⟩
  have hGc : ∀ m, PowerSeries.coeff m G = a (g₀ m) := fun m => by
    rw [hGdef, PowerSeries.coeff_mk]; rfl
  obtain ⟨ρ₁, hρ₁, hball⟩ := Metric.eventually_nhds_iff_ball.1 hB''ne
  set r := min ρ ρ₁ with hr
  have hr0 : 0 < r := lt_min hρ hρ₁
  have hGr : AbsConv G r := absConv_mono hG hr0.le (min_le_left _ _)
  have hid : (B'' : PowerSeries ℂ) * G = (E' : PowerSeries ℂ) := by
    rw [← sub_eq_zero]
    have h1 : AbsConv ((B'' : PowerSeries ℂ) * G) r :=
      AbsConv.mul hr0.le (AbsConv.polynomial hr0.le _) hGr
    have h2 : AbsConv (-(E' : PowerSeries ℂ)) r := by
      have := AbsConv.polynomial hr0.le (-E') (ρ := r)
      rwa [Polynomial.coe_neg] at this
    rw [sub_eq_add_neg]
    refine eq_zero_of_eval_eq_zero hr0 (AbsConv.add hr0.le h1 h2) fun t ht => ?_
    have ht1 : ‖t‖ ≤ ρ := ht.le.trans (min_le_left _ _)
    have ht2 : B''.eval t ≠ 0 := hball t (by
      rw [mem_ball_zero_iff]; exact ht.trans_le (min_le_right _ _))
    rw [eval_add hr0.le h1 h2 ht.le, eval_mul hr0.le (AbsConv.polynomial hr0.le _) hGr ht.le,
      eval_polynomial hr0.le _ ht.le, hev t ht1, ← Polynomial.coe_neg,
      eval_polynomial hr0.le _ ht.le]
    simp only [h₂, eval_neg]
    field_simp
    ring
  -- a `ℚ̄`-linear form with `l (B''(0)) = 1`
  set b := B''.coeff 0 with hb
  have hb0 : b ≠ 0 := by rwa [hb, coeff_zero_eq_eval_zero]
  obtain ⟨l, hl⟩ := LinearMap.exists_leftInverse_of_injective
    (LinearMap.toSpanSingleton KZ.Qbar ℂ b) (by
      rw [LinearMap.ker_eq_bot]
      intro x y hxy
      simp only [LinearMap.toSpanSingleton_apply] at hxy
      exact smul_left_injective _ hb0 hxy)
  have hlb : l b = 1 := by
    have := LinearMap.congr_fun hl 1
    simpa using this
  have hlmul : ∀ (c : ℂ) (q : KZ.Qbar), l (c * a q) = l c * q := by
    intro c q
    have : c * a q = q • c := by rw [Algebra.smul_def]; exact mul_comm _ _
    rw [this, map_smul, smul_eq_mul, mul_comm]
  let Bq := lmapPoly l B''
  let Eq := lmapPoly l E'
  have hid₂ : ((Bq.map a : ℂ[X]) : PowerSeries ℂ) * G = ((Eq.map a : ℂ[X]) : PowerSeries ℂ) := by
    ext n
    have h1 := congrArg (PowerSeries.coeff n) hid
    rw [PowerSeries.coeff_mul] at h1 ⊢
    rw [Polynomial.coeff_coe] at h1
    rw [Polynomial.coeff_coe, coeff_map, coeff_lmapPoly]
    rw [← h1, map_sum, map_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Polynomial.coeff_coe, coeff_map, coeff_lmapPoly, Polynomial.coeff_coe, hGc, hlmul,
      map_mul]
  have hpoly : E' * Bq.map a = Eq.map a * B'' := by
    apply Polynomial.coe_injective ℂ
    rw [Polynomial.coe_mul, Polynomial.coe_mul, ← hid, ← hid₂]
    ring
  refine ⟨Eq.map a, Bq.map a * X ^ k, fun i => ?_, fun i => ?_, ?_, ?_⟩
  · rw [coeff_map]; exact (Eq.coeff i).2
  · rw [coeff_mul_X_pow']
    split_ifs
    · rw [coeff_map]; exact (Bq.coeff _).2
    · exact zero_mem _
  · refine mul_ne_zero (fun h0 => ?_) (pow_ne_zero _ X_ne_zero)
    have h1 : (Bq.map a).coeff 0 = 1 := by
      rw [coeff_map, coeff_lmapPoly, hlb, map_one]
    rw [h0, coeff_zero] at h1
    exact zero_ne_one h1
  · rw [← mul_assoc, hpoly, hBB]
    ring

end SemialgMoments.OneVar

end
end

#print axioms SemialgMoments.OneVar.exists_qbar_rational
