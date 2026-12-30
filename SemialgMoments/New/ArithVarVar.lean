module

public import SemialgMoments.New.ArithVarRealise
public import SemialgMoments.New.ArithVarParam
public import SemialgMoments.New.ArithVarLerch
public import SemialgMoments.New.ArithVarUpper

/-!
# Explicit variations: finite sums (Theorem B, converse) and Lerch sums (eq. (jump))
-/

@[expose] public section
noncomputable section

namespace SemialgMoments.ArithVar

open Complex Filter Topology Set MeasureTheory Problem26
open OAI.NumberTheory.Transcendence

/-- A finite sum `Σ c_{β,j} r^β (log r)^j` on the positive ray. -/
def nilR (T : Finset (ℚ × ℕ)) (c : ℚ × ℕ → ℂ) (r : ℝ) : ℂ :=
  ∑ p ∈ T, c p * ((r ^ ((p.1 : ℚ) : ℝ) : ℝ) : ℂ) * ((Real.log r : ℝ) : ℂ) ^ p.2

theorem nilsson_ofReal (T : Finset (ℚ × ℕ)) (c : ℚ × ℕ → ℂ) {r : ℝ} (hr : 0 < r) :
    FiltVar.nilsson T c (r : ℂ) = nilR T c r := by
  unfold FiltVar.nilsson nilR
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Complex.ofReal_cpow hr.le, Complex.ofReal_log hr.le]
  norm_cast

theorem analyticAt_nilsson (T : Finset (ℚ × ℕ)) (c : ℚ × ℕ → ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    AnalyticAt ℂ (FiltVar.nilsson T c) z := by
  unfold FiltVar.nilsson
  refine Finset.analyticAt_fun_sum _ fun p _ => ?_
  exact (analyticAt_const.mul (analyticAt_id.cpow analyticAt_const hz)).mul
    ((analyticAt_clog hz).pow _)

theorem VarOf.congr {M : ℕ → ℂ} {Δ Δ' : ℝ → ℂ} (h : VarOf M Δ)
    (he : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), Δ' t = Δ t) : VarOf M Δ' := by
  obtain ⟨G, ρ', t₀, t₁, γ, γ', F, F', Φ, Φ', h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11,
    h12, h13, h14, h15, h16, h17⟩ := h
  refine ⟨G, ρ', t₀, t₁, γ, γ', F, F', Φ, Φ', h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11,
    h12, h13, h14, h15, h16, ?_⟩
  filter_upwards [h17, he] with t ht ht'
  rw [ht', ht]

theorem InV.congr {n : ℕ} {Δ Δ' : ℝ → ℂ} (h : InV n Δ)
    (he : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), Δ' t = Δ t) : InV n Δ' := by
  obtain ⟨M, hM, hV⟩ := h
  exact ⟨M, hM, hV.congr he⟩

theorem varOf_zero : VarOf (fun _ => 0) (fun _ => 0) :=
  ⟨fun _ => 0, 1, 0, 1, fun s => ((s : ℝ) : ℂ), fun s => ((s : ℝ) : ℂ), fun _ _ => 0,
    fun _ _ => 0, fun _ => 0, fun _ => 0, fun t _ => by simp [hasSum_zero], by simp,
    one_pos, by fun_prop, by fun_prop, by simp, by simp, by simp, by simp,
    ⟨fun _ => analyticAt_const, fun _ => Eventually.of_forall fun _ => EventuallyEq.rfl⟩,
    ⟨fun _ => analyticAt_const, fun _ => Eventually.of_forall fun _ => EventuallyEq.rfl⟩,
    EventuallyEq.rfl, EventuallyEq.rfl, fun _ _ _ => ⟨analyticAt_const, analyticAt_const⟩,
    EventuallyEq.rfl, EventuallyEq.rfl, Eventually.of_forall fun _ => by simp⟩

/-- **Theorem B, converse (finite realisation).**  Every finite sum
`Σ c_{β,j} t^β (log t)^j` with `c_{β,j} ∈ π 𝒮_{n-1-j}` belongs to `𝒱_n`.  Unconditional. -/
theorem thmB_converse {n : ℕ} (T : Finset (ℚ × ℕ)) (c : ℚ × ℕ → ℂ)
    (hc : ∀ p ∈ T, FiltVar.piSA n p.2 (c p)) : InV n (nilR T c) := by
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  rcases n with _ | q
  · have h0 : ∀ p ∈ T, c p = 0 := fun p hp => by
      rcases hc p hp with h | ⟨h, -⟩
      · exact h
      · exact absurd h (Nat.not_lt_zero _)
    have : nilR T c = fun _ => 0 := by
      funext r
      exact Finset.sum_eq_zero fun p hp => by rw [h0 p hp]; simp
    rw [this]
    exact ⟨fun _ => 0, hasPres_zero 0, varOf_zero⟩
  · -- the coefficients of `P = Δ/(2πi)`
    set c' : ℚ × ℕ → ℂ := fun p => if p ∈ T ∧ c p ≠ 0 then c p / (2 * Real.pi * I) else 0 with hc'
    set T' := T.filter (fun p => c p ≠ 0) with hT'
    have hmem : ∀ p ∈ T', p.2 ≤ q ∧ c' p ∈ saSpan (q - p.2) := by
      intro p hp
      obtain ⟨hpT, hne⟩ := Finset.mem_filter.1 hp
      rcases hc p hpT with h | ⟨hlt, a, ha, hca⟩
      · exact absurd h hne
      · refine ⟨by omega, ?_⟩
        have : c' p = (1 / (2 * I)) * a := by
          have e : c' p = c p / (2 * Real.pi * I) := by simp [hc', hpT, hne]
          rw [e, hca]
          field_simp
        rw [this, show q - p.2 = q + 1 - 1 - p.2 by omega]
        refine qbar_mul_mem_saSpan (div_mem (one_mem _) (mul_mem ?_ FiltVar.I_mem_Qbar)) ha
        exact_mod_cast natCast_mem KZ.Qbar 2
    obtain ⟨K, hK, hMB⟩ := inIM_nilsson T' c' hmem
    have hH : HolExt (nilR T' c') :=
      ⟨1, FiltVar.nilsson T' c', one_pos, fun z hz _ => analyticAt_nilsson T' c' hz,
        fun r hr _ => nilsson_ofReal T' c' hr⟩
    refine (thmA_superset hK hMB hH).congr (Eventually.of_forall fun t => ?_)
    unfold nilR
    rw [Finset.mul_sum, hT', Finset.sum_filter]
    refine Finset.sum_congr rfl fun p hp => ?_
    by_cases h : c p = 0
    · simp [h]
    · have e : c' p = c p / (2 * Real.pi * I) := by simp [hc', hp, h]
      rw [ite_eq_left h, e]
      have h2 : (2 * (Real.pi : ℂ) * I) ≠ 0 := by simp [hpi]
      field_simp

/-- **The variation of a Lerch sum, eq. (jump).**  For the sequence
`M_m = Σ A_{a,d}/(m+a)^d` the branch obtained by one positive circuit about `1` (based at `1/2`)
minus the original branch is `-2πi Σ A_{a,d} t^{-a} (log t)^{d-1}/(d-1)!`.  Purely analytic: the
`A_{a,d}` are arbitrary complex numbers. -/
theorem varOf_lerch (E : Finset (ℚ × ℕ)) (A : ℚ × ℕ → ℂ) (hE : ∀ p ∈ E, 0 < p.1 ∧ 1 ≤ p.2) :
    VarOf (fun m : ℕ => ∑ p ∈ E, A p / ((m : ℂ) + ((p.1 : ℚ) : ℂ)) ^ p.2)
      (fun t : ℝ => -(2 * Real.pi * I * lerchDens E A (t : ℂ))) := by
  obtain ⟨Tail, hTail, hsum⟩ := lerch_series_eq E A hE
  have key := varOf_cauchy
    (M := fun m : ℕ => ∑ p ∈ E, A p / ((m : ℂ) + ((p.1 : ℚ) : ℂ)) ^ p.2)
    (Pc := lerchDens E A) (Tail := Tail) (a := 1) (b := 2) (r := 1 / 2) (-1)
    (by norm_num) (by norm_num) (by norm_num) ?_
    (fun z hz _ => analyticAt_lerchDens E A hz)
    (fun z hz => hTail z (by rw [Metric.mem_ball, dist_zero_right]; linarith))
  · exact key.congr (Eventually.of_forall fun t => by ring)
  · intro t ht
    have h := hsum t (by simpa using ht)
    have e : (∫ u in (1 : ℝ)..2, lerchDens E A (u : ℂ) / ((u : ℂ) - t)) + Tail t =
        -1 * cauJ (lerchDens E A) 1 2 t + Tail t := by
      rw [cauJ]; ring
    rw [e] at h
    exact h

end SemialgMoments.ArithVar
