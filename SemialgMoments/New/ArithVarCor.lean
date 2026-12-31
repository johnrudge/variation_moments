module

public import SemialgMoments.New.ArithVarMain
public import SemialgMoments.New.ArithVarOps

/-!
# Arithmetic variation: corollaries and the checks of the hypothesis `VarInclusion`

* Checks of `VarInclusion` (non-vacuity, guards, cross-check with `FiltVarFor`).
* Theorem B: stability under `ℚ̄(t)[∂_t]`; Corollary 13.1 at `t = 0` (log degree `< n`, sharp);
  Taylor truncations (Proposition 13.2, finite part; the `e^t` example, finite part);
  sharpness of Proposition 4.5.
-/

@[expose] public section
noncomputable section

namespace SemialgMoments.ArithVar

open Complex Filter Topology Set MeasureTheory Problem26 Asymptotics
open OAI.NumberTheory.Transcendence

private theorem two_pi_I_ne : (2 * (Real.pi : ℂ) * I) ≠ 0 := by
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  simp [hpi]

theorem two_mem_Qbar : (2 : ℂ) ∈ KZ.Qbar := by exact_mod_cast natCast_mem KZ.Qbar 2

/-- `2πi x ∈ π 𝒮_{n-1-j}` iff `x ∈ 𝒮_{n-1-j}`. -/
theorem piSA_two_pi_I_mul {n j : ℕ} {x : ℂ} :
    FiltVar.piSA n j (2 * Real.pi * I * x) ↔ x = 0 ∨ (j < n ∧ x ∈ saSpan (n - 1 - j)) := by
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  constructor
  · rintro (h | ⟨hj, a, ha, hca⟩)
    · exact Or.inl ((mul_eq_zero.1 h).resolve_left two_pi_I_ne)
    · refine Or.inr ⟨hj, ?_⟩
      have h1 : 2 * I * x = a := by apply mul_left_cancel₀ hpi; linear_combination hca
      have hx : x = (-I / 2) * a := by
        rw [← h1]; linear_combination x * Complex.I_mul_I
      rw [hx]
      exact qbar_mul_mem_saSpan (div_mem (neg_mem FiltVar.I_mem_Qbar) two_mem_Qbar) ha
  · rintro (h | ⟨hj, hx⟩)
    · exact Or.inl (by rw [h, mul_zero])
    · exact Or.inr ⟨hj, 2 * I * x, qbar_mul_mem_saSpan (mul_mem two_mem_Qbar FiltVar.I_mem_Qbar) hx,
        by ring⟩

/-! ## Checks of `VarInclusion` -/

/-- A presentation of an element of `ℐ_0` with polynomial growth satisfies the mass bound. -/
theorem massBound_of_inI_zero {K : (Fin 1 → ℝ) → ℂ} {P : ℝ → ℂ} (hK : ParamRep 0 K P) (C : ℝ)
    (m : ℕ) (hP : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), ‖P r‖ ≤ C * r ^ (-(m : ℤ))) : MassBound K := by
  obtain ⟨ε, hε, hev⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (hK.ev.and hP)
  refine massBound_zero_of (measurable_of_sa hK.sa) C m ε hε fun y hy0 hyε => ?_
  obtain ⟨⟨-, h1⟩, h2⟩ := hev ⟨hy0, hyε⟩
  rw [h1, par_integral_fin_zero] at h2
  have : (Fin.cons (y 0) default : Fin 1 → ℝ) = y := by
    funext i; fin_cases i; rfl
  simpa only [fib, this] using h2

/-- **Guard (transcendental data).**  `-2πi · π/t` is not in `2πi ℐ_0`. -/
theorem not_inTwoPiI_one_pi :
    ¬ InTwoPiI 1 (fun t : ℝ => -(2 * Real.pi * I * ((Real.pi : ℂ) / (t : ℂ)))) := by
  rintro ⟨P, ⟨K, hK⟩, hP⟩
  have hPe : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), P r = -((Real.pi : ℂ) / (r : ℂ)) := by
    filter_upwards [hP] with r hr
    apply mul_left_cancel₀ two_pi_I_ne
    rw [← hr]; ring
  have hMB : MassBound K := massBound_of_inI_zero hK Real.pi 1 (by
    filter_upwards [hPe, self_mem_nhdsWithin] with r hr hr0
    have hr0' : (0 : ℝ) < r := hr0
    rw [hr, norm_neg, norm_div, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_pos Real.pi_pos, abs_of_pos hr0']
    simp [div_eq_mul_inv])
  have := (prop_moving_nilR hK hMB {((-1 : ℚ), 0)} (fun _ => -(Real.pi : ℂ)) (by
    filter_upwards [hPe, self_mem_nhdsWithin] with r hr hr0
    have hr0' : (0 : ℝ) < r := hr0
    rw [hr, nilR, Finset.sum_singleton]
    have : ((((-1 : ℚ) : ℚ) : ℝ)) = -1 := by norm_num
    rw [this, Real.rpow_neg_one]
    push_cast; ring) _ (Finset.mem_singleton_self _)).1
  exact pi_notMem_saSpan_zero (by simpa using neg_mem this)

/-- **Guard (transcendental data), continued.**  The sequence `π/(m+1)` — the moments of the
one-variable data `f = x`, density `π·1_{(0,1)}`, semialgebraic over `ℝ` but not over the real
algebraic numbers — has the variation `-2πi·π/t`, which is not in `2πi ℐ_0`.  So the inclusion of
Theorem A fails without definability over `k`. -/
theorem varInclusion_guard :
    (∀ m : ℕ, ∫ a : ℝ, (a : ℂ) ^ m * ((Real.pi : ℂ) * FiltVar.unitInd a) =
      (Real.pi : ℂ) / ((m : ℂ) + 1)) ∧
    ∃ Δ : ℝ → ℂ, VarOf (fun m : ℕ => (Real.pi : ℂ) / ((m : ℂ) + 1)) Δ ∧ ¬ InTwoPiI 1 Δ := by
  refine ⟨fun m => ?_, _, ?_, not_inTwoPiI_one_pi⟩
  · have := FiltVar.integral_pow_mul_unitInd m
    rw [show (Real.pi : ℂ) / ((m : ℂ) + 1) = (Real.pi : ℂ) * (1 / ((m : ℂ) + 1)) by ring,
      ← this, ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun a => by ring)
  · have h := varOf_lerch {((1 : ℚ), 1)} (fun _ => (Real.pi : ℂ)) (by simp)
    have e : (fun m : ℕ => ∑ p ∈ ({((1 : ℚ), 1)} : Finset (ℚ × ℕ)),
        (Real.pi : ℂ) / ((m : ℂ) + ((p.1 : ℚ) : ℂ)) ^ p.2) =
        fun m : ℕ => (Real.pi : ℂ) / ((m : ℂ) + 1) := by
      funext m; simp
    rw [e] at h
    refine h.congr (Eventually.of_forall fun t => ?_)
    simp [lerchDens, Complex.cpow_neg_one, div_eq_mul_inv]

/-- Consequently, under the hypothesis, `π/(m+1)` has no presentation of dimension `1`. -/
theorem not_hasPres_one_pi (hV : VarInclusion 1) :
    ¬ HasPres 1 (fun m : ℕ => (Real.pi : ℂ) / ((m : ℂ) + 1)) := fun h => by
  obtain ⟨-, Δ, hΔ, hn⟩ := varInclusion_guard
  exact hn (hV Δ ⟨_, h, hΔ⟩)

/-- **Non-vacuity in dimension `1`.**  For `c` algebraic, EVERY difference of two branches of
`Σ c t^m/(m+1)` (the moments of `c·1_{(0,1)}`), along all pairs of paths, lies in `2πi ℐ_0`:
it is `2πi · n c/t`, `n ∈ ℤ`. -/
theorem inTwoPiI_one_of_lebesgue {c : ℂ} (hc : c ∈ KZ.Qbar) {Δ : ℝ → ℂ}
    (h : VarOf (fun m : ℕ => c / ((m : ℂ) + 1)) Δ) : InTwoPiI 1 Δ := by
  obtain ⟨n, hn⟩ := varOf_log_classify c h
  refine ⟨fun r => (n : ℂ) * c / (r : ℂ), (inI_zero_iff _).2 ⟨_, ?_, Eventually.of_forall fun _ => rfl⟩,
    hn⟩
  have hc' : Geo.SA ∅ (fun _ : ℝ => c) := sa_qbar hc
  sadef

/-- The instance is not empty: `-2πi/t` is such a difference. -/
theorem varOf_lebesgue : VarOf (fun m : ℕ => (1 : ℂ) / ((m : ℂ) + 1))
    (fun t : ℝ => -(2 * Real.pi * I * (1 / (t : ℂ)))) := by
  have h := varOf_lerch {((1 : ℚ), 1)} (fun _ => (1 : ℂ)) (by simp)
  have e : (fun m : ℕ => ∑ p ∈ ({((1 : ℚ), 1)} : Finset (ℚ × ℕ)),
      (1 : ℂ) / ((m : ℂ) + ((p.1 : ℚ) : ℂ)) ^ p.2) = fun m : ℕ => (1 : ℂ) / ((m : ℂ) + 1) := by
    funext m; simp
  rw [e] at h
  refine h.congr (Eventually.of_forall fun t => ?_)
  simp [lerchDens, Complex.cpow_neg_one]

/-- The monomial `-2πi t^{-1} (log t)^n / n!` (the variation of `L_{1,n+1}`) is in `𝒱_{n+1}`. -/
theorem inV_lerch_one (n : ℕ) :
    InV (n + 1) (nilR {((-1 : ℚ), n)} (fun _ => 2 * Real.pi * I * (-1 / (n.factorial : ℂ)))) := by
  refine thmB_converse _ _ fun p hp => ?_
  rw [Finset.mem_singleton] at hp
  subst hp
  refine piSA_two_pi_I_mul.2 (Or.inr ⟨Nat.lt_succ_self n, ?_⟩)
  have : (-1 / (n.factorial : ℂ)) = (-1 / (n.factorial : ℂ)) * 1 := by ring
  rw [this]
  exact qbar_mul_mem_saSpan (div_mem (neg_mem (one_mem _)) (natCast_mem _ _)) (one_mem_saSpan _)

/-- **Guard (dimension).**  The element `-2πi t^{-1}(log t)^n/n!` of `𝒱_{n+1}` is not `2πi` times
a parameter integral in fewer than `n` variables satisfying the mass bound: the index `n - 1` in
`𝒱_n ⊆ 2πi ℐ_{n-1}` cannot be lowered. -/
theorem varInclusion_dim_guard (n : ℕ) {q : ℕ} (hq : q < n) :
    ¬ ∃ (K : (Fin (q + 1) → ℝ) → ℂ) (P : ℝ → ℂ), ParamRep q K P ∧ MassBound K ∧
      ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
        nilR {((-1 : ℚ), n)} (fun _ => 2 * Real.pi * I * (-1 / (n.factorial : ℂ))) t =
          2 * Real.pi * I * P t := by
  rintro ⟨K, P, hK, hMB, hP⟩
  have := (coeff_scaled hK hMB (1 / (2 * Real.pi * I)) (Δ := nilR {((-1 : ℚ), n)}
    (fun _ => 2 * Real.pi * I * (-1 / (n.factorial : ℂ)))) (by
      filter_upwards [hP] with r hr
      rw [hr]; field_simp [two_pi_I_ne]) {((-1 : ℚ), n)}
      (fun _ => 2 * Real.pi * I * (-1 / (n.factorial : ℂ))) (-1) one_pos (by
      simp only [sub_self]; exact isBigO_zero _ _) n (Finset.mem_singleton_self _)).2 hq
  have hfac : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have h3 : (1 / (2 * (Real.pi : ℂ) * I)) * (2 * Real.pi * I * (-1 / (n.factorial : ℂ))) =
      -1 / (n.factorial : ℂ) := by
    field_simp [two_pi_I_ne]
  rw [h3, div_eq_zero_iff] at this
  rcases this with h | h
  · exact one_ne_zero (neg_eq_zero.1 h)
  · exact hfac h

/-- **Cross-check with `FiltVar.FiltVarFor`.**  `VarInclusion n` and the mass bound imply the
conclusion of the earlier hypothesis `FiltVarFor n P` for every pair in at most `n` variables, for
loops based at a positive point `t₀` of the disc of convergence. -/
theorem filtVar_of_varInclusion {n : ℕ} (hV : VarInclusion n) (hM : ∀ q, n = q + 1 → MassHyp q)
    (P : SemialgPair) (hP : ∀ i, P.N i ≤ n) (G : ℂ → ℂ) (ρ : ℝ)
    (hG : ∀ t : ℂ, ‖t‖ < ρ → HasSum (fun m : ℕ => P.moment m * t ^ m) (G t))
    (t₀ : ℝ) (ht₀ : 0 < t₀) (ht₀ρ : t₀ < ρ) (γ : unitInterval → ℂ) (F : unitInterval → ℂ → ℂ)
    (hγ : Continuous γ) (h0 : γ 0 = (t₀ : ℂ)) (h1 : γ 1 = (t₀ : ℂ))
    (hF : Monodromy.IsContinuation γ F) (hF0 : F 0 =ᶠ[𝓝 (t₀ : ℂ)] G)
    (T : Finset (ℚ × ℕ)) (c : ℚ × ℕ → ℂ)
    (hT : (fun t => F 1 t - G t) =ᶠ[𝓝 (t₀ : ℂ)] FiltVar.nilsson T c) :
    ∀ p ∈ T, FiltVar.piSA n p.2 (c p) := by
  refine (thmB_finite_iff hV hM T c).1 ⟨P.moment, ⟨P, hP, fun _ => rfl⟩, ?_⟩
  have hGa := chk_analytic (ht₀.trans ht₀ρ) hG
  have hGx : ∀ x : ℝ, 0 < x → x ≤ t₀ → AnalyticAt ℂ G (x : ℂ) := fun x hx hxt =>
    hGa _ (by rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hx]; linarith)
  refine ⟨G, ρ, t₀, t₀, γ, fun _ => (t₀ : ℂ), F, fun _ => G, fun t => G t + FiltVar.nilsson T c t,
    G, hG, by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht₀]; exact ht₀ρ, ht₀, hγ,
    continuous_const, h0, rfl, h1, rfl, hF,
    ⟨fun _ => hGx t₀ ht₀ le_rfl, fun _ => Eventually.of_forall fun _ => EventuallyEq.rfl⟩,
    hF0, EventuallyEq.rfl, fun x hx hxt => ⟨(hGx x hx hxt).add
      (analyticAt_nilsson T c (Or.inl (by simpa using hx))), hGx x hx hxt⟩, ?_, EventuallyEq.rfl,
    ?_⟩
  · filter_upwards [hT] with t ht
    rw [← ht]; ring
  · filter_upwards [self_mem_nhdsWithin] with t ht
    rw [← nilsson_ofReal T c ht]; ring

/-- **Cross-check with `FiltVar.min_dim_iff`.**  From `VarInclusion` and the mass bound: a
presentation of `π^k/(m+1)^d` (`d ≥ 1`) of dimension `≤ n` exists iff `k + d ≤ n` — the same
conclusion as was drawn from `FiltVarHyp`. -/
theorem min_dim_iff' {n : ℕ} (hV : VarInclusion n) (hM : ∀ q, n = q + 1 → MassHyp q) (k : ℕ)
    {d : ℕ} (hd : 1 ≤ d) :
    HasPres n (fun m : ℕ => (Real.pi : ℂ) ^ k / ((m : ℂ) + 1) ^ d) ↔ k + d ≤ n := by
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  have h := thmC_iff hV hM {((1 : ℚ), d)} (fun _ => (Real.pi : ℂ) ^ k) (by simp [hd])
    (fun _ _ => pow_ne_zero _ hpi)
  have e : (fun m : ℕ => ∑ p ∈ ({((1 : ℚ), d)} : Finset (ℚ × ℕ)),
      (Real.pi : ℂ) ^ k / ((m : ℂ) + ((p.1 : ℚ) : ℂ)) ^ p.2) =
      fun m : ℕ => (Real.pi : ℂ) ^ k / ((m : ℂ) + 1) ^ d := by
    funext m; simp
  rw [e] at h
  rw [h]
  simp only [Finset.mem_singleton, forall_eq]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp only [pow_zero, zero_add]
    exact ⟨fun h => h.1, fun h => ⟨h, one_mem_saSpan _⟩⟩
  · rw [pi_pow_mem_saSpan_iff hk]
    omega

/-! ## Theorem B: stability under `ℚ̄(t)[∂_t]` -/

/-- Theorem B in the form `CoeffIn`. -/
theorem thmB_coeffIn {q : ℕ} (hV : VarInclusion (q + 1)) (hM : MassHyp q) (hE : ExpHyp q)
    {Δ : ℝ → ℂ} (hΔ : InV (q + 1) Δ) : CoeffIn (piSub (q + 1)) Δ := by
  obtain ⟨e, k₀, J, g, hg, hc⟩ := thmB hV hM hE hΔ
  exact ⟨e, k₀, J, g, hg, fun k j hj => mem_piSub_iff.2 (hc k j hj)⟩

/-- **Theorem B, "the bound persists after applying any operator in `ℚ̄(t)[∂_t]`".**  For
`Δ ∈ 𝒱_{q+1}` and `D = Σ_i (p_i/q_i) ∂_t^i` with `p_i, q_i ∈ ℚ̄[t]`, `q_i ≠ 0`, the function `DΔ`
has a convergent expansion (2.5) with coefficients in `π 𝒮_{q-j}`. -/
theorem thmB_diffOp {q : ℕ} (hV : VarInclusion (q + 1)) (hM : MassHyp q) (hE : ExpHyp q)
    {Δ : ℝ → ℂ} (hΔ : InV (q + 1) Δ) (m : ℕ) (p r : Fin (m + 1) → Polynomial ℂ)
    (hp : ∀ i k, (p i).coeff k ∈ KZ.Qbar) (hr : ∀ i k, (r i).coeff k ∈ KZ.Qbar)
    (hr0 : ∀ i, r i ≠ 0) :
    ∃ (e : ℕ) (k₀ : ℤ) (J : ℕ) (g : ℕ → ℂ → ℂ),
      ConvExp (fun t : ℝ => ∑ i : Fin (m + 1),
        (p i).eval (t : ℂ) / (r i).eval (t : ℂ) * iteratedDeriv i Δ t) e k₀ J g ∧
      ∀ (k : ℤ) (j : ℕ), j ≤ J → FiltVar.piSA (q + 1) j (convCoeff g k₀ k j) := by
  obtain ⟨e, k₀, J, g, hg, hc⟩ :=
    (thmB_coeffIn hV hM hE hΔ).diffOp (piSub_antitone (q + 1)) m p r hp hr hr0
  exact ⟨e, k₀, J, g, hg, fun k j hj => mem_piSub_iff.1 (hc k j hj)⟩

/-! ## Corollary 13.1 at `t = 0`, Taylor truncations, sharpness of Prop. 4.5 -/

/-- **Corollary 13.1 at the initial point** (the content of `(T^e - 1)^n W = 0` at `t = 0`): in
every expansion of every `Δ ∈ 𝒱_n` the log degree is at most `n - 1`.  Sharp by `inV_lerch_one`
(log degree exactly `n - 1` in `𝒱_n`). -/
theorem cor61_zero {n : ℕ} (hV : VarInclusion n) (hM : ∀ q, n = q + 1 → MassHyp q)
    {Δ : ℝ → ℂ} (hΔ : InV n Δ) {e : ℕ} {k₀ : ℤ} {J : ℕ} {c : ℤ → ℕ → ℂ}
    (h : PLExp' Δ e k₀ J c) (k : ℤ) (hk : k₀ ≤ k) (j : ℕ) (hj : j ≤ J) (hjn : n ≤ j) :
    c k j = 0 := by
  rcases thmB_coeff hV hM hΔ h k hk j hj with h0 | ⟨hlt, -⟩
  · exact h0
  · omega

/-- **Taylor truncations** (Proposition 13.2, finite part; the `e^t` example, finite part).  A
nonzero finite sum without logarithms whose coefficients are nonzero rational multiples of `2πi A`
(`A ≠ 0`) lies in `𝒱_n` iff `n ≥ 1` and `A ∈ 𝒮_{n-1}`: it requires exactly `1 + ℓ(A)` variables,
whatever the degree of truncation.  This applies to the Taylor polynomials of
`2πi A (log(1+t))^q` and of `2πi e^t` (`A = 1`: they all lie in `𝒱_1`). -/
theorem inV_truncation_iff {n : ℕ} (hV : VarInclusion n) (hM : ∀ q, n = q + 1 → MassHyp q)
    (T : Finset (ℚ × ℕ)) (hT : T.Nonempty) (hT0 : ∀ p ∈ T, p.2 = 0) (A : ℂ) (hA : A ≠ 0)
    (ρ : ℚ × ℕ → ℚ) (hρ : ∀ p ∈ T, ρ p ≠ 0) :
    InV n (nilR T (fun p => 2 * Real.pi * I * ((ρ p : ℂ) * A))) ↔ 1 ≤ n ∧ A ∈ saSpan (n - 1) := by
  have hρc : ∀ p ∈ T, ((ρ p : ℚ) : ℂ) ≠ 0 := fun p hp => by exact_mod_cast hρ p hp
  have hQ : ∀ x : ℚ, ((x : ℚ) : ℂ) ∈ KZ.Qbar := fun x => by
    exact_mod_cast SubfieldClass.ratCast_mem KZ.Qbar x
  rw [thmB_finite_iff hV hM]
  constructor
  · intro h
    obtain ⟨p, hp⟩ := hT
    rcases piSA_two_pi_I_mul.1 (h p hp) with h0 | ⟨hlt, hm⟩
    · exact absurd h0 (mul_ne_zero (hρc p hp) hA)
    · rw [hT0 p hp] at hlt hm
      refine ⟨hlt, ?_⟩
      have : A = ((ρ p : ℂ))⁻¹ * ((ρ p : ℂ) * A) := by field_simp [hρc p hp]
      rw [this]
      exact qbar_mul_mem_saSpan (inv_mem (hQ _)) (by simpa using hm)
  · rintro ⟨hn, hAm⟩ p hp
    refine piSA_two_pi_I_mul.2 (Or.inr ⟨by rw [hT0 p hp]; exact hn, ?_⟩)
    rw [hT0 p hp]
    exact qbar_mul_mem_saSpan (hQ _) (by simpa using hAm)

/-- Unconditional half for `A = 1`: e.g. every Taylor truncation of `2πi e^t` is in `𝒱_1`. -/
theorem inV_one_of_rational (T : Finset (ℚ × ℕ)) (hT0 : ∀ p ∈ T, p.2 = 0) (ρ : ℚ × ℕ → ℚ) :
    InV 1 (nilR T (fun p => 2 * Real.pi * I * (ρ p : ℂ))) := by
  refine thmB_converse T _ fun p hp => piSA_two_pi_I_mul.2 (Or.inr ⟨by rw [hT0 p hp]; exact one_pos, ?_⟩)
  have : ((ρ p : ℚ) : ℂ) = ((ρ p : ℚ) : ℂ) * 1 := by ring
  rw [this]
  exact qbar_mul_mem_saSpan (by exact_mod_cast SubfieldClass.ratCast_mem KZ.Qbar (ρ p)) (one_mem_saSpan _)

/-- **Sharpness of Proposition 4.5** (the remark after it): for `A ≠ 0`, the monomial
`r^β (log r)^j A` is a parameter integral in `q` variables (with the mass bound) iff
`j + ℓ(A) ≤ q`. -/
theorem inIM_monomial_iff {q : ℕ} (β : ℚ) (j : ℕ) {A : ℂ} (hA : A ≠ 0) :
    InIM q (nilR {(β, j)} (fun _ => A)) ↔ j ≤ q ∧ A ∈ saSpan (q - j) := by
  constructor
  · rintro ⟨K, hK, hMB⟩
    have := prop_moving_nilR hK hMB {(β, j)} (fun _ => A) (Eventually.of_forall fun _ => rfl)
      (β, j) (Finset.mem_singleton_self _)
    refine ⟨?_, this.1⟩
    by_contra hlt
    exact hA (this.2 (not_le.1 hlt))
  · rintro ⟨hj, hAm⟩
    exact inIM_nilsson _ _ fun p hp => by
      rw [Finset.mem_singleton] at hp; subst hp; exact ⟨hj, hAm⟩

end SemialgMoments.ArithVar
