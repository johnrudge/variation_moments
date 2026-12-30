module

public import SemialgMoments.Families.PiLevel
public import SemialgMoments.Families.LiftProof

/-!
# Proposition gap, as stated

For `q ≥ 1` and `A ≠ 0`: `Δ_q = 2πi A (log(1+t))^q ∈ 𝒱_n ⇔ n ≥ q + 1 + ℓ(A)`; and each nonzero
Taylor polynomial of `Δ_q` at zero lies in `𝒱_n` exactly when `n ≥ 1 + ℓ(A)`. A Taylor polynomial
of degree `≤ N` is a polynomial `P` with `Δ_q(t) - P(t) = O(t^{N+1})` as `t → 0+`.
-/

@[expose] public section
noncomputable section

namespace SemialgMoments.ArithVar

open Filter Topology Asymptotics Polynomial Complex Finset

/-! ### Uniqueness of Taylor polynomials -/

theorem eval_zero_of_isBigO (N : ℕ) (D : ℂ[X])
    (h : (fun t : ℝ => D.eval (t : ℂ)) =O[𝓝[>] 0] (fun t : ℝ => t ^ (N + 1))) : D.eval 0 = 0 := by
  have h1 : Tendsto (fun t : ℝ => D.eval (t : ℂ)) (𝓝[>] 0) (𝓝 (D.eval 0)) := by
    have := ((D.continuous.comp continuous_ofReal).tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    simpa [Function.comp_def] using this
  have h2 : Tendsto (fun t : ℝ => D.eval (t : ℂ)) (𝓝[>] 0) (𝓝 0) := by
    refine h.trans_tendsto ?_
    have := ((continuous_pow (N + 1)).tendsto (0 : ℝ)).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    simpa using this
  exact tendsto_nhds_unique h1 h2

theorem poly_eq_zero_of_isBigO : ∀ (N : ℕ) (D : ℂ[X]), D.natDegree ≤ N →
    (fun t : ℝ => D.eval (t : ℂ)) =O[𝓝[>] 0] (fun t : ℝ => t ^ (N + 1)) → D = 0 := by
  intro N
  induction N with
  | zero =>
    intro D hD h
    rw [eq_C_of_natDegree_le_zero hD, coeff_zero_eq_eval_zero, eval_zero_of_isBigO 0 D h, map_zero]
  | succ n ih =>
    intro D hD h
    have h0 := eval_zero_of_isBigO _ D h
    obtain ⟨D', rfl⟩ : X ∣ D := X_dvd_iff.2 (by rw [coeff_zero_eq_eval_zero]; exact h0)
    by_cases hD' : D' = 0
    · rw [hD', mul_zero]
    have hdeg : D'.natDegree ≤ n := by rw [natDegree_X_mul hD'] at hD; omega
    have hinv : (fun t : ℝ => ((t : ℂ))⁻¹) =O[𝓝[>] 0] (fun t : ℝ => t⁻¹) :=
      IsBigO.of_bound 1 (Eventually.of_forall fun t => by simp)
    have h' := (h.mul hinv).congr' (f₂ := fun t : ℝ => D'.eval (t : ℂ))
      (g₂ := fun t : ℝ => t ^ (n + 1))
      (by
        filter_upwards [self_mem_nhdsWithin] with t ht
        have : (t : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt ht)
        simp only [eval_mul, eval_X]
        field_simp)
      (by
        filter_upwards [self_mem_nhdsWithin] with t ht
        have : t ≠ 0 := ne_of_gt ht
        field_simp
        ring)
    rw [ih D' hdeg h', mul_zero]

/-! ### Rational Taylor polynomials of `log(1+t)^q` -/

/-- The partial sums of `log(1+t)`. -/
def logS (N : ℕ) : ℚ[X] := -∑ i ∈ range N, C (1 / ((i : ℚ) + 1)) * (-X) ^ (i + 1)

theorem aeval_logS (N : ℕ) (t : ℝ) :
    aeval t (logS N) = -∑ i ∈ range N, (-t) ^ (i + 1) / ((i : ℝ) + 1) := by
  simp [logS, map_sum, div_eq_mul_inv, mul_comm]

theorem log_sub_logS (N : ℕ) :
    (fun t : ℝ => Real.log (1 + t) - aeval t (logS N)) =O[𝓝 0] (fun t : ℝ => t ^ (N + 1)) := by
  refine IsBigO.of_bound 2 ?_
  have hev : ∀ᶠ t : ℝ in 𝓝 0, |t| < 1 / 2 := by
    have h0 : Tendsto (fun t : ℝ => |t|) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_abs.tendsto (0 : ℝ))
    exact h0.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  filter_upwards [hev] with t ht
  have h1 : |(-t)| < 1 := by rw [abs_neg]; linarith
  have h := Real.abs_log_sub_add_sum_range_le h1 N
  rw [abs_neg, sub_neg_eq_add] at h
  rw [aeval_logS, Real.norm_eq_abs, Real.norm_eq_abs, sub_neg_eq_add, add_comm (Real.log _),
    abs_pow]
  calc _ ≤ |t| ^ (N + 1) / (1 - |t|) := h
    _ ≤ 2 * |t| ^ (N + 1) := by
      rw [div_le_iff₀ (by linarith)]
      have : 0 ≤ |t| ^ (N + 1) := by positivity
      nlinarith

theorem isBigO_one_of_continuousAt {f : ℝ → ℝ} (hf : ContinuousAt f 0) :
    f =O[𝓝 0] (fun _ => (1 : ℝ)) :=
  hf.tendsto.isBigO_one ℝ

/-- The truncation of a polynomial to degree `≤ N`. -/
def truncP (N : ℕ) (p : ℚ[X]) : ℚ[X] := ∑ m ∈ range (N + 1), C (p.coeff m) * X ^ m

theorem truncP_natDegree (N : ℕ) (p : ℚ[X]) : (truncP N p).natDegree ≤ N := by
  refine natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
  exact (natDegree_C_mul_X_pow_le _ _).trans (by simpa [Nat.lt_succ_iff] using hm)

theorem X_pow_dvd_sub_truncP (N : ℕ) (p : ℚ[X]) : X ^ (N + 1) ∣ p - truncP N p := by
  rw [X_pow_dvd_iff]
  intro d hd
  simp only [truncP, coeff_sub, finsetSum_coeff, coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single d (fun b _ hb => ite_eq_right (Ne.symm hb)) (fun h => absurd
    (Finset.mem_range.2 hd) h), ite_eq_left rfl, sub_self]

/-- The Taylor polynomials of `log(1+t)^q` have rational coefficients. -/
theorem exists_rat_taylor (q N : ℕ) : ∃ R : ℚ[X], R.natDegree ≤ N ∧
    (fun t : ℝ => Real.log (1 + t) ^ q - aeval t R) =O[𝓝 0] (fun t : ℝ => t ^ (N + 1)) := by
  set S := logS N
  refine ⟨truncP N (S ^ q), truncP_natDegree N _, ?_⟩
  -- `L^q - S^q = (L - S) Σ L^a S^b`
  have hL : ContinuousAt (fun t : ℝ => Real.log (1 + t)) 0 :=
    (Real.continuousAt_log (by norm_num)).comp (by fun_prop)
  have hS : Continuous (fun t : ℝ => aeval t S) := (Polynomial.continuous_aeval S)
  have hsum : ContinuousAt (fun t : ℝ => ∑ a ∈ range q,
      Real.log (1 + t) ^ a * aeval t S ^ (q - 1 - a)) 0 := by
    refine tendsto_finsetSum _ fun a _ => ?_
    exact ((hL.pow a).mul ((hS.continuousAt).pow _))
  have h1 : (fun t : ℝ => Real.log (1 + t) ^ q - aeval t S ^ q) =O[𝓝 0]
      (fun t : ℝ => t ^ (N + 1)) := by
    have := (log_sub_logS N).mul (isBigO_one_of_continuousAt hsum)
    simp only [mul_one] at this
    refine this.congr_left fun t => ?_
    rw [mul_comm, Commute.geom_sum₂_mul (Commute.all _ _)]
  obtain ⟨Q, hQ⟩ := X_pow_dvd_sub_truncP N (S ^ q)
  have h2 : (fun t : ℝ => aeval t S ^ q - aeval t (truncP N (S ^ q))) =O[𝓝 0]
      (fun t : ℝ => t ^ (N + 1)) := by
    have := (isBigO_refl (fun t : ℝ => t ^ (N + 1)) (𝓝 0)).mul
      (isBigO_one_of_continuousAt (Polynomial.continuous_aeval Q).continuousAt)
    simp only [mul_one] at this
    refine this.congr_left fun t => ?_
    have := congrArg (aeval t) hQ
    simp only [map_sub, map_pow, map_mul, aeval_X] at this
    rw [this]
  exact (h1.add h2).congr_left fun t => by ring

/-! ### The proposition -/

theorem mem_saSpan_ell {A : ℂ} {d : ℕ} : (∃ ℓ, A ∈ saSpan ℓ ∧ ℓ ≤ d) ↔ ell A ≤ d := by
  constructor
  · rintro ⟨ℓ, hℓ, hd⟩; exact (ell_le_of_mem hℓ).trans (by exact_mod_cast hd)
  · intro h
    have hne : ell A ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top d) h
    obtain ⟨ℓ, hℓ, e⟩ := ell_attained hne
    exact ⟨ℓ, hℓ, by rw [e] at h; exact_mod_cast h⟩

/-- **Proposition gap**, first sentence, with `ℓ(A)`. -/
theorem gap_ell {n q : ℕ} {A : ℂ} (hA : A ≠ 0) :
    InV n (gapDelta A q) ↔ (q : ℕ∞) + 1 + ell A ≤ n := by
  rw [gap_iff hA]
  constructor
  · rintro ⟨ℓ, hℓ, hn⟩
    have := ell_le_of_mem hℓ
    calc (q : ℕ∞) + 1 + ell A ≤ q + 1 + ℓ := by gcongr
      _ ≤ n := by exact_mod_cast hn
  · intro h
    have hne : ell A ≠ ⊤ := by
      intro h'; rw [h', add_top] at h; exact ENat.natCast_ne_top n (top_le_iff.1 h)
    obtain ⟨ℓ, hℓ, e⟩ := ell_attained hne
    rw [e] at h
    exact ⟨ℓ, hℓ, by exact_mod_cast h⟩

theorem qbar_I : (Complex.I : ℂ) ∈ Problem26.KZ.Qbar :=
  mem_algebraicClosure_iff.2 (Complex.isIntegral_I ℚ).isAlgebraic

/-- `2πi A r ∈ π 𝒮_d ⇔ A ∈ 𝒮_d` for rational `r ≠ 0`. -/
theorem two_pi_I_mem_iff {A : ℂ} {r : ℚ} (hr : r ≠ 0) (d : ℕ) :
    (∃ a ∈ saSpan d, 2 * Real.pi * I * A * (r : ℂ) = (Real.pi : ℂ) * a) ↔ A ∈ saSpan d := by
  set w : Problem26.KZ.Qbar := ⟨2 * I * (r : ℂ), mul_mem (mul_mem (by
    exact IntermediateField.algebraMap_mem _ 2) qbar_I) (IntermediateField.algebraMap_mem _ r)⟩
  have hw : w ≠ 0 := by
    intro h
    have := congrArg Subtype.val h
    simp only [w, ZeroMemClass.coe_zero] at this
    have : (r : ℂ) ≠ 0 := by exact_mod_cast hr
    simp_all
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  constructor
  · rintro ⟨a, ha, e⟩
    have hea : a = (w : ℂ) * A := by
      apply mul_left_cancel₀ hπ; rw [← e]; simp only [w]; ring
    have hws : (w : ℂ) * A = w • A := by rw [Algebra.smul_def]; rfl
    have : A = w⁻¹ • a := by
      rw [hea, hws, inv_smul_smul₀ hw]
    rw [this]; exact Submodule.smul_mem _ _ ha
  · intro h
    refine ⟨w • A, Submodule.smul_mem _ _ h, ?_⟩
    rw [Algebra.smul_def, IntermediateField.algebraMap_apply]
    show _ = (Real.pi : ℂ) * ((2 * I * ((r : ℚ) : ℂ)) * A)
    ring

theorem pos_mem_iff_ell {A : ℂ} {n : ℕ} : (0 < n ∧ A ∈ saSpan (n - 1)) ↔ 1 + ell A ≤ n := by
  constructor
  · rintro ⟨hn, h⟩
    have := ell_le_of_mem h
    calc 1 + ell A ≤ 1 + ((n - 1 : ℕ) : ℕ∞) := by gcongr
      _ = n := by rw [← ENat.natCast_one, ← ENat.natCast_add]; congr 1; omega
  · intro h
    have hne : ell A ≠ ⊤ := by
      intro h'; rw [h', add_top] at h; exact ENat.natCast_ne_top n (top_le_iff.1 h)
    obtain ⟨ℓ, hℓ, e⟩ := ell_attained hne
    rw [e] at h
    have h' : 1 + ℓ ≤ n := by exact_mod_cast h
    exact ⟨by omega, saSpan_mono (by omega) hℓ⟩

/-- **Proposition gap**, second sentence: a nonzero Taylor polynomial `P` of `Δ_q` at zero
(of any degree `≤ N`) lies in `𝒱_n` exactly when `n ≥ 1 + ℓ(A)`. -/
theorem gap_taylor {n q N : ℕ} {A : ℂ} (hA : A ≠ 0) (P : ℂ[X]) (hdeg : P.natDegree ≤ N)
    (htay : (fun t : ℝ => gapDelta A q t - P.eval (t : ℂ)) =O[𝓝[>] 0]
      (fun t : ℝ => t ^ (N + 1))) (hP : P ≠ 0) :
    InV n (fun t : ℝ => P.eval (t : ℂ)) ↔ 1 + ell A ≤ n := by
  obtain ⟨R, hRdeg, hR⟩ := exists_rat_taylor q N
  set κ : ℂ := 2 * Real.pi * I * A with hκ
  -- `P = κ R`
  have hPR : P = C κ * R.map (algebraMap ℚ ℂ) := by
    rw [← sub_eq_zero]
    refine poly_eq_zero_of_isBigO N _ ?_ ?_
    · refine (natDegree_sub_le _ _).trans (max_le hdeg ?_)
      exact (natDegree_C_mul_le _ _).trans ((natDegree_map_le).trans hRdeg)
    · have h2 : (fun t : ℝ => κ * ((Real.log (1 + t) ^ q - aeval t R : ℝ) : ℂ)) =O[𝓝[>] 0]
          (fun t : ℝ => t ^ (N + 1)) :=
        (((IsBigO.of_bound 1 (Eventually.of_forall fun t => by
          rw [one_mul, Complex.norm_real])).trans
          (hR.mono nhdsWithin_le_nhds)).const_mul_left κ)
      refine (h2.sub htay).congr_left fun t => ?_
      simp only [eval_sub, eval_mul, eval_C, eval_map_algebraMap, gapDelta, hκ]
      push_cast
      rw [show (aeval (t : ℂ) R) = ((aeval t R : ℝ) : ℂ) by
        simpa using (Polynomial.aeval_algebraMap_apply (B := ℂ) t R)]
      ring
  have hR0 : R ≠ 0 := by rintro rfl; apply hP; rw [hPR, Polynomial.map_zero, mul_zero]
  have hκ0 : κ ≠ 0 := by
    rw [hκ]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero))
      I_ne_zero) hA
  set T : Finset (ℚ × ℕ) := R.support.image fun m : ℕ => ((m : ℚ), 0) with hT
  set c : ℚ × ℕ → ℂ := fun p => κ * ((R.coeff ⌊p.1⌋.toNat : ℚ) : ℂ) with hc
  have hinj : Set.InjOn (fun m : ℕ => ((m : ℚ), 0)) (R.support : Set ℕ) := fun a _ b _ h => by
    have := congrArg Prod.fst h
    simp only at this
    exact_mod_cast this
  have hgerm : ∀ r : ℝ, 0 < r → P.eval (r : ℂ) = nilR T c r := by
    intro r hr
    rw [nilR, hT, Finset.sum_image hinj, hPR, eval_mul, eval_C, eval_map, eval₂_eq_sum,
      Polynomial.sum_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [hc, Int.floor_natCast, Int.toNat_natCast, pow_zero, mul_one]
    rw [show ((m : ℚ) : ℝ) = (m : ℝ) by push_cast; rfl, Real.rpow_natCast]
    push_cast
    rw [eq_ratCast]
    ring
  have hiff : InV n (fun t : ℝ => P.eval (t : ℂ)) ↔ InV n (nilR T c) :=
    ⟨fun h => h.congr (by filter_upwards [self_mem_nhdsWithin] with t ht; exact (hgerm t ht).symm),
      fun h => h.congr (by filter_upwards [self_mem_nhdsWithin] with t ht; exact hgerm t ht)⟩
  rw [hiff, thmB_finite_iff (LiftProof.varInclusion_all n) (massHyp_succ n) T c]
  have hpt : ∀ p ∈ T, (FiltVar.piSA n p.2 (c p) ↔ 0 < n ∧ A ∈ saSpan (n - 1)) := by
    intro p hp
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hp
    have hcm : R.coeff m ≠ 0 := mem_support_iff.1 hm
    simp only [FiltVar.piSA, hc, Int.floor_natCast, Int.toNat_natCast, Nat.sub_zero]
    have hne : κ * ((R.coeff m : ℚ) : ℂ) ≠ 0 := mul_ne_zero hκ0 (by exact_mod_cast hcm)
    rw [or_iff_right hne, ← two_pi_I_mem_iff hcm (n - 1)]
  have hTne : T.Nonempty := (support_nonempty.2 hR0).image _
  rw [← pos_mem_iff_ell]
  constructor
  · intro h
    obtain ⟨p, hp⟩ := hTne
    exact (hpt p hp).1 (h p hp)
  · intro h p hp
    exact (hpt p hp).2 h

end SemialgMoments.ArithVar

end
