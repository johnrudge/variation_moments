module

public import SemialgMoments.Families.RayCoeff

/-!
# Corollary `rays`(1) on the rays `s = ξ/r`

Every branch of `H` on a ray `s = ξ/r` (that is, of `G` on the ray `t = ζ r`, `ζ = 1/ξ`) belongs
to `ℐ_n`.

* `InIM.mul_pi`: `π · ℐ_q ⊆ ℐ_{q+1}` (`π = ∫_0^1 4/(1+v²) dv`), and `inI_of_inTwoPiI`:
  `2πi ℐ_{n-1} ⊆ ℐ_n`.
* `inI_series_ray`: the principal branch `G(ζ r)` is a parameter integral: by `ess_bounded` the
  observable is bounded where the density is nonzero, so `G(t) = Σ_i ∫ g_i / (1 - t f_i)` near
  `t = 0`, cut off to the bounded part.
* **`rays1_ray`**: a branch differs from the principal branch by an element of `2πi ℐ_{n-1}`
  (Corollary `rays`(2), `varInclusion_ray`).
-/

open Complex Filter Topology Set MeasureTheory Metric unitInterval
open OAI.NumberTheory.Transcendence Geo Rect Problem26

@[expose] public section
noncomputable section

namespace SemialgMoments.ArithVar

open VarN Monodromy BranchClaim

/-! ### `2πi ℐ_{n-1} ⊆ ℐ_n` -/

/-- The integrand `4/(1+v²)` on `(0,1)`, with integral `π`. -/
def piK (v : ℝ) : ℝ := if 0 < v ∧ v < 1 then 4 / (1 + v ^ 2) else 0

theorem piK_eq : piK = (Ioo (0 : ℝ) 1).indicator fun v => 4 / (1 + v ^ 2) := by
  funext v; simp only [piK, indicator, mem_Ioo]

theorem piK_nonneg (v : ℝ) : 0 ≤ piK v := by
  unfold piK; split_ifs <;> positivity

theorem integrable_piK : Integrable piK := by
  rw [piK_eq, integrable_indicator_iff measurableSet_Ioo]
  have hc : Continuous fun v : ℝ => 4 / (1 + v ^ 2) :=
    continuous_const.div (by fun_prop) fun v => by positivity
  exact (hc.integrableOn_Icc (a := 0) (b := 1)).mono_set Ioo_subset_Icc_self

theorem integral_piK : ∫ v, piK v = Real.pi := by
  rw [piK_eq, integral_indicator measurableSet_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one]
  have e : (fun v : ℝ => 4 / (1 + v ^ 2)) = fun v => 4 * (1 + v ^ 2)⁻¹ := by
    funext v; rw [div_eq_mul_inv]
  rw [e, intervalIntegral.integral_const_mul, integral_inv_one_add_sq, Real.arctan_one,
    Real.arctan_zero]
  ring

theorem InIM.mul_pi {q : ℕ} {P : ℝ → ℂ} (h : InIM q P) :
    InIM (q + 1) (fun r => (Real.pi : ℂ) * P r) := by
  obtain ⟨K, hK, hM⟩ := h
  have s1 := hK.sa
  have hsa : Geo.SA ∅ (parExt K fun _ v => ((piK v : ℝ) : ℂ)) := by
    unfold parExt piK
    sadef
  have hint : Integrable fun v : ℝ => ((piK v : ℝ) : ℂ) := integrable_piK.ofReal
  have hval : ∫ v : ℝ, ((piK v : ℝ) : ℂ) = (Real.pi : ℂ) := by
    rw [integral_complex_ofReal, integral_piK]
  have hnorm : ∫ v : ℝ, ‖((piK v : ℝ) : ℂ)‖ = Real.pi := by
    have : (fun v : ℝ => ‖((piK v : ℝ) : ℂ)‖) = piK := by
      funext v; rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (piK_nonneg v)]
    rw [this, integral_piK]
  obtain ⟨h1, h2⟩ := par_ext (g := fun _ v => ((piK v : ℝ) : ℂ)) (G := fun _ => (Real.pi : ℂ))
    hK hM hsa 0 4 1 one_pos (fun r _ _ => ⟨hint, hval, by
      rw [hnorm, pow_zero, one_mul]; linarith [Real.pi_lt_four]⟩)
  exact ⟨_, h1, h2⟩

/-- **`2πi ℐ_{n-1} ⊆ ℐ_n`.** -/
theorem inI_of_inTwoPiI {n : ℕ} {Δ : ℝ → ℂ} (h : InTwoPiI n Δ) : InI n Δ := by
  cases n with
  | zero =>
    refine (Two.inI_zero' 0).congr ?_
    filter_upwards [show ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), Δ t = 0 from h] with t ht using ht
  | succ q =>
    obtain ⟨P, ⟨K, hK⟩, hΔ⟩ := h
    have hPM : InIM q P := ⟨K, hK, massHyp q K P hK⟩
    have h2I : (2 * Complex.I : ℂ) ∈ KZ.Qbar := by
      exact mul_mem (by simpa using natCast_mem KZ.Qbar 2)
        (mem_algebraicClosure_iff.mpr (Complex.isIntegral_I ℚ).isAlgebraic)
    refine (InI.qbar_mul h2I hPM.mul_pi.inI).congr ?_
    filter_upwards [hΔ] with r hr
    rw [hr]; ring

/-! ### The principal branch -/

/-- **Cut-off of one term**: the density, restricted to the part where the observable is bounded,
gives the same moments. -/
theorem pair_cut {N : ℕ} {f g : (Fin N → ℝ) → ℂ} (hf : Geo.SA ∅ f) (hg : Geo.SA ∅ g)
    (hint : ∀ m : ℕ, Integrable fun x => f x ^ m * g x) :
    ∃ (B : ℝ) (c : (Fin N → ℝ) → ℂ), 0 < B ∧ Geo.SA ∅ c ∧ (∀ x, c x ≠ 0 → ‖f x‖ ≤ B) ∧
      (∀ x, ‖c x‖ ≤ ‖g x‖) ∧ ∀ m : ℕ, ∫ x, f x ^ m * g x = ∫ x, f x ^ m * c x := by
  obtain ⟨R, hR⟩ := ess_bounded hf hg hint
  obtain ⟨nb, hnb⟩ := exists_nat_ge (max R 0)
  have hn : Geo.SA ∅ (fun _ : Fin N → ℝ => (nb : ℝ)) := Geo.SA.natCast nb
  refine ⟨nb + 1, fun x => if ‖f x‖ ≤ nb then g x else 0, by positivity, by sadef,
    fun x hx => ?_, fun x => ?_, fun m => ?_⟩
  · by_contra h
    simp only [show ¬ ‖f x‖ ≤ nb from fun h' => h (h'.trans (by linarith)), ite_false] at hx
    exact hx rfl
  · simp only; split_ifs <;> simp
  · refine integral_congr_ae ?_
    filter_upwards [hR] with x hx
    by_cases h : ‖f x‖ ≤ nb
    · simp [h]
    · have : g x = 0 := by
        by_contra h0
        exact h ((hx h0).trans ((le_max_left _ _).trans hnb))
      simp [h, this]

theorem pair_hasSum {N : ℕ} {f c : (Fin N → ℝ) → ℂ} (hf : Measurable f) (hc : Measurable c)
    (hci : Integrable c) {B : ℝ} (hcb : ∀ x, c x ≠ 0 → ‖f x‖ ≤ B) {t : ℂ}
    (ht : ‖t‖ * B ≤ 1 / 2) :
    HasSum (fun m : ℕ => (∫ x, f x ^ m * c x) * t ^ m) (∫ x, c x / (1 - t * f x)) := by
  set F : ℕ → (Fin N → ℝ) → ℂ := fun m x => (t * f x) ^ m * c x with hF
  have hsmall : ∀ x, c x ≠ 0 → ‖t * f x‖ ≤ 1 / 2 := fun x hx => by
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left (hcb x hx) (norm_nonneg t)).trans ht
  have hbound : ∀ m x, ‖F m x‖ ≤ (1 / 2) ^ m * ‖c x‖ := fun m x => by
    by_cases h : c x = 0
    · simp [hF, h]
    · rw [hF, norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hsmall x h) m)
        (norm_nonneg _)
  have hFm : ∀ m, AEStronglyMeasurable (F m) :=
    fun m => (((measurable_const.mul hf).pow_const m).mul hc).aestronglyMeasurable
  have hFi : ∀ m, Integrable (F m) := fun m =>
    Integrable.mono' (hci.norm.const_mul ((1 / 2) ^ m)) (hFm m)
      (Eventually.of_forall (hbound m))
  have hsum : Summable fun m => ∫ x, ‖F m x‖ := by
    refine Summable.of_nonneg_of_le (fun m => integral_nonneg fun x => norm_nonneg _)
      (fun m => ?_) (summable_geometric_two.mul_right (∫ x, ‖c x‖))
    calc ∫ x, ‖F m x‖ ≤ ∫ x, (1 / 2) ^ m * ‖c x‖ :=
          integral_mono (hFi m).norm (hci.norm.const_mul _) (hbound m)
      _ = (1 / 2) ^ m * ∫ x, ‖c x‖ := integral_const_mul _ _
  have H := hasSum_integral_of_summable_integral_norm hFi hsum
  have e1 : (fun m : ℕ => (∫ x, f x ^ m * c x) * t ^ m) = fun m => ∫ x, F m x := by
    funext m
    rw [← integral_mul_const]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [hF, mul_pow]; ring
  have e2 : (∫ x, ∑' m, F m x) = ∫ x, c x / (1 - t * f x) := by
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    by_cases h : c x = 0
    · simp [hF, h]
    · have h1 : ‖t * f x‖ < 1 := (hsmall x h).trans_lt (by norm_num)
      simp only [hF]
      rw [tsum_mul_right, tsum_geometric_of_norm_lt_one h1, div_eq_mul_inv, mul_comm]
  rw [e1, ← e2]
  exact H

/-- **The principal branch on the ray `t = ζ r` is in `ℐ_n`.** -/
theorem inI_series_ray {n : ℕ} {M : ℕ → ℂ} (hM : HasPres n M) {ζ : ℂ} (hζ : ζ ∈ KZ.Qbar)
    {G : ℂ → ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (hG : ∀ t : ℂ, ‖t‖ < ρ → HasSum (fun m => M m * t ^ m) (G t)) :
    InI n (fun r => G (ζ * r)) := by
  obtain ⟨P, hN, hPM⟩ := hM
  have hf := fun i => semialgFun_iff.1 (P.semialg_f i)
  have hg := fun i => semialgFun_iff.1 (P.semialg_g i)
  have hcut := fun i => pair_cut (hf i) (hg i) (P.integrable i)
  choose B c hB hcsa hcb hcg hcm using hcut
  have hfm := fun i => measurable_of_sa (hf i)
  have hcmeas := fun i => measurable_of_sa (hcsa i)
  have hci : ∀ i, Integrable (c i) := fun i => by
    have h0 := P.integrable i 0
    simp only [pow_zero, one_mul] at h0
    exact Integrable.mono' h0.norm (hcmeas i).aestronglyMeasurable
      (Eventually.of_forall (hcg i))
  set Bs : ℝ := ∑ i, B i + 1 with hBs
  have hBs0 : 0 < Bs := by
    have : 0 ≤ ∑ i, B i := Finset.sum_nonneg fun i _ => (hB i).le
    linarith
  have hBi : ∀ i, B i ≤ Bs := fun i => by
    have : B i ≤ ∑ i, B i :=
      Finset.single_le_sum (f := B) (fun i _ => (hB i).le) (Finset.mem_univ i)
    linarith
  set K : ∀ i, (Fin (P.N i + 1) → ℝ) → ℂ := fun i y =>
    c i (Fin.tail y) / (1 - ζ * ((y 0 : ℝ) : ℂ) * P.f i (Fin.tail y)) with hK
  have hKsa : ∀ i, Geo.SA ∅ (K i) := fun i => by
    have h1 := hf i
    have h2 := hcsa i
    have h3 : Geo.SA ∅ (fun _ : Fin (P.N i + 1) → ℝ => ζ) := sa_qbar hζ
    simp only [hK]
    unfold Fin.tail
    sadef
  set ε : ℝ := min (ρ / (‖ζ‖ + 1)) (1 / (2 * (‖ζ‖ + 1) * Bs)) with hε
  have hε0 : 0 < ε := lt_min (by positivity) (by positivity)
  have hsmall : ∀ r : ℝ, 0 < r → r < ε → ‖ζ * (r : ℂ)‖ < ρ ∧ ∀ i, ‖ζ * (r : ℂ)‖ * B i ≤ 1 / 2 := by
    intro r hr0 hrε
    have hn : ‖ζ * (r : ℂ)‖ ≤ (‖ζ‖ + 1) * r := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0]
      nlinarith [norm_nonneg ζ]
    have h1 : r < ρ / (‖ζ‖ + 1) := hrε.trans_le (min_le_left _ _)
    have h2 : r < 1 / (2 * (‖ζ‖ + 1) * Bs) := hrε.trans_le (min_le_right _ _)
    have hz1 : 0 < ‖ζ‖ + 1 := by positivity
    refine ⟨hn.trans_lt ?_, fun i => ?_⟩
    · rw [lt_div_iff₀ hz1] at h1; linarith
    · rw [lt_div_iff₀ (by positivity)] at h2
      calc ‖ζ * (r : ℂ)‖ * B i ≤ (‖ζ‖ + 1) * r * Bs :=
            mul_le_mul hn (hBi i) (hB i).le (by positivity)
        _ ≤ 1 / 2 := by nlinarith
  have hfib : ∀ i r x, fib (K i) r x = c i x / (1 - ζ * (r : ℂ) * P.f i x) := fun i r x => by
    simp only [fib, hK, Fin.tail_cons, Fin.cons_zero]
  have hrep : ∀ i, InI (P.N i) (fun r => ∫ x, fib (K i) r x) := fun i => by
    refine ⟨K i, hKsa i, ?_⟩
    filter_upwards [Ioo_mem_nhdsGT hε0] with r hr
    refine ⟨?_, rfl⟩
    obtain ⟨-, hs⟩ := hsmall r hr.1 hr.2
    have hb : ∀ x, ‖fib (K i) r x‖ ≤ 2 * ‖c i x‖ := fun x => by
      rw [hfib]
      by_cases h : c i x = 0
      · simp [h]
      · have h1 : ‖ζ * (r : ℂ) * P.f i x‖ ≤ 1 / 2 := by
          rw [norm_mul]
          exact (mul_le_mul_of_nonneg_left (hcb i x h) (norm_nonneg _)).trans (hs i)
        have h2 : 1 / 2 ≤ ‖1 - ζ * (r : ℂ) * P.f i x‖ := by
          have := norm_sub_norm_le (1 : ℂ) (ζ * (r : ℂ) * P.f i x)
          rw [norm_one] at this
          linarith
        rw [norm_div]
        rw [div_le_iff₀ (by linarith)]
        nlinarith [norm_nonneg (c i x)]
    refine Integrable.mono' ((hci i).norm.const_mul 2) ?_ (Eventually.of_forall hb)
    have : Measurable (fib (K i) r) := by
      have e : fib (K i) r = fun x => c i x / (1 - ζ * (r : ℂ) * P.f i x) := funext (hfib i r)
      rw [e]
      exact (hcmeas i).div (measurable_const.sub (measurable_const.mul (hfm i)))
    exact this.aestronglyMeasurable
  have hsumI : InI n (fun r => ∑ i, ∫ x, fib (K i) r x) :=
    InI.sum _ fun i _ => (hrep i).mono (hN i)
  refine hsumI.congr ?_
  filter_upwards [Ioo_mem_nhdsGT hε0] with r hr
  obtain ⟨hρr, hs⟩ := hsmall r hr.1 hr.2
  have H1 := hG _ hρr
  have H2 : HasSum (fun m => M m * (ζ * (r : ℂ)) ^ m)
      (∑ i, ∫ x, c i x / (1 - ζ * (r : ℂ) * P.f i x)) := by
    have := hasSum_sum (s := Finset.univ) fun i _ =>
      pair_hasSum (hfm i) (hcmeas i) (hci i) (hcb i) (hs i)
    convert this using 1
    funext m
    rw [← hPM m, SemialgPair.moment, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hcm i m]
  rw [H1.unique H2]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [hfib]

/-! ### Corollary `rays`(1) on the rays `s = ξ/r` -/

/-- `β` is the germ at `r = 0⁺` of a branch of `G = Σ M_m t^m` on the ray `t = ζ r`: the
continuation of `G` from a point `t₀` of its disc of convergence along a path `γ` to `ζ t₁`, then
down the ray. (The branch of `H(s) = G(1/s)/s` on the ray `s = ζ⁻¹/r` is `ζ r β(r)`.) -/
def OneOfRay (M : ℕ → ℂ) (ζ : ℂ) (β : ℝ → ℂ) : Prop :=
  ∃ (G : ℂ → ℂ) (ρ : ℝ) (t₀ : ℂ) (t₁ : ℝ) (γ : unitInterval → ℂ) (F : unitInterval → ℂ → ℂ)
    (Φ : ℂ → ℂ),
    (∀ t : ℂ, ‖t‖ < ρ → HasSum (fun m => M m * t ^ m) (G t)) ∧ ‖t₀‖ < ρ ∧ 0 < t₁ ∧
    Continuous γ ∧ γ 0 = t₀ ∧ γ 1 = ζ * t₁ ∧ Monodromy.IsContinuation γ F ∧ F 0 =ᶠ[𝓝 t₀] G ∧
    (∀ x : ℝ, 0 < x → x ≤ t₁ → AnalyticAt ℂ Φ (ζ * x)) ∧ Φ =ᶠ[𝓝 (ζ * t₁)] F 1 ∧
    ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), β r = Φ (ζ * r)

/-- **Corollary `rays`(1) on the rays `s = ξ/r`**: every branch of the moment series of a
presentation of dimension at most `n` on the ray `t = ζ r` (`ζ ∈ ℚ̄`, `ζ ≠ 0`) is in `ℐ_n`. -/
theorem rays1_ray {n : ℕ} {M : ℕ → ℂ} (hM : HasPres n M) {ζ : ℂ} (hζq : ζ ∈ KZ.Qbar)
    (hζ : ζ ≠ 0) {β : ℝ → ℂ} (h : OneOfRay M ζ β) : InI n β := by
  obtain ⟨G, ρ, t₀, t₁, γ, F, Φ, hG, ht₀, ht₁, hγ, h0, h1, hF, hF0, hΦ, hΦ1, hβ⟩ := h
  have hρ : 0 < ρ := (norm_nonneg _).trans_lt ht₀
  have hGa := chk_analytic hρ hG
  have hζn : 0 < ‖ζ‖ := norm_pos_iff.2 hζ
  set t₁' : ℝ := min t₁ (ρ / (2 * ‖ζ‖)) with ht₁'
  have ht₁'0 : 0 < t₁' := lt_min ht₁ (by positivity)
  have ht₁'t : t₁' ≤ t₁ := min_le_left _ _
  have hdisc : ∀ x : ℝ, 0 < x → x ≤ t₁' → ‖ζ * (x : ℂ)‖ < ρ := fun x hx hx' => by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx]
    have : x ≤ ρ / (2 * ‖ζ‖) := hx'.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at this
    nlinarith
  -- the first path: `γ`, then down the ray to `ζ t₁'`
  set γp : Path t₀ (ζ * t₁) := ⟨⟨γ, hγ⟩, h0, h1⟩
  have hγp : PCont γp (G : GermAt t₀) (Φ : GermAt (ζ * t₁)) :=
    ⟨F, hF, Germ.coe_eq.2 hF0, Germ.coe_eq.2 hΦ1.symm⟩
  have hseg : PCont (linePath (ζ * t₁) (ζ * t₁')) (Φ : GermAt (ζ * t₁))
      (Φ : GermAt (ζ * t₁')) := by
    refine PCont.of_analytic _ fun s => ?_
    have e : linePath (ζ * t₁) (ζ * t₁') s = ζ * ((t₁ + (s : ℝ) * (t₁' - t₁) : ℝ) : ℂ) := by
      rw [linePath_apply]; push_cast; ring
    rw [e]
    have hs0 := s.2.1
    have hs1 := s.2.2
    refine hΦ _ ?_ ?_ <;> nlinarith
  obtain ⟨F₁, hF₁, hF₁0, hF₁1⟩ := pCont_trans hγp hseg
  -- the second path: straight to `ζ t₁'` inside the disc
  have hmem : ζ * (t₁' : ℂ) ∈ ball (0 : ℂ) ρ := mem_ball_zero_iff.2 (hdisc t₁' ht₁'0 le_rfl)
  obtain ⟨F₂, hF₂, hF₂0, hF₂1⟩ : PCont (linePath t₀ (ζ * t₁')) (G : GermAt t₀)
      (G : GermAt (ζ * t₁')) :=
    PCont.of_analytic _ fun s => hGa _ (linePath_mem_ball (mem_ball_zero_iff.2 ht₀) hmem s)
  have hV : VarOfRay M ζ (fun r => Φ (ζ * r) - G (ζ * r)) :=
    ⟨G, ρ, t₀, t₁', _, _, F₁, F₂, Φ, G, hG, ht₀, ht₁'0, (γp.trans _).continuous,
      (linePath t₀ (ζ * t₁')).continuous, (γp.trans _).source, (linePath _ _).source,
      (γp.trans _).target, (linePath _ _).target, hF₁, hF₂, Germ.coe_eq.1 hF₁0,
      Germ.coe_eq.1 hF₂0, fun x hx hx' => ⟨hΦ x hx (hx'.trans ht₁'t),
        hGa _ (mem_ball_zero_iff.2 (hdisc x hx hx'))⟩, Germ.coe_eq.1 hF₁1.symm,
      Germ.coe_eq.1 hF₂1.symm, Eventually.of_forall fun r => rfl⟩
  have hΔ := inI_of_inTwoPiI (varInclusion_ray hM hζq hζ hV)
  have hP := inI_series_ray hM hζq hρ hG
  refine (hΔ.add hP).congr ?_
  filter_upwards [hβ] with r hr
  rw [hr]; ring

/-- The same for the branch `ζ r β(r)` of `H(s) = G(1/s)/s` on the ray `s = ζ⁻¹/r`. -/
theorem rays1_ray_H {n : ℕ} {M : ℕ → ℂ} (hM : HasPres n M) {ζ : ℂ} (hζq : ζ ∈ KZ.Qbar)
    (hζ : ζ ≠ 0) {β : ℝ → ℂ} (h : OneOfRay M ζ β) :
    InI n (fun r => ζ * ((r : ℝ) : ℂ) * β r) := by
  obtain ⟨K, hK⟩ := rays1_ray hM hζq hζ h
  have hM' := massHyp n K β hK
  have h1 := (InIM.mul_rpowQ 1 ⟨K, hK, hM'⟩).inI
  refine (InI.qbar_mul hζq h1).congr ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hr0 : (0 : ℝ) < r := hr
  rw [rpowQ_of_pos 1 hr0, Rat.cast_one, Real.rpow_one]
  ring

/-! ### Corollary `raycoeff` for one branch on the rays `s = ξ/r` -/

/-- **Expansion and coefficient bound for `ℐ_q`** (Lemma `growth`(1) and Proposition `moving`),
for a germ continuous near `0⁺`. -/
theorem coeff_of_inI {q : ℕ} {P : ℝ → ℂ} (hP : InI q P) {η : ℝ} (hη0 : 0 < η)
    (hηc : ContinuousOn P (Ioo 0 η)) :
    ∃ (e : ℕ) (k₀ : ℤ) (J : ℕ) (g : ℕ → ℂ → ℂ), ConvExp P e k₀ J g ∧
      ∀ (k : ℤ) (j : ℕ), j ≤ J → convCoeff g k₀ k j ∈ saSpan (q - j) := by
  obtain ⟨K, hK⟩ := hP
  have hM := massHyp q K P hK
  obtain ⟨e, k₀, J, g, hg⟩ :=
    expHypC_of_coreG (coreG_of_coreM (coreM_holds _)) K P hK ⟨η, hη0, hηc⟩
  refine ⟨e, k₀, J, g, hg, fun k j hj => ?_⟩
  by_cases hk : k₀ ≤ k
  · exact (prop_moving hK hM hg.plExp' k hk j hj).1
  · simp [convCoeff, hk]

/-- **Corollary `raycoeff` for one branch on the rays `s = ξ/r`.** -/
theorem raycoeff1_ray {n : ℕ} {M : ℕ → ℂ} (hM : HasPres n M) {ζ : ℂ} (hζq : ζ ∈ KZ.Qbar)
    (hζ : ζ ≠ 0) {β : ℝ → ℂ} (h : OneOfRay M ζ β) :
    ∃ (e : ℕ) (k₀ : ℤ) (J : ℕ) (g : ℕ → ℂ → ℂ), ConvExp β e k₀ J g ∧
      ∀ (k : ℤ) (j : ℕ), j ≤ J → convCoeff g k₀ k j ∈ saSpan (n - j) := by
  have hI := rays1_ray hM hζq hζ h
  obtain ⟨G, ρ, t₀, t₁, γ, F, Φ, -, -, ht₁, -, -, -, -, -, hΦ, -, hβ⟩ := h
  obtain ⟨η, hη, hc⟩ := exists_continuousOn_of_eventually ht₁ (fun x hx hx' => by
    have h1 : ContinuousAt (fun y : ℝ => ζ * (y : ℂ)) x :=
      (continuous_const.mul Complex.continuous_ofReal).continuousAt
    exact ContinuousAt.comp (f := fun y : ℝ => ζ * (y : ℂ)) (hΦ x hx hx').continuousAt h1) hβ
  exact coeff_of_inI hI hη hc

end SemialgMoments.ArithVar
