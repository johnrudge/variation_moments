module

public import SemialgMoments.New.ArithVarInclOneVar
public import SemialgMoments.New.OneVarStructurePuiseux

/-!
# Lemma 4.3 for `q = 0`, and the unconditional theorems in dimension one

For `q = 0` the class `ℐ_0` consists of the semialgebraic germs (`inI_zero_iff`), and both
conclusions of Lemma 4.3 (Cluckers–Miller) follow from the Puiseux expansion of a semialgebraic
function of one variable (`puiseux_right`):

* `sa_expansion`: a semialgebraic `k : ℝ → ℂ` is `r^{-n/N} G(r^{1/N})` near `0+`, `G` holomorphic
  at `0`;
* `massHyp_zero : MassHyp 0` and `expHyp_zero : ExpHyp 0`.

With `varInclusion_one` (`New/ArithVarInclOneVar.lean`) the conditional results of
`New/ArithVar{Main,Cor}.lean` become unconditional in dimension `n = 1`: `thmB_one`,
`thmB_coeff_one`, `thmB_diffOp_one`, `thmB_finite_iff_one`, `thmC_iff_one`, `min_dim_iff_one`,
`cor61_zero_one`, `inV_truncation_iff_one`, `not_hasPres_one_pi'`.
-/

@[expose] public section
noncomputable section

open Complex Filter Topology Set Metric MeasureTheory Problem26
open OAI.NumberTheory.Transcendence

namespace SemialgMoments.ArithVar

open SemialgMoments.OneVar SemialgMoments.ArithVar.Incl

theorem tendsto_pow_nhdsGT {N : ℕ} (hN : 0 < N) :
    Tendsto (fun u : ℝ => u ^ N) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have : Continuous fun u : ℝ => u ^ N := by fun_prop
    exact (this.tendsto' 0 0 (by simp [hN.ne'])).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with u hu
    exact pow_pos hu _

theorem tendsto_rpow_nhdsGT {a : ℝ} (ha : 0 < a) :
    Tendsto (fun x : ℝ => x ^ a) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have h := (Real.continuousAt_rpow_const 0 a (Or.inr ha.le)).tendsto
    rw [Real.zero_rpow ha.ne'] at h
    exact h.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with x hx
    exact Real.rpow_pos_of_pos hx _

/-- Puiseux expansion of a real semialgebraic function at `0+`. -/
theorem puiseux_sa_real {u : ℝ → ℝ} (hu : Geo.SA ∅ u) :
    ∃ (N : ℕ) (F : ℂ → ℂ), 0 < N ∧ MeromorphicAt F 0 ∧
      ∀ᶠ v : ℝ in 𝓝[>] 0, F (v : ℂ) = u (v ^ N) := by
  obtain ⟨P, hP, -, hroot⟩ := sa_algRel hu
  have hD := sa_continuousAt_finite hu
  obtain ⟨ε, hε, -, hεD⟩ := exists_Ioo_avoid hD one_pos
  have hcont : ∀ᶠ x : ℝ in 𝓝[>] 0, ContinuousAt (fun x => (u x : ℂ)) x := by
    filter_upwards [Ioo_mem_nhdsGT hε] with x hx
    have := hεD x hx
    simp only [mem_ofPred_eq, not_not] at this
    exact Complex.continuous_ofReal.continuousAt.comp this
  obtain ⟨N, F, hN, hF, he⟩ := puiseux_right (c := 0) hP (Eventually.of_forall hroot) hcont
  exact ⟨N, F, hN, hF, he.mono fun v hv => by simpa using hv⟩

/-- Puiseux expansion of a complex semialgebraic function at `0+`. -/
theorem puiseux_sa {k : ℝ → ℂ} (hk : Geo.SA ∅ k) :
    ∃ (N : ℕ) (F : ℂ → ℂ), 0 < N ∧ MeromorphicAt F 0 ∧
      ∀ᶠ v : ℝ in 𝓝[>] 0, F (v : ℂ) = k (v ^ N) := by
  have h1 : Geo.SA ∅ (fun x => (k x).re) := by sadef
  have h2 : Geo.SA ∅ (fun x => (k x).im) := by sadef
  obtain ⟨N1, F1, hN1, hF1, he1⟩ := puiseux_sa_real h1
  obtain ⟨N2, F2, hN2, hF2, he2⟩ := puiseux_sa_real h2
  refine ⟨N1 * N2, fun z => F1 (z ^ N2) + Complex.I * F2 (z ^ N1), Nat.mul_pos hN1 hN2,
    (meromorphicAt_comp_pow hF1 hN2).add
      ((MeromorphicAt.const Complex.I 0).mul (meromorphicAt_comp_pow hF2 hN1)), ?_⟩
  filter_upwards [(tendsto_pow_nhdsGT hN2).eventually he1,
    (tendsto_pow_nhdsGT hN1).eventually he2] with v a b
  simp only [Complex.ofReal_pow] at a b
  rw [a, b, ← pow_mul, ← pow_mul, mul_comm N2 N1, mul_comm Complex.I]
  exact Complex.re_add_im _

/-- **A semialgebraic germ is `r^{-n/N} G(r^{1/N})` with `G` holomorphic at `0`.** -/
theorem sa_expansion {k : ℝ → ℂ} (hk : Geo.SA ∅ k) :
    ∃ (N n : ℕ) (G : ℂ → ℂ), 0 < N ∧ AnalyticAt ℂ G 0 ∧
      ∀ᶠ r : ℝ in 𝓝[>] 0, k r = ((r ^ (((-(n : ℤ) : ℤ) : ℝ) / (N : ℝ)) : ℝ) : ℂ) *
        G ((r ^ ((1 : ℝ) / (N : ℝ)) : ℝ) : ℂ) := by
  obtain ⟨N, F, hN, ⟨n, hG⟩, he⟩ := puiseux_sa hk
  refine ⟨N, n, fun z => (z - 0) ^ n • F z, hN, hG, ?_⟩
  have hN' : (0 : ℝ) < 1 / (N : ℝ) := by positivity
  filter_upwards [(tendsto_rpow_nhdsGT hN').eventually he, self_mem_nhdsWithin] with r hr hr0
  have hr0' : (0 : ℝ) < r := hr0
  set v := r ^ ((1 : ℝ) / (N : ℝ)) with hv
  have hv0 : 0 < v := Real.rpow_pos_of_pos hr0' _
  have hvN : v ^ N = r := by
    rw [hv, one_div]
    exact Real.rpow_inv_natCast_pow hr0'.le hN.ne'
  have hvn : v ^ n = r ^ ((n : ℝ) / (N : ℝ)) := by
    rw [hv, ← Real.rpow_natCast, ← Real.rpow_mul hr0'.le]
    congr 1; ring
  have hneg : r ^ (((-(n : ℤ) : ℤ) : ℝ) / (N : ℝ)) = (v ^ n)⁻¹ := by
    rw [hvn, ← Real.rpow_neg hr0'.le]
    congr 1; push_cast; ring
  have hk' : k r = F (v : ℂ) := by rw [hr, hvN]
  rw [hk', hneg]
  simp only [sub_zero, smul_eq_mul]
  have : (v : ℂ) ^ n ≠ 0 := pow_ne_zero _ (by exact_mod_cast hv0.ne')
  push_cast
  field_simp

/-- **Lemma 4.3 (expansion) for `q = 0`.** -/
theorem expHyp_zero : ExpHyp 0 := by
  intro K P hK
  obtain ⟨k, hk, hPk⟩ := (inI_zero_iff P).1 ⟨K, hK⟩
  obtain ⟨N, n, G, hN, hG, he⟩ := sa_expansion hk
  refine ⟨N, -(n : ℤ), 0, fun _ => G, hN, fun _ => hG, ?_⟩
  filter_upwards [hPk, he] with r h1 h2
  rw [h1, h2]
  simp

/-- **Lemma 4.3 (mass bound) for `q = 0`.** -/
theorem massHyp_zero : MassHyp 0 := by
  intro K P hK
  set k : ℝ → ℂ := fun r => K (fun _ => r) with hkdef
  have hk : Geo.SA ∅ k := by have := hK.sa; sadef
  have hKk : ∀ y : Fin 1 → ℝ, K y = k (y 0) := fun y => by
    simp only [hkdef]
    congr 1
    funext i
    rw [Fin.fin_one_eq_zero i]
  obtain ⟨N, n, G, hN, hG, he⟩ := sa_expansion hk
  obtain ⟨δ, hδ, hGb⟩ := Metric.continuousAt_iff.1 hG.continuousAt 1 one_pos
  have hN' : (0 : ℝ) < 1 / (N : ℝ) := by positivity
  have hball : ∀ᶠ r : ℝ in 𝓝[>] 0, r ^ ((1 : ℝ) / (N : ℝ)) < δ :=
    (tendsto_rpow_nhdsGT hN').eventually (nhdsWithin_le_nhds (Iio_mem_nhds hδ))
  have hev : ∀ᶠ r : ℝ in 𝓝[>] 0, ‖k r‖ ≤ (‖G 0‖ + 1) * r ^ (-(n : ℤ)) := by
    filter_upwards [he, hball, self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iio_mem_nhds one_pos)] with r h1 h2 hr0 hr1
    have hr0' : (0 : ℝ) < r := hr0
    have hr1' : r < 1 := hr1
    rw [h1, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hr0'.le _)]
    have hGv : ‖G ((r ^ ((1 : ℝ) / (N : ℝ)) : ℝ) : ℂ)‖ ≤ ‖G 0‖ + 1 := by
      have hd : dist ((r ^ ((1 : ℝ) / (N : ℝ)) : ℝ) : ℂ) 0 < δ := by
        rw [dist_zero_right, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hr0'.le _)]
        exact h2
      have := hGb hd
      rw [dist_eq_norm] at this
      calc ‖G _‖ = ‖(G _ - G 0) + G 0‖ := by rw [sub_add_cancel]
        _ ≤ ‖G _ - G 0‖ + ‖G 0‖ := norm_add_le _ _
        _ ≤ ‖G 0‖ + 1 := by linarith
    have hpow : r ^ (((-(n : ℤ) : ℤ) : ℝ) / (N : ℝ)) ≤ r ^ (-(n : ℤ)) := by
      rw [← Real.rpow_intCast]
      refine Real.rpow_le_rpow_of_exponent_ge hr0' hr1'.le ?_
      have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
      push_cast
      rw [neg_div, neg_le_neg_iff]
      exact div_le_self (by positivity) hN1
    calc r ^ (((-(n : ℤ) : ℤ) : ℝ) / (N : ℝ)) * ‖G _‖ ≤ r ^ (-(n : ℤ)) * (‖G 0‖ + 1) :=
          mul_le_mul hpow hGv (norm_nonneg _) (zpow_nonneg hr0'.le _)
      _ = (‖G 0‖ + 1) * r ^ (-(n : ℤ)) := mul_comm _ _
  obtain ⟨ε, hε, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hev
  exact massBound_zero_of (measurable_of_sa hK.sa) _ n ε hε fun y hy0 hyε => by
    rw [hKk]; exact hsub ⟨hy0, hyε⟩

theorem massHyp_one_succ : ∀ q, 1 = q + 1 → MassHyp q := fun q hq => by
  obtain rfl : q = 0 := by omega
  exact massHyp_zero

/-! ## Unconditional consequences in dimension one -/

/-- **Theorem B for `n = 1`, unconditional.** -/
theorem thmB_one {Δ : ℝ → ℂ} (hΔ : InV 1 Δ) :
    ∃ (e : ℕ) (k₀ : ℤ) (J : ℕ) (g : ℕ → ℂ → ℂ), ConvExp Δ e k₀ J g ∧
      ∀ (k : ℤ) (j : ℕ), j ≤ J → FiltVar.piSA 1 j (convCoeff g k₀ k j) :=
  thmB varInclusion_one massHyp_zero expHyp_zero hΔ

/-- **Theorem B, coefficient bound, for `n = 1`, unconditional.** -/
theorem thmB_coeff_one {Δ : ℝ → ℂ} (hΔ : InV 1 Δ) {e : ℕ} {k₀ : ℤ} {J : ℕ} {c : ℤ → ℕ → ℂ}
    (h : PLExp' Δ e k₀ J c) (k : ℤ) (hk : k₀ ≤ k) (j : ℕ) (hj : j ≤ J) :
    FiltVar.piSA 1 j (c k j) :=
  thmB_coeff varInclusion_one massHyp_one_succ hΔ h k hk j hj

/-- **Theorem B, stability under `ℚ̄(t)[∂_t]`, for `n = 1`, unconditional.** -/
theorem thmB_diffOp_one {Δ : ℝ → ℂ} (hΔ : InV 1 Δ) (m : ℕ) (p r : Fin (m + 1) → Polynomial ℂ)
    (hp : ∀ i k, (p i).coeff k ∈ KZ.Qbar) (hr : ∀ i k, (r i).coeff k ∈ KZ.Qbar)
    (hr0 : ∀ i, r i ≠ 0) :
    ∃ (e : ℕ) (k₀ : ℤ) (J : ℕ) (g : ℕ → ℂ → ℂ),
      ConvExp (fun t : ℝ => ∑ i : Fin (m + 1),
        (p i).eval (t : ℂ) / (r i).eval (t : ℂ) * iteratedDeriv i Δ t) e k₀ J g ∧
      ∀ (k : ℤ) (j : ℕ), j ≤ J → FiltVar.piSA 1 j (convCoeff g k₀ k j) :=
  thmB_diffOp varInclusion_one massHyp_zero expHyp_zero hΔ m p r hp hr hr0

/-- **Formula (minjump) for `n = 1`, unconditional.** -/
theorem thmB_finite_iff_one (T : Finset (ℚ × ℕ)) (c : ℚ × ℕ → ℂ) :
    InV 1 (nilR T c) ↔ ∀ p ∈ T, FiltVar.piSA 1 p.2 (c p) :=
  thmB_finite_iff varInclusion_one massHyp_one_succ T c

/-- **Theorem C at `n = 1`, unconditional.** -/
theorem thmC_iff_one (E : Finset (ℚ × ℕ)) (A : ℚ × ℕ → ℂ) (hE : ∀ p ∈ E, 0 < p.1 ∧ 1 ≤ p.2)
    (hA : ∀ p ∈ E, A p ≠ 0) :
    HasPres 1 (fun m : ℕ => ∑ p ∈ E, A p / ((m : ℂ) + ((p.1 : ℚ) : ℂ)) ^ p.2) ↔
      ∀ p ∈ E, p.2 ≤ 1 ∧ A p ∈ saSpan (1 - p.2) :=
  thmC_iff varInclusion_one massHyp_one_succ E A hE hA

/-- `π^k/(m+1)^d` (`d ≥ 1`) has a presentation of dimension `1` iff `k + d ≤ 1`. -/
theorem min_dim_iff_one (k : ℕ) {d : ℕ} (hd : 1 ≤ d) :
    HasPres 1 (fun m : ℕ => (Real.pi : ℂ) ^ k / ((m : ℂ) + 1) ^ d) ↔ k + d ≤ 1 :=
  min_dim_iff' varInclusion_one massHyp_one_succ k hd

/-- Corollary 13.1 at `t = 0` for `n = 1`: no logarithms in the branch differences. -/
theorem cor61_zero_one {Δ : ℝ → ℂ} (hΔ : InV 1 Δ) {e : ℕ} {k₀ : ℤ} {J : ℕ} {c : ℤ → ℕ → ℂ}
    (h : PLExp' Δ e k₀ J c) (k : ℤ) (hk : k₀ ≤ k) (j : ℕ) (hj : j ≤ J) (hjn : 1 ≤ j) :
    c k j = 0 :=
  cor61_zero varInclusion_one massHyp_one_succ hΔ h k hk j hj hjn

/-- Taylor truncations in dimension one. -/
theorem inV_truncation_iff_one (T : Finset (ℚ × ℕ)) (hT : T.Nonempty) (hT0 : ∀ p ∈ T, p.2 = 0)
    (A : ℂ) (hA : A ≠ 0) (ρ : ℚ × ℕ → ℚ) (hρ : ∀ p ∈ T, ρ p ≠ 0) :
    InV 1 (nilR T (fun p => 2 * Real.pi * I * ((ρ p : ℂ) * A))) ↔ 1 ≤ 1 ∧ A ∈ saSpan (1 - 1) :=
  inV_truncation_iff varInclusion_one massHyp_one_succ T hT hT0 A hA ρ hρ

/-- `π/(m+1)` is not the moment sequence of any semialgebraic pair (over `ℝ_alg`) in
dimensions `≤ 1`. -/
theorem not_hasPres_one_pi' : ¬ HasPres 1 (fun m : ℕ => (Real.pi : ℂ) / ((m : ℂ) + 1)) :=
  not_hasPres_one_pi varInclusion_one

/-- **Theorem B for the polytope class, in every dimension.**  For a pair whose terms are of
dimension `≤ 1`, planar terms or polytope terms (of any dimension), every difference of two
branches has a convergent expansion (2.5) whose coefficients satisfy the bound of dimension `1`:
no logarithms, and coefficients in `π 𝒮_0`. -/
theorem thmB_polytopeClass (P : SemialgPair)
    (hcl : ∀ i, P.N i ≤ 1 ∨ Planar.PlanarTerm (P.f i) (P.g i) ∨
      Polytope.PolytopeTerm (P.f i) (P.g i)) {Δ : ℝ → ℂ} (hV : VarOf P.moment Δ) :
    ∃ (e : ℕ) (k₀ : ℤ) (J : ℕ) (g : ℕ → ℂ → ℂ), ConvExp Δ e k₀ J g ∧
      ∀ (k : ℤ) (j : ℕ), j ≤ J → FiltVar.piSA 1 j (convCoeff g k₀ k j) := by
  have hT := inTwoPiI_one_of_polytopeClass P hcl hV
  obtain ⟨Pr, ⟨K, hK⟩, hP⟩ := id hT
  obtain ⟨e, k₀, J, g, hg⟩ := expHyp_zero K Pr hK
  have hc := hg.const_mul (2 * Real.pi * I) hP
  refine ⟨e, k₀, J, _, hc, fun k j hj => ?_⟩
  by_cases hk : k₀ ≤ k
  · exact piSA_of_plExp' hT massHyp_one_succ hc.plExp' k hk j hj
  · left
    simp [convCoeff, hk]

end SemialgMoments.ArithVar
