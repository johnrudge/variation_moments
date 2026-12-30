module

public import SemialgMoments.New.OneVarGrowthData
public import SemialgMoments.New.OneVarGrowthGeom

/-!
# Moderate growth of arc integrals, VI: the theorem

`ArcData.modGrowth_momGen`: **the moment generating function of an analytic arc has moderate
growth along continuation** (`ModGrowth`), with respect to every finite set `S` containing `0` and
the inverses of the exceptional values.

Proof.  Fix a point `st ∈ S` (or infinity).  On a half-disc at `st` (half-plane at infinity) every
branch is `t⁻¹ Hs(t⁻¹)` plus a fixed combination of root germs (`GrowthSetup.region_bound`), where
`Hs` is the comparison function of `FinData` (`InfData`); the first term is `O(1/|t - st|)` on a
larger sector, so its derivatives are bounded by the Cauchy estimates, and the root germs are
bounded by the envelope `acqEnv p`.  The region seen from a point `z₁` along segments is covered
by three half-discs (`cover_fin`, `cover_inf`, `segBound_of_regions`).
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology Metric intervalIntegral unitInterval Polynomial

namespace SemialgMoments.OneVar

open Monodromy BranchClaim

/-- Cauchy estimate for `t ↦ t⁻¹ Hs(t⁻¹)`. -/
theorem ht_jet {Hs : ℂ → ℂ} {z : ℂ} {r M : ℝ} (hr : 0 < r)
    (hball : ∀ c, dist c z < 2 * r → c ≠ 0 ∧ AnalyticAt ℂ Hs c⁻¹ ∧ ‖c⁻¹ * Hs c⁻¹‖ ≤ M) (n : ℕ) :
    ‖iteratedDeriv n (fun t => t⁻¹ * Hs t⁻¹) z‖ ≤ n.factorial * M / r ^ n := by
  have hd : DifferentiableOn ℂ (fun t => t⁻¹ * Hs t⁻¹) (ball z (2 * r)) := fun c hc => by
    obtain ⟨h0, ha, -⟩ := hball c (mem_ball.1 hc)
    exact ((analyticAt_inv h0).mul (AnalyticAt.comp (g := Hs) (f := Inv.inv) ha
      (analyticAt_inv h0))).differentiableAt.differentiableWithinAt
  exact Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hr
    (hd.diffContOnCl_ball (closedBall_subset_ball (by linarith)))
    fun c hc => (hball c (by rw [mem_sphere.1 hc]; linarith)).2.2

theorem halfDisc_subset_compl {S : Set ℂ} {st : ℂ} {ε εS : ℝ}
    (hballS : ∀ z ∈ S, dist z st < εS → z = st) (hε : ε ≤ εS) (u : ℂ) :
    halfDisc st ε u ⊆ Sᶜ := by
  intro t ht htS
  obtain ⟨h1, h2⟩ := ht
  have := hballS t htS (by rw [dist_eq_norm]; linarith)
  rw [this] at h2
  simp at h2

theorem re_mul_conj_ge (x v : ℂ) (hv : ‖v‖ = 1) : -‖x‖ ≤ (x * (starRingEnd ℂ) v).re := by
  have h := Complex.abs_re_le_norm (x * (starRingEnd ℂ) v)
  rw [norm_mul, RCLike.norm_conj, hv, mul_one] at h
  exact (abs_le.1 h).1

namespace GrowthSetup

variable {φ ρ : ℂ → ℂ} {a b : ℝ} {p : ℂ[X][X]} {S : Set ℂ} (G : GrowthSetup φ ρ a b p S)
include G

/-- The bound on a half-disc at a finite point. -/
theorem regionBound_fin {t₀ : ℂ} (harc₀ : t₀⁻¹ ∉ arc φ a b) {st : ℂ} {ε εS εe Ce : ℝ} {Ne : ℕ}
    (hD : FinData φ ρ a b p st ε) (hballS : ∀ z ∈ S, dist z st < εS → z = st)
    (hE : ∀ z, z ≠ st → dist z st < εe → acqEnv p z ≤ Ce * (dist z st ^ Ne)⁻¹) {ε₁ : ℝ}
    (h1 : 2 * ε₁ ≤ ε) (h2 : 2 * ε₁ ≤ εS) (h3 : 2 * ε₁ ≤ εe) (h4 : 2 * ε₁ ≤ 1) {v : ℂ}
    (hv : ‖v‖ = 1) :
    RegionBound S (halfDisc st ε₁ v) (fun N z => (dist z st ^ N)⁻¹)
      ((momGen φ ρ a b : ℂ → ℂ) : GermAt t₀) := by
  intro w γ hw hγ k hk n
  obtain ⟨Hs, C, N, hN, hrel, hH⟩ := hD v hv
  have hpos : ∀ z ∈ halfDisc st ε₁ v, 0 < ‖z - st‖ := fun z hz => by
    refine norm_pos_iff.2 (sub_ne_zero.2 fun h => ?_)
    have := hz.2
    rw [h] at this
    simp at this
  have hε₁ : 0 < ε₁ := (hpos w hw).trans hw.1
  have hsub := halfDisc_subset_compl hballS (show ε₁ ≤ εS by linarith) v
  have hHs : ∀ z ∈ halfDisc st ε₁ v, AnalyticAt ℂ Hs z⁻¹ := fun z hz =>
    (hH z (hpos z hz) (by have := hz.1; linarith) (by have := hz.2; have := hpos z hz; linarith)).1
  obtain ⟨Ck, hCk, hbd⟩ := G.region_bound harc₀ (convex_halfDisc _ _ _) (isOpen_halfDisc _ _ _)
    hsub hN hrel hHs hw hγ hk
  refine ⟨Ne + 1 + n, n.factorial * (2 * |C| + Ck * (|Ce| * 2 ^ Ne)) * 8 ^ n,
    fun z hz f hf => ?_⟩
  set d := dist z st with hd
  have hd0 : 0 < d := by rw [hd, dist_eq_norm]; exact hpos z hz
  have hdε : d < ε₁ := by rw [hd, dist_eq_norm]; exact hz.1
  have hd1 : d ≤ 1 := by linarith
  set W := (d ^ (Ne + 1))⁻¹ with hW
  have hW0 : 0 ≤ W := by positivity
  have hW1 : d⁻¹ ≤ W := inv_anti₀ (by positivity) (pow_le_of_le_one hd0.le hd1 (Nat.succ_ne_zero _))
  have hW2 : (d ^ Ne)⁻¹ ≤ W :=
    inv_anti₀ (by positivity) (pow_le_pow_of_le_one hd0.le hd1 (Nat.le_succ _))
  have hc : ∀ c, dist c z < 2 * (d / 8) → 3 / 4 * d ≤ dist c st ∧ dist c st < 2 * ε₁ ∧
      -(‖c - st‖ / 2) < ((c - st) * (starRingEnd ℂ) v).re := by
    intro c hc
    have t1 : dist z st ≤ dist z c + dist c st := dist_triangle _ _ _
    have t2 : dist c st ≤ dist c z + dist z st := dist_triangle _ _ _
    rw [dist_comm z c] at t1
    refine ⟨by linarith, by linarith, ?_⟩
    have e1 : (c - st) * (starRingEnd ℂ) v =
        (z - st) * (starRingEnd ℂ) v + (c - z) * (starRingEnd ℂ) v := by ring
    have e2 := re_mul_conj_ge (c - z) v hv
    have e3 := hz.2
    rw [e1, Complex.add_re, ← dist_eq_norm]
    rw [← dist_eq_norm] at e2
    linarith
  have hcS : ∀ c, dist c z < 2 * (d / 8) → c ∉ S := fun c hc' hcS => by
    obtain ⟨a1, a2, -⟩ := hc c hc'
    have := hballS c hcS (by linarith)
    rw [this, dist_self] at a1
    linarith
  have key1 := hbd z hz f hf n (d / 8) (|Ce| * 2 ^ Ne * W) (by positivity) fun c hc' => by
    obtain ⟨a1, a2, -⟩ := hc c hc'
    refine ⟨hcS c hc', ?_⟩
    have hne : c ≠ st := fun h => by rw [h, dist_self] at a1; linarith
    refine (hE c hne (by linarith)).trans ?_
    have hle : (dist c st ^ Ne)⁻¹ ≤ ((d / 2) ^ Ne)⁻¹ :=
      inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) (by linarith) _)
    calc Ce * (dist c st ^ Ne)⁻¹ ≤ |Ce| * (dist c st ^ Ne)⁻¹ :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
      _ ≤ |Ce| * ((d / 2) ^ Ne)⁻¹ := mul_le_mul_of_nonneg_left hle (abs_nonneg _)
      _ = |Ce| * 2 ^ Ne * (d ^ Ne)⁻¹ := by rw [div_pow, inv_div]; ring
      _ ≤ |Ce| * 2 ^ Ne * W := mul_le_mul_of_nonneg_left hW2 (by positivity)
  have key2 := ht_jet (Hs := Hs) (z := z) (r := d / 8) (M := 2 * |C| * W) (by positivity)
    (fun c hc' => by
      obtain ⟨a1, a2, a3⟩ := hc c hc'
      have hcp : 0 < ‖c - st‖ := by rw [← dist_eq_norm]; linarith
      obtain ⟨b1, b2⟩ := hH c hcp (by rw [← dist_eq_norm]; linarith) a3
      refine ⟨G.ne_zero (hcS c hc'), b1, b2.trans ?_⟩
      rw [← dist_eq_norm] at hcp ⊢
      calc C / dist c st ≤ |C| / dist c st := div_le_div_of_nonneg_right (le_abs_self _) hcp.le
        _ ≤ |C| / (d / 2) := div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) (by linarith)
        _ = 2 * |C| * d⁻¹ := by field_simp
        _ ≤ 2 * |C| * W := mul_le_mul_of_nonneg_left hW1 (by positivity)) n
  calc ‖iteratedDeriv n f z‖
      ≤ n.factorial * (2 * |C| * W) / (d / 8) ^ n +
        Ck * (n.factorial * (|Ce| * 2 ^ Ne * W) / (d / 8) ^ n) :=
        (key1).trans (add_le_add key2 le_rfl)
    _ = n.factorial * (2 * |C| + Ck * (|Ce| * 2 ^ Ne)) * 8 ^ n * (d ^ (Ne + 1 + n))⁻¹ := by
        rw [hW, pow_add d (Ne + 1) n, div_pow]
        field_simp

/-- Moderate growth at a finite point. -/
theorem segBound_fin {t₀ : ℂ} (ht₀ : t₀ ∉ S) (harc₀ : t₀⁻¹ ∉ arc φ a b) {st : ℂ} (hst : st ∈ S)
    {ε : ℝ} (hε : 0 < ε) (hD : FinData φ ρ a b p st ε) :
    ∃ ε₁ : ℝ, 0 < ε₁ ∧ ∀ (z₁ : ℂ) (γ : Path t₀ z₁), (∀ t, γ t ∉ S) →
      ∀ h, PCont γ ((momGen φ ρ a b : ℂ → ℂ) : GermAt t₀) h →
        SegBound (ball st ε₁ ∩ Sᶜ) (fun N z => (dist z st ^ N)⁻¹) h := by
  obtain ⟨εS, hεS, hballS⟩ : ∃ εS : ℝ, 0 < εS ∧ ∀ z ∈ S, dist z st < εS → z = st := by
    have hcl : IsClosed (S \ {st}) := (G.fin.subset sdiff_subset).isClosed
    obtain ⟨ε₁, hε₁, hb⟩ := Metric.mem_nhds_iff.1
      (hcl.isOpen_compl.mem_nhds (show st ∈ (S \ {st})ᶜ by simp))
    exact ⟨ε₁, hε₁, fun z hz hd => by_contra fun hne => hb (mem_ball.2 hd) ⟨hz, hne⟩⟩
  have hp : p ≠ 0 := fun h => (G.regular ht₀).1 (by rw [h]; simp)
  obtain ⟨-, hfin, -⟩ := moder_acqEnv hp
  obtain ⟨Ne, Ce, εe, hεe, hE⟩ := hfin st
  set ε₁ := min (min ε εS) (min εe 1) / 2 with hε₁def
  have hm1 : 2 * ε₁ ≤ ε := by
    rw [hε₁def]; linarith [min_le_left (min ε εS) (min εe 1), min_le_left ε εS]
  have hm2 : 2 * ε₁ ≤ εS := by
    rw [hε₁def]; linarith [min_le_left (min ε εS) (min εe 1), min_le_right ε εS]
  have hm3 : 2 * ε₁ ≤ εe := by
    rw [hε₁def]; linarith [min_le_right (min ε εS) (min εe 1), min_le_left εe 1]
  have hm4 : 2 * ε₁ ≤ 1 := by
    rw [hε₁def]; linarith [min_le_right (min ε εS) (min εe 1), min_le_right εe 1]
  have hε₁ : 0 < ε₁ := by
    rw [hε₁def]
    have : 0 < min (min ε εS) (min εe 1) := lt_min (lt_min hε hεS) (lt_min hεe one_pos)
    linarith
  have RB : ∀ v : ℂ, ‖v‖ = 1 → RegionBound S (halfDisc st ε₁ v) (fun N z => (dist z st ^ N)⁻¹)
      ((momGen φ ρ a b : ℂ → ℂ) : GermAt t₀) := fun v hv =>
    G.regionBound_fin harc₀ hD hballS hE hm1 hm2 hm3 hm4 hv
  have hsub := halfDisc_subset_compl (ε := ε₁) hballS (by linarith)
  refine ⟨ε₁, hε₁, fun z₁ γ hγ h hh => ?_⟩
  by_cases hz₁ : z₁ ∈ ball st ε₁ ∩ Sᶜ
  · obtain ⟨v, wp, wm, hv, a1, a2, a3, a4, a5, hcov⟩ :=
      cover_fin (S := S) hst hz₁.1 (fun h => hz₁.2 (h ▸ hst))
    have hIv : ‖Complex.I * v‖ = 1 := by rw [norm_mul, Complex.norm_I, hv, mul_one]
    refine segBound_of_regions (G.pathCont_momGen harc₀)
      (growthWeight_ball hst (by linarith)) hγ hh
      (convex_halfDisc _ _ _) (convex_halfDisc _ _ _) (convex_halfDisc _ _ _) (hsub v)
      (hsub _) (hsub _) a1 a2 a3 a4 a5 (RB v hv) (RB _ hIv) (RB _ (by rw [norm_neg, hIv]))
      fun z₂ hz => ?_
    rcases hcov z₂ hz with c1 | ⟨c1, u, c2, c3, c4⟩ | ⟨c1, u, c2, c3, c4⟩
    · exact Or.inl c1
    · exact Or.inr (Or.inl ⟨c1, _, convex_halfDisc st ε₁ u, hsub u, c2, c3, c4⟩)
    · exact Or.inr (Or.inr ⟨c1, _, convex_halfDisc st ε₁ u, hsub u, c2, c3, c4⟩)
  · exact fun j => ⟨0, 0, fun z₂ hz => absurd (by
      have := hz 0
      rwa [(segPath z₁ z₂).source] at this) hz₁⟩

/-- The bound on a half-plane near infinity. -/
theorem regionBound_inf {t₀ : ℂ} (harc₀ : t₀⁻¹ ∉ arc φ a b) {RD RS Re Ce : ℝ} {Ne : ℕ}
    (hD : InfData φ ρ a b p RD) (hS : ∀ z ∈ S, ‖z‖ ≤ RS)
    (hE : ∀ z : ℂ, Re < ‖z‖ → acqEnv p z ≤ Ce * ‖z‖ ^ Ne) {R₀ : ℝ} (h1 : RD ≤ R₀ / 2)
    (h2 : RS ≤ R₀ / 2) (h3 : Re ≤ R₀ / 2) (h4 : 2 ≤ R₀) {v : ℂ} (hv : ‖v‖ = 1) :
    RegionBound S (halfPlane R₀ v) (fun N z => ‖z‖ ^ N)
      ((momGen φ ρ a b : ℂ → ℂ) : GermAt t₀) := by
  intro w γ hw hγ k hk n
  obtain ⟨Hs, C, N, hN, hrel, hH⟩ := hD v hv
  have hsub : halfPlane R₀ v ⊆ Sᶜ := fun t ht htS => by
    have := norm_gt_of_mem_halfPlane (by rw [hv]; norm_num) (by linarith) ht
    have := hS t htS
    linarith
  have hnorm : ∀ z ∈ halfPlane R₀ v, R₀ < ‖z‖ := fun z hz => by
    have h5 : (z * (starRingEnd ℂ) v).re ≤ ‖z‖ := by
      have := Complex.re_le_norm (z * (starRingEnd ℂ) v)
      rwa [norm_mul, RCLike.norm_conj, hv, mul_one] at this
    have h6 : R₀ < (z * (starRingEnd ℂ) v).re := hz
    linarith
  have hHs : ∀ z ∈ halfPlane R₀ v, AnalyticAt ℂ Hs z⁻¹ := fun z hz =>
    (hH z (by have := hnorm z hz; linarith) (by
      have h6 : R₀ < (z * (starRingEnd ℂ) v).re := hz
      have := norm_nonneg z
      linarith)).1
  obtain ⟨Ck, hCk, hbd⟩ := G.region_bound harc₀ (convex_halfPlane _ _) (isOpen_halfPlane _ _)
    hsub hN hrel hHs hw hγ hk
  refine ⟨Ne, n.factorial * (|C| + Ck * (|Ce| * 2 ^ Ne)) * 8 ^ n, fun z hz f hf => ?_⟩
  set d := ‖z‖ with hd
  have hdR : R₀ < d := hnorm z hz
  have hd1 : 1 ≤ d := by linarith
  have hd0 : 0 < d := by linarith
  have hc : ∀ c, dist c z < 2 * (d / 8) → 3 / 4 * d ≤ ‖c‖ ∧ ‖c‖ ≤ 2 * d ∧
      -(‖c‖ / 2) < (c * (starRingEnd ℂ) v).re := by
    intro c hc
    rw [dist_eq_norm] at hc
    have t1 : ‖z‖ ≤ ‖c‖ + ‖c - z‖ := by
      have := norm_sub_le c (c - z)
      rwa [sub_sub_cancel] at this
    have t2 : ‖c‖ ≤ ‖c - z‖ + ‖z‖ := by
      have := norm_add_le (c - z) z
      rwa [sub_add_cancel] at this
    refine ⟨by linarith, by linarith, ?_⟩
    have e1 : c * (starRingEnd ℂ) v = z * (starRingEnd ℂ) v + (c - z) * (starRingEnd ℂ) v := by
      ring
    have e2 := re_mul_conj_ge (c - z) v hv
    have e3 : R₀ < (z * (starRingEnd ℂ) v).re := hz
    rw [e1, Complex.add_re]
    linarith
  have hcS : ∀ c, dist c z < 2 * (d / 8) → c ∉ S := fun c hc' hcS => by
    obtain ⟨a1, -, -⟩ := hc c hc'
    have := hS c hcS
    linarith
  have hdN : 1 ≤ d ^ Ne := one_le_pow₀ hd1
  have key1 := hbd z hz f hf n (d / 8) (|Ce| * 2 ^ Ne * d ^ Ne) (by positivity) fun c hc' => by
    obtain ⟨a1, a2, -⟩ := hc c hc'
    refine ⟨hcS c hc', (hE c (by linarith)).trans ?_⟩
    calc Ce * ‖c‖ ^ Ne ≤ |Ce| * ‖c‖ ^ Ne :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
      _ ≤ |Ce| * (2 * d) ^ Ne :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) a2 _) (abs_nonneg _)
      _ = |Ce| * 2 ^ Ne * d ^ Ne := by rw [mul_pow]; ring
  have key2 := ht_jet (Hs := Hs) (z := z) (r := d / 8) (M := |C| * d ^ Ne) (by positivity)
    (fun c hc' => by
      obtain ⟨a1, a2, a3⟩ := hc c hc'
      obtain ⟨b1, b2⟩ := hH c (by linarith) a3
      refine ⟨G.ne_zero (hcS c hc'), b1, b2.trans ((le_abs_self C).trans ?_)⟩
      exact le_mul_of_one_le_right (abs_nonneg _) hdN) n
  have hdn : 1 ≤ d ^ n := one_le_pow₀ hd1
  calc ‖iteratedDeriv n f z‖
      ≤ n.factorial * (|C| * d ^ Ne) / (d / 8) ^ n +
        Ck * (n.factorial * (|Ce| * 2 ^ Ne * d ^ Ne) / (d / 8) ^ n) :=
        (key1).trans (add_le_add key2 le_rfl)
    _ = n.factorial * (|C| + Ck * (|Ce| * 2 ^ Ne)) * 8 ^ n * d ^ Ne / d ^ n := by
        rw [div_pow]
        field_simp
    _ ≤ n.factorial * (|C| + Ck * (|Ce| * 2 ^ Ne)) * 8 ^ n * d ^ Ne :=
        div_le_self (by positivity) hdn

/-- Moderate growth at infinity. -/
theorem segBound_inf {t₀ : ℂ} (ht₀ : t₀ ∉ S) (harc₀ : t₀⁻¹ ∉ arc φ a b) :
    ∃ R : ℝ, ∀ (z₁ : ℂ) (γ : Path t₀ z₁), (∀ t, γ t ∉ S) →
      ∀ h, PCont γ ((momGen φ ρ a b : ℂ → ℂ) : GermAt t₀) h →
        SegBound ({z | R < ‖z‖} ∩ Sᶜ) (fun N z => ‖z‖ ^ N) h := by
  obtain ⟨RD, -, hD⟩ := G.infData
  obtain ⟨RS, hRS⟩ := isBounded_iff_forall_norm_le.1 G.fin.isBounded
  have hp : p ≠ 0 := fun h => (G.regular ht₀).1 (by rw [h]; simp)
  obtain ⟨-, -, Ne, Ce, Re, hE⟩ := moder_acqEnv hp
  set R₀ := 2 * max (max RD RS) (max Re 1) with hR₀
  have g1 : RD ≤ R₀ / 2 := by
    rw [hR₀]; linarith [le_max_left (max RD RS) (max Re 1), le_max_left RD RS]
  have g2 : RS ≤ R₀ / 2 := by
    rw [hR₀]; linarith [le_max_left (max RD RS) (max Re 1), le_max_right RD RS]
  have g3 : Re ≤ R₀ / 2 := by
    rw [hR₀]; linarith [le_max_right (max RD RS) (max Re 1), le_max_left Re 1]
  have g4 : 2 ≤ R₀ := by
    rw [hR₀]; linarith [le_max_right (max RD RS) (max Re 1), le_max_right Re 1]
  have RB : ∀ v : ℂ, ‖v‖ = 1 → RegionBound S (halfPlane R₀ v) (fun N z => ‖z‖ ^ N)
      ((momGen φ ρ a b : ℂ → ℂ) : GermAt t₀) := fun v hv =>
    G.regionBound_inf harc₀ hD hRS hE g1 g2 g3 g4 hv
  have hsub1 : ∀ v : ℂ, ‖v‖ = 1 → halfPlane R₀ v ⊆ Sᶜ := fun v hv t ht htS => by
    have := norm_gt_of_mem_halfPlane (by rw [hv]; norm_num) (by linarith) ht
    have := hRS t htS
    linarith
  have hsub2 : ∀ u : ℂ, ‖u‖ ≤ 2 → halfPlane (2 * R₀) u ⊆ Sᶜ := fun u hu t ht htS => by
    have := norm_gt_of_mem_halfPlane hu (by linarith) ht
    have := hRS t htS
    linarith
  refine ⟨4 * R₀, fun z₁ γ hγ h hh => ?_⟩
  by_cases hz₁ : z₁ ∈ {z : ℂ | 4 * R₀ < ‖z‖} ∩ Sᶜ
  · obtain ⟨v, wp, wm, hv, a1, a2, a3, a4, a5, hcov⟩ :=
      cover_inf (R₀ := R₀) (by linarith) (z₁ := z₁) hz₁.1
    have hIv : ‖Complex.I * v‖ = 1 := by rw [norm_mul, Complex.norm_I, hv, mul_one]
    have hIv' : ‖-(Complex.I * v)‖ = 1 := by rw [norm_neg, hIv]
    refine segBound_of_regions (G.pathCont_momGen harc₀)
      (growthWeight_ext (by linarith)) hγ hh
      (convex_halfPlane _ _) (convex_halfPlane _ _) (convex_halfPlane _ _) (hsub1 v hv)
      (hsub1 _ hIv) (hsub1 _ hIv') a1 a2 a3 a4 a5 (RB v hv) (RB _ hIv) (RB _ hIv')
      fun z₂ hz => ?_
    rcases hcov z₂ (fun t => (hz t).1) with c1 | ⟨c1, u, hu, c2, c3, c4⟩ | ⟨c1, u, hu, c2, c3, c4⟩
    · exact Or.inl c1
    · exact Or.inr (Or.inl ⟨c1, _, convex_halfPlane (2 * R₀) u, hsub2 u hu, c2, c3, c4⟩)
    · exact Or.inr (Or.inr ⟨c1, _, convex_halfPlane (2 * R₀) u, hsub2 u hu, c2, c3, c4⟩)
  · exact fun j => ⟨0, 0, fun z₂ hz => absurd (by
      have := hz 0
      rwa [(segPath z₁ z₂).source] at this) hz₁⟩

/-- Moderate growth of `momGen`, in the standing setting. -/
theorem modGrowth_momGen {t₀ : ℂ} (ht₀ : t₀ ∉ S) (harc₀ : t₀⁻¹ ∉ arc φ a b) :
    ModGrowth S t₀ ((momGen φ ρ a b : ℂ → ℂ) : GermAt t₀) := by
  refine ⟨fun s hs => ?_, G.segBound_inf ht₀ harc₀⟩
  rcases eq_or_ne s 0 with rfl | hs0
  · obtain ⟨ε, hε, hD⟩ := G.finData_zero
    exact G.segBound_fin ht₀ harc₀ hs hε hD
  · obtain ⟨ε, hε, hD⟩ := G.finData_ne hs0
    exact G.segBound_fin ht₀ harc₀ hs hε hD

end GrowthSetup

/-- **The moment generating function of an analytic arc has moderate growth along
continuation.**  `S` is any finite set containing `0` and the inverses of the exceptional values
(end values, critical values, non-regular points of `p`); the base point `t₀ ∉ S` has its inverse
off the arc. -/
theorem ArcData.modGrowth_momGen {φ ρ : ℂ → ℂ} {a b : ℝ} {p : ℂ[X][X]} (H : ArcData φ ρ a b p)
    (hreg : (Regular p)ᶜ.Finite)
    (hcrit : {x : ℝ | x ∈ Icc a b ∧ deriv φ (x : ℂ) = 0}.Finite) {S : Set ℂ} (hS : S.Finite)
    (h0 : (0 : ℂ) ∈ S) (hexc : Inv.inv '' excSet φ a b p ⊆ S) {t₀ : ℂ} (ht₀ : t₀ ∉ S)
    (harc : t₀⁻¹ ∉ arc φ a b) :
    ModGrowth S t₀ ((momGen φ ρ a b : ℂ → ℂ) : GermAt t₀) :=
  GrowthSetup.modGrowth_momGen ⟨H, hreg, hcrit, hS, h0, hexc⟩ ht₀ harc

end SemialgMoments.OneVar

end
end

#print axioms SemialgMoments.OneVar.ArcData.modGrowth_momGen
