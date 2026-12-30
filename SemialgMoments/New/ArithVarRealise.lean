module

public import SemialgMoments.New.ArithVarCauchy
public import SemialgMoments.New.PairRadius
public import SemialgMoments.New.AlgGen2
public import SemialgMoments.New.BranchClaimStatement

/-!
# Theorem A, the inclusion `2πi ℐ_{n-1} ⊆ 𝒱_n` (paper §2, Lemma 2.2 and "The construction")

Given `P ∈ ℐ_q` with the conclusions of Lemma 2.1 (mass bound; holomorphic extension to a slit
disc), the germ `-∫_a^b P(u)/(u-t) du` has a one-term presentation of dimension `q + 1` with
observable `1/u` on `[a, b] × ℝ^q`, and one positive circuit about `a` changes it by `2πi P`.
-/

@[expose] public section
noncomputable section

namespace SemialgMoments.ArithVar

open Complex Filter Topology Set MeasureTheory Problem26
open OAI.NumberTheory.Transcendence

variable {q : ℕ}

/-- The observable `1/u` on the strip `a ≤ u ≤ b`. -/
def reF (a b : ℚ) (y : Fin (q + 1) → ℝ) : ℂ :=
  if (a : ℝ) ≤ y 0 ∧ y 0 ≤ (b : ℝ) then (((y 0)⁻¹ : ℝ) : ℂ) else 0

/-- The density `-K(u,x)/u` on the strip. -/
def reG (a b : ℚ) (K : (Fin (q + 1) → ℝ) → ℂ) (y : Fin (q + 1) → ℝ) : ℂ :=
  if (a : ℝ) ≤ y 0 ∧ y 0 ≤ (b : ℝ) then -(((y 0)⁻¹ : ℝ) : ℂ) * K y else 0

theorem re_nice {K : (Fin (q + 1) → ℝ) → ℂ} (hK : Geo.SA ∅ K) {L : ℕ} {ε : ℝ}
    (hint : Integrable (fun y : Fin (q + 1) → ℝ =>
      if 0 < y 0 ∧ y 0 < ε then y 0 ^ L * ‖K y‖ else 0))
    {a b : ℚ} (ha : 0 < a) (hb : (b : ℝ) < ε) :
    Nice (reF (q := q) a b) (reG a b K) ((a : ℝ)⁻¹) := by
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  refine ⟨by unfold reF; sadef, by unfold reG; sadef, fun y => ?_, ?_⟩
  · unfold reF
    split_ifs with h
    · rw [Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_of_pos (ha'.trans_le h.1)]
      exact inv_anti₀ ha' h.1
    · simpa using (inv_pos.2 ha').le
  · have hmeas : Measurable (reG a b K) := measurable_of_sa (by unfold reG; sadef)
    refine (hint.const_mul ((a : ℝ)⁻¹ * ((a : ℝ) ^ L)⁻¹)).mono' hmeas.aestronglyMeasurable
      (ae_of_all _ fun y => ?_)
    unfold reG
    split_ifs with h1 h2 h2
    · have hy : 0 < y 0 := ha'.trans_le h1.1
      rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_of_pos hy]
      have e1 : (y 0)⁻¹ ≤ (a : ℝ)⁻¹ := inv_anti₀ ha' h1.1
      have e2 : (1 : ℝ) ≤ ((a : ℝ) ^ L)⁻¹ * y 0 ^ L := by
        rw [inv_mul_eq_div, le_div_iff₀ (pow_pos ha' L), one_mul]
        exact pow_le_pow_left₀ ha'.le h1.1 L
      calc (y 0)⁻¹ * ‖K y‖ ≤ (a : ℝ)⁻¹ * ‖K y‖ := by gcongr
        _ = (a : ℝ)⁻¹ * 1 * ‖K y‖ := by ring
        _ ≤ (a : ℝ)⁻¹ * (((a : ℝ) ^ L)⁻¹ * y 0 ^ L) * ‖K y‖ := by gcongr
        _ = _ := by ring
    · exact absurd ⟨ha'.trans_le h1.1, h1.2.trans_lt hb⟩ h2
    · simp only [norm_zero]
      exact mul_nonneg (by positivity) (mul_nonneg (pow_nonneg h2.1.le _) (norm_nonneg _))
    · simp

/-- The transform of the pair `(reF, reG)` is the Cauchy integral of `P` over `[a, b]`. -/
theorem re_integral {K : (Fin (q + 1) → ℝ) → ℂ} (hK : Geo.SA ∅ K) {L : ℕ} {ε : ℝ}
    (hint : Integrable (fun y : Fin (q + 1) → ℝ =>
      if 0 < y 0 ∧ y 0 < ε then y 0 ^ L * ‖K y‖ else 0))
    {a b : ℚ} (ha : 0 < a) (hab : a ≤ b) (hb : (b : ℝ) < ε) {P : ℝ → ℂ}
    (hP : ∀ u ∈ Icc (a : ℝ) b, P u = ∫ x, fib K u x) {t : ℂ} (ht : ‖t‖ < a) :
    ∫ y, (1 - t * reF (q := q) a b y)⁻¹ * reG a b K y
      = -∫ u in (a : ℝ)..b, P u / ((u : ℂ) - t) := by
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hab' : (a : ℝ) ≤ b := by exact_mod_cast hab
  have hn := re_nice hK hint ha hb
  set H : ℝ × (Fin q → ℝ) → ℂ := fun z =>
    if (a : ℝ) ≤ z.1 ∧ z.1 ≤ (b : ℝ) then -(K (Fin.cons z.1 z.2) / ((z.1 : ℂ) - t)) else 0 with hH
  have hne : ∀ u : ℝ, (a : ℝ) ≤ u → (u : ℂ) - t ≠ 0 := by
    intro u hu h
    have : ‖t‖ = |u| := by rw [← sub_eq_zero.1 h, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_of_pos (ha'.trans_le hu)] at this
    linarith
  have hfun : (fun y => (1 - t * reF (q := q) a b y)⁻¹ * reG a b K y) =
      H ∘ (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (q + 1) => ℝ) 0) := by
    funext y
    simp only [Function.comp_apply, MeasurableEquiv.piFinSuccAbove_apply,
      Fin.insertNthEquiv_zero, Fin.consEquiv_symm_apply, hH, reF, reG, Fin.cons_self_tail]
    split_ifs with h
    · have hy : (y 0 : ℂ) ≠ 0 := by exact_mod_cast (ha'.trans_le h.1).ne'
      have h2 := hne (y 0) h.1
      have h3 : 1 - t * (((y 0)⁻¹ : ℝ) : ℂ) = ((y 0 : ℂ) - t) / (y 0 : ℂ) := by
        push_cast; field_simp
      rw [h3]; push_cast; field_simp
    · simp
  have hmp := volume_preserving_piFinSuccAbove (fun _ : Fin (q + 1) => ℝ) 0
  have hbd : ∀ y, ‖(1 - t * reF (q := q) a b y)⁻¹‖ ≤ (1 - (a : ℝ)⁻¹ * ‖t‖)⁻¹ := by
    intro y
    have h1 : (a : ℝ)⁻¹ * ‖t‖ < 1 := by rw [inv_mul_lt_iff₀ ha']; simpa using ht
    have h2 : ‖t * reF (q := q) a b y‖ ≤ (a : ℝ)⁻¹ * ‖t‖ := by
      rw [norm_mul, mul_comm]; exact mul_le_mul_of_nonneg_right (hn.bd y) (norm_nonneg _)
    rw [norm_inv]
    refine inv_anti₀ (by linarith) ?_
    calc 1 - (a : ℝ)⁻¹ * ‖t‖ ≤ ‖(1 : ℂ)‖ - ‖t * reF (q := q) a b y‖ := by rw [norm_one]; linarith
      _ ≤ ‖1 - t * reF (q := q) a b y‖ := norm_sub_norm_le _ _
  have hI : Integrable (fun y => (1 - t * reF (q := q) a b y)⁻¹ * reG a b K y) := by
    refine hn.int_g.bdd_mul ?_ (ae_of_all _ hbd)
    exact ((measurable_const.sub (measurable_const.mul hn.meas_f)).inv).aestronglyMeasurable
  have hHI : Integrable H ((volume : Measure ℝ).prod volume) := by
    rw [hfun] at hI
    exact (hmp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).1 hI
  rw [hfun]
  simp only [Function.comp_def]
  rw [hmp.integral_comp' (f := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (q + 1) => ℝ) 0) H,
    show (volume : Measure (ℝ × (Fin q → ℝ))) = (volume : Measure ℝ).prod volume from rfl,
    integral_prod _ hHI, intervalIntegral.integral_of_le hab', ← integral_Icc_eq_integral_Ioc,
    ← integral_neg, ← integral_indicator measurableSet_Icc]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  simp only [hH, indicator, mem_Icc]
  split_ifs with h
  · rw [integral_neg, integral_div, hP u h]; rfl
  · simp

/-- **Lemma 2.2, as a statement about `VarOf`.**  If `Σ M_m t^m = σ·(-∫_a^b Pc(u)/(u-t) du) +
Tail(t)` on `‖t‖ < a`, with `Pc` holomorphic on the slit disc of radius `b` and `Tail` holomorphic
on the closed disc of radius `a + r`, then `σ · 2πi · Pc` is a difference of two branches: the
branch obtained by one positive circuit about `a` from the base point `a - r`, minus the original
branch. -/
theorem varOf_cauchy {M : ℕ → ℂ} {Pc Tail : ℂ → ℂ} {a b r : ℝ} (σ : ℂ)
    (hr0 : 0 < r) (hra : r < a) (hrb : r < b - a)
    (hsum : ∀ t : ℂ, ‖t‖ < a → HasSum (fun m => M m * t ^ m) (σ * cauJ Pc a b t + Tail t))
    (hPc : ∀ z : ℂ, z ∈ slitPlane → ‖z‖ ≤ b → AnalyticAt ℂ Pc z)
    (hTail : ∀ z : ℂ, ‖z‖ ≤ a + r → AnalyticAt ℂ Tail z) :
    VarOf M (fun t : ℝ => σ * (2 * Real.pi * I * Pc (t : ℂ))) := by
  have ha : 0 < a := hr0.trans hra
  have hab : a < b := by linarith
  have hseg : ∀ u ∈ Icc a b, AnalyticAt ℂ Pc (u : ℂ) := fun u hu =>
    hPc _ (Or.inl (by simpa using ha.trans_le hu.1))
      (by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (ha.trans_le hu.1)]; exact hu.2)
  have hnorm : ∀ z : ℂ, ‖z - a‖ = r → ‖z‖ ≤ a + r := fun z hz => by
    calc ‖z‖ = ‖(z - a) + a‖ := by ring_nf
      _ ≤ ‖z - a‖ + ‖(a : ℂ)‖ := norm_add_le _ _
      _ = a + r := by rw [hz, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha]; ring
  have hcirc : ∀ z : ℂ, ‖z - a‖ = r → AnalyticAt ℂ Pc z := fun z hz => by
    refine hPc z (Or.inl ?_) ((hnorm z hz).trans (by linarith))
    have h1 : |(z - a).re| ≤ r := hz ▸ Complex.abs_re_le_norm _
    simp only [Complex.sub_re, Complex.ofReal_re] at h1
    linarith [(abs_le.1 h1).1]
  have hcont : ContinuousOn (fun u : ℝ => Pc (u : ℂ)) (Icc a b) := fun u hu =>
    ((hseg u hu).continuousAt.comp Complex.continuous_ofReal.continuousAt).continuousWithinAt
  have hJ : ∀ x : ℝ, x < a → AnalyticAt ℂ (cauJ Pc a b) (x : ℂ) := fun x hx =>
    analyticAt_cauJ hab.le hcont fun u hu h => by
      have : u = x := by exact_mod_cast h
      linarith [hu.1]
  have hTx : ∀ x : ℝ, 0 < x → x ≤ a - r → AnalyticAt ℂ Tail (x : ℂ) := fun x hx hxa =>
    hTail _ (by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx]; linarith)
  have hPx : ∀ x : ℝ, 0 < x → x ≤ a - r → AnalyticAt ℂ Pc (x : ℂ) := fun x hx hxa =>
    hPc _ (Or.inl (by simpa using hx))
      (by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx]; linarith)
  obtain ⟨FJ, hFJ, hFJ0, hFJ1⟩ := exists_cauJ_continuation hab hr0 hrb hseg hcirc
  have hG0 : AnalyticAt ℂ (fun t => σ * cauJ Pc a b t + Tail t) ((a - r : ℝ) : ℂ) :=
    ((analyticAt_const.mul (hJ _ (by linarith))).add (hTx _ (by linarith) le_rfl))
  refine ⟨fun t => σ * cauJ Pc a b t + Tail t, a, ((a - r : ℝ) : ℂ), a - r, circA a r,
    fun _ => ((a - r : ℝ) : ℂ), fun s t => σ * FJ s t + Tail t,
    fun _ t => σ * cauJ Pc a b t + Tail t,
    fun t => σ * (cauJ Pc a b t + 2 * Real.pi * I * Pc t) + Tail t,
    fun t => σ * cauJ Pc a b t + Tail t, hsum, ?_, by linarith, continuous_circA a r,
    continuous_const, by simp, rfl, by simp, rfl, ?_, ?_, ?_, EventuallyEq.rfl, ?_, ?_,
    EventuallyEq.rfl, ?_⟩
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]; linarith
  · refine ⟨fun s => ((analyticAt_const.mul (hFJ.analyticAt s)).add
      (hTail _ (hnorm _ (cau_circA_norm a r hr0.le s)))), fun s => ?_⟩
    filter_upwards [hFJ.locally_eq s] with s' hs'
    filter_upwards [hs'] with t ht
    rw [ht]
  · exact ⟨fun _ => hG0, fun _ => Eventually.of_forall fun _ => EventuallyEq.rfl⟩
  · show (fun t => σ * FJ 0 t + Tail t) =ᶠ[_] _
    rw [hFJ0]
  · intro x hx hxa
    exact ⟨(analyticAt_const.mul ((hJ x (by linarith)).add
      (analyticAt_const.mul (hPx x hx hxa)))).add (hTx x hx hxa),
      (analyticAt_const.mul (hJ x (by linarith))).add (hTx x hx hxa)⟩
  · show _ =ᶠ[_] (fun t => σ * FJ 1 t + Tail t)
    rw [hFJ1]
  · exact Eventually.of_forall fun t => by ring

/-- **Theorem A, the inclusion `2πi ℐ_q ⊆ 𝒱_{q+1}`.**  For `P ∈ ℐ_q` given by `K`, with the two
conclusions of Lemma 2.1 for it (the mass bound for `K`, and — a consequence of the convergent
expansion, `ConvExp.holExt'` — a holomorphic extension of `P` to a slit disc), `2πi P ∈ 𝒱_{q+1}`.
The presentation is a single term on `[a, b] × ℝ^q` with observable `1/u`, and the two branches
differ by one positive circuit about `a`. -/
theorem thmA_superset {K : (Fin (q + 1) → ℝ) → ℂ} {P : ℝ → ℂ} (hK : ParamRep q K P)
    (hM : MassBound K) (hH : HolExt P) :
    InV (q + 1) (fun t : ℝ => 2 * Real.pi * I * P t) := by
  obtain ⟨L, ε, hε, hint⟩ := hM
  obtain ⟨ρ, Pc, hρ, hPc, hPP⟩ := hH
  obtain ⟨ε₁, hε₁, hev⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hK.ev
  obtain ⟨b, hb0, hb⟩ := exists_rat_btwn (lt_min hε (lt_min hρ hε₁))
  have hbε : (b : ℝ) < ε := hb.trans_le (min_le_left _ _)
  have hbρ : (b : ℝ) < ρ := hb.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hbε₁ : (b : ℝ) < ε₁ := hb.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hb0' : (0 : ℚ) < b := by exact_mod_cast hb0
  have ha : (0 : ℚ) < b / 2 := by positivity
  have hab : b / 2 ≤ b := by linarith
  have hn := re_nice hK.sa hint ha hbε
  have hcast : ((b / 2 : ℚ) : ℝ) = (b : ℝ) / 2 := by push_cast; ring
  have hPu : ∀ u ∈ Icc ((b / 2 : ℚ) : ℝ) b, P u = ∫ x, fib K u x := fun u hu =>
    (hev ⟨by rw [hcast] at hu; linarith [hu.1], hu.2.trans_lt hbε₁⟩).2
  refine ⟨mom (reF (b / 2) b) (reG (b / 2) b K), ⟨hn.pair, fun _ => le_rfl,
    hn.pair_moment⟩, ?_⟩
  have key := varOf_cauchy (M := mom (reF (q := q) (b / 2) b) (reG (b / 2) b K))
    (Pc := Pc) (Tail := fun _ => 0) (a := (b : ℝ) / 2) (b := b) (r := (b : ℝ) / 4) 1
    (by positivity) (by linarith) (by linarith) ?_
    (fun z hz hzb => hPc z hz (hzb.trans_lt hbρ)) (fun _ _ => analyticAt_const)
  · obtain ⟨G, ρ', t₀, t₁, γ, γ', F, F', Φ, Φ', h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11,
      h12, h13, h14, h15, h16, h17⟩ := key
    refine ⟨G, ρ', t₀, t₁, γ, γ', F, F', Φ, Φ', h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11,
      h12, h13, h14, h15, h16, ?_⟩
    filter_upwards [h17, Ioo_mem_nhdsGT hρ] with t ht htρ
    rw [← ht, one_mul, hPP t htρ.1 htρ.2]
  · intro t ht
    have ht' : ((b / 2 : ℚ) : ℝ)⁻¹ * ‖t‖ < 1 := by
      rw [hcast, inv_mul_lt_iff₀ (by positivity)]; simpa using ht
    have h := BranchClaim.hasSum_nice hn ht'
    rw [re_integral hK.sa hint ha hab hbε hPu (by rw [hcast]; exact ht)] at h
    have e : (-∫ u in ((b / 2 : ℚ) : ℝ)..b, P u / ((u : ℂ) - t)) =
        1 * cauJ Pc ((b : ℝ) / 2) b t + 0 := by
      rw [one_mul, add_zero, cauJ, hcast]
      congr 1
      refine intervalIntegral.integral_congr fun u hu => ?_
      rw [uIcc_of_le (by linarith)] at hu
      rw [hPP u (by linarith [hu.1]) (hu.2.trans_lt hbρ)]
    rw [e] at h
    exact h
