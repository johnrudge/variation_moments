module

public import SemialgMoments.Families.ThmAUncond
public import SemialgMoments.Families.G1Straight
public import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Theorem A: the realisation clause

Every element of `2πi ℐ_q` is the change of a generating function along one positive circuit about
`1/c`, for a presentation with a single term whose observable is `c·x₁` on the slab `0 ≤ x₁ ≤ 1`,
with `c ∈ ℚ_{>0}` and the density supported in that slab (`thmA_realise`).

The construction of `thmA_superset` uses the observable `1/u` on `[a,b] × ℝ^q`; the substitution
`u = a/y` (`cov_inv`) moves it to the slab with observable `y/a`, as in Lemma cauchy.
-/

@[expose] public section
noncomputable section

open Set Filter Topology MeasureTheory Complex Problem26
open OAI.NumberTheory.Transcendence

namespace SemialgMoments.ArithVar

variable {q : ℕ}

/-- The substitution `(y, x) ↦ (a/y, x)`. -/
def invMap (a : ℝ) (y : Fin (q + 1) → ℝ) : Fin (q + 1) → ℝ := Fin.cons (a / y 0) (Fin.tail y)

theorem invMap_eq_straight (a : ℝ) :
    invMap (q := q) a = Growth1Gen.straight 0 (fun y => a / y 0) := by
  funext y; rfl

theorem invMap_invMap {a : ℝ} (ha : a ≠ 0) {y : Fin (q + 1) → ℝ} (hy : y 0 ≠ 0) :
    invMap a (invMap a y) = y := by
  simp only [invMap, Fin.cons_zero, Fin.tail_cons]
  rw [div_div_cancel₀ ha]
  exact Fin.cons_self_tail y

/-- The derivative of `invMap`. -/
def invL (a : ℝ) (y : Fin (q + 1) → ℝ) : (Fin (q + 1) → ℝ) →L[ℝ] (Fin (q + 1) → ℝ) :=
  Growth1Gen.straightD 0 ((-(a / y 0 ^ 2)) • ContinuousLinearMap.proj 0)

theorem invMap_hasFDerivAt (a : ℝ) {y : Fin (q + 1) → ℝ} (hy : y 0 ≠ 0) :
    HasFDerivAt (invMap a) (invL a y) y := by
  have h0 : HasFDerivAt (fun y : Fin (q + 1) → ℝ => y 0) (ContinuousLinearMap.proj 0) y :=
    hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ => ℝ) 0 y
  have hd : HasDerivAt (fun s : ℝ => a / s) (-(a / y 0 ^ 2)) (y 0) := by
    have := (hasDerivAt_inv hy).const_mul a
    convert this using 1
    · funext s; rw [div_eq_mul_inv]
    · field_simp
  have hφ : HasFDerivAt (fun y : Fin (q + 1) → ℝ => a / y 0)
      ((-(a / y 0 ^ 2)) • (ContinuousLinearMap.proj 0 :
        (Fin (q + 1) → ℝ) →L[ℝ] ℝ)) y := by
    refine (hd.hasFDerivAt.comp y h0).congr_fderiv ?_
    ext v
    simp [mul_comm]
  rw [hasFDerivAt_pi']
  intro i
  refine Fin.cases ?_ (fun k => ?_) i
  · simpa [invMap, invL, Growth1Gen.straightD] using hφ
  · simpa [invMap, invL, Growth1Gen.straightD, Fin.tail] using
      (hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin (q + 1) => ℝ) (Fin.succ k) y)

theorem abs_det_invL (a : ℝ) (y : Fin (q + 1) → ℝ) :
    |(invL a y).det| = |a / y 0 ^ 2| := by
  rw [invL, Growth1Gen.abs_det_straight 0 _ _ (Growth1Gen.straightD_apply 0 _)]
  simp

/-- The positive half-space `{y₀ > 0}`. -/
def posH : Set (Fin (q + 1) → ℝ) := {y | 0 < y 0}

theorem isOpen_posH : IsOpen (posH (q := q)) :=
  isOpen_lt continuous_const (continuous_apply 0)

theorem invMap_image {a : ℝ} (ha : 0 < a) : invMap a '' posH (q := q) = posH := by
  ext z
  refine ⟨fun ⟨y, hy, e⟩ => ?_, fun hz => ⟨invMap a z, ?_, invMap_invMap ha.ne' (ne_of_gt hz)⟩⟩
  · rw [← e]; show 0 < a / y 0; exact div_pos ha hy
  · show 0 < a / z 0; exact div_pos ha hz

theorem invMap_injOn {a : ℝ} (ha : 0 < a) : InjOn (invMap a) (posH (q := q)) := by
  intro y hy y' hy' e
  rw [← invMap_invMap ha.ne' (ne_of_gt hy), e, invMap_invMap ha.ne' (ne_of_gt hy')]

/-- **The substitution `u = a/y`.** For `H` supported in `{y₀ > 0}`. -/
theorem cov_inv {a : ℝ} (ha : 0 < a) (H : (Fin (q + 1) → ℝ) → ℂ)
    (hH : ∀ y, H y ≠ 0 → 0 < y 0) :
    (Integrable H ↔ Integrable (fun y => if 0 < y 0 then ((a / y 0 ^ 2 : ℝ) : ℂ) * H (invMap a y)
      else 0)) ∧
    ∫ y, H y = ∫ y, if 0 < y 0 then ((a / y 0 ^ 2 : ℝ) : ℂ) * H (invMap a y) else 0 := by
  have hs : MeasurableSet (posH (q := q)) := isOpen_posH.measurableSet
  have hf' : ∀ y ∈ posH (q := q), HasFDerivWithinAt (invMap a) (invL a y) posH y :=
    fun y hy => (invMap_hasFDerivAt a (ne_of_gt hy)).hasFDerivWithinAt
  have hsupp : ∀ y, y ∉ posH (q := q) → H y = 0 := fun y hy => by
    by_contra h; exact hy (hH y h)
  set H' : (Fin (q + 1) → ℝ) → ℂ := fun y => if 0 < y 0 then ((a / y 0 ^ 2 : ℝ) : ℂ) *
    H (invMap a y) else 0 with hH'
  have hsupp' : ∀ y, y ∉ posH (q := q) → H' y = 0 := fun y hy => by
    simp only [hH']; rw [ite_eq_right (show ¬ 0 < y 0 from hy)]
  have heq : EqOn (fun y => |(invL a y).det| • H (invMap a y)) H' posH := by
    intro y hy
    simp only [hH', ite_eq_left (show 0 < y 0 from hy), abs_det_invL,
      abs_of_pos (div_pos ha (pow_pos hy 2)), Complex.real_smul]
  refine ⟨?_, ?_⟩
  · rw [← integrableOn_iff_integrable_of_support_subset (s := posH)
        (fun y hy => by by_contra h; exact hy (hsupp y h)),
      ← integrableOn_iff_integrable_of_support_subset (s := posH)
        (fun y hy => by by_contra h; exact hy (hsupp' y h)),
      ← invMap_image ha, integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hs hf'
        (invMap_injOn ha), invMap_image ha]
    exact integrableOn_congr_fun heq hs
  · rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp,
      ← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp', ← invMap_image ha,
      integral_image_eq_integral_abs_det_fderiv_smul volume hs hf' (invMap_injOn ha),
      invMap_image ha]
    exact setIntegral_congr_fun hs heq


/-! ## Variation along a prescribed circuit -/

/-- `Δ` is the change of the generating function of `M` along one positive circuit about `a`
(radius `r < a`, based at `a - r`): `VarOf` with the two paths fixed to that circuit and the
constant path. -/
def CircVar (M : ℕ → ℂ) (Δ : ℝ → ℂ) (a : ℝ) : Prop :=
  ∃ (r : ℝ), 0 < r ∧ r < a ∧ ∃ (G : ℂ → ℂ) (ρ : ℝ)
    (F F' : unitInterval → ℂ → ℂ) (Φ Φ' : ℂ → ℂ),
    (∀ t : ℂ, ‖t‖ < ρ → HasSum (fun m => M m * t ^ m) (G t)) ∧ ‖((a - r : ℝ) : ℂ)‖ < ρ ∧
    0 < a - r ∧
    Continuous (circA a r) ∧ Continuous (fun _ : unitInterval => ((a - r : ℝ) : ℂ)) ∧
    circA a r 0 = ((a - r : ℝ) : ℂ) ∧ (fun _ : unitInterval => ((a - r : ℝ) : ℂ)) 0 =
      ((a - r : ℝ) : ℂ) ∧
    circA a r 1 = ((a - r : ℝ) : ℂ) ∧ (fun _ : unitInterval => ((a - r : ℝ) : ℂ)) 1 =
      ((a - r : ℝ) : ℂ) ∧
    Monodromy.IsContinuation (circA a r) F ∧
    Monodromy.IsContinuation (fun _ : unitInterval => ((a - r : ℝ) : ℂ)) F' ∧
    F 0 =ᶠ[𝓝 ((a - r : ℝ) : ℂ)] G ∧ F' 0 =ᶠ[𝓝 ((a - r : ℝ) : ℂ)] G ∧
    (∀ x : ℝ, 0 < x → x ≤ a - r → AnalyticAt ℂ Φ (x : ℂ) ∧ AnalyticAt ℂ Φ' (x : ℂ)) ∧
    Φ =ᶠ[𝓝 ((a - r : ℝ) : ℂ)] F 1 ∧ Φ' =ᶠ[𝓝 ((a - r : ℝ) : ℂ)] F' 1 ∧
    ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), Δ t = Φ (t : ℂ) - Φ' (t : ℂ)

theorem CircVar.varOf {M : ℕ → ℂ} {Δ : ℝ → ℂ} {a : ℝ} (h : CircVar M Δ a) : VarOf M Δ := by
  obtain ⟨r, -, -, G, ρ, F, F', Φ, Φ', h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13,
    h14, h15, h16, h17⟩ := h
  exact ⟨G, ρ, _, _, _, _, F, F', Φ, Φ', h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13,
    h14, h15, h16, h17⟩

theorem circVar_cauchy {M : ℕ → ℂ} {Pc Tail : ℂ → ℂ} {a b r : ℝ} (σ : ℂ)
    (hr0 : 0 < r) (hra : r < a) (hrb : r < b - a)
    (hsum : ∀ t : ℂ, ‖t‖ < a → HasSum (fun m => M m * t ^ m) (σ * cauJ Pc a b t + Tail t))
    (hPc : ∀ z : ℂ, z ∈ slitPlane → ‖z‖ ≤ b → AnalyticAt ℂ Pc z)
    (hTail : ∀ z : ℂ, ‖z‖ ≤ a + r → AnalyticAt ℂ Tail z) :
    CircVar M (fun t : ℝ => σ * (2 * Real.pi * I * Pc (t : ℂ))) a := by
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
  refine ⟨r, hr0, hra, fun t => σ * cauJ Pc a b t + Tail t, a, fun s t => σ * FJ s t + Tail t,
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


/-! ## The presentation on the slab `0 ≤ x₁ ≤ 1` -/

/-- The observable `c·x₁` on the slab `0 ≤ x₁ ≤ 1`. -/
def cubeObs (c : ℝ) (y : Fin (q + 1) → ℝ) : ℂ :=
  if 0 ≤ y 0 ∧ y 0 ≤ 1 then ((c * y 0 : ℝ) : ℂ) else 0

/-- The density `-K(a/y, x)/y` on `a/b ≤ y ≤ 1` (Lemma cauchy, eq. (projection)). -/
def cubeG (a b : ℚ) (K : (Fin (q + 1) → ℝ) → ℂ) (y : Fin (q + 1) → ℝ) : ℂ :=
  if (a : ℝ) / b ≤ y 0 ∧ y 0 ≤ 1 then -(((y 0)⁻¹ : ℝ) : ℂ) * K (invMap a y) else 0

theorem cubeG_supp {a b : ℚ} (ha : 0 < a) (hb : 0 < b) {K : (Fin (q + 1) → ℝ) → ℂ}
    {y : Fin (q + 1) → ℝ} (h : cubeG a b K y ≠ 0) : (a : ℝ) / b ≤ y 0 ∧ y 0 ≤ 1 := by
  unfold cubeG at h
  split_ifs at h with h1
  · exact h1
  · exact absurd rfl h

/-- The pointwise identity behind the substitution `u = a/y`. -/
theorem cube_pt {a b : ℚ} (ha : 0 < a) (hab : a ≤ b) (K : (Fin (q + 1) → ℝ) → ℂ) (m : ℕ)
    (y : Fin (q + 1) → ℝ) :
    (if 0 < y 0 then (((a : ℝ) / y 0 ^ 2 : ℝ) : ℂ) *
      (reF a b (invMap a y) ^ m * reG a b K (invMap a y)) else 0) =
    cubeObs ((a : ℝ)⁻¹) y ^ m * cubeG a b K y := by
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hb' : (0 : ℝ) < b := ha'.trans_le (by exact_mod_cast hab)
  have hab' : (a : ℝ) ≤ b := by exact_mod_cast hab
  have hi0 : invMap (a : ℝ) y 0 = a / y 0 := rfl
  by_cases hy : 0 < y 0
  · rw [ite_eq_left hy]
    have hc : ((a : ℝ) ≤ a / y 0 ∧ a / y 0 ≤ b) ↔ ((a : ℝ) / b ≤ y 0 ∧ y 0 ≤ 1) := by
      rw [le_div_iff₀ hy, div_le_iff₀ hy, div_le_iff₀ hb']
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨by linarith, by nlinarith⟩
      · rintro ⟨h1, h2⟩; exact ⟨by nlinarith, by linarith⟩
    unfold reF reG cubeG cubeObs
    rw [hi0]
    by_cases h : (a : ℝ) / b ≤ y 0 ∧ y 0 ≤ 1
    · have h' := hc.2 h
      have h0 : 0 ≤ y 0 ∧ y 0 ≤ 1 := ⟨hy.le, h.2⟩
      rw [ite_eq_left h', ite_eq_left h', ite_eq_left h, ite_eq_left h0]
      have hy0 : (y 0 : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
      have ha0 : (a : ℂ) ≠ 0 := by exact_mod_cast ha'.ne'
      push_cast
      field_simp
    · have h' : ¬ ((a : ℝ) ≤ a / y 0 ∧ a / y 0 ≤ b) := fun h'' => h (hc.1 h'')
      rw [ite_eq_right h', ite_eq_right h', ite_eq_right h]
      simp
  · rw [ite_eq_right hy]
    have h : ¬ ((a : ℝ) / b ≤ y 0 ∧ y 0 ≤ 1) := fun h => hy ((div_pos ha' hb').trans_le h.1)
    unfold cubeG
    rw [ite_eq_right h, mul_zero]

theorem cube_nice {a b : ℚ} (ha : 0 < a) (hab : a ≤ b) {K : (Fin (q + 1) → ℝ) → ℂ}
    (hK : Geo.SA ∅ K) {R : ℝ} (hn : Nice (reF (q := q) a b) (reG a b K) R) :
    Nice (cubeObs (q := q) ((a : ℝ)⁻¹)) (cubeG a b K) ((a : ℝ)⁻¹) := by
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  refine ⟨by unfold cubeObs; sadef, by unfold cubeG invMap; sadef, fun y => ?_, ?_⟩
  · unfold cubeObs
    split_ifs with h
    · rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.2 ha'),
        abs_of_nonneg h.1]
      exact mul_le_of_le_one_right (inv_pos.2 ha').le h.2
    · simpa using (inv_pos.2 ha').le
  · have e := (cov_inv ha' (fun y => reF (q := q) a b y ^ 0 * reG a b K y) (fun y hy => by
      simp only [pow_zero, one_mul] at hy
      unfold reG at hy
      split_ifs at hy with h1
      · exact ha'.trans_le h1.1
      · exact absurd rfl hy)).1
    have h1 := e.1 (by simpa using hn.int_g)
    refine h1.congr (ae_of_all _ fun y => ?_)
    simpa using cube_pt ha hab K 0 y

theorem cube_mom {a b : ℚ} (ha : 0 < a) (hab : a ≤ b) (K : (Fin (q + 1) → ℝ) → ℂ) (m : ℕ) :
    mom (reF (q := q) a b) (reG a b K) m = mom (cubeObs ((a : ℝ)⁻¹)) (cubeG a b K) m := by
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have e := (cov_inv ha' (fun y => reF (q := q) a b y ^ m * reG a b K y) (fun y hy => by
      have : reG a b K y ≠ 0 := right_ne_zero_of_mul hy
      unfold reG at this
      split_ifs at this with h1
      · exact ha'.trans_le h1.1
      · exact absurd rfl this)).2
  unfold mom
  rw [e]
  exact integral_congr_ae (ae_of_all _ fun y => cube_pt ha hab K m y)

/-- **Theorem A, the realisation clause.** For `P ∈ ℐ_q`, there are `c ∈ ℚ_{>0}` and a
presentation with a single term in `q + 1` variables, observable `c·x₁` on the slab
`0 ≤ x₁ ≤ 1` and density supported in that slab, whose generating function changes by `2πi P`
along one positive circuit about `1/c`. -/
theorem thmA_realise {K : (Fin (q + 1) → ℝ) → ℂ} {P : ℝ → ℂ} (hK : ParamRep q K P) :
    ∃ (c : ℚ) (g : (Fin (q + 1) → ℝ) → ℂ) (hn : Nice (cubeObs (q := q) (c : ℝ)) g c),
      0 < c ∧ hn.pair.r = 1 ∧ (∀ y, g y ≠ 0 → 0 ≤ y 0 ∧ y 0 ≤ 1) ∧
      HasPres (q + 1) hn.pair.moment ∧
      CircVar hn.pair.moment (fun t : ℝ => 2 * Real.pi * I * P t) ((c : ℝ)⁻¹) := by
  obtain ⟨L, ε, hε, hint⟩ := massHyp q K P hK
  obtain ⟨e', k₀', J', g', hc'⟩ := Growth1Gen.growth_one hK
  obtain ⟨ρ, Pc, hρ, hPc, hPP⟩ := hc'.holExt'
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
  have hn' := cube_nice ha hab hK.sa hn
  have hcq : (((b / 2)⁻¹ : ℚ) : ℝ) = (((b / 2 : ℚ) : ℝ))⁻¹ := by push_cast; ring
  rw [← hcq] at hn'
  refine ⟨(b / 2)⁻¹, cubeG (b / 2) b K, hn', inv_pos.2 ha, rfl,
    fun y hy => ?_, ⟨hn'.pair, fun _ => le_rfl, fun _ => rfl⟩, ?_⟩
  · have := cubeG_supp ha hb0' hy
    exact ⟨(div_pos (by exact_mod_cast ha) hb0).le.trans this.1, this.2⟩
  have hmom : ∀ m, hn'.pair.moment m = mom (reF (q := q) (b / 2) b) (reG (b / 2) b K) m := by
    intro m
    rw [Nice.pair_moment, cube_mom ha hab K m, hcq]
  have hinv : ((((b / 2)⁻¹ : ℚ) : ℝ))⁻¹ = (b : ℝ) / 2 := by push_cast; rw [inv_inv]
  rw [hinv]
  have key := circVar_cauchy (M := hn'.pair.moment)
    (Pc := Pc) (Tail := fun _ => 0) (a := (b : ℝ) / 2) (b := b) (r := (b : ℝ) / 4) 1
    (by positivity) (by linarith) (by linarith) ?_
    (fun z hz hzb => hPc z hz (hzb.trans_lt hbρ)) (fun _ _ => analyticAt_const)
  · obtain ⟨r, hr0, hra, G, ρ', F, F', Φ, Φ', h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11,
      h12, h13, h14, h15, h16, h17⟩ := key
    refine ⟨r, hr0, hra, G, ρ', F, F', Φ, Φ', h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11,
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
    simp only [hmom]
    exact h

end SemialgMoments.ArithVar

end
