module

public import SemialgMoments.Families.ExpReduce
public import SemialgMoments.Families.CoreMProof
public import SemialgMoments.Families.SAFinite
public import SemialgMoments.R.LiftGateM

/-!
# Lemma growth (1) for real parameters

Real-parameter version of `Families/ExpReduce.lean` and `Families/CoreMProof.lean`: gates
`R.Rect.Gate` (real coefficients) in place of OAI gates.

* `R.Rect.Gate.anaG`: real gates are analytic near the closed cube.
* `CoreMR`, `CoreGR`, `coreMR_holds`, `coreGR_of_coreMR`.
* `expHypCK_holds`: **Lemma growth (1)** for presentations `ParamRepK k` over any `k` whose germ
  is continuous near `0+`. The mass bound is `SAFinite.massBound_of_paramRepK`.
-/

@[expose] public section
noncomputable section

open Complex Filter Topology Set MeasureTheory Function
open OAI.NumberTheory.Transcendence Geo
open_orig OAI.NumberTheory.Transcendence.Rect Problem26 Problem26.ThmZ

/-- **Real gates are analytic on a neighbourhood of the closed cube.** -/
theorem SemialgMoments.R.Rect.Gate.anaG {N : ℕ} {f : BoxSpace N → ℝ}
    (hf : SemialgMoments.R.Rect.Gate f) : SemialgMoments.Ana.AnaG f := by
  obtain ⟨S, i, rfl⟩ := hf.system
  obtain ⟨g, he, t, ht, hst, hg, _⟩ := PolyImplicit.exists_extend compact_tile S.cont S.sol
  have han : AnalyticOnNhd ℝ g t :=
    ht.analyticOn_iff_analyticOnNhd.1 ((contDiffOn_omega_iff_analyticOn ht.uniqueDiffOn).1 hg)
  refine ⟨fun x => g x i, t, ht, hst, fun x hx =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin S.m => ℝ) i).analyticAt _ |>.comp
      (han x hx), fun x hx => ?_⟩
  simp only [he hx]

namespace SemialgMoments.ExpReduceR

open SemialgMoments.ArithVar

/-- **The analytic core of Lemma growth (1)** (Lion–Rolin / Cluckers–Miller for gate pieces): the
push-forward of `(b + i b') dy` on the unit cube under the monomial-times-unit gate `u` has, near `0+`, a continuous
integrable density which is a Nilsson germ. -/
def CoreGR (N : ℕ) : Prop :=
  ∀ (u b b' : BoxSpace N → ℝ), SemialgMoments.R.Rect.Gate u → SemialgMoments.R.LiftGateM.MonoGate u → SemialgMoments.R.Rect.Gate b → SemialgMoments.R.Rect.Gate b' →
    ∃ ρ > 0, ∃ F : ℝ → ℂ, NilGerm F ∧ ContinuousOn F (Ioo 0 ρ) ∧ IntegrableOn F (Ioo 0 ρ) ∧
      ∀ φ : ℝ → ℝ, Measurable φ → (∃ B, ∀ r, |φ r| ≤ B) → (∀ r ∉ Ioo 0 ρ, φ r = 0) →
        ∫ x in Thimble.cube N, ((φ (u x) : ℝ) : ℂ) * ((b x : ℂ) + Complex.I * b' x) =
          ∫ r in Ioo 0 ρ, (φ r : ℂ) * F r

/-- **The monomial core**: `CoreG` for `u = y^d U`, `d ≥ 0`, `d ≠ 0`, `U > 0` a gate. -/
def CoreMR (N : ℕ) : Prop :=
  ∀ (d : Fin N → ℤ), 0 ≤ d → d ≠ 0 → ∀ (U b b' : BoxSpace N → ℝ), SemialgMoments.R.Rect.Gate U →
    (∀ x ∈ tile, 0 < U x) → SemialgMoments.R.Rect.Gate b → SemialgMoments.R.Rect.Gate b' →
    ∃ ρ > 0, ∃ F : ℝ → ℂ, NilGerm F ∧ ContinuousOn F (Ioo 0 ρ) ∧ IntegrableOn F (Ioo 0 ρ) ∧
      ∀ φ : ℝ → ℝ, Measurable φ → (∃ B, ∀ r, |φ r| ≤ B) → (∀ r ∉ Ioo 0 ρ, φ r = 0) →
        ∫ x in box, ((φ (laur d x * U x) : ℝ) : ℂ) * ((b x : ℂ) + Complex.I * b' x) =
          ∫ r in Ioo 0 ρ, (φ r : ℂ) * F r

theorem coreGR_of_coreMR {N : ℕ} (hM : CoreMR N) : CoreGR N := by
  intro u b b' hu hm hb hb'
  rcases hm with h0 | ⟨d, hd, hdu⟩
  · exact coreG_triv b b' one_pos fun x hx => by simp [h0 x hx]
  obtain ⟨U, hU, hUn, he⟩ := hdu
  rcases sign_or connected_tile.isPreconnected hU.cont hUn with hpos | hneg
  · by_cases hd0 : d = 0
    · obtain ⟨c, hc, hcl⟩ := hU.lower hUn
      refine coreG_triv b b' hc fun x hx hm => ?_
      have := hcl x (box_tile hx)
      rw [he x hx, hd0, laur_zero, one_mul] at hm
      rw [abs_of_pos (hpos x (box_tile hx))] at this
      linarith [hm.2]
    · obtain ⟨ρ, hρ, F, hFN, hFc, hFi, hFφ⟩ := hM d hd hd0 U b b' hU hpos hb hb'
      refine ⟨ρ, hρ, F, hFN, hFc, hFi, fun φ hφm hφb hφ => ?_⟩
      rw [← setIntegral_congr_set box_ae_eq_cube, ← hFφ φ hφm hφb hφ]
      exact setIntegral_congr_fun open_box.measurableSet fun x hx => by simp only [he x hx]
  · refine coreG_triv b b' one_pos fun x hx hm => ?_
    rw [he x hx] at hm
    have := mul_neg_of_pos_of_neg (laur_pos d hx) (hneg x (box_tile hx))
    linarith [hm.1]

/-- **`CoreM` holds** in every dimension. -/
theorem coreMR_holds (N : ℕ) : CoreMR N := by
  intro d hd0 _ U b b' hU hUpos hb hb'
  set dn : Fin N → ℕ := fun i => (d i).toNat
  have hlaur : ∀ x, laur d x = ∏ i, x i ^ dn i := fun x => Finset.prod_congr rfl fun i _ => by
    rw [← zpow_natCast, Int.toNat_of_nonneg (hd0 i)]
  have hw : Ana.AnaL (fun x => (b x : ℂ) + Complex.I * b' x) :=
    hb.anaG.anaL.ofReal.add ((Ana.AnaL.const Complex.I).mul hb'.anaG.anaL.ofReal)
  obtain ⟨ρ, hρ, F, h1, h2, h3, h4⟩ := goodW_unit dn hU.anaG hUpos hw
  refine ⟨ρ, hρ, F, h1, h2, h3, fun φ hm hB hs => ?_⟩
  rw [← h4 φ ⟨hm, hB, hs⟩]
  simp only [hlaur]


/-- **Lemma growth (1)** over the parameters `k`, for presentations with a continuous germ. -/
def ExpHypCK (k : Set ℝ) (q : ℕ) : Prop :=
  ∀ (K : (Fin (q + 1) → ℝ) → ℂ) (P : ℝ → ℂ), ParamRepK k q K P →
    (∃ ρ > 0, ContinuousOn P (Ioo 0 ρ)) → NilGerm P

/-- **Reduction of Lemma growth (1)** (continuous germs) to the analytic core. -/
theorem expHypCK_of_coreGR {k : Set ℝ} {q : ℕ} (hC : CoreGR (q + 1)) : ExpHypCK k q := by
  intro K P hK ⟨ρ0, hρ0, hPc⟩
  obtain ⟨L, ε, hε, hint⟩ := SAFinite.massBound_of_paramRepK hK
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  set ε' : ℝ := 1 / ((n : ℝ) + 1) with hε'def
  have hε'0 : 0 < ε' := Nat.one_div_pos_of_nat
  have hε'1 : ε' ≤ 1 := by
    rw [hε'def, div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hcond : ∀ t : ℝ, (0 < t ∧ t * ((n : ℝ) + 1) < 1) ↔ t ∈ Ioo 0 ε' := fun t => by
    rw [hε'def, mem_Ioo, lt_div_iff₀ (by positivity)]
  obtain ⟨δ, hδ0, hδ⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1 hK.ev
  have hKm : Measurable K := SemialgMoments.R.ThmZ.sa_measurable_complex hK.sa.to_univ
  let f : (Fin (q + 1) → ℝ) → ℂ := fun y =>
    if 0 < y 0 ∧ y 0 * ((n : ℝ) + 1) < 1 then ((y 0 : ℝ) : ℂ) else 0
  let g : (Fin (q + 1) → ℝ) → ℂ := fun y =>
    if 0 < y 0 ∧ y 0 * ((n : ℝ) + 1) < 1 then ((y 0 ^ L : ℝ) : ℂ) * K y else 0
  have hnsa : Geo.SA Set.univ (fun _ : Fin (q + 1) → ℝ => (n : ℝ)) := Geo.SA.natCast n
  have hKsa := hK.sa.to_univ
  have hfs : Geo.SA Set.univ f := by simp only [f]; sadef
  have hgs : Geo.SA Set.univ g := by simp only [g]; sadef
  have hfm := SemialgMoments.R.ThmZ.sa_measurable_complex hfs
  have hgm := SemialgMoments.R.ThmZ.sa_measurable_complex hgs
  have hmom : ∀ m : ℕ, Integrable (fun x => f x ^ m * g x) := by
    intro m
    refine hint.mono' ((hfm.pow_const m).mul hgm).aestronglyMeasurable
      (Eventually.of_forall fun y => ?_)
    simp only [f, g]
    split_ifs with h1 h2
    · have hy := (hcond _).1 h1
      have h0 : 0 ≤ y 0 := hy.1.le
      rw [norm_mul, norm_pow, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg h0, Real.norm_of_nonneg (pow_nonneg h0 L)]
      have : y 0 ^ m ≤ 1 := pow_le_one₀ h0 (hy.2.le.trans hε'1)
      nlinarith [norm_nonneg (K y), pow_nonneg h0 L, mul_nonneg (pow_nonneg h0 L) (norm_nonneg (K y))]
    · exact absurd ⟨((hcond _).1 h1).1, ((hcond _).1 h1).2.trans hn⟩ h2
    · simpa using mul_nonneg (pow_nonneg (by assumption : 0 < y 0 ∧ y 0 < ε).1.le L)
        (norm_nonneg (K y))
    · simp
  obtain ⟨r, G, hG, hGm, hdec⟩ := SemialgMoments.R.LiftGateM.gateDecompM (q + 1) f g hfs hgs hmom
  have hc := fun k => hC (G k 0) (G k 2) (G k 3) (hG k 0) (hGm k) (hG k 2) (hG k 3)
  choose ρk hρk F hFN hFc hFi hFφ using hc
  set ρ : ℝ := Finset.univ.fold min (min ε' (min δ ρ0)) ρk with hρdef
  have hρ0' : 0 < ρ := (Finset.lt_fold_min _).2 ⟨lt_min hε'0 (lt_min hδ0 hρ0), fun k _ => hρk k⟩
  have hρle := (Finset.le_fold_min (s := Finset.univ) (b := min ε' (min δ ρ0))
    (f := ρk) ρ).1 le_rfl
  have hρε : ρ ≤ ε' := hρle.1.trans (min_le_left _ _)
  have hρδ : ρ ≤ δ := hρle.1.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hρρ0 : ρ ≤ ρ0 := hρle.1.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hρk' : ∀ k, ρ ≤ ρk k := fun k => hρle.2 k (Finset.mem_univ k)
  set Ψ : ℝ → ℂ := fun t => ∑ k, F k t with hΨ
  set Φ : ℝ → ℂ := fun t => ((t ^ L : ℝ) : ℂ) * P t with hΦ
  -- the key identity for bounded test functions supported in `(0, ρ)`
  have key : ∀ φ : ℝ → ℝ, Measurable φ → (∃ B, ∀ t, |φ t| ≤ B) → (∀ t ∉ Ioo 0 ρ, φ t = 0) →
      Integrable (fun t : ℝ => ∫ x, (φ ((Fin.cons t x : Fin (q + 1) → ℝ) 0) : ℂ) *
        ((((Fin.cons t x : Fin (q + 1) → ℝ) 0) ^ L : ℝ) : ℂ) * K (Fin.cons t x)) ∧
      ∫ t in Ioo 0 ρ, (φ t : ℂ) * Φ t = ∫ t in Ioo 0 ρ, (φ t : ℂ) * Ψ t := by
    intro φ hφm ⟨B, hB⟩ hφ
    let X : ℂ → ℂ := fun s => ((φ s.re : ℝ) : ℂ)
    have hXm : Measurable X := Complex.measurable_ofReal.comp (hφm.comp Complex.measurable_re)
    have hXb : ∀ R : ℝ, ∃ C : ℝ, ∀ s, ‖s‖ ≤ R → ‖X s‖ ≤ C :=
      fun R => ⟨B, fun s _ => by simp only [X, Complex.norm_real, Real.norm_eq_abs]; exact hB _⟩
    obtain ⟨hXi, hXe⟩ := hdec X hXm hXb
    let H : (Fin (q + 1) → ℝ) → ℂ := fun y => (φ (y 0) : ℂ) * ((y 0 ^ L : ℝ) : ℂ) * K y
    have hH : (fun y => X (f y) * g y) = H := by
      funext y
      simp only [X, f, g, H]
      split_ifs with h1
      · simp [mul_assoc]
      · have : φ (y 0) = 0 := hφ _ fun hy => h1 ((hcond _).2 ⟨hy.1, hy.2.trans_le hρε⟩)
        simp [this]
    rw [hH] at hXi hXe
    obtain ⟨hfi, hfe⟩ := integral_cons_split hXi
    refine ⟨hfi, ?_⟩
    have hL : ∫ y, H y = ∫ t in Ioo 0 ρ, (φ t : ℂ) * Φ t := by
      rw [hfe, int_supp hφ Φ subset_rfl]
      refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      simp only [H, Fin.cons_zero]
      rw [integral_const_mul]
      by_cases ht : t ∈ Ioo 0 ρ
      · simp only [Φ]
        rw [(hδ ⟨ht.1, ht.2.trans_le hρδ⟩).2]
        simp only [fib]; ring
      · simp [hφ t ht]
    have hR : ∑ k, ∫ x in Thimble.cube (q + 1), X ((G k 0 x : ℂ) + Complex.I * G k 1 x) *
        ((G k 2 x : ℂ) + Complex.I * G k 3 x) = ∫ t in Ioo 0 ρ, (φ t : ℂ) * Ψ t := by
      have hφk : ∀ k, ∀ t ∉ Ioo 0 (ρk k), φ t = 0 := fun k t ht =>
        hφ t fun h => ht ⟨h.1, h.2.trans_le (hρk' k)⟩
      have hint' : ∀ k, IntegrableOn (fun t => (φ t : ℂ) * F k t) (Ioo 0 ρ) := fun k =>
        ((hFi k).mono_set (Ioo_subset_Ioo_right (hρk' k))).bdd_mul
          (Complex.measurable_ofReal.comp hφm).aestronglyMeasurable
          (Eventually.of_forall fun t => by
            simp only [Complex.norm_real, Real.norm_eq_abs]; exact hB t)
      simp only [Ψ, Finset.mul_sum]
      rw [integral_finsetSum _ fun k _ => hint' k]
      refine Finset.sum_congr rfl fun k _ => ?_
      have := hFφ k φ hφm ⟨B, hB⟩ (hφk k)
      simp only [X, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
        Complex.I_im, Complex.ofReal_im, zero_mul, one_mul, sub_zero, mul_zero, add_zero]
      rw [this, int_supp (hφk k) _ subset_rfl, int_supp hφ _ subset_rfl]
    rw [← hL, hXe, hR]
  have hΨc : ContinuousOn Ψ (Ioo 0 ρ) :=
    continuousOn_finsetSum _ fun k _ => (hFc k).mono (Ioo_subset_Ioo_right (hρk' k))
  have hΨi : IntegrableOn Ψ (Ioo 0 ρ) :=
    integrable_finsetSum _ fun k _ => (hFi k).mono_set (Ioo_subset_Ioo_right (hρk' k))
  have hΦc : ContinuousOn Φ (Ioo 0 ρ) :=
    ((Complex.continuous_ofReal.comp (continuous_pow L)).continuousOn).mul
      (hPc.mono (Ioo_subset_Ioo_right hρρ0))
  have hΦi : IntegrableOn Φ (Ioo 0 ρ) := by
    have h1 := (key ((Ioo 0 ρ).indicator (1 : ℝ → ℝ)) (measurable_one.indicator measurableSet_Ioo)
      ⟨1, fun t => by by_cases h : t ∈ Ioo 0 ρ <;> simp [h]⟩
      (fun t ht => by simp [ht])).1
    refine (h1.integrableOn (s := Ioo 0 ρ)).congr_fun (fun t ht => ?_) measurableSet_Ioo
    simp only [Fin.cons_zero, indicator_of_mem ht, Pi.one_apply, ofReal_one, one_mul]
    rw [integral_const_mul]
    simp only [Φ]
    rw [(hδ ⟨ht.1, ht.2.trans_le hρδ⟩).2]
    rfl
  have heq : EqOn Φ Ψ (Ioo 0 ρ) := by
    refine eqOn_of_test hΦi hΨi hΦc hΨc fun s hs hsub => ?_
    have h := (key (s.indicator 1) (measurable_one.indicator hs)
      ⟨1, fun t => by by_cases h : t ∈ s <;> simp [h]⟩
      (fun t ht => by simp [show t ∉ s from fun h => ht (hsub h)])).2
    have hc : ∀ Θ : ℝ → ℂ, ∫ t in Ioo 0 ρ, ((s.indicator (1 : ℝ → ℝ) t : ℝ) : ℂ) * Θ t =
        ∫ t in s, Θ t := fun Θ => by
      have : (fun t => ((s.indicator (1 : ℝ → ℝ) t : ℝ) : ℂ) * Θ t) = s.indicator Θ := by
        funext t; by_cases ht : t ∈ s <;> simp [ht]
      rw [this, setIntegral_indicator hs, inter_eq_right.2 hsub]
    rwa [hc, hc] at h
  have hN : NilGerm Ψ := NilGerm.sum _ fun k _ => hFN k
  refine (hN.mul_pow_inv L).congr ?_
  filter_upwards [Ioo_mem_nhdsGT hρ0'] with t ht
  rw [← heq ht]
  simp only [Φ]
  rw [← mul_assoc, ← ofReal_inv, ← ofReal_mul,
    inv_mul_cancel₀ (pow_pos ht.1 L).ne', ofReal_one, one_mul]


/-- **Lemma growth (1) for real parameters** (continuous germs). -/
theorem expHypCK_holds (k : Set ℝ) (q : ℕ) : ExpHypCK k q :=
  expHypCK_of_coreGR (coreGR_of_coreMR (coreMR_holds (q + 1)))

end SemialgMoments.ExpReduceR

end
