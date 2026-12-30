module

public import SemialgMoments.Families.NilGerm
public import SemialgMoments.Families.LiftGateM
public import SemialgMoments.New.ArithVarCor

/-!
# Lemma growth (1): reduction to the analytic core

`CoreG N`: the push-forward of `b dy` on `[0,1]^N` under `u`, for OAI gates `u, b`, has near
`0+` a continuous integrable density which is a Nilsson germ.

`expHypC_of_coreG`: `CoreG (q+1)` gives Lemma growth (1) in dimension `q` for presentations
whose germ is continuous near `0+` (`ExpHypC q`). The reduction uses the mass bound
(`massHyp`), Fubini, and the gate decomposition of the pair `(r, r^L K)`.

`thmB_of_coreG`: Theorem B (expansion and coefficients), from `CoreG (q+1)` only.
-/

@[expose] public section
noncomputable section

open Complex Filter Topology Set MeasureTheory
open OAI.NumberTheory.Transcendence Geo Rect Problem26

namespace SemialgMoments.ArithVar

/-- **The analytic core of Lemma growth (1)** (Lion–Rolin / Cluckers–Miller for gate pieces): the
push-forward of `(b + i b') dy` on the unit cube under the monomial-times-unit gate `u` has, near `0+`, a continuous
integrable density which is a Nilsson germ. -/
def CoreG (N : ℕ) : Prop :=
  ∀ (u b b' : BoxSpace N → ℝ), Gate u → LiftGateM.MonoGate u → Gate b → Gate b' →
    ∃ ρ > 0, ∃ F : ℝ → ℂ, NilGerm F ∧ ContinuousOn F (Ioo 0 ρ) ∧ IntegrableOn F (Ioo 0 ρ) ∧
      ∀ φ : ℝ → ℝ, Measurable φ → (∃ B, ∀ r, |φ r| ≤ B) → (∀ r ∉ Ioo 0 ρ, φ r = 0) →
        ∫ x in Thimble.cube N, ((φ (u x) : ℝ) : ℂ) * ((b x : ℂ) + Complex.I * b' x) =
          ∫ r in Ioo 0 ρ, (φ r : ℂ) * F r

/-- **The monomial core**: `CoreG` for `u = y^d U`, `d ≥ 0`, `d ≠ 0`, `U > 0` a gate. -/
def CoreM (N : ℕ) : Prop :=
  ∀ (d : Fin N → ℤ), 0 ≤ d → d ≠ 0 → ∀ (U b b' : BoxSpace N → ℝ), Gate U →
    (∀ x ∈ tile, 0 < U x) → Gate b → Gate b' →
    ∃ ρ > 0, ∃ F : ℝ → ℂ, NilGerm F ∧ ContinuousOn F (Ioo 0 ρ) ∧ IntegrableOn F (Ioo 0 ρ) ∧
      ∀ φ : ℝ → ℝ, Measurable φ → (∃ B, ∀ r, |φ r| ≤ B) → (∀ r ∉ Ioo 0 ρ, φ r = 0) →
        ∫ x in box, ((φ (laur d x * U x) : ℝ) : ℂ) * ((b x : ℂ) + Complex.I * b' x) =
          ∫ r in Ioo 0 ρ, (φ r : ℂ) * F r

/-- The conclusion of `CoreG` when `u` stays out of `(0, ρ)`. -/
theorem coreG_triv {N : ℕ} {u : BoxSpace N → ℝ} (b b' : BoxSpace N → ℝ) {ρ : ℝ} (hρ : 0 < ρ)
    (hu : ∀ x ∈ box, u x ∉ Ioo 0 ρ) :
    ∃ ρ > 0, ∃ F : ℝ → ℂ, NilGerm F ∧ ContinuousOn F (Ioo 0 ρ) ∧ IntegrableOn F (Ioo 0 ρ) ∧
      ∀ φ : ℝ → ℝ, Measurable φ → (∃ B, ∀ r, |φ r| ≤ B) → (∀ r ∉ Ioo 0 ρ, φ r = 0) →
        ∫ x in Thimble.cube N, ((φ (u x) : ℝ) : ℂ) * ((b x : ℂ) + Complex.I * b' x) =
          ∫ r in Ioo 0 ρ, (φ r : ℂ) * F r := by
  refine ⟨ρ, hρ, fun _ => 0, nilGerm_zero, continuousOn_const, integrableOn_zero,
    fun φ _ _ hφ => ?_⟩
  rw [← setIntegral_congr_set box_ae_eq_cube, setIntegral_congr_fun open_box.measurableSet
    (g := fun _ => 0) fun x hx => by simp [hφ _ (hu x hx)]]
  simp

theorem coreG_of_coreM {N : ℕ} (hM : CoreM N) : CoreG N := by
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

/-- **Lemma growth (1)** for presentations with a continuous germ. -/
def ExpHypC (q : ℕ) : Prop :=
  ∀ (K : (Fin (q + 1) → ℝ) → ℂ) (P : ℝ → ℂ), ParamRep q K P →
    (∃ ρ > 0, ContinuousOn P (Ioo 0 ρ)) → NilGerm P

theorem NilGerm.const_mul {P : ℝ → ℂ} (hP : NilGerm P) (c : ℂ) : NilGerm fun r => c * P r := by
  obtain ⟨e, k₀, J, g, h⟩ := hP
  exact ⟨e, k₀, J, _, h.const_mul c (Eventually.of_forall fun r => rfl)⟩

/-- Fubini in the first coordinate. -/
theorem integral_cons_split {q : ℕ} {F : (Fin (q + 1) → ℝ) → ℂ} (hF : Integrable F) :
    Integrable (fun r : ℝ => ∫ x, F (Fin.cons r x)) ∧
      ∫ y, F y = ∫ r : ℝ, ∫ x, F (Fin.cons r x) := by
  set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (q + 1) => ℝ) 0 with he
  have hmp : MeasurePreserving e volume ((volume : Measure ℝ).prod (volume : Measure (Fin q → ℝ))) :=
    volume_preserving_piFinSuccAbove (fun _ : Fin (q + 1) => ℝ) 0
  have hs : ∀ p : ℝ × (Fin q → ℝ), e.symm p = Fin.cons p.1 p.2 := fun p => by
    rw [he, MeasurableEquiv.piFinSuccAbove_symm_apply]
    exact Fin.insertNth_zero' _ _
  have hint : Integrable (fun p : ℝ × (Fin q → ℝ) => F (Fin.cons p.1 p.2))
      ((volume : Measure ℝ).prod volume) := by
    have := (hmp.symm e).integrable_comp_emb e.symm.measurableEmbedding |>.2 hF
    simpa [Function.comp_def, hs] using this
  refine ⟨hint.integral_prod_left, ?_⟩
  rw [← integral_prod _ hint]
  have := (hmp.symm e).integral_comp' (g := F)
  simpa [hs] using this.symm

/-- Equality of continuous functions from equality of all bounded test integrals. -/
theorem eqOn_of_test {ρ : ℝ} {Φ Ψ : ℝ → ℂ} (hΦ : IntegrableOn Φ (Ioo 0 ρ))
    (hΨ : IntegrableOn Ψ (Ioo 0 ρ)) (hΦc : ContinuousOn Φ (Ioo 0 ρ))
    (hΨc : ContinuousOn Ψ (Ioo 0 ρ))
    (h : ∀ s : Set ℝ, MeasurableSet s → s ⊆ Ioo 0 ρ → ∫ r in s, Φ r = ∫ r in s, Ψ r) :
    EqOn Φ Ψ (Ioo 0 ρ) := by
  refine Measure.eqOn_open_of_ae_eq (μ := volume) ?_ isOpen_Ioo hΦc hΨc
  refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
    (fun s hs _ => by
        rw [IntegrableOn, Measure.restrict_restrict hs]; exact hΦ.mono_set inter_subset_right)
    (fun s hs _ => by
        rw [IntegrableOn, Measure.restrict_restrict hs]; exact hΨ.mono_set inter_subset_right)
    fun s hs _ => ?_
  rw [Measure.restrict_restrict hs]
  exact h _ (hs.inter measurableSet_Ioo) inter_subset_right

/-- Integrals of `φ F` with `φ` supported in `(0, ρ)` do not see the domain beyond `(0, ρ)`. -/
theorem int_supp {ρ : ℝ} {φ : ℝ → ℝ} (hφ : ∀ r ∉ Ioo 0 ρ, φ r = 0) (F : ℝ → ℂ) {S : Set ℝ}
    (hS : Ioo 0 ρ ⊆ S) : ∫ r in S, (φ r : ℂ) * F r = ∫ r, (φ r : ℂ) * F r :=
  setIntegral_eq_integral_of_forall_compl_eq_zero fun r hr => by
    rw [hφ r fun h => hr (hS h), ofReal_zero, zero_mul]

/-- **Reduction of Lemma growth (1)** (continuous germs) to the analytic core. -/
theorem expHypC_of_coreG {q : ℕ} (hC : CoreG (q + 1)) : ExpHypC q := by
  intro K P hK ⟨ρ0, hρ0, hPc⟩
  obtain ⟨L, ε, hε, hint⟩ := massHyp q K P hK
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  set ε' : ℝ := 1 / ((n : ℝ) + 1) with hε'def
  have hε'0 : 0 < ε' := Nat.one_div_pos_of_nat
  have hε'1 : ε' ≤ 1 := by
    rw [hε'def, div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hcond : ∀ t : ℝ, (0 < t ∧ t * ((n : ℝ) + 1) < 1) ↔ t ∈ Ioo 0 ε' := fun t => by
    rw [hε'def, mem_Ioo, lt_div_iff₀ (by positivity)]
  obtain ⟨δ, hδ0, hδ⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1 hK.ev
  have hKm : Measurable K := Problem26.ThmZ.sa_measurable_complex hK.sa
  let f : (Fin (q + 1) → ℝ) → ℂ := fun y =>
    if 0 < y 0 ∧ y 0 * ((n : ℝ) + 1) < 1 then ((y 0 : ℝ) : ℂ) else 0
  let g : (Fin (q + 1) → ℝ) → ℂ := fun y =>
    if 0 < y 0 ∧ y 0 * ((n : ℝ) + 1) < 1 then ((y 0 ^ L : ℝ) : ℂ) * K y else 0
  have hnsa : Geo.SA ∅ (fun _ : Fin (q + 1) → ℝ => (n : ℝ)) := Geo.SA.natCast n
  have hKsa := hK.sa
  have hfs : Geo.SA ∅ f := by simp only [f]; sadef
  have hgs : Geo.SA ∅ g := by simp only [g]; sadef
  have hfm := Problem26.ThmZ.sa_measurable_complex hfs
  have hgm := Problem26.ThmZ.sa_measurable_complex hgs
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
  obtain ⟨r, G, hG, hGm, hdec⟩ := LiftGateM.gateDecompM (q + 1) f g hfs hgs hmom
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

/-- A variation is continuous on some interval `(0, η)`. -/
theorem InV.continuousOn {n : ℕ} {Δ : ℝ → ℂ} (hΔ : InV n Δ) :
    ∃ η > 0, ContinuousOn Δ (Ioo 0 η) := by
  obtain ⟨M, -, G, ρ, t₀, t₁, γ, γ', F, F', Φ, Φ', -, -, ht₁, -, -, -, -, -, -, -, -, -, -, han,
    -, -, hev⟩ := hΔ
  obtain ⟨η, hη0, hη⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1 hev
  refine ⟨min η t₁, lt_min hη0 ht₁, fun x hx => ?_⟩
  have hx1 : x ∈ Ioo 0 η := ⟨hx.1, hx.2.trans_le (min_le_left _ _)⟩
  have ha := han x hx.1 (hx.2.trans_le (min_le_right _ _)).le
  have hc : ContinuousAt (fun t : ℝ => Φ (t : ℂ) - Φ' (t : ℂ)) x :=
    (ha.1.continuousAt.comp continuous_ofReal.continuousAt).sub
      (ha.2.continuousAt.comp continuous_ofReal.continuousAt)
  refine (hc.congr ?_).continuousWithinAt
  filter_upwards [Ioo_mem_nhds hx1.1 hx1.2] with t ht
  exact (hη ht).symm

/-- **Theorem B, first part**, from the analytic core `CoreG (q+1)` alone. -/
theorem thmB_of_coreG {q : ℕ} (hC : CoreG (q + 1)) {Δ : ℝ → ℂ} (hΔ : InV (q + 1) Δ) :
    ∃ (e : ℕ) (k₀ : ℤ) (J : ℕ) (g : ℕ → ℂ → ℂ), ConvExp Δ e k₀ J g ∧
      ∀ (k : ℤ) (j : ℕ), j ≤ J → FiltVar.piSA (q + 1) j (convCoeff g k₀ k j) := by
  obtain ⟨P, ⟨K, hK⟩, hP⟩ := LiftProof.varInclusion_all (q + 1) Δ hΔ
  obtain ⟨η, hη0, hηc⟩ := hΔ.continuousOn
  obtain ⟨η', hη'0, hη'⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1 hP
  have hPc : ContinuousOn P (Ioo 0 (min η η')) := by
    have h2 : (2 * Real.pi * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
    refine ((hηc.mono (Ioo_subset_Ioo_right (min_le_left _ _))).div_const
      (2 * Real.pi * I)).congr fun t ht => ?_
    have := hη' ⟨ht.1, ht.2.trans_le (min_le_right _ _)⟩
    simp only [Set.mem_ofPred_eq] at this
    show P t = Δ t / (2 * Real.pi * I)
    rw [this, mul_div_cancel_left₀ _ h2]
  obtain ⟨e, k₀, J, g, hg⟩ :=
    expHypC_of_coreG hC K P hK ⟨min η η', lt_min hη0 hη'0, hPc⟩
  have hc := hg.const_mul (2 * Real.pi * I) hP
  refine ⟨e, k₀, J, _, hc, fun k j hj => ?_⟩
  by_cases hk : k₀ ≤ k
  · exact thmB_coeff_uncond hΔ hc.plExp' k hk j hj
  · left
    simp [convCoeff, hk]

theorem thmB_coeffIn_of_coreG {q : ℕ} (hC : CoreG (q + 1)) {Δ : ℝ → ℂ}
    (hΔ : InV (q + 1) Δ) : CoeffIn (piSub (q + 1)) Δ := by
  obtain ⟨e, k₀, J, g, hg, hc⟩ := thmB_of_coreG hC hΔ
  exact ⟨e, k₀, J, g, hg, fun k j hj => mem_piSub_iff.2 (hc k j hj)⟩

/-- **Theorem B, operators in `ℚ̄(t)[∂_t]`**, from `CoreG (q+1)` alone. -/
theorem thmB_diffOp_of_coreG {q : ℕ} (hC : CoreG (q + 1))
    {Δ : ℝ → ℂ} (hΔ : InV (q + 1) Δ) (m : ℕ) (p r : Fin (m + 1) → Polynomial ℂ)
    (hp : ∀ i k, (p i).coeff k ∈ KZ.Qbar) (hr : ∀ i k, (r i).coeff k ∈ KZ.Qbar)
    (hr0 : ∀ i, r i ≠ 0) :
    ∃ (e : ℕ) (k₀ : ℤ) (J : ℕ) (g : ℕ → ℂ → ℂ),
      ConvExp (fun t : ℝ => ∑ i : Fin (m + 1),
        (p i).eval (t : ℂ) / (r i).eval (t : ℂ) * iteratedDeriv i Δ t) e k₀ J g ∧
      ∀ (k : ℤ) (j : ℕ), j ≤ J → FiltVar.piSA (q + 1) j (convCoeff g k₀ k j) := by
  obtain ⟨e, k₀, J, g, hg, hc⟩ :=
    (thmB_coeffIn_of_coreG hC hΔ).diffOp (piSub_antitone (q + 1)) m p r hp hr hr0
  exact ⟨e, k₀, J, g, hg, fun k j hj => mem_piSub_iff.1 (hc k j hj)⟩

/-- **Theorem B, first part**, from the monomial core `CoreM (q+1)` alone. -/
theorem thmB_of_coreM {q : ℕ} (hM : CoreM (q + 1)) {Δ : ℝ → ℂ} (hΔ : InV (q + 1) Δ) :
    ∃ (e : ℕ) (k₀ : ℤ) (J : ℕ) (g : ℕ → ℂ → ℂ), ConvExp Δ e k₀ J g ∧
      ∀ (k : ℤ) (j : ℕ), j ≤ J → FiltVar.piSA (q + 1) j (convCoeff g k₀ k j) :=
  thmB_of_coreG (coreG_of_coreM hM) hΔ

theorem thmB_diffOp_of_coreM {q : ℕ} (hM : CoreM (q + 1))
    {Δ : ℝ → ℂ} (hΔ : InV (q + 1) Δ) (m : ℕ) (p r : Fin (m + 1) → Polynomial ℂ)
    (hp : ∀ i k, (p i).coeff k ∈ KZ.Qbar) (hr : ∀ i k, (r i).coeff k ∈ KZ.Qbar)
    (hr0 : ∀ i, r i ≠ 0) :
    ∃ (e : ℕ) (k₀ : ℤ) (J : ℕ) (g : ℕ → ℂ → ℂ),
      ConvExp (fun t : ℝ => ∑ i : Fin (m + 1),
        (p i).eval (t : ℂ) / (r i).eval (t : ℂ) * iteratedDeriv i Δ t) e k₀ J g ∧
      ∀ (k : ℤ) (j : ℕ), j ≤ J → FiltVar.piSA (q + 1) j (convCoeff g k₀ k j) :=
  thmB_diffOp_of_coreG (coreG_of_coreM hM) hΔ m p r hp hr hr0

end SemialgMoments.ArithVar
