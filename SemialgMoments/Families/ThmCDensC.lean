module

public import SemialgMoments.New.Stieltjes
public import SemialgMoments.Families.RaysN2

/-!
# The density of Lemma `stieltjes` is continuous

`densHypC_all n`: the density of `DensHyp` can be taken continuous on `(0, ε)`. The proof is that
of `densHyp_of_raysHyp`, keeping track of the continuity of the jump `(H⁻ - H⁺)/(2πi)`.
-/

open MeasureTheory Set Filter Topology Real Asymptotics Complex

@[expose] public section
noncomputable section

namespace SemialgMoments.ArithVar

/-- `DensHyp` with a density continuous on `(0, ε)`. -/
def DensHypC (n : ℕ) : Prop :=
  ∀ (P : SemialgPair), (∀ i, P.N i ≤ n) →
    ∀ {α : Type} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ] (f₀ : α → ℝ) (C : ℂ),
      Measurable f₀ → (∀ᵐ x ∂μ, 0 < f₀ x) → (∃ B, ∀ x, |f₀ x| ≤ B) →
      (∀ m, P.moment m = C * ∫ x, (f₀ x : ℂ) ^ m ∂μ) →
      ∃ ε : ℝ, 0 < ε ∧ ∃ Pd : ℝ → ℂ, ContinuousOn Pd (Ioo 0 ε) ∧
        (n = 0 → ∀ r ∈ Ioo (0 : ℝ) ε, Pd r = 0) ∧
        (∀ q, n = q + 1 → InI q Pd) ∧ IntegrableOn Pd (Ioo (0 : ℝ) ε) ∧
        ∀ φ : ℝ → ℝ, Measurable φ → (∃ B, ∀ x, |φ x| ≤ B) →
          C * ∫ x, (((Ioo (0 : ℝ) ε).indicator φ (f₀ x) : ℝ) : ℂ) ∂μ =
            ∫ r in Ioo (0 : ℝ) ε, (φ r : ℂ) * Pd r

/-- **Lemma `stieltjes`**, keeping the continuity of the density (a copy of
`densHyp_of_raysHyp`). -/
theorem densHypC_of_raysHyp {n : ℕ} (hR : RaysHyp n) : DensHypC n := by
  intro P hN α _ μ _ f₀ C hf₀ hpos hbd hmom
  obtain ⟨ε, hε, U, Hp, Hm, hU, hεU, hHp, hHm, hp, hm, hn0, hq⟩ :=
    hR P hN μ f₀ C hf₀ hpos hbd hmom
  set J := jumpDens Hp Hm with hJdef
  have hJc : ContinuousOn J (Ioo 0 ε) := continuousOn_jumpDens hεU hHp hHm
  set ν : Measure ℝ := μ.map f₀ with hν
  have hI : ∀ c d, 0 < c → c < d → d < ε → C * ((ν (Ioo c d)).toReal : ℂ) = ∫ x in Ioo c d, J x :=
    fun c d hc hcd hd => by
      rw [hν, Measure.map_apply hf₀ measurableSet_Ioo]
      exact stieltjes_Ioo hf₀ C hU hεU hHp hHm hp hm hc hcd hd
  have hJint : ∀ c d, 0 < c → d < ε → IntegrableOn J (Ioo c d) := fun c d hc hd =>
    ((hJc.mono fun x hx => ⟨hc.trans_le hx.1, hx.2.trans_lt hd⟩).integrableOn_Icc).mono_set
      Ioo_subset_Icc_self
  refine ⟨ε, hε, J, hJc, fun h0 x hx => ?_, fun q hnq => hq q hnq, ?_⟩
  · simp only [hJdef, jumpDens, hn0 h0 x hx, sub_self, zero_div]
  by_cases hC : C = 0
  · -- no mass: `J = 0` on `(0, ε)`
    have hJ0 := eq_zero_of_integral_Ioo hJc fun c d hc hcd hd => by
      rw [← hI c d hc hcd hd, hC, zero_mul]
    refine ⟨integrableOn_zero.congr_fun (fun x hx => (hJ0 x hx).symm) measurableSet_Ioo,
      fun φ _ _ => ?_⟩
    rw [hC, zero_mul, setIntegral_congr_fun measurableSet_Ioo (g := fun _ => (0 : ℂ))
      fun x hx => by simp only; rw [hJ0 x hx, mul_zero]]
    simp
  -- `J/C` is real and nonnegative
  have hq' : ∀ c d, 0 < c → c < d → d < ε →
      ∫ x in Ioo c d, J x / C = ((ν (Ioo c d)).toReal : ℂ) := fun c d hc hcd hd => by
    rw [integral_div, ← hI c d hc hcd hd]; field_simp
  have hre_int : ∀ c d, 0 < c → c < d → d < ε →
      ∫ x in Ioo c d, (J x / C).re = (ν (Ioo c d)).toReal := fun c d hc hcd hd => by
    have := integral_re (𝕜 := ℂ) ((hJint c d hc hd).div_const C)
    simp only [RCLike.re_to_complex] at this
    rw [this, hq' c d hc hcd hd, Complex.ofReal_re]
  have him : ∀ x ∈ Ioo 0 ε, (J x / C).im = 0 := by
    have hcont : ContinuousOn (fun x => (((J x / C).im : ℝ) : ℂ)) (Ioo 0 ε) :=
      Complex.continuous_ofReal.comp_continuousOn
        (Complex.continuous_im.comp_continuousOn (hJc.div_const C))
    have := eq_zero_of_integral_Ioo hcont fun c d hc hcd hd => by
      have h2 := integral_im (𝕜 := ℂ) ((hJint c d hc hd).div_const C)
      simp only [RCLike.im_to_complex] at h2
      rw [integral_complex_ofReal, h2, hq' c d hc hcd hd, Complex.ofReal_im, Complex.ofReal_zero]
    intro x hx
    exact_mod_cast this x hx
  have hre : ∀ x ∈ Ioo 0 ε, 0 ≤ (J x / C).re := by
    intro x hx
    by_contra hneg
    push Not at hneg
    have hcont : ContinuousAt (fun y => (J y / C).re) x :=
      Complex.continuous_re.continuousAt.comp
        ((hJc.continuousAt (isOpen_Ioo.mem_nhds hx)).div_const C)
    have hev : ∀ᶠ y in 𝓝 x, (J y / C).re < 0 ∧ y ∈ Ioo 0 ε :=
      (hcont.eventually (gt_mem_nhds hneg)).and (isOpen_Ioo.mem_nhds hx)
    obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff.1 hev
    have hball' : ∀ y ∈ Icc x (x + η / 2), (J y / C).re < 0 ∧ y ∈ Ioo 0 ε := fun y hy =>
      hball (by rw [Real.dist_eq, abs_of_nonneg (by linarith [hy.1])]; linarith [hy.2])
    have hd := (hball' (x + η / 2) ⟨by linarith, le_rfl⟩).2
    have hcont' : ContinuousOn (fun y => -(J y / C).re) (uIcc x (x + η / 2)) := by
      rw [uIcc_of_le (by linarith)]
      exact (Complex.continuous_re.comp_continuousOn
        ((hJc.mono fun y hy => (hball' y hy).2).div_const C)).neg
    have hpos := intervalIntegral.intervalIntegral_pos_of_pos_on hcont'.intervalIntegrable
      (fun y hy => by linarith [(hball' y ⟨hy.1.le, hy.2.le⟩).1]) (by linarith : x < x + η / 2)
    rw [intervalIntegral.integral_of_le (by linarith), integral_Ioc_eq_integral_Ioo, integral_neg,
      hre_int x _ hx.1 (by linarith) hd.2] at hpos
    linarith [ENNReal.toReal_nonneg (a := ν (Ioo x (x + η / 2)))]
  -- the real density
  classical
  set r : ℝ → ℝ := (Ioo 0 ε).indicator fun x => (J x / C).re with hr
  have hr0 : ∀ x, 0 ≤ r x := fun x => by
    by_cases hx : x ∈ Ioo 0 ε
    · rw [hr, indicator_of_mem hx]; exact hre x hx
    · rw [hr, indicator_of_notMem hx]
  have hrm : Measurable r := by
    have h1 : ContinuousOn (fun x => (J x / C).re) (Ioo 0 ε) :=
      Complex.continuous_re.comp_continuousOn (hJc.div_const C)
    have := h1.measurable_piecewise (g := fun _ => (0 : ℝ)) continuousOn_const measurableSet_Ioo
    convert this using 1
    funext x; by_cases hx : x ∈ Ioo 0 ε <;> simp [hr, hx, Set.piecewise]
  have hrJ : ∀ x ∈ Ioo 0 ε, J x = C * (r x : ℂ) := fun x hx => by
    have h1 : J x / C = ((J x / C).re : ℂ) := Complex.ext (by simp) (by simp [him x hx])
    rw [hr, indicator_of_mem hx, ← h1]; field_simp
  have hrcd : ∀ c d, 0 < c → c < d → d < ε → ∫ x in Ioo c d, r x = (ν (Ioo c d)).toReal :=
    fun c d hc hcd hd => by
      rw [← hre_int c d hc hcd hd]
      refine setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
      rw [hr, indicator_of_mem (show x ∈ Ioo 0 ε from ⟨hc.trans hx.1, hx.2.trans hd⟩)]
  set dens : ℝ → ENNReal := fun x => ENNReal.ofReal (r x) with hdens
  set m₂ : Measure ℝ := volume.withDensity dens with hm₂
  have hm₂cd : ∀ c d, 0 < c → c < d → d < ε → m₂ (Ioo c d) = ν (Ioo c d) := fun c d hc hcd hd => by
    have hri : IntegrableOn r (Ioo c d) := by
      refine IntegrableOn.congr_fun (show IntegrableOn (fun x => (J x / C).re) (Ioo c d) volume from
        ((hJint c d hc hd).div_const C).re) (fun x hx => ?_) measurableSet_Ioo
      rw [hr, indicator_of_mem (show x ∈ Ioo 0 ε from ⟨hc.trans hx.1, hx.2.trans hd⟩)]
    rw [hm₂, withDensity_apply _ measurableSet_Ioo, hdens,
      ← ofReal_integral_eq_lintegral_ofReal hri (Eventually.of_forall hr0),
      hrcd c d hc hcd hd, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have hL : ∀ c d, 0 ≤ c → c < d → d ≤ ε → ν (Ioo c d) = m₂ (Ioo c d) := by
    intro c d hc hcd hd
    set s : ℕ → Set ℝ := fun k => Ioo (c + (d - c) / (k + 3)) (d - (d - c) / (k + 3)) with hs
    have hδ : ∀ k : ℕ, 0 < (d - c) / ((k : ℝ) + 3) := fun k => div_pos (by linarith) (by positivity)
    have hδ2 : ∀ k : ℕ, 2 * ((d - c) / ((k : ℝ) + 3)) < d - c := fun k => by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith [k.cast_nonneg (α := ℝ)]
    have hmono : Monotone s := fun k l hkl => by
      have : (d - c) / ((l : ℝ) + 3) ≤ (d - c) / ((k : ℝ) + 3) :=
        div_le_div_of_nonneg_left (by linarith) (by positivity) (by exact_mod_cast (by omega : k + 3 ≤ l + 3))
      exact Ioo_subset_Ioo (by linarith) (by linarith)
    have hUn : (⋃ k, s k) = Ioo c d := by
      ext x
      simp only [mem_iUnion, hs, mem_Ioo]
      constructor
      · rintro ⟨k, h1, h2⟩; exact ⟨by linarith [hδ k], by linarith [hδ k]⟩
      · rintro ⟨h1, h2⟩
        obtain ⟨k, hk⟩ := exists_nat_gt ((d - c) / min (x - c) (d - x))
        have hmin : 0 < min (x - c) (d - x) := lt_min (by linarith) (by linarith)
        have hk' : (d - c) / ((k : ℝ) + 3) < min (x - c) (d - x) := by
          rw [div_lt_iff₀ (by positivity)]
          rw [div_lt_iff₀ hmin] at hk
          nlinarith [min_le_left (x - c) (d - x)]
        exact ⟨k, by linarith [min_le_left (x - c) (d - x)], by linarith [min_le_right (x - c) (d - x)]⟩
    have heqk : ∀ k, ν (s k) = m₂ (s k) := fun k =>
      (hm₂cd _ _ (by linarith [hδ k]) (by linarith [hδ2 k]) (by linarith [hδ k])).symm
    have h1 := tendsto_measure_iUnion_atTop (μ := ν) hmono
    have h2 := tendsto_measure_iUnion_atTop (μ := m₂) hmono
    rw [hUn] at h1 h2
    exact tendsto_nhds_unique h1 (h2.congr fun k => (heqk k).symm)
  have hdens_ind : dens = (Ioo 0 ε).indicator dens := by
    funext x; by_cases hx : x ∈ Ioo 0 ε
    · rw [indicator_of_mem hx]
    · rw [indicator_of_notMem hx, hdens]; simp [hr, hx]
  have hconc : ∀ S, MeasurableSet S → m₂ S = m₂ (S ∩ Ioo 0 ε) := fun S hS => by
    rw [hm₂, withDensity_apply _ hS, withDensity_apply _ (hS.inter measurableSet_Ioo), hdens_ind,
      lintegral_indicator measurableSet_Ioo, lintegral_indicator measurableSet_Ioo,
      Measure.restrict_restrict measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo]
    congr 2
    ext x; simp only [mem_inter_iff]; tauto
  have heq : ν.restrict (Ioo 0 ε) = m₂ := by
    refine ext_of_generate_finite _ (BorelSpace.measurable_eq.trans borel_eq_generateFrom_Ioo_rat)
      isPiSystem_Ioo_rat ?_ ?_
    · intro S hS
      simp only [mem_iUnion, mem_singleton_iff] at hS
      obtain ⟨a, b, -, rfl⟩ := hS
      rw [Measure.restrict_apply measurableSet_Ioo, hconc _ measurableSet_Ioo, Ioo_inter_Ioo]
      by_cases hlt : (a : ℝ) ⊔ 0 < (b : ℝ) ⊓ ε
      · exact hL _ _ (le_max_right _ _) hlt (min_le_right _ _)
      · rw [Ioo_eq_empty hlt, measure_empty, measure_empty]
    · rw [Measure.restrict_apply_univ, hconc _ MeasurableSet.univ, univ_inter]
      exact hL 0 ε le_rfl hε le_rfl
  -- integrability
  have hrint : IntegrableOn r (Ioo 0 ε) := by
    refine ⟨hrm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal
      (Eventually.of_forall hr0)).2 ?_⟩
    have : m₂ (Ioo 0 ε) < ⊤ := by rw [← hL 0 ε le_rfl hε le_rfl]; exact measure_lt_top _ _
    rwa [hm₂, withDensity_apply _ measurableSet_Ioo] at this
  refine ⟨IntegrableOn.congr_fun (show IntegrableOn (fun x => C * ((r x : ℝ) : ℂ)) (Ioo 0 ε) volume from
      hrint.ofReal.const_mul C) (fun x hx => (hrJ x hx).symm) measurableSet_Ioo,
    fun φ hφ _ => ?_⟩
  have hcore : ∫ z, (Ioo 0 ε).indicator φ (f₀ z) ∂μ = ∫ x in Ioo 0 ε, φ x * r x := by
    calc ∫ z, (Ioo 0 ε).indicator φ (f₀ z) ∂μ = ∫ x, (Ioo 0 ε).indicator φ x ∂ν :=
          (integral_map hf₀.aemeasurable (hφ.indicator measurableSet_Ioo).aestronglyMeasurable).symm
      _ = ∫ x in Ioo 0 ε, φ x ∂ν := integral_indicator measurableSet_Ioo
      _ = ∫ x, φ x ∂m₂ := by rw [heq]
      _ = ∫ x, (dens x).toReal • φ x :=
          integral_withDensity_eq_integral_toReal_smul hrm.ennreal_ofReal
            (Eventually.of_forall fun x => ENNReal.ofReal_lt_top) φ
      _ = ∫ x in Ioo 0 ε, φ x * r x := by
          rw [← integral_indicator measurableSet_Ioo]
          congr 1; funext x
          by_cases hx : x ∈ Ioo 0 ε
          · rw [indicator_of_mem hx, hdens, ENNReal.toReal_ofReal (hr0 x), smul_eq_mul, mul_comm]
          · rw [indicator_of_notMem hx, hdens]; simp [hr, hx]
  rw [integral_complex_ofReal, hcore,
    setIntegral_congr_fun measurableSet_Ioo (g := fun x => C * ((φ x * r x : ℝ) : ℂ))
      fun x hx => by simp only; rw [hrJ x hx]; push_cast; ring,
    integral_const_mul, integral_complex_ofReal]

theorem densHypC_all (n : ℕ) : DensHypC n := densHypC_of_raysHyp (VarN.raysHyp_all n)

end SemialgMoments.ArithVar
