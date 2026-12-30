module

public import SemialgMoments.New.ArithVarNLine

@[expose] public section
noncomputable section

open Filter Topology Metric Set MeasureTheory Problem26

/-!
# `LerayHyp` for the line datum

`lerayHyp_line : LerayHyp lineDatum`, with exceptional set `E = ∅`.

For the line datum (`Y = ℂ`, `U = z`, `b = 1`, `D = {0, 1}`) a chain `Z` of smooth `1`-cubes
`c` has period `per Z s = Σ_c n_c ∫_0^1 γ_c'/(s - γ_c)` with `γ_c(t) = c(t)`.  If
`Z = ∂e + d` with `d` in `D`, then `∂Z = 0` (`∂∂ = 0`, and the cubes of `d` are constant since
`[0,1]` is connected and `D` is discrete), so for `s` off `Z`,
`exp (per Z s) = Π_c ((γ_c(0) - s)/(γ_c(1) - s))^{n_c} = 1` (telescoping through the
multiplicative evaluation of the `0`-boundary).  Hence `per Z / 2πi` is integer valued and
continuous near `s`, so locally constant `= n`, and `per Z = 2πi · fibPer` for the constant fibre
family `Ψ(s) = s` with coefficient `n` (whose fibre period is `n`).
-/

namespace SemialgMoments.ArithVar.VarN

namespace LineLeray

theorem line_perDens (c : Cub 1 1) (s : ℂ) (x) : lineDatum.perDens c s x =
    fderiv ℝ (fun x' => c x' 0) x (Pi.single 0 1) / (s - c x 0) := by
  show MvPolynomial.eval (c x) (1 : MvPolynomial (Fin 1) ℂ) /
    (s - MvPolynomial.eval (c x) (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℂ)) *
    (Matrix.of fun i j : Fin 1 => fderiv ℝ (fun x' => c x' i) x (Pi.single j 1)).det = _
  rw [map_one, MvPolynomial.eval_X, Matrix.det_unique]
  simp only [Matrix.of_apply, Fin.default_eq_zero]
  ring

theorem line_F (s : ℂ) (y : Fin 1 → ℂ) : y ∈ lineDatum.F s ↔ y 0 = s := by
  show ((∀ i : Fin 0, _) ∧ MvPolynomial.eval y (1 : MvPolynomial (Fin 1) ℂ) ≠ 0) ∧
    MvPolynomial.eval y (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℂ) = s ↔ _
  simp
theorem line_D (y : Fin 1 → ℂ) : y ∈ lineDatum.D ↔ y 0 = 0 ∨ y 0 = 1 := by
  show ((∀ i : Fin 0, _) ∧ MvPolynomial.eval y (1 : MvPolynomial (Fin 1) ℂ) ≠ 0) ∧
    (∃ i : Fin 1, y i = 0 ∨ y i = 1) ↔ _
  simp [Fin.exists_fin_one]
theorem line_Y (y : Fin 1 → ℂ) : y ∈ lineDatum.Y := by
  show (∀ i : Fin 0, _) ∧ MvPolynomial.eval y (1 : MvPolynomial (Fin 1) ℂ) ≠ 0
  simp
/-- Clamp to `[0,1]`. -/
def clamp01 (t : ℝ) : ℝ := max 0 (min 1 t)

theorem continuous_clamp01 : Continuous clamp01 := by unfold clamp01; fun_prop
theorem clamp01_mem (t : ℝ) : clamp01 t ∈ Icc (0:ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
theorem clamp01_of_mem {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : clamp01 t = t := by
  unfold clamp01; rw [min_eq_right ht.2, max_eq_right ht.1]

theorem exp_integral_log_deriv (γ : ℝ → ℂ) (hγ : ContDiff ℝ 1 γ) (s : ℂ)
    (hs : ∀ t ∈ Icc (0:ℝ) 1, γ t ≠ s) :
    Complex.exp (∫ t in (0:ℝ)..1, deriv γ t / (s - γ t)) = (γ 0 - s) / (γ 1 - s) := by
  set f : ℝ → ℂ := fun t => deriv γ (clamp01 t) / (s - γ (clamp01 t)) with hf_def
  have hfc : Continuous f := by
    refine Continuous.div ((hγ.continuous_deriv le_rfl).comp continuous_clamp01)
      (continuous_const.sub (hγ.continuous.comp continuous_clamp01)) fun t => ?_
    exact sub_ne_zero.2 (hs _ (clamp01_mem t)).symm
  have heq : ∫ t in (0:ℝ)..1, deriv γ t / (s - γ t) = ∫ t in (0:ℝ)..1, f t := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le zero_le_one] at ht
    simp only [hf_def, clamp01_of_mem ht]
  rw [heq]
  set φ : ℝ → ℂ := fun x => (γ x - s) * Complex.exp (∫ t in (0:ℝ)..x, f t) with hφ
  have hder : ∀ x, HasDerivAt φ (deriv γ x * Complex.exp (∫ t in (0:ℝ)..x, f t) +
      (γ x - s) * (Complex.exp (∫ t in (0:ℝ)..x, f t) * f x)) x := by
    intro x
    have h1 : HasDerivAt γ (deriv γ x) x :=
      ((hγ.differentiable one_ne_zero) x).hasDerivAt
    have h2 := (hfc.integral_hasStrictDerivAt 0 x).hasDerivAt.cexp
    exact (h1.sub_const s).mul h2
  have hconst := constant_of_has_deriv_right_zero (f := φ) (a := 0) (b := 1)
    (fun x _ => (hder x).continuousAt.continuousWithinAt) (fun x hx => by
      have hx' : x ∈ Icc (0:ℝ) 1 := Ico_subset_Icc_self hx
      convert (hder x).hasDerivWithinAt using 1
      have hne : s - γ x ≠ 0 := sub_ne_zero.2 (hs x hx').symm
      simp only [hf_def, clamp01_of_mem hx']
      field_simp
      ring) 1 (right_mem_Icc.2 zero_le_one)
  simp only [hφ, intervalIntegral.integral_same, Complex.exp_zero, mul_one] at hconst
  have hne : γ 1 - s ≠ 0 := sub_ne_zero.2 (hs 1 (right_mem_Icc.2 zero_le_one))
  rw [eq_div_iff hne, ← hconst, mul_comm]
theorem bdry_single {q N : ℕ} (c : Cub (q + 1) N) (n : ℤ) :
    bdry (Finsupp.single c n) = n • bdryCube c := by
  simp [bdry]

theorem face_face_00 {N : ℕ} (c : Cub 2 N) (ε δ : ℝ) :
    face 0 δ (face 0 ε c) = fun _ => c ![ε, δ] := by
  funext y
  simp only [face]
  congr 1
  funext i
  fin_cases i <;> simp

theorem face_face_01 {N : ℕ} (c : Cub 2 N) (ε δ : ℝ) :
    face 0 δ (face 1 ε c) = fun _ => c ![δ, ε] := by
  funext y
  simp only [face]
  congr 1
  funext i
  fin_cases i
  · exact Fin.insertNth_apply_succAbove (α := fun _ => ℝ) (1 : Fin 2) ε (Fin.cons δ y) 0
  · simp

theorem bdry_bdryCube_two {N : ℕ} (c : Cub 2 N) : bdry (bdryCube c) = (0 : Chain 0 N) := by
  have h1 : ∀ c' : Cub 1 N, bdry (Finsupp.single c' (1:ℤ)) = bdryCube c' := fun c' => by
    rw [bdry_single (q := 0), one_smul]
  simp only [bdryCube, Fin.sum_univ_succ, Fin.sum_univ_zero, map_add, map_zsmul, map_sub, h1]
  simp only [Fin.succ_zero_eq_one, map_zero, add_zero]
  simp only [face_face_00, face_face_01, Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul,
    neg_smul, Fin.isValue]
  abel

theorem bdry_bdry_two {N : ℕ} (e : Chain 2 N) : bdry (bdry e) = (0 : Chain 0 N) := by
  have : (bdry : Chain (0 + 1) N →+ Chain 0 N).comp (bdry : Chain (1 + 1) N →+ Chain 1 N) = 0 := by
    refine Finsupp.addHom_ext fun c n => ?_
    simp [bdry_single, bdry_bdryCube_two]
  exact DFunLike.congr_fun this e

theorem face_one {N : ℕ} (c : Cub 1 N) (ε : ℝ) : face 0 ε c = fun _ => c (fun _ => ε) := by
  funext y
  simp only [face]
  congr 1
  funext i
  fin_cases i
  simp

theorem bdryCube_eq_zero_of_const (c : Cub 1 1) (hc : Continuous c)
    (hD : ∀ x ∈ cube 1, c x 0 = 0 ∨ c x 0 = 1) : bdryCube c = 0 := by
  have hval : c (fun _ => 0) 0 = c (fun _ => 1) 0 := by
    by_contra hne
    have hmem : ∀ t ∈ Icc (0:ℝ) 1, (fun _ : Fin 1 => t) ∈ cube 1 := fun t ht =>
      ⟨fun _ => ht.1, fun _ => ht.2⟩
    set r : ℝ → ℝ := fun t => (c (fun _ => t) 0).re with hr
    have hrc : ContinuousOn r (uIcc 0 1) :=
      (Complex.continuous_re.comp ((continuous_apply 0).comp
        (hc.comp (continuous_pi fun _ => continuous_id)))).continuousOn
    have h0 := hD _ (hmem 0 (left_mem_Icc.2 zero_le_one))
    have h1 := hD _ (hmem 1 (right_mem_Icc.2 zero_le_one))
    have hhalf : (1/2 : ℝ) ∈ uIcc (r 0) (r 1) := by
      simp only [hr]
      rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
      · exact absurd (h0.trans h1.symm) hne
      · rw [h0, h1]; simp [uIcc]; norm_num
      · rw [h0, h1]; simp [uIcc]; norm_num
      · exact absurd (h0.trans h1.symm) hne
    obtain ⟨t, ht, hrt⟩ := intermediate_value_uIcc hrc hhalf
    rw [uIcc_of_le zero_le_one] at ht
    rcases hD _ (hmem t ht) with h | h <;> simp [hr, h] at hrt
  have hv : c (fun _ => 0) = c (fun _ => 1) := by
    funext i; fin_cases i; exact hval
  simp [bdryCube, face_one, hv]
/-- Integral over the unit 1-cube as an interval integral. -/
theorem integral_cube_one (f : (Fin 1 → ℝ) → ℂ) :
    ∫ x in cube 1, f x = ∫ t in (0:ℝ)..1, f fun _ => t := by
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
  convert!
    (((volume_preserving_funUnique (Fin 1) ℝ).symm _).setIntegral_preimage_emb
        (MeasurableEquiv.measurableEmbedding _) f _).symm
  exact ((OrderIso.funUnique (Fin 1) ℝ).symm.preimage_Icc 0 1).symm

theorem hasDerivAt_curve (c : Cub 1 1) (hc : ContDiff ℝ (⊤ : ℕ∞) c) (t : ℝ) :
    HasDerivAt (fun t : ℝ => c (fun _ => t) 0)
      (fderiv ℝ (fun x' => c x' 0) (fun _ => t) (Pi.single 0 1)) t := by
  have hg : Differentiable ℝ (fun x' : Fin 1 → ℝ => c x' 0) :=
    ((contDiff_apply ℝ ℂ (0 : Fin 1)).comp hc).differentiable (by simp)
  have hι : HasDerivAt (fun t : ℝ => (fun _ : Fin 1 => t)) (Pi.single 0 1) t := by
    refine hasDerivAt_pi.2 fun i => ?_
    fin_cases i
    simpa using hasDerivAt_id' t
  exact (hg _).hasFDerivAt.comp_hasDerivAt t hι

theorem integral_perDens_line (c : Cub 1 1) (hc : ContDiff ℝ (⊤ : ℕ∞) c) (s : ℂ) :
    ∫ x in cube 1, lineDatum.perDens c s x =
      ∫ t in (0:ℝ)..1, deriv (fun t : ℝ => c (fun _ => t) 0) t / (s - c (fun _ => t) 0) := by
  refine (integral_cube_one (fun x => lineDatum.perDens c s x)).trans ?_
  refine intervalIntegral.integral_congr fun t _ => ?_
  rw [(hasDerivAt_curve c hc t).deriv]
  exact line_perDens c s _

theorem exp_integral_perDens_line (c : Cub 1 1) (hc : ContDiff ℝ (⊤ : ℕ∞) c) (s : ℂ)
    (hs : ∀ x ∈ cube 1, c x 0 ≠ s) :
    Complex.exp (∫ x in cube 1, lineDatum.perDens c s x) =
      (c (fun _ => 0) 0 - s) / (c (fun _ => 1) 0 - s) := by
  rw [integral_perDens_line c hc s]
  refine exp_integral_log_deriv (fun t : ℝ => c (fun _ => t) 0) ?_ s fun t ht => ?_
  · exact ((contDiff_apply ℝ ℂ (0 : Fin 1)).comp hc).comp
      (contDiff_pi.2 fun _ => contDiff_id) |>.of_le (by simp)
  · exact hs _ ⟨fun _ => ht.1, fun _ => ht.2⟩

/-- `w - s` as a unit (or `1` if it vanishes). -/
def uDiff (s w : ℂ) : ℂˣ := if h : w - s = 0 then 1 else Units.mk0 _ h

theorem coe_uDiff {s w : ℂ} (h : w ≠ s) : (uDiff s w : ℂ) = w - s := by
  simp [uDiff, sub_eq_zero, h]

/-- The multiplicative evaluation of a `0`-chain at `s`: `∏ (v - s)^{n_v}`. -/
def evH (s : ℂ) : Chain 0 1 →+ Additive ℂˣ :=
  Finsupp.liftAddHom fun v => zmultiplesHom _ (Additive.ofMul (uDiff s (v 0 0)))

theorem evH_bdryCube (s : ℂ) (c : Cub 1 1) :
    evH s (bdryCube c) =
      Additive.ofMul (uDiff s (c (fun _ => 0) 0) / uDiff s (c (fun _ => 1) 0)) := by
  simp only [bdryCube, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, map_sub,
    face_one, Fin.val_zero, pow_zero, one_smul, evH, Finsupp.liftAddHom_apply_single,
    zmultiplesHom_apply, ofMul_div]

theorem exp_per_line (Z : Chain 1 1) (s : ℂ)
    (hZ : ∀ c ∈ Z.support, ContDiff ℝ (⊤ : ℕ∞) c ∧ ∀ x ∈ cube 1, c x 0 ≠ s)
    (hb : bdry Z = 0) : Complex.exp (lineDatum.per Z s) = 1 := by
  set r : Cub 1 1 → ℂˣ := fun c => uDiff s (c (fun _ => 0) 0) / uDiff s (c (fun _ => 1) 0)
    with hr
  have key : (evH s).comp bdry Z = Z.sum fun c n => n • Additive.ofMul (r c) := by
    conv_lhs => rw [← Finsupp.sum_single Z]
    rw [map_finsuppSum]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [AddMonoidHom.comp_apply, bdry_single, map_zsmul, evH_bdryCube, hr]
  rw [AddMonoidHom.comp_apply, hb, map_zero] at key
  have hexp : ∀ c ∈ Z.support, Complex.exp (∫ x in cube 1, lineDatum.perDens c s x) = r c := by
    intro c hc
    obtain ⟨hcs, hav⟩ := hZ c hc
    rw [exp_integral_perDens_line c hcs s hav, hr, Units.val_div_eq_div_val,
      coe_uDiff (hav (fun _ => 0) ⟨fun _ => le_rfl, fun _ => zero_le_one⟩),
      coe_uDiff (hav (fun _ => 1) ⟨fun _ => zero_le_one, fun _ => le_rfl⟩)]
  have h1 := congrArg (fun a : Additive ℂˣ => ((Additive.toMul a : ℂˣ) : ℂ)) key
  simp only [toMul_zero, Units.val_one, Finsupp.sum, toMul_sum, toMul_zsmul, toMul_ofMul,
    Units.coe_prod, Units.val_zpow_eq_zpow_val] at h1
  show Complex.exp (∑ c ∈ Z.support, ((Z c : ℤ) : ℂ) * ∫ x in cube 1, lineDatum.perDens c s x) = 1
  rw [Complex.exp_sum, h1]
  refine Finset.prod_congr rfl fun c hc => ?_
  rw [Complex.exp_int_mul, hexp c hc]

/-- Clamp a point of `ℝ¹` to the unit cube. -/
def clampV (x : Fin 1 → ℝ) : Fin 1 → ℝ := fun i => clamp01 (x i)

theorem continuous_clampV : Continuous clampV :=
  continuous_pi fun i => continuous_clamp01.comp (continuous_apply i)
theorem clampV_mem (x : Fin 1 → ℝ) : clampV x ∈ cube 1 :=
  ⟨fun i => (clamp01_mem (x i)).1, fun i => (clamp01_mem (x i)).2⟩
theorem clampV_of_mem {x : Fin 1 → ℝ} (hx : x ∈ cube 1) : clampV x = x := by
  funext i; exact clamp01_of_mem ⟨hx.1 i, hx.2 i⟩

theorem continuousOn_integral_perDens_line (c : Cub 1 1) (hc : ContDiff ℝ (⊤ : ℕ∞) c)
    (K : Set ℂ) (hK : IsCompact K) (hav : ∀ s' ∈ K, ∀ x ∈ cube 1, c x 0 ≠ s') :
    ContinuousOn (fun s' => ∫ x in cube 1, lineDatum.perDens c s' x) K := by
  have := isCompact_iff_compactSpace.mp hK
  rw [continuousOn_iff_continuous_domRestrict]
  have hg : ContDiff ℝ (⊤ : ℕ∞) (fun x' : Fin 1 → ℝ => c x' 0) :=
    (contDiff_apply ℝ ℂ (0 : Fin 1)).comp hc
  set F : K → (Fin 1 → ℝ) → ℂ := fun p x =>
    fderiv ℝ (fun x' => c x' 0) (clampV x) (Pi.single 0 1) / ((p : ℂ) - c (clampV x) 0) with hF
  have hFc : Continuous (Function.uncurry F) := by
    refine Continuous.div ?_ ?_ fun px => ?_
    · exact ((hg.continuous_fderiv (by simp)).comp
        (continuous_clampV.comp continuous_snd)).clm_apply continuous_const
    · exact (continuous_subtype_val.comp continuous_fst).sub
        ((continuous_apply 0).comp (hc.continuous.comp (continuous_clampV.comp continuous_snd)))
    · exact sub_ne_zero.2 (hav _ px.1.2 _ (clampV_mem px.2)).symm
  have hcont := continuous_parametric_integral_of_continuous (μ := volume) hFc
    (isCompact_Icc : IsCompact (cube 1))
  convert hcont using 1
  funext p
  refine setIntegral_congr_fun measurableSet_Icc fun x hx => ?_
  simp only [hF, clampV_of_mem hx]
  exact line_perDens c p x

theorem not_lt_of_intValued {K : Set ℂ} (hK : IsPreconnected K) {g : ℂ → ℝ}
    (hg : ContinuousOn g K) (hint : ∀ z ∈ K, ∃ n : ℤ, g z = n) {a b : ℂ} (ha : a ∈ K)
    (hb : b ∈ K) : ¬ g a < g b := by
  intro hlt
  obtain ⟨na, hna⟩ := hint a ha
  obtain ⟨nb, hnb⟩ := hint b hb
  rw [hna, hnb, Int.cast_lt] at hlt
  have hle : ((na : ℝ) + 1) ≤ nb := by exact_mod_cast hlt
  obtain ⟨z, hz, hgz⟩ := hK.intermediate_value ha hb hg
    (show (na : ℝ) + 1/2 ∈ Icc (g a) (g b) by rw [hna, hnb]; constructor <;> linarith)
  obtain ⟨k, hk⟩ := hint z hz
  rw [hk] at hgz
  rcases le_or_gt k na with h | h
  · have : (k : ℝ) ≤ na := by exact_mod_cast h
    linarith
  · have : (na : ℝ) + 1 ≤ k := by exact_mod_cast h
    linarith

theorem eq_of_intValued {K : Set ℂ} (hK : IsPreconnected K) {g : ℂ → ℝ}
    (hg : ContinuousOn g K) (hint : ∀ z ∈ K, ∃ n : ℤ, g z = n) {a b : ℂ} (ha : a ∈ K)
    (hb : b ∈ K) : g a = g b :=
  le_antisymm (not_lt.1 (not_lt_of_intValued hK hg hint hb ha))
    (not_lt.1 (not_lt_of_intValued hK hg hint ha hb))

theorem per_line_eventually_const (Z : Chain 1 1) (s : ℂ)
    (hsm : ∀ c ∈ Z.support, ContDiff ℝ (⊤ : ℕ∞) c)
    (hav : ∀ᶠ s' in 𝓝 s, ∀ c ∈ Z.support, ∀ x ∈ cube 1, c x 0 ≠ s') (hb : bdry Z = 0) :
    ∃ n : ℤ, lineDatum.per Z =ᶠ[𝓝 s] fun _ => n * (2 * Real.pi * Complex.I) := by
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 hav
  set K := closedBall s (r / 2) with hKdef
  have hKsub : K ⊆ ball s r := closedBall_subset_ball (by linarith)
  have hKav : ∀ s' ∈ K, ∀ c ∈ Z.support, ∀ x ∈ cube 1, c x 0 ≠ s' :=
    fun s' hs' => hball s' (hKsub hs')
  have hsK : s ∈ K := mem_closedBall_self (by linarith)
  have hKn : K ∈ 𝓝 s := closedBall_mem_nhds s (by linarith)
  have hper : ∀ s', lineDatum.per Z s' =
      ∑ c ∈ Z.support, ((Z c : ℤ) : ℂ) * ∫ x in cube 1, lineDatum.perDens c s' x :=
    fun s' => rfl
  have hcont : ContinuousOn (lineDatum.per Z) K := by
    have : lineDatum.per Z = fun s' =>
        ∑ c ∈ Z.support, ((Z c : ℤ) : ℂ) * ∫ x in cube 1, lineDatum.perDens c s' x :=
      funext hper
    rw [this]
    refine continuousOn_finsetSum _ fun c hc => continuousOn_const.mul ?_
    exact continuousOn_integral_perDens_line c (hsm c hc) K (isCompact_closedBall s _)
      fun s' hs' => hKav s' hs' c hc
  have h2pi : (2 * Real.pi * Complex.I) ≠ 0 := by simp [Real.pi_ne_zero]
  have hint0 : ∀ s' ∈ K, ∃ n : ℤ, lineDatum.per Z s' = n * (2 * Real.pi * Complex.I) :=
    fun s' hs' => Complex.exp_eq_one_iff.1
      (exp_per_line Z s' (fun c hc => ⟨hsm c hc, hKav s' hs' c hc⟩) hb)
  set g : ℂ → ℝ := fun s' => (lineDatum.per Z s' / (2 * Real.pi * Complex.I)).re with hg
  have hgc : ContinuousOn g K :=
    Complex.continuous_re.comp_continuousOn (hcont.div_const _)
  have hgint : ∀ s' ∈ K, ∃ n : ℤ, g s' = n ∧
      lineDatum.per Z s' = n * (2 * Real.pi * Complex.I) := by
    intro s' hs'
    obtain ⟨n, hn⟩ := hint0 s' hs'
    refine ⟨n, ?_, hn⟩
    simp only [hg, hn, mul_div_cancel_right₀ _ h2pi, Complex.intCast_re]
  obtain ⟨n0, hn0, -⟩ := hgint s hsK
  refine ⟨n0, Filter.mem_of_superset hKn fun s' hs' => ?_⟩
  obtain ⟨n, hn, hper'⟩ := hgint s' hs'
  have := eq_of_intValued (convex_closedBall s _).isPreconnected hgc
    (fun z hz => (hgint z hz).imp fun _ h => h.1) hs' hsK
  rw [hn, hn0, Int.cast_inj] at this
  show lineDatum.per Z s' = n0 * (2 * Real.pi * Complex.I)
  rw [hper', this]

theorem bdry_eq_zero_of_const (d : Chain 1 1)
    (hd : ∀ c ∈ d.support, Continuous c ∧ ∀ x ∈ cube 1, c x 0 = 0 ∨ c x 0 = 1) :
    bdry d = 0 := by
  conv_lhs => rw [← Finsupp.sum_single d]
  rw [map_finsuppSum]
  refine Finset.sum_eq_zero fun c hc => ?_
  beta_reduce
  rw [bdry_single, bdryCube_eq_zero_of_const c (hd c hc).1 (hd c hc).2, smul_zero]

/-- The constant family of fibre points `Ψ(s) = s`, with coefficient `n`. -/
def lineFib (s₀ : ℂ) (n : ℤ) : lineDatum.FibFam s₀ where
  m := 1
  coef := fun _ => n
  Ψ := fun _ s _ => fun _ => s
  smooth := fun _ => contDiff_pi.2 fun _ => contDiff_fst
  mem := Filter.Eventually.of_forall fun s _ _ _ => (line_F s _).2 rfl
  cycle := Filter.Eventually.of_forall fun _ => trivial

theorem fibPer_lineFib (s₀ : ℂ) (n : ℤ) (s : ℂ) : lineDatum.fibPer (lineFib s₀ n) s = n := by
  have hd : ∀ j x, lineDatum.fibDens ((lineFib s₀ n).Ψ j) s x = 1 := by
    intro j x
    show MvPolynomial.eval (fun _ => s) (1 : MvPolynomial (Fin 1) ℂ) *
      (Matrix.of fun i : Fin 1 => Fin.cases
        (fderiv ℝ (fun s' : ℂ => s') s 1)
        (fun j : Fin 0 => fderiv ℝ (fun x' : Fin 0 → ℝ => s) x (Pi.single j 1))).det = 1
    rw [map_one, one_mul, Matrix.det_unique]
    simp
  simp only [CubeDatum.fibPer, hd]
  show ∑ _j : Fin 1, (n : ℂ) * ∫ _x in cube 0, (1 : ℂ) = n
  simp [cube, measureReal_def, Real.volume_Icc_pi]

theorem leray_line_core (s : ℂ) (Z : Chain 1 1) (e : Chain 2 1) (d : Chain 1 1)
    (hZsm : ∀ c ∈ Z.support, ContDiff ℝ (⊤ : ℕ∞) c)
    (hd : ∀ c ∈ d.support, Continuous c ∧ ∀ x ∈ cube 1, c x 0 = 0 ∨ c x 0 = 1)
    (hav : ∀ᶠ s' in 𝓝 s, ∀ c ∈ Z.support, ∀ x ∈ cube 1, c x 0 ≠ s')
    (hZ : Z = bdry e + d) : lineDatum.Afib s (lineDatum.per Z) := by
  have hb : bdry Z = 0 := by
    rw [hZ, map_add, bdry_bdry_two, bdry_eq_zero_of_const d hd, add_zero]
  obtain ⟨n, hn⟩ := per_line_eventually_const Z s hZsm hav hb
  refine ⟨lineFib s n, hn.trans (Filter.Eventually.of_forall fun s' => ?_)⟩
  simp only [fibPer_lineFib]
  ring

end LineLeray

open LineLeray in
/-- **Leray for the line datum.** -/
theorem lerayHyp_line : LerayHyp lineDatum := by
  refine ⟨∅, finite_empty, fun s _ Z hZ hav ⟨e, d, _, hd, hZed⟩ => ?_⟩
  refine leray_line_core s Z e d (fun c hc => (hZ c hc).1) (fun c hc => ⟨(hd c hc).1.continuous,
    fun x hx => (line_D _).1 ((hd c hc).2 x hx)⟩) ?_ hZed
  refine hav.mono fun s' h c hc x hx => ?_
  have := h c hc x hx
  have hX : MvPolynomial.eval (c x) (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℂ) = c x 0 :=
    MvPolynomial.eval_X _
  exact fun h' => this (hX.trans h')

end SemialgMoments.ArithVar.VarN
