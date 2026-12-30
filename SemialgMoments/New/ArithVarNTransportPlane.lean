module

public import SemialgMoments.New.ArithVarNTransportMain
public import SemialgMoments.New.ArithVarNLineLocSys

/-!
# A surface datum (`q = 1`) satisfying both transport inputs

`planeDatum`: `p = 2`, `Y = ℂ²`, `U = z₁`, `b = 1`, `σ = id` on `[0,1]²`.  The fibres
`F_s = {z₁ = s}` are lines, `F_s ∩ D = {(s, 0), (s, 1)}` for `s ∉ {0, 1}`, and the residue form is
`dz₂` on `F_s`.  Here the fibre cycles are genuine `1`-chains (smooth families of paths with
arbitrary interior), and the relative-cycle condition is what makes the periods integers:

* `fibPer_eq`: `fibPer Φ (s) = Σ_j n_j (z₂(Ψ_j(s, 1)) - z₂(Ψ_j(s, 0)))` (fundamental theorem of
  calculus on the paths; the `s`-derivative column of the residue density is `(1, ·)` because
  `z₁ = s` on `F_s`);
* `plane_fibPer`: off `{0, 1}` this is a locally constant integer (the boundary of the chain lies
  in `{z₂ ∈ {0, 1}}`, evaluated by the additive functional `bdryVal`);
* `fibLocSysHyp_plane`, `rayFibHyp_plane` (both with `E = {0, 1}`);
* `transport_plane_of_fib`: hence, by the reduction `transport_of_fib`, the body of
  `TransportHyp 2` for any number of copies of `planeDatum` — a non-vacuous instance at `n = 2`.
-/

@[expose] public section
noncomputable section

open Filter Topology Set Metric MeasureTheory Problem26

namespace SemialgMoments.ArithVar.VarN

open CubeDatum LineLS

theorem qbar_coeff_one' {n : ℕ} (d : Fin n →₀ ℕ) : (1 : MvPolynomial (Fin n) ℂ).coeff d ∈ KZ.Qbar := by
  classical
  by_cases h : d = 0
  · subst h; simp
  · simp [MvPolynomial.coeff_one, Ne.symm h]

theorem qbar_coeff_X' {n : ℕ} (i : Fin n) (d : Fin n →₀ ℕ) :
    (MvPolynomial.X i : MvPolynomial (Fin n) ℂ).coeff d ∈ KZ.Qbar := by
  classical
  by_cases h : Finsupp.single i 1 = d
  · simp [MvPolynomial.coeff_X, h]
  · simp [MvPolynomial.coeff_X, h]

/-- The plane datum. -/
def planeDatum : CubeDatum where
  q := 1
  k := 0
  eqs := Fin.elim0
  h := (1 : MvPolynomial (Fin 2) ℂ)
  U := (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ)
  b := (1 : MvPolynomial (Fin 2) ℂ)
  etale := fun y _ _ => by simp
  σ := fun x i => (x i : ℂ)
  σ_smooth := contDiff_pi.2 fun i => Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ ℝ i)
  σ_mem := fun _ _ => ⟨fun i => Fin.elim0 i, by simp⟩
  σ_z := fun _ _ _ => rfl

theorem planeDatum_alg : CubeDatum.Alg (planeDatum) where
  qbar_eqs := fun i => Fin.elim0 i
  qbar_h := qbar_coeff_one'
  qbar_U := qbar_coeff_X' 0
  qbar_b := qbar_coeff_one'


theorem plane_mem_F {s : ℂ} {y : Fin 2 → ℂ} : y ∈ planeDatum.F s ↔ y 0 = s := by
  constructor
  · rintro ⟨-, h⟩
    exact (MvPolynomial.eval_X (f := y) 0).symm.trans h
  · intro h
    refine ⟨⟨fun i => Fin.elim0 i, ?_⟩, ?_⟩
    · change MvPolynomial.eval y (1 : MvPolynomial (Fin 2) ℂ) ≠ 0
      simp
    · exact (MvPolynomial.eval_X (f := y) 0).trans h

theorem plane_mem_DF {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) {y : Fin 2 → ℂ}
    (h : y ∈ planeDatum.D ∩ planeDatum.F s) : y 1 = 0 ∨ y 1 = 1 := by
  obtain ⟨⟨-, i, hi⟩, hF⟩ := h
  have h0 : y 0 = s := plane_mem_F.1 hF
  fin_cases i
  · exact absurd (h0.symm.trans (hi.elim (fun h => h) fun h => absurd (h0.symm.trans h) hs1))
      hs0
  · exact hi

theorem plane_mem_DF_of {s : ℂ} {y : Fin 2 → ℂ} (h0 : y 0 = s) (h1 : y 1 = 0 ∨ y 1 = 1) :
    y ∈ planeDatum.D ∩ planeDatum.F s :=
  ⟨⟨(plane_mem_F.2 h0).1, 1, h1⟩, plane_mem_F.2 h0⟩

/-! ## The residue density -/

theorem cube_one_nhds {x : Fin 1 → ℝ} (hx : 0 < x 0 ∧ x 0 < 1) : cube 1 ∈ 𝓝 x := by
  have hop : IsOpen {x' : Fin 1 → ℝ | 0 < x' 0 ∧ x' 0 < 1} :=
    (isOpen_lt continuous_const (continuous_apply 0)).inter
      (isOpen_lt (continuous_apply 0) continuous_const)
  refine mem_of_superset (hop.mem_nhds hx) fun x' hx' => ?_
  refine ⟨fun i => ?_, fun i => ?_⟩
  · rw [Fin.fin_one_eq_zero i]; exact hx'.1.le
  · rw [Fin.fin_one_eq_zero i]; exact hx'.2.le

/-- The path `t ↦ z₂(c(t))` of a `1`-cube. -/
def pth (c : Cub 1 2) (t : ℝ) : ℂ := c (fun _ => t) 1

theorem fderiv_eq_deriv_pth {c : Cub 1 2} (hc : ContDiff ℝ (⊤ : ℕ∞) c) (t : ℝ) :
    fderiv ℝ (fun x' => c x' 1) (fun _ => t) (Pi.single 0 1) = deriv (pth c) t := by
  have hι : HasDerivAt (fun t : ℝ => fun _ : Fin 1 => t) (fun _ => (1 : ℝ)) t :=
    hasDerivAt_pi.2 fun _ => hasDerivAt_id t
  have hl : DifferentiableAt ℝ (fun x' : Fin 1 → ℝ => c x' 1) (fun _ => t) :=
    ((contDiff_apply ℝ ℂ (1 : Fin 2)).comp hc).differentiable (by simp) _
  have := fderiv_comp_deriv t hl hι.differentiableAt
  rw [show pth c = (fun x' : Fin 1 → ℝ => c x' 1) ∘ (fun t : ℝ => fun _ : Fin 1 => t) from rfl,
    this, hι.deriv]
  congr 1
  funext i
  have : i = 0 := Fin.fin_one_eq_zero i
  subst this
  simp

theorem smooth_slice {Ψ : ℂ → Cub 1 2}
    (hΨ : ContDiff ℝ (⊤ : ℕ∞) fun w : ℂ × (Fin 1 → ℝ) => Ψ w.1 w.2) (s : ℂ) :
    ContDiff ℝ (⊤ : ℕ∞) (Ψ s) :=
  hΨ.comp (contDiff_const.prodMk contDiff_id)

/-- The residue density at interior points. -/
theorem fibDens_plane {Ψ : ℂ → Cub 1 2}
    (hΨ : ContDiff ℝ (⊤ : ℕ∞) fun w : ℂ × (Fin 1 → ℝ) => Ψ w.1 w.2) {s : ℂ}
    (hmem : ∀ᶠ s' in 𝓝 s, ∀ x ∈ cube 1, Ψ s' x ∈ planeDatum.F s') {t : ℝ}
    (ht : 0 < t ∧ t < 1) :
    planeDatum.fibDens Ψ s (fun _ => t) = deriv (pth (Ψ s)) t := by
  have hx : (fun _ : Fin 1 => t) ∈ cube 1 := const_mem_cube ⟨ht.1.le, ht.2.le⟩
  have h00 : fderiv ℝ (fun s' : ℂ => Ψ s' (fun _ => t) 0) s 1 = 1 := by
    have he : (fun s' : ℂ => Ψ s' (fun _ => t) 0) =ᶠ[𝓝 s] fun s' => s' := by
      filter_upwards [hmem] with s' hs'
      exact plane_mem_F.1 (hs' _ hx)
    rw [he.fderiv_eq, fderiv_fun_id]
    rfl
  have h01 : fderiv ℝ (fun x' : Fin 1 → ℝ => Ψ s x' 0) (fun _ => t) (Pi.single 0 1) = 0 := by
    have he : (fun x' : Fin 1 → ℝ => Ψ s x' 0) =ᶠ[𝓝 (fun _ => t)] fun _ => s := by
      filter_upwards [cube_one_nhds (x := fun _ => t) ht] with x' hx'
      exact plane_mem_F.1 (hmem.self_of_nhds x' hx')
    rw [he.fderiv_eq]
    simp
  change MvPolynomial.eval (Ψ s fun _ => t) (1 : MvPolynomial (Fin 2) ℂ) *
    (Matrix.of fun i : Fin 2 => Fin.cases
      (fderiv ℝ (fun s' : ℂ => Ψ s' (fun _ => t) (Fin.castAdd 0 i)) s 1)
      (fun j : Fin 1 => fderiv ℝ (fun x' => Ψ s x' (Fin.castAdd 0 i)) (fun _ => t)
        (Pi.single j 1))).det = _
  rw [Matrix.det_fin_two]
  simp only [Matrix.of_apply, Fin.cases_zero]
  have e0 : (Fin.castAdd 0 (0 : Fin 2) : Fin 2) = 0 := rfl
  have e1 : (Fin.castAdd 0 (1 : Fin 2) : Fin 2) = 1 := rfl
  rw [e0, e1, h00, show ((1 : Fin 2)) = Fin.succ 0 from rfl, Fin.cases_succ]
  simp only [Fin.cases_succ]
  rw [h01]
  have e : (Fin.succ 0 : Fin 2) = 1 := rfl
  rw [e, map_one, fderiv_eq_deriv_pth (smooth_slice hΨ s)]
  ring

/-- **The fibre period of one path is the difference of its end values of `z₂`.** -/
theorem integral_fibDens_plane {Ψ : ℂ → Cub 1 2}
    (hΨ : ContDiff ℝ (⊤ : ℕ∞) fun w : ℂ × (Fin 1 → ℝ) => Ψ w.1 w.2) {s : ℂ}
    (hmem : ∀ᶠ s' in 𝓝 s, ∀ x ∈ cube 1, Ψ s' x ∈ planeDatum.F s') :
    ∫ x in cube 1, planeDatum.fibDens Ψ s x = pth (Ψ s) 1 - pth (Ψ s) 0 := by
  have hp : ContDiff ℝ (⊤ : ℕ∞) (pth (Ψ s)) :=
    (contDiff_apply ℝ ℂ (1 : Fin 2)).comp ((smooth_slice hΨ s).comp (contDiff_pi.2 fun _ => contDiff_id))
  have hmp := MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ
  have := hmp.setIntegral_preimage_emb (MeasurableEquiv.funUnique (Fin 1) ℝ).measurableEmbedding
    (fun t : ℝ => planeDatum.fibDens Ψ s (fun _ => t)) (Icc 0 1)
  have hpre : (MeasurableEquiv.funUnique (Fin 1) ℝ) ⁻¹' Icc 0 1 = cube 1 := by
    ext x
    show _ ↔ x ∈ (Icc 0 1 : Set (Fin 1 → ℝ))
    simp only [mem_preimage, mem_Icc, Pi.le_def, Fin.forall_fin_one]
    rfl
  rw [hpre] at this
  have hI : ∫ x in cube 1, planeDatum.fibDens Ψ s x =
      ∫ t in Icc (0 : ℝ) 1, planeDatum.fibDens Ψ s (fun _ => t) := by
    rw [← this]
    refine setIntegral_congr_fun (measurableSet_Icc) fun x _ => ?_
    refine congrArg (planeDatum.fibDens Ψ s) ?_
    funext i; rw [Fin.fin_one_eq_zero i]; rfl
  rw [hI, integral_Icc_eq_integral_Ioo]
  rw [setIntegral_congr_fun measurableSet_Ioo (fun t ht => fibDens_plane hΨ hmem ht)]
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  exact intervalIntegral.integral_deriv_eq_sub (fun t _ => (hp.differentiable (by simp)) t)
    ((hp.continuous_deriv (by simp)).intervalIntegrable _ _)

/-- **The fibre period of a family of paths.** -/
theorem fibPer_plane {s₀ : ℂ} (Φ : planeDatum.FibFam s₀) :
    ∀ᶠ s in 𝓝 s₀, planeDatum.fibPer Φ s =
      ∑ j, (Φ.coef j : ℂ) * (pth (Φ.Ψ j s) 1 - pth (Φ.Ψ j s) 0) := by
  filter_upwards [Φ.mem.eventually_nhds] with s hs
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  exact integral_fibDens_plane (Φ.smooth j) (hs.mono fun s' h => h j)

/-! ## Integrality from the boundary condition -/

/-- The value of `z₂` on `0`-chains. -/
def bdryVal : Chain 0 2 →+ ℂ :=
  Finsupp.liftAddHom fun c => zmultiplesHom ℂ (c 0 1)

theorem bdryVal_single (c : Cub 0 2) (n : ℤ) : bdryVal (Finsupp.single c n) = n • c 0 1 := by
  simp [bdryVal]

theorem face_zero_apply (ε : ℝ) (c : Cub 1 2) : face 0 ε c 0 = c (fun _ => ε) := by
  simp only [face]
  congr 1
  funext i
  rw [Fin.fin_one_eq_zero i]
  rfl

theorem bdryVal_bdry_single (c : Cub 1 2) :
    bdryVal (bdry (Finsupp.single c 1)) = pth c 0 - pth c 1 := by
  rw [bdry_single, one_smul, bdryCube, Fin.sum_univ_one]
  simp only [Fin.val_zero, pow_zero, one_smul, map_sub, bdryVal_single, one_smul,
    face_zero_apply, pth]

theorem bdryVal_int {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) {Z : Chain 0 2}
    (hZ : SuppIn Z (planeDatum.D ∩ planeDatum.F s)) : ∃ K : ℤ, bdryVal Z = K := by
  classical
  have hv : ∀ c ∈ Z.support, c 0 1 = ((if c 0 1 = 1 then 1 else 0 : ℤ) : ℂ) := by
    intro c hc
    have hm := (hZ c hc).2 0 (by rw [cube_zero_eq_univ]; trivial)
    rcases plane_mem_DF hs0 hs1 hm with h | h <;> rw [h] <;> simp
  refine ⟨Z.sum fun c n => n * (if c 0 1 = 1 then 1 else 0 : ℤ), ?_⟩
  simp only [bdryVal, Finsupp.liftAddHom_apply, Finsupp.sum, zmultiplesHom_apply, Int.cast_sum,
    Int.cast_mul]
  refine Finset.sum_congr rfl fun c hc => ?_
  rw [zsmul_eq_mul]
  exact congrArg _ (hv c hc)

theorem bdryVal_sum {m : ℕ} (coef : Fin m → ℤ) (Ψ : Fin m → Cub 1 2) :
    bdryVal (bdry (q := 0) (N := 2) (∑ j, coef j • Finsupp.single (Ψ j) (1 : ℤ))) =
      -∑ j, (coef j : ℂ) * (pth (Ψ j) 1 - pth (Ψ j) 0) := by
  rw [map_sum, map_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_zsmul, map_zsmul, bdryVal_bdry_single, zsmul_eq_mul]
  ring

theorem bdryVal_fam {s₀ : ℂ} (Φ : planeDatum.FibFam s₀) (s : ℂ) :
    bdryVal (bdry (q := 0) (N := 2)
      (∑ j, (Φ.coef j • Finsupp.single (Φ.Ψ j s) (1 : ℤ) : Chain 1 2))) =
      -∑ j, (Φ.coef j : ℂ) * (pth (Φ.Ψ j s) 1 - pth (Φ.Ψ j s) 0) :=
  bdryVal_sum Φ.coef fun j => Φ.Ψ j s

/-- **Fibre periods of the plane datum are locally constant integers off `{0, 1}`.** -/
theorem plane_fibPer {s₀ : ℂ} (hs0 : s₀ ≠ 0) (hs1 : s₀ ≠ 1) (Φ : planeDatum.FibFam s₀) :
    ∃ K : ℤ, planeDatum.fibPer Φ =ᶠ[𝓝 s₀] fun _ => (K : ℂ) := by
  set f : ℂ → ℂ := fun s => ∑ j, (Φ.coef j : ℂ) * (pth (Φ.Ψ j s) 1 - pth (Φ.Ψ j s) 0) with hf
  have hfc : ContinuousAt f s₀ := by
    have hc : ∀ j (t : ℝ), Continuous fun s => pth (Φ.Ψ j s) t := fun j t =>
      (continuous_apply 1).comp ((Φ.smooth j).continuous.comp
        (continuous_id.prodMk continuous_const))
    exact (continuous_finsetSum _ fun j _ =>
      continuous_const.mul ((hc j 1).sub (hc j 0))).continuousAt
  have hint : ∀ᶠ s in 𝓝 s₀, ∃ K : ℤ, f s = K := by
    have h0 : ∀ᶠ s in 𝓝 s₀, s ≠ 0 := continuousAt_id.eventually_ne hs0
    have h1 : ∀ᶠ s in 𝓝 s₀, s ≠ 1 := continuousAt_id.eventually_ne hs1
    filter_upwards [Φ.cycle, h0, h1] with s hs hs0' hs1'
    have hs2 : SuppIn (bdry (q := 0) (N := 2)
        (∑ j, (Φ.coef j • Finsupp.single (Φ.Ψ j s) (1 : ℤ) : Chain 1 2))) _ := hs
    obtain ⟨K, hK⟩ := bdryVal_int hs0' hs1' hs2
    refine ⟨-K, ?_⟩
    rw [bdryVal_fam] at hK
    simp only [hf]
    push_cast
    rw [← hK, neg_neg]
  obtain ⟨K₀, hK₀⟩ := hint.self_of_nhds
  refine ⟨K₀, ?_⟩
  have hnear : ∀ᶠ s in 𝓝 s₀, ‖f s - f s₀‖ < 1 := by
    have := hfc.sub_const (f s₀) |>.norm
    simp only [sub_self, norm_zero] at this
    exact this.eventually (gt_mem_nhds one_pos)
  filter_upwards [fibPer_plane Φ, hint, hnear] with s h1 ⟨K, hK⟩ h3
  rw [h1]
  change f s = _
  rw [hK, hK₀] at h3
  rw [hK]
  have h4 : ‖((K - K₀ : ℤ) : ℂ)‖ < 1 := by push_cast; exact h3
  rw [Complex.norm_intCast] at h4
  have h5 : |K - K₀| < 1 := by exact_mod_cast h4
  have h6 := abs_lt.1 h5
  rw [show K = K₀ by omega]

/-! ## The two hypotheses for the plane datum -/

/-- The straight path from `(s, 0)` to `(s, 1)`. -/
def vpath : ℂ → Cub 1 2 := fun s x => ![s, ((x 0 : ℝ) : ℂ)]

theorem vpath_smooth : ContDiff ℝ (⊤ : ℕ∞) fun w : ℂ × (Fin 1 → ℝ) => vpath w.1 w.2 := by
  refine contDiff_pi.2 fun i => ?_
  fin_cases i
  · exact contDiff_fst
  · exact Complex.ofRealCLM.contDiff.comp ((contDiff_apply ℝ ℝ 0).comp contDiff_snd)

theorem face_vpath (s : ℂ) (ε : ℝ) : face 0 ε (vpath s) = fun _ => ![s, (ε : ℂ)] := by
  funext x
  rw [show x = 0 from Subsingleton.elim _ _, face_zero_apply]
  rfl

/-- `K` copies of the straight path: a fibre family with period `K`. -/
def vFam (s₀ : ℂ) (K : ℤ) : planeDatum.FibFam s₀ where
  m := 1
  coef := fun _ => K
  Ψ := fun _ => vpath
  smooth := fun _ => vpath_smooth
  mem := Eventually.of_forall fun s _ _ _ => plane_mem_F.2 rfl
  cycle := Eventually.of_forall fun s => by
    change SuppIn (bdry (q := 0) (N := 2)
      (∑ _j : Fin 1, (K • Finsupp.single (vpath s) (1 : ℤ) : Chain 1 2))) _
    rw [Fin.sum_univ_one, map_zsmul, bdry_single, one_smul, bdryCube, Fin.sum_univ_one]
    simp only [Fin.val_zero, pow_zero, one_smul]
    refine SuppIn.zsmul (SuppIn.sub ?_ ?_) K
    · refine suppIn_single 1 (by rw [face_vpath]; exact contDiff_const) fun x _ => ?_
      rw [face_vpath]
      exact plane_mem_DF_of rfl (Or.inl rfl)
    · refine suppIn_single 1 (by rw [face_vpath]; exact contDiff_const) fun x _ => ?_
      rw [face_vpath]
      exact plane_mem_DF_of rfl (Or.inr (by simp))

theorem plane_afib_const (s₀ : ℂ) (K : ℤ) :
    planeDatum.Afib s₀ fun _ => 2 * Real.pi * Complex.I * (K : ℂ) := by
  refine ⟨vFam s₀ K, ?_⟩
  filter_upwards [fibPer_plane (vFam s₀ K)] with s hs
  rw [hs]
  simp [vFam, pth, vpath]
  change (K : ℂ) = ((Finset.univ : Finset (Fin 1)).card : ℂ) * K
  simp

theorem plane_afib {s₀ : ℂ} (hs0 : s₀ ≠ 0) (hs1 : s₀ ≠ 1) {a : ℂ → ℂ}
    (ha : planeDatum.Afib s₀ a) :
    ∃ K : ℤ, a =ᶠ[𝓝 s₀] fun _ => 2 * Real.pi * Complex.I * (K : ℂ) := by
  obtain ⟨Φ, hΦ⟩ := ha
  obtain ⟨K, hK⟩ := plane_fibPer hs0 hs1 Φ
  refine ⟨K, ?_⟩
  filter_upwards [hΦ, hK] with s h1 h2
  rw [h1, h2]

/-- **`FibLocSysHyp` for the plane datum** (`E = {0, 1}`). -/
theorem fibLocSysHyp_plane : FibLocSysHyp planeDatum := by
  refine ⟨{0, 1}, (finite_singleton 1).insert 0,
    ⟨fun {s f g} ⟨Φ, hΦ⟩ hfg => ⟨Φ, hfg.symm.trans hΦ⟩, ?_⟩⟩
  intro s₀ hs₀
  simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] at hs₀
  have hr : 0 < min ‖s₀‖ ‖s₀ - 1‖ :=
    lt_min (norm_pos_iff.2 hs₀.1) (norm_pos_iff.2 (sub_ne_zero.2 hs₀.2))
  have hball : ∀ s ∈ ball s₀ (min ‖s₀‖ ‖s₀ - 1‖), s ≠ 0 ∧ s ≠ 1 := by
    intro s hs
    rw [mem_ball, dist_eq_norm] at hs
    constructor
    · rintro rfl
      have := hs.trans_le (min_le_left _ _)
      rw [zero_sub, norm_neg] at this
      exact lt_irrefl _ this
    · rintro rfl
      have := hs.trans_le (min_le_right _ _)
      rw [norm_sub_rev] at this
      exact lt_irrefl _ this
  refine ⟨_, hr, fun s hs f hf => ?_⟩
  obtain ⟨K, hK⟩ := plane_afib (hball s hs).1 (hball s hs).2 hf
  exact ⟨fun _ => 2 * Real.pi * Complex.I * (K : ℂ), fun _ _ => analyticAt_const, hK.symm,
    fun s' _ => plane_afib_const s' K⟩

/-- **`RayFibHyp` for the plane datum** (`E = {0, 1}`). -/
theorem rayFibHyp_plane : RayFibHyp planeDatum := by
  refine ⟨{0, 1}, (finite_singleton 1).insert 0, fun x₁ g a hx₁ hE ha hg han => ?_⟩
  have hx₁0 : (x₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hx₁.ne'
  have hs := hE x₁ hx₁ le_rfl
  simp only [mem_insert_iff, mem_singleton_iff, not_or] at hs
  obtain ⟨K, hK⟩ := plane_afib hs.1 hs.2 ha
  set c : ℂ := 2 * Real.pi * Complex.I * (K : ℂ) with hc
  have hall : ∀ᶠ z in 𝓝 (x₁ : ℂ), a z⁻¹ = c := (tendsto_inv₀ hx₁0).eventually hK
  have h1 : ∀ᶠ z in 𝓝 (x₁ : ℂ), g z - z⁻¹ * c = 0 := by
    filter_upwards [hg, hall] with z h1 h2
    rw [h1, h2, sub_self]
  have hseg := chk_segment (D := fun z => g z - z⁻¹ * c) (fun x hx hx' =>
    (han x hx hx').sub ((analyticAt_inv (Complex.ofReal_ne_zero.2 hx.ne')).mul analyticAt_const))
    h1 hx₁
  refine ⟨fun r => (K : ℂ) * ((r : ℂ))⁻¹, (inI_zero_zsmul_inv K).mono (Nat.zero_le _),
    chk_germ hx₁ fun x hx hx' => ?_⟩
  have := hseg x hx hx'
  rw [sub_eq_zero] at this
  show g x = _
  rw [this, hc]
  ring

/-- **Non-vacuity of the reduction at `n = 2`**: the body of `TransportHyp 2` for any number of
copies of the plane datum, from `transport_of_fib`. -/
theorem transport_plane_of_fib (J : ℕ) :
    ∃ E : Set ℂ, E.Finite ∧ ∀ (x₁ : ℝ) (g : ℂ → ℂ) (a : Fin J → ℂ → ℂ), 0 < x₁ →
      ((x₁ : ℂ)⁻¹ ∉ E) → (∀ j, planeDatum.Afib (x₁ : ℂ)⁻¹ (a j)) →
      g =ᶠ[𝓝 (x₁ : ℂ)] (fun z => ∑ j, z⁻¹ * a j z⁻¹) →
      (∀ x : ℝ, 0 < x → x ≤ x₁ → AnalyticAt ℂ g x) → InTwoPiI 2 fun r => g r :=
  transport_of_fib (n := 2) (fun _ : Fin J => planeDatum) (fun _ => le_rfl)
    (fun _ => fibLocSysHyp_plane) (fun _ => rayFibHyp_plane)

end SemialgMoments.ArithVar.VarN
