module

public import SemialgMoments.Families.SingRetr
public import SemialgMoments.Families.HomTransport

/-!
# The period of `ω/(s - U)` is a period functional on `Y ∖ F_s`

`perFunC 𝔇 s`: the germ at `s` of `s' ↦ ∫_Z ω/(s' - U)` is a period functional on smooth
`(𝔇.q+1)`-chains of `Y ∖ F_s`: Stokes (`per_bdry_eq_zero`), vanishing on `D` (the form restricts to
zero on the faces), vanishing on degenerate cubes (a zero column in the Jacobian), invariance
under subdivision (change of variables), and dependence only on the values on the cube.

Hence **`pairCS 𝔇 s : Λ_s →ₗ[ℤ] Germ (𝓝 s) ℂ`** on the singular homology
`Λ_s = H_{q+1}(Y ∖ F_s, D ∖ F_s; ℤ)`, computed by any smooth representative.
-/

@[expose] public section
noncomputable section

open Set Filter Topology Metric MeasureTheory

namespace SemialgMoments.ArithVar.VarN.RayTop.Sing

open CubeDatum TrivChains CubHom

/-! ## Degenerate cubes -/

theorem fderiv_single_eq_zero_of_invariant {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : (Fin n → ℝ) → E} {j : Fin n}
    (hf : ∀ x t, f (Function.update x j t) = f x) (x : Fin n → ℝ) :
    fderiv ℝ f x (Pi.single j 1) = 0 := by
  classical
  by_cases hd : DifferentiableAt ℝ f x
  · have hline : HasDerivAt (fun t : ℝ => x + t • (Pi.single j 1 : Fin n → ℝ))
        (Pi.single j 1) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single j 1 : Fin n → ℝ)).const_add x
    have h1 : HasDerivAt (fun t : ℝ => f (x + t • (Pi.single j 1 : Fin n → ℝ)))
        (fderiv ℝ f x (Pi.single j 1)) 0 := by
      have h0 : x + (0 : ℝ) • (Pi.single j 1 : Fin n → ℝ) = x := by simp
      have := hd.hasFDerivAt
      rw [← h0] at hd
      have h2 := hd.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hline
      simpa only [h0, Function.comp_def] using h2
    have hconst : (fun t : ℝ => f (x + t • (Pi.single j 1 : Fin n → ℝ))) = fun _ => f x := by
      funext t
      have : x + t • (Pi.single j 1 : Fin n → ℝ) = Function.update x j (x j + t) := by
        funext i
        by_cases hi : i = j
        · subst hi; simp
        · simp [hi]
      rw [this, hf]
    rw [hconst] at h1
    exact h1.unique (hasDerivAt_const 0 (f x))
  · rw [fderiv_zero_of_not_differentiableAt hd]; rfl

variable (𝔇 : CubeDatum)

theorem perDens_degen {c : Cub (𝔇.q + 1) 𝔇.N} (h : Degen c) (s : ℂ) (x : Fin (𝔇.q + 1) → ℝ) :
    𝔇.perDens c s x = 0 := by
  obtain ⟨j, hj⟩ := h
  unfold CubeDatum.perDens
  rw [Matrix.det_eq_zero_of_column_eq_zero j fun i => ?_, mul_zero]
  simp only [Matrix.of_apply]
  exact fderiv_single_eq_zero_of_invariant (fun x t => by simp only [hj]) x

theorem per_degen {δ : Chain (𝔇.q + 1) 𝔇.N} (h : ∀ c ∈ δ.support, Degen c) (s : ℂ) :
    𝔇.per δ s = 0 := by
  rw [LerayCalc.per_eq_sum]
  refine Finset.sum_eq_zero fun c hc => ?_
  simp only [perDens_degen 𝔇 (h c hc), integral_zero, mul_zero]

/-! ## Dependence on the values on the cube only -/

theorem cube_ae_eq_pi {n : ℕ} :
    (Set.pi univ fun _ => Ioo (0 : ℝ) 1) =ᵐ[volume] (Icc (0 : Fin n → ℝ) 1) := by
  have := Measure.univ_pi_Ioo_ae_eq_Icc (μ := fun _ : Fin n => (volume : Measure ℝ))
    (f := 0) (g := 1)
  simpa [← volume_pi] using this

theorem perDens_congr {c c' : Cub (𝔇.q + 1) 𝔇.N} (h : EqOn c c' (cube (𝔇.q + 1))) (s : ℂ)
    {x : Fin (𝔇.q + 1) → ℝ} (hx : x ∈ Set.pi univ fun _ => Ioo (0 : ℝ) 1) :
    𝔇.perDens c s x = 𝔇.perDens c' s x := by
  have hO : IsOpen (Set.pi univ fun _ : Fin (𝔇.q + 1) => Ioo (0 : ℝ) 1) :=
    isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo
  have hsub : (Set.pi univ fun _ : Fin (𝔇.q + 1) => Ioo (0 : ℝ) 1) ⊆ cube (𝔇.q + 1) :=
    fun y hy => ⟨fun i => (hy i (mem_univ _)).1.le, fun i => (hy i (mem_univ _)).2.le⟩
  have hev : c =ᶠ[𝓝 x] c' := Filter.mem_of_superset (hO.mem_nhds hx) fun y hy => h (hsub hy)
  unfold CubeDatum.perDens
  have hx' := h (hsub hx)
  rw [hx']
  congr 2
  ext i j
  simp only [Matrix.of_apply]
  have : (fun x' => 𝔇.z (c x') i) =ᶠ[𝓝 x] fun x' => 𝔇.z (c' x') i :=
    hev.mono fun y hy => by simp only [hy]
  rw [this.fderiv_eq]

theorem integral_perDens_congr {c c' : Cub (𝔇.q + 1) 𝔇.N} (h : EqOn c c' (cube (𝔇.q + 1)))
    (s : ℂ) : ∫ x in cube (𝔇.q + 1), 𝔇.perDens c s x = ∫ x in cube (𝔇.q + 1), 𝔇.perDens c' s x := by
  rw [cube, ← setIntegral_congr_set cube_ae_eq_pi, ← setIntegral_congr_set cube_ae_eq_pi]
  exact setIntegral_congr_fun (isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo).measurableSet
    fun x hx => perDens_congr 𝔇 h s hx

/-! ## Subdivision -/

theorem perDens_comp_aff (c : Cub (𝔇.q + 1) 𝔇.N) (ε : Fin (𝔇.q + 1) → Bool) (s : ℂ)
    (x : Fin (𝔇.q + 1) → ℝ) :
    𝔇.perDens (c ∘ aff ε) s x = ((1 / 2 : ℂ)) ^ (𝔇.q + 1) * 𝔇.perDens c s (aff ε x) := by
  unfold CubeDatum.perDens
  have hmat : (Matrix.of fun i j : Fin (𝔇.q + 1) =>
      fderiv ℝ (fun x' => 𝔇.z ((c ∘ aff ε) x') i) x (Pi.single j 1)) =
      (1 / 2 : ℂ) • Matrix.of fun i j : Fin (𝔇.q + 1) =>
        fderiv ℝ (fun x' => 𝔇.z (c x') i) (aff ε x) (Pi.single j 1) := by
    ext i j
    simp only [Matrix.of_apply, Matrix.smul_apply, Function.comp_apply]
    rw [fderiv_comp_aff (fun y => 𝔇.z (c y) i) ε x (Pi.single j 1), Complex.real_smul,
      smul_eq_mul]
    push_cast; ring
  rw [hmat, Matrix.det_smul, Fintype.card_fin]
  simp only [Function.comp_apply]
  ring

theorem continuousOn_perDens {c : Cub (𝔇.q + 1) 𝔇.N} (hc : ContDiff ℝ (⊤ : ℕ∞) c) {s : ℂ}
    (hs : ∀ x ∈ cube (𝔇.q + 1), MvPolynomial.eval (c x) 𝔇.U ≠ s) :
    ContinuousOn (𝔇.perDens c s) (cube (𝔇.q + 1)) := by
  have hb : Continuous fun x => MvPolynomial.eval (c x) 𝔇.b :=
    (MvPolynomial.continuous_eval _).comp hc.continuous
  have hU : Continuous fun x => MvPolynomial.eval (c x) 𝔇.U :=
    (MvPolynomial.continuous_eval _).comp hc.continuous
  have hz : ∀ i : Fin (𝔇.q + 1), ContDiff ℝ (⊤ : ℕ∞) fun x' => 𝔇.z (c x') i := fun i =>
    (contDiff_apply ℝ ℂ (Fin.castAdd 𝔇.k i)).comp hc
  have hdet : Continuous fun x => (Matrix.of fun i j : Fin (𝔇.q + 1) =>
      fderiv ℝ (fun x' => 𝔇.z (c x') i) x (Pi.single j 1)).det := by
    refine Continuous.matrix_det (continuous_pi fun i => continuous_pi fun j => ?_)
    exact ((hz i).continuous_fderiv (by simp)).clm_apply continuous_const
  refine ContinuousOn.mul ?_ hdet.continuousOn
  exact hb.continuousOn.div (continuous_const.sub hU).continuousOn
    fun x hx => sub_ne_zero.2 (hs x hx).symm

theorem integral_perDens_split {c : Cub (𝔇.q + 1) 𝔇.N} {s : ℂ}
    (hc : ContinuousOn (𝔇.perDens c s) (cube (𝔇.q + 1))) :
    ∫ x in cube (𝔇.q + 1), 𝔇.perDens c s x =
      ∑ ε : Fin (𝔇.q + 1) → Bool, ∫ x in cube (𝔇.q + 1), 𝔇.perDens (c ∘ aff ε) s x := by
  rw [integral_cube_eq_sum_aff (hc.integrableOn_compact isCompact_Icc)]
  refine Finset.sum_congr rfl fun ε _ => ?_
  rw [show (fun x => 𝔇.perDens (c ∘ aff ε) s x) =
      fun x => ((1 / 2 : ℂ)) ^ (𝔇.q + 1) * 𝔇.perDens c s (aff ε x) from
    funext fun x => perDens_comp_aff 𝔇 c ε s x, integral_const_mul, Complex.real_smul]
  push_cast; ring

theorem per_Sd {Z : Chain (𝔇.q + 1) 𝔇.N} {s : ℂ}
    (hZ : ∀ c ∈ Z.support, ContinuousOn (𝔇.perDens c s) (cube (𝔇.q + 1))) :
    𝔇.per (Sd Z) s = 𝔇.per Z s := by
  classical
  conv_lhs => rw [← Finsupp.sum_single Z]
  rw [Finsupp.sum, map_sum, LerayCalc.per_sum]
  rw [LerayCalc.per_eq_sum]
  refine Finset.sum_congr rfl fun c hc => ?_
  rw [Sd_single, LerayCalc.per_zsmul, sdCube, LerayCalc.per_sum]
  rw [integral_perDens_split 𝔇 (hZ c hc)]
  simp only [LerayCalc.per_single, Int.cast_one, one_mul]

/-! ## The period functional -/

theorem suppIn_YF_of {r : ℕ} {Z : Chain r 𝔇.N} {s : ℂ} (h : SuppIn Z (𝔇.Y \ 𝔇.F s)) :
    SuppIn Z (HomTransport.YF 𝔇 s) := by
  rwa [HomTransport.YF_eq]

theorem germ_eq_zero {s : ℂ} {f : ℂ → ℂ} (h : f =ᶠ[𝓝 s] 0) : ((f : ℂ → ℂ) : Germ (𝓝 s) ℂ) = 0 :=
  (Germ.coe_eq.2 h).trans rfl

/-- **The period functional of `ω/(s - U)` on `Y ∖ F_s`.** -/
def perFunC (s : ℂ) : PerFun 𝔇 (𝔇.Y \ 𝔇.F s) (𝔇.q + 1) (Germ (𝓝 s) ℂ) where
  P := HomTransport.perG 𝔇 s
  bdry0 e he := by
    show ((𝔇.per (bdry e) : ℂ → ℂ) : Germ (𝓝 s) ℂ) = 0
    refine germ_eq_zero ?_
    filter_upwards [HomTransport.eventually_suppIn_YF 𝔇 (suppIn_YF_of 𝔇 he)] with s' he'
    exact LerayStokes.per_bdry_eq_zero 𝔇 e s' fun c hc => ⟨(he' c hc).1, fun x hx => (he' c hc).2 x hx⟩
  face0 d hd := by
    show ((𝔇.per d : ℂ → ℂ) : Germ (𝓝 s) ℂ) = 0
    refine germ_eq_zero (Eventually.of_forall fun s' => ?_)
    exact LerayFaces.per_eq_zero_of_suppIn_D 𝔇 d (fun c hc => ⟨(hd c hc).1,
      fun x hx => ((hd c hc).2 x hx).1⟩) s'
  degen0 δ _ hδ := by
    show ((𝔇.per δ : ℂ → ℂ) : Germ (𝓝 s) ℂ) = 0
    exact germ_eq_zero (Eventually.of_forall fun s' => per_degen 𝔇 hδ s')
  sd Z hZ := by
    show ((𝔇.per (Sd Z) : ℂ → ℂ) : Germ (𝓝 s) ℂ) = ((𝔇.per Z : ℂ → ℂ) : Germ (𝓝 s) ℂ)
    refine Germ.coe_eq.2 ?_
    filter_upwards [HomTransport.eventually_suppIn_YF 𝔇 (suppIn_YF_of 𝔇 hZ)] with s' hZ'
    exact per_Sd 𝔇 fun c hc => continuousOn_perDens 𝔇 (hZ' c hc).1 fun x hx => ((hZ' c hc).2 x hx).2
  congr c c' _ _ _ h := by
    show ((𝔇.per (Finsupp.single c 1) : ℂ → ℂ) : Germ (𝓝 s) ℂ) =
      ((𝔇.per (Finsupp.single c' 1) : ℂ → ℂ) : Germ (𝓝 s) ℂ)
    refine Germ.coe_eq.2 (Eventually.of_forall fun s' => ?_)
    rw [LerayCalc.per_single, LerayCalc.per_single, integral_perDens_congr 𝔇 h]

/-- **`Λ_s = H_{q+1}(Y ∖ F_s, D ∖ F_s; ℤ)`** (singular homology). -/
abbrev LamS (s : ℂ) : Type := Hs (𝔇.Y \ 𝔇.F s) 𝔇.D (𝔇.q + 1)

/-- **The pairing** `⟨κ⟩ = ∫_κ ω/(s - U)` on singular homology, as a germ at `s`. -/
def pairCS (s : ℂ) : LamS 𝔇 s →ₗ[ℤ] Germ (𝓝 s) ℂ :=
  pairS (perFunC 𝔇 s) sdiff_subset (retrSupply_comp 𝔇 s)

theorem pairCS_cls {s : ℂ} {z : Ch (𝔇.q + 1) ↥(𝔇.Y \ 𝔇.F s)}
    (hz : z ∈ ZS (𝔇.Y \ 𝔇.F s) 𝔇.D (𝔇.q + 1)) {W : Chain (𝔇.q + 1) 𝔇.N}
    (hW : SmoothRelD 𝔇 (𝔇.q + 1) W (𝔇.Y \ 𝔇.F s))
    (hzW : z - ΦS (𝔇.Y \ 𝔇.F s) W ∈ relBnd (Tsub (𝔇.Y \ 𝔇.F s) 𝔇.D) (𝔇.q + 1)) :
    pairCS 𝔇 s (clsS 𝔇.D z hz) = ((𝔇.per W : ℂ → ℂ) : Germ (𝓝 s) ℂ) :=
  pairS_cls _ _ _ hz hW hzW

end SemialgMoments.ArithVar.VarN.RayTop.Sing
