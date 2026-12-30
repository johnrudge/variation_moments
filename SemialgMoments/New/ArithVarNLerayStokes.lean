module

public import SemialgMoments.New.ArithVarNLerayCalc
public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
public import Mathlib.MeasureTheory.Integral.DivergenceTheorem

/-!
# Stokes for the period form on `Y`

`LerayStokes.per_bdry_eq_zero`: if `e` is a smooth `(p+1)`-chain in `Y` whose cubes avoid the
fibre `F_s`, then `∫_{∂e} ω_s = 0`, where `ω_s = b dz₁ ∧ ⋯ ∧ dz_p / (s - U)`.

Proof: for one cube `c`, the divergence theorem on `[0,1]^{p+1}` (Mathlib) applied to the
components `(-1)^i (c^*ω)(e_0, …, ê_i, …, e_p)` gives `per (∂c) = -∫ d(c^*ω)`, and
`d(c^*ω) = c^*(dω)` (Mathlib `extDeriv_pullback`).  At `y = c(x) ∈ Y`, `dω(w_0, …, w_p)` is the
determinant with first row `dg(w_j)` (`g = b/(s-U)`) and remaining rows `dz(w_j)`; for tangent
vectors `w_j` of `Y` the first row is a combination of the others (`tangent_factor`), so it
vanishes.
-/

@[expose] public section
noncomputable section

open Filter Topology Metric Set MeasureTheory

namespace SemialgMoments.ArithVar.VarN

namespace LerayStokes

open LerayCalc

variable (𝔇 : CubeDatum)

/-- The projection to the `z`-coordinates. -/
def zL : (Fin 𝔇.N → ℂ) →ₗ[ℂ] (Fin (𝔇.q + 1) → ℂ) :=
  LinearMap.pi fun k => LinearMap.proj (Fin.castAdd 𝔇.k k)

/-- `dz₁ ∧ ⋯ ∧ dz_p` as a complex alternating map. -/
def Ω₀A : (Fin 𝔇.N → ℂ) [⋀^Fin (𝔇.q + 1)]→ₗ[ℂ] ℂ :=
  (Matrix.detRowAlternating : (Fin (𝔇.q + 1) → ℂ) [⋀^Fin (𝔇.q + 1)]→ₗ[ℂ] ℂ).compLinearMap (zL 𝔇)

/-- The constant form `dz₁ ∧ ⋯ ∧ dz_p` (as a real alternating map). -/
def Ω₀ : (Fin 𝔇.N → ℂ) [⋀^Fin (𝔇.q + 1)]→L[ℝ] ℂ where
  toMultilinearMap := (Ω₀A 𝔇).toMultilinearMap.restrictScalars ℝ
  map_eq_zero_of_eq' := fun v _ _ h hij => (Ω₀A 𝔇).map_eq_zero_of_eq v h hij
  cont := by
    have hL : Continuous (zL 𝔇 : (Fin 𝔇.N → ℂ) → (Fin (𝔇.q + 1) → ℂ)) :=
      (zL 𝔇).continuous_of_finiteDimensional
    exact Continuous.matrix_det (continuous_pi fun j => hL.comp (continuous_apply j))

theorem Ω₀_apply (v : Fin (𝔇.q + 1) → Fin 𝔇.N → ℂ) :
    Ω₀ 𝔇 v = (Matrix.of fun k j => v j (Fin.castAdd 𝔇.k k)).det := by
  rw [← Matrix.det_transpose]; rfl

/-- The coefficient `g = b/(s - U)`. -/
def g (s : ℂ) (y : Fin 𝔇.N → ℂ) : ℂ :=
  MvPolynomial.eval y 𝔇.b / (s - MvPolynomial.eval y 𝔇.U)

/-- The form `ω_s = g · dz₁ ∧ ⋯ ∧ dz_p`. -/
def ω (s : ℂ) (y : Fin 𝔇.N → ℂ) : (Fin 𝔇.N → ℂ) [⋀^Fin (𝔇.q + 1)]→L[ℝ] ℂ :=
  g 𝔇 s y • Ω₀ 𝔇

theorem ω_apply (s : ℂ) (y : Fin 𝔇.N → ℂ) (v) : ω 𝔇 s y v = g 𝔇 s y * Ω₀ 𝔇 v := rfl

/-- The complex derivative of `g`. -/
theorem hasFDerivAt_g (s : ℂ) {y : Fin 𝔇.N → ℂ} (hy : MvPolynomial.eval y 𝔇.U ≠ s) :
    ∃ G : (Fin 𝔇.N → ℂ) →L[ℂ] ℂ, HasFDerivAt (g 𝔇 s) G y := by
  have hne : s - MvPolynomial.eval y 𝔇.U ≠ 0 := sub_ne_zero.2 hy.symm
  have hd : DifferentiableAt ℂ (g 𝔇 s) y := by
    have h1 := (hasFDerivAt_eval 𝔇.b y).differentiableAt
    have h2 : DifferentiableAt ℂ (fun y => s - MvPolynomial.eval y 𝔇.U) y :=
      (differentiableAt_const s).sub (hasFDerivAt_eval 𝔇.U y).differentiableAt
    have := h1.mul (h2.inv hne)
    convert this using 1
    funext y; simp [g, div_eq_mul_inv]
  exact ⟨_, hd.hasFDerivAt⟩

theorem differentiableAt_ω (s : ℂ) {y : Fin 𝔇.N → ℂ} (hy : MvPolynomial.eval y 𝔇.U ≠ s) :
    DifferentiableAt ℝ (ω 𝔇 s) y := by
  obtain ⟨G, hG⟩ := hasFDerivAt_g 𝔇 s hy
  exact ((hG.restrictScalars ℝ).differentiableAt).smul_const (Ω₀ 𝔇)

/-- **`dω = 0` on `Y`**: at `y ∈ Y` off `F_s`, `dω_s` vanishes on tangent vectors of `Y`. -/
theorem extDeriv_ω_eq_zero (s : ℂ) {y : Fin 𝔇.N → ℂ} (hy : y ∈ 𝔇.Y)
    (hU : MvPolynomial.eval y 𝔇.U ≠ s) (w : Fin (𝔇.q + 2) → Fin 𝔇.N → ℂ)
    (hw : ∀ j i, polyD (𝔇.eqs i) y (w j) = 0) : extDeriv (ω 𝔇 s) y w = 0 := by
  obtain ⟨G, hG⟩ := hasFDerivAt_g 𝔇 s hU
  set lam : Fin 𝔇.N → ℂ := fun l => G (fun j => if l = j then 1 else 0) with hlam
  obtain ⟨a, ha⟩ := tangent_factor 𝔇 hy lam
  have hGw : ∀ v : Fin 𝔇.N → ℂ, G v = ∑ l, lam l * v l := fun v => by
    have := LinearMap.pi_apply_eq_sum_univ (G : (Fin 𝔇.N → ℂ) →ₗ[ℂ] ℂ) v
    simp only [ContinuousLinearMap.coe_coe, smul_eq_mul] at this
    rw [this]
    exact Finset.sum_congr rfl fun l _ => mul_comm _ _
  have hterm : ∀ i : Fin (𝔇.q + 2), fderiv ℝ (fun y' => ω 𝔇 s y' (Fin.removeNth i w)) y (w i) =
      G (w i) * Ω₀ 𝔇 (Fin.removeNth i w) := by
    intro i
    have h1 := (hG.restrictScalars ℝ).const_mul (Ω₀ 𝔇 (Fin.removeNth i w))
    have h2 : (fun y' => ω 𝔇 s y' (Fin.removeNth i w)) =
        fun y' => Ω₀ 𝔇 (Fin.removeNth i w) * g 𝔇 s y' := by
      funext y'; rw [ω_apply, mul_comm]
    rw [h2, h1.fderiv]
    simp [mul_comm]
  rw [extDeriv_apply (differentiableAt_ω 𝔇 s hU)]
  simp_rw [hterm]
  set A : Matrix (Fin (𝔇.q + 2)) (Fin (𝔇.q + 2)) ℂ :=
    Matrix.of fun r j => (Fin.cons (G (w j)) (fun k => w j (Fin.castAdd 𝔇.k k)) :
      Fin (𝔇.q + 2) → ℂ) r with hA
  have hdet : A.det = 0 := by
    refine det_eq_zero_of_vecMul A (Fin.cons 1 fun k => -a k) ?_ fun j => ?_
    · intro h
      have := congrFun h 0
      simp at this
    · rw [Fin.sum_univ_succ]
      simp only [hA, Matrix.of_apply, Fin.cons_zero, Fin.cons_succ, one_mul, neg_mul,
        Finset.sum_neg_distrib]
      rw [hGw, ha (w j) (fun i => hw j i), add_neg_cancel]
  rw [Matrix.det_succ_row_zero] at hdet
  rw [← hdet]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Ω₀_apply]
  simp only [hA, Matrix.of_apply, Fin.cons_zero, zsmul_eq_mul]
  push_cast
  rw [mul_assoc]
  congr 2

/-! ## One cube -/

section cube

variable {𝔇} (s : ℂ) (c : Cub (𝔇.q + 2) 𝔇.N)

/-- The pull-back `c^*ω_s`. -/
def η (x : Fin (𝔇.q + 2) → ℝ) : (Fin (𝔇.q + 2) → ℝ) [⋀^Fin (𝔇.q + 1)]→L[ℝ] ℂ :=
  (ω 𝔇 s (c x)).compContinuousLinearMap (fderiv ℝ c x)

theorem η_apply (x : Fin (𝔇.q + 2) → ℝ) (u : Fin (𝔇.q + 1) → Fin (𝔇.q + 2) → ℝ) :
    η s c x u = g 𝔇 s (c x) *
      (Matrix.of fun k j => fderiv ℝ c x (u j) (Fin.castAdd 𝔇.k k)).det := by
  simp only [η, ContinuousAlternatingMap.compContinuousLinearMap_apply, ω_apply, Ω₀_apply]
  rfl

/-- The standard basis. -/
def stdB (n : ℕ) : Fin n → Fin n → ℝ := fun j => Pi.single j 1

/-- The components of the divergence-theorem field. -/
def fc (i : Fin (𝔇.q + 2)) (x : Fin (𝔇.q + 2) → ℝ) : ℂ :=
  (-1 : ℂ) ^ (i : ℕ) * η s c x (Fin.removeNth i (stdB (𝔇.q + 2)))

end cube

/-- The linear part of `Fin.insertNth i ε`. -/
def Lins {n : ℕ} (i : Fin (n + 1)) : (Fin n → ℝ) →L[ℝ] (Fin (n + 1) → ℝ) :=
  ContinuousLinearMap.pi fun m =>
    Fin.insertNth (α := fun _ => (Fin n → ℝ) →L[ℝ] ℝ) i 0 (fun j => ContinuousLinearMap.proj j) m

theorem hasFDerivAt_insertNth {n : ℕ} (i : Fin (n + 1)) (ε : ℝ) (x : Fin n → ℝ) :
    HasFDerivAt (fun x' : Fin n → ℝ => (Fin.insertNth i ε x' : Fin (n + 1) → ℝ)) (Lins i) x := by
  refine (hasFDerivAt_pi (φ := fun m (x' : Fin n → ℝ) => (Fin.insertNth i ε x' : Fin (n + 1) → ℝ) m)
    (φ' := fun m => Fin.insertNth (α := fun _ => (Fin n → ℝ) →L[ℝ] ℝ) i 0
      (fun j => ContinuousLinearMap.proj j) m)).2 fun m => ?_
  rcases Fin.eq_self_or_eq_succAbove i m with rfl | ⟨j, rfl⟩
  · simp only [Fin.insertNth_apply_same]
    exact hasFDerivAt_const _ _
  · simp only [Fin.insertNth_apply_succAbove]
    exact hasFDerivAt_apply j x

theorem Lins_single {n : ℕ} (i : Fin (n + 1)) (j : Fin n) :
    Lins i (Pi.single j 1) = Pi.single (i.succAbove j) 1 := by
  funext m
  rcases Fin.eq_self_or_eq_succAbove i m with rfl | ⟨j', rfl⟩
  · simp [Lins, Fin.insertNth_apply_same]
  · simp [Lins, Fin.insertNth_apply_succAbove, Pi.single_apply]

section cube2

variable {𝔇} (s : ℂ) {c : Cub (𝔇.q + 2) 𝔇.N}

theorem differentiable_of_smooth (hc : ContDiff ℝ (⊤ : ℕ∞) c) : Differentiable ℝ c :=
  hc.differentiable (by simp)

/-- The face values of the field are the period densities of the faces. -/
theorem fc_insertNth (hc : ContDiff ℝ (⊤ : ℕ∞) c) (i : Fin (𝔇.q + 2)) (ε : ℝ)
    (x : Fin (𝔇.q + 1) → ℝ) :
    fc s c i (Fin.insertNth i ε x) = (-1 : ℂ) ^ (i : ℕ) * 𝔇.perDens (face i ε c) s x := by
  rw [fc, η_apply, CubeDatum.perDens]
  congr 2
  congr 1
  ext k j
  have hcomp : HasFDerivAt (fun x' => c (Fin.insertNth i ε x'))
      ((fderiv ℝ c (Fin.insertNth i ε x)).comp (Lins i)) x :=
    ((differentiable_of_smooth hc) _).hasFDerivAt.comp x (hasFDerivAt_insertNth i ε x)
  simp only [Matrix.of_apply, CubeDatum.z, face]
  rw [fderiv_coord hcomp.differentiableAt, hcomp.fderiv]
  simp only [ContinuousLinearMap.comp_apply, Lins_single]
  rfl

theorem differentiableAt_η (hc : ContDiff ℝ (⊤ : ℕ∞) c) {x : Fin (𝔇.q + 2) → ℝ}
    (hU : MvPolynomial.eval (c x) 𝔇.U ≠ s) : DifferentiableAt ℝ (η s c) x := by
  have hcd : DifferentiableAt ℝ c x := differentiable_of_smooth hc x
  have hfd : DifferentiableAt ℝ (fderiv ℝ c) x :=
    (hc.fderiv_right (m := 1) (by norm_cast)).differentiable (by simp) x
  exact ((differentiableAt_ω 𝔇 s hU).comp x hcd).continuousAlternatingMapCompContinuousLinearMap hfd

theorem differentiableAt_η_apply (hc : ContDiff ℝ (⊤ : ℕ∞) c) {x : Fin (𝔇.q + 2) → ℝ}
    (hU : MvPolynomial.eval (c x) 𝔇.U ≠ s) (u : Fin (𝔇.q + 1) → Fin (𝔇.q + 2) → ℝ) :
    DifferentiableAt ℝ (fun x' => η s c x' u) x :=
  (differentiableAt_η s hc hU).continuousAlternatingMap_apply (fun _ => differentiableAt_const _)

theorem differentiableAt_fc (hc : ContDiff ℝ (⊤ : ℕ∞) c) {x : Fin (𝔇.q + 2) → ℝ}
    (hU : MvPolynomial.eval (c x) 𝔇.U ≠ s) (i : Fin (𝔇.q + 2)) :
    DifferentiableAt ℝ (fc s c i) x :=
  (differentiableAt_η_apply s hc hU _).const_mul _

/-- The divergence vanishes at interior points. -/
theorem div_eq_zero (hc : ContDiff ℝ (⊤ : ℕ∞) c) {x : Fin (𝔇.q + 2) → ℝ}
    (hY : ∀ᶠ x' in 𝓝 x, c x' ∈ 𝔇.Y) (hU : MvPolynomial.eval (c x) 𝔇.U ≠ s) :
    ∑ i, fderiv ℝ (fc s c i) x (Pi.single i 1) = 0 := by
  have hη := differentiableAt_η s hc hU
  have key : extDeriv (η s c) x (stdB (𝔇.q + 2)) =
      ∑ i, fderiv ℝ (fc s c i) x (Pi.single i 1) := by
    rw [extDeriv_apply hη]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show fc s c i = fun x' => (-1 : ℂ) ^ (i : ℕ) * η s c x' (Fin.removeNth i (stdB _))
      from rfl, fderiv_const_mul (differentiableAt_η_apply s hc hU _)]
    simp [zsmul_eq_mul, stdB]
  rw [← key]
  have hpull := extDeriv_pullback (ω := ω 𝔇 s) (f := c) (x := x) (r := 2)
    (differentiableAt_ω 𝔇 s hU) (hc.contDiffAt.of_le (by norm_cast)) (by simp)
  rw [show η s c = fun x ↦ (ω 𝔇 s (c x)).compContinuousLinearMap (fderiv ℝ c x) from rfl, hpull,
    ContinuousAlternatingMap.compContinuousLinearMap_apply]
  exact extDeriv_ω_eq_zero 𝔇 s hY.self_of_nhds hU _ fun j i =>
    tangent_of_eventually_mem 𝔇 (differentiable_of_smooth hc x) hY _ i

end cube2

/-- The period of the boundary of one cube. -/
theorem per_bdryCube (s : ℂ) (c : Cub (𝔇.q + 2) 𝔇.N) :
    𝔇.per (bdryCube c) s = ∑ i : Fin (𝔇.q + 2), (-1 : ℂ) ^ (i : ℕ) *
      ((∫ x in cube (𝔇.q + 1), 𝔇.perDens (face i 0 c) s x) -
        ∫ x in cube (𝔇.q + 1), 𝔇.perDens (face i 1 c) s x) := by
  rw [bdryCube, per_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [per_zsmul, sub_eq_add_neg, per_add, per_neg, per_single, per_single]
  push_cast
  ring

/-- **Stokes for one cube.** -/
theorem per_bdryCube_eq_zero (s : ℂ) (c : Cub (𝔇.q + 2) 𝔇.N) (hc : ContDiff ℝ (⊤ : ℕ∞) c)
    (hcube : ∀ x ∈ cube (𝔇.q + 2), c x ∈ 𝔇.Y ∧ MvPolynomial.eval (c x) 𝔇.U ≠ s) :
    𝔇.per (bdryCube c) s = 0 := by
  set B : Set (Fin (𝔇.q + 2) → ℝ) :=
    Set.pi univ fun i => Ioo ((0 : Fin (𝔇.q + 2) → ℝ) i) ((1 : Fin (𝔇.q + 2) → ℝ) i) with hB
  have hBo : IsOpen B := isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo
  have hBc : B ⊆ cube (𝔇.q + 2) := fun x hx =>
    ⟨fun i => (hx i (mem_univ _)).1.le, fun i => (hx i (mem_univ _)).2.le⟩
  have hBdiv : ∀ x ∈ B, ∑ i, fderiv ℝ (fc s c i) x (Pi.single i 1) = 0 := fun x hx =>
    div_eq_zero s hc (Filter.eventually_of_mem (hBo.mem_nhds hx) fun x' hx' => (hcube x' (hBc hx')).1)
      (hcube x (hBc hx)).2
  have hset : B =ᵐ[volume] Icc (0 : Fin (𝔇.q + 2) → ℝ) 1 := Measure.univ_pi_Ioo_ae_eq_Icc
  have hae : (fun x => ∑ i, fderiv ℝ (fc s c i) x (Pi.single i 1)) =ᵐ[volume.restrict
      (Icc (0 : Fin (𝔇.q + 2) → ℝ) 1)] 0 := by
    rw [← Measure.restrict_congr_set hset]
    exact (ae_restrict_iff' hBo.measurableSet).2 (Eventually.of_forall hBdiv)
  -- continuity of the field on the closed cube
  have hfc : Continuous (fderiv ℝ c) := hc.continuous_fderiv (by simp)
  have hg : ContinuousOn (fun x => g 𝔇 s (c x)) (Icc 0 1) := by
    refine ContinuousOn.div ((MvPolynomial.continuous_eval _).comp hc.continuous).continuousOn
      (continuousOn_const.sub ((MvPolynomial.continuous_eval _).comp hc.continuous).continuousOn)
      fun x hx => sub_ne_zero.2 (hcube x hx).2.symm
  have Hc : ∀ i, ContinuousOn (fc s c i) (Icc 0 1) := by
    intro i
    have hdet : Continuous fun x => (Matrix.of fun k j =>
        fderiv ℝ c x (Fin.removeNth i (stdB (𝔇.q + 2)) j) (Fin.castAdd 𝔇.k k)).det :=
      Continuous.matrix_det (continuous_pi fun k => continuous_pi fun j => by
        simp only [Matrix.of_apply]
        exact (continuous_apply _).comp (hfc.clm_apply continuous_const))
    refine ((continuousOn_const (c := (-1 : ℂ) ^ (i : ℕ))).mul
      (hg.mul hdet.continuousOn)).congr fun x _ => ?_
    rw [fc, η_apply]; rfl
  have Hd : ∀ x ∈ B \ (∅ : Set (Fin (𝔇.q + 2) → ℝ)), ∀ i,
      HasFDerivAt (fc s c i) (fderiv ℝ (fc s c i) x) x := fun x hx i =>
    (differentiableAt_fc s hc (hcube x (hBc hx.1)).2 i).hasFDerivAt
  have Hi : IntegrableOn (fun x => ∑ i, fderiv ℝ (fc s c i) x (Pi.single i 1))
      (Icc (0 : Fin (𝔇.q + 2) → ℝ) 1) :=
    (integrable_zero _ _ _).congr hae.symm
  have hdiv := integral_divergence_of_hasFDerivAt_off_countable' (0 : Fin (𝔇.q + 2) → ℝ) 1
    zero_le_one (fc s c) (fun i x => fderiv ℝ (fc s c i) x) ∅ countable_empty Hc Hd Hi
  rw [integral_congr_ae hae] at hdiv
  simp only [Pi.zero_apply, integral_zero] at hdiv
  rw [per_bdryCube]
  have hface : ∀ i : Fin (𝔇.q + 2), Icc ((0 : Fin (𝔇.q + 2) → ℝ) ∘ i.succAbove)
      ((1 : Fin (𝔇.q + 2) → ℝ) ∘ i.succAbove) = cube (𝔇.q + 1) := fun _ => rfl
  simp only [hface, Pi.one_apply, fc_insertNth s hc, integral_const_mul] at hdiv
  rw [← neg_eq_zero, ← Finset.sum_neg_distrib, hdiv]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- **Stokes for the period form**: the period of the boundary of a smooth chain in `Y` avoiding
`F_s` vanishes at `s`. -/
theorem per_bdry_eq_zero (e : Chain (𝔇.q + 2) 𝔇.N) (s : ℂ)
    (he : ∀ c ∈ e.support, ContDiff ℝ (⊤ : ℕ∞) c ∧
      ∀ x ∈ cube (𝔇.q + 2), c x ∈ 𝔇.Y ∧ MvPolynomial.eval (c x) 𝔇.U ≠ s) :
    𝔇.per (bdry e) s = 0 := by
  have hb : bdry e = ∑ c ∈ e.support, e c • bdryCube c := by
    simp [bdry, Finsupp.liftAddHom_apply, Finsupp.sum]
  rw [hb, per_sum]
  refine Finset.sum_eq_zero fun c hc => ?_
  rw [per_zsmul, per_bdryCube_eq_zero 𝔇 s c (he c hc).1 (he c hc).2, mul_zero]

end LerayStokes

end SemialgMoments.ArithVar.VarN
