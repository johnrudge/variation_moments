module

public import SemialgMoments.Families.CubeSd
public import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Fibre periods are invariant under subdivision

* `resDens_comp_aff`: `resDens (c ∘ aff ε) x = 2^{-q} resDens c (aff ε x)`.
* `integral_cube_eq_sum_aff`: `∫_{[0,1]^q} g = Σ_ε 2^{-q} ∫_{[0,1]^q} g ∘ aff ε` for `g`
  integrable on the cube.
* **`fibPerC_Sd_iter`**: `fibPerC (Sd^[k] X) = fibPerC X` when every cube of `X` has a residue
  density continuous on the cube.
-/

@[expose] public section
noncomputable section

open Set Filter Topology Metric MeasureTheory

namespace SemialgMoments.ArithVar.VarN.RayTop

open CubeDatum TrivChains TrivHyp FibStokes

variable {q : ℕ}

/-- The inverse of `aff ε`. -/
def affInv (ε : Fin q → Bool) (y : Fin q → ℝ) : Fin q → ℝ := fun i => 2 * y i - ev (ε i)

theorem aff_affInv (ε : Fin q → Bool) (y : Fin q → ℝ) : aff ε (affInv ε y) = y := by
  funext i; simp only [aff, affInv]; ring

theorem hasFDerivAt_aff (ε : Fin q → Bool) (x : Fin q → ℝ) :
    HasFDerivAt (aff ε) ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ (Fin q → ℝ)) x := by
  have e : aff ε = fun x => (1 / 2 : ℝ) • x + fun i => ev (ε i) / 2 := by
    funext x i; simp only [aff, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [e]
  exact ((ContinuousLinearMap.id ℝ _).hasFDerivAt.const_smul (1 / 2 : ℝ)).add_const _

theorem fderiv_comp_aff {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : (Fin q → ℝ) → F) (ε : Fin q → Bool) (x v : Fin q → ℝ) :
    fderiv ℝ (fun x' => g (aff ε x')) x v = (1 / 2 : ℝ) • fderiv ℝ g (aff ε x) v := by
  by_cases hg : DifferentiableAt ℝ g (aff ε x)
  · rw [fderiv_fun_comp x hg (hasFDerivAt_aff ε x).differentiableAt, (hasFDerivAt_aff ε x).fderiv]
    simp
  · have hn : ¬ DifferentiableAt ℝ (fun x' => g (aff ε x')) x := by
      intro h
      apply hg
      have hi : DifferentiableAt ℝ (affInv ε) (aff ε x) := by
        unfold affInv; fun_prop
      have hx : affInv ε (aff ε x) = x := by funext i; simp only [aff, affInv]; ring
      have h' : DifferentiableAt ℝ (fun x' => g (aff ε x')) (affInv ε (aff ε x)) := by
        rw [hx]; exact h
      have := h'.comp (aff ε x) hi
      refine this.congr_of_eventuallyEq ?_
      filter_upwards with y
      simp only [Function.comp_apply, aff_affInv]
    rw [fderiv_zero_of_not_differentiableAt hn, fderiv_zero_of_not_differentiableAt hg]
    simp

variable (𝔇 : CubeDatum)

theorem resDens_comp_aff (c : Cub 𝔇.q 𝔇.N) (ε : Fin 𝔇.q → Bool) (x : Fin 𝔇.q → ℝ) :
    resDens 𝔇 (c ∘ aff ε) x = ((1 / 2 : ℂ)) ^ 𝔇.q * resDens 𝔇 c (aff ε x) := by
  unfold resDens
  set M : Matrix (Fin (𝔇.q + 1)) (Fin (𝔇.q + 1)) ℂ := Matrix.of fun i => Fin.cases
    (vres 𝔇 (c (aff ε x)) i)
    (fun j : Fin 𝔇.q => fderiv ℝ (fun x' => 𝔇.z (c x') i) (aff ε x) (Pi.single j 1)) with hM
  set d : Fin (𝔇.q + 1) → ℂ := Fin.cases 1 (fun _ => (1 / 2 : ℂ)) with hd
  have hmat : (Matrix.of fun i : Fin (𝔇.q + 1) => Fin.cases (vres 𝔇 ((c ∘ aff ε) x) i)
      (fun j : Fin 𝔇.q => fderiv ℝ (fun x' => 𝔇.z ((c ∘ aff ε) x') i) x (Pi.single j 1))) =
      M * Matrix.diagonal d := by
    ext i j
    rw [Matrix.mul_diagonal]
    refine Fin.cases ?_ (fun j => ?_) j
    · simp [hM, hd]
    · simp only [Matrix.of_apply, Fin.cases_succ, hM, hd, Function.comp_apply]
      rw [fderiv_comp_aff (fun y => 𝔇.z (c y) i) ε x (Pi.single j 1)]
      rw [Complex.real_smul]; push_cast; ring
  rw [hmat, Matrix.det_mul, Matrix.det_diagonal, Fin.prod_univ_succ]
  simp only [hd, Fin.cases_zero, Fin.cases_succ, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, one_mul, Function.comp_apply]
  ring

/-- The image of the cube under `aff ε`. -/
theorem aff_image_cube (ε : Fin q → Bool) :
    aff ε '' cube q = {y | y ∈ cube q ∧ ∀ i, ev (ε i) / 2 ≤ y i ∧ y i ≤ (1 + ev (ε i)) / 2} := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨aff_mem_cube ε hx, fun i => ?_⟩
    have h1 := hx.1 i; have h2 := hx.2 i
    simp only [aff, Pi.zero_apply, Pi.one_apply] at *
    constructor <;> linarith
  · rintro ⟨-, hy⟩
    refine ⟨affInv ε y, ⟨fun i => ?_, fun i => ?_⟩, aff_affInv ε y⟩
    · have := (hy i).1; simp only [affInv, Pi.zero_apply]; linarith
    · have := (hy i).2; simp only [affInv, Pi.one_apply]; linarith

theorem volume_coord_eq (i : Fin q) (a : ℝ) : volume {y : Fin q → ℝ | y i = a} = 0 := by
  classical
  have hsub : {y : Fin q → ℝ | y i = a} ⊆
      Set.pi univ (fun j => if j = i then ({a} : Set ℝ) else univ) := by
    intro y hy j _
    by_cases h : j = i
    · subst h; simpa using hy
    · simp [h]
  refine measure_mono_null hsub ?_
  rw [volume_pi_pi]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)

variable {𝔇}

/-- **Splitting the cube into the `2^q` half-size cubes.** -/
theorem integral_cube_eq_sum_aff {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {g : (Fin q → ℝ) → F} (hg : IntegrableOn g (cube q)) :
    ∫ y in cube q, g y = ∑ ε : Fin q → Bool, ((1 / 2 : ℝ) ^ q) • ∫ x in cube q, g (aff ε x) := by
  classical
  have hU : (⋃ ε : Fin q → Bool, aff ε '' cube q) = cube q := by
    apply Subset.antisymm
    · exact iUnion_subset fun ε => by rintro _ ⟨x, hx, rfl⟩; exact aff_mem_cube ε hx
    · intro y hy
      refine mem_iUnion.2 ⟨fun i => decide ((2 : ℝ)⁻¹ < y i), ?_⟩
      rw [aff_image_cube]
      refine ⟨hy, fun i => ?_⟩
      have h1 := hy.1 i; have h2 := hy.2 i
      simp only [Pi.zero_apply, Pi.one_apply] at h1 h2
      by_cases h : (2 : ℝ)⁻¹ < y i <;> simp [h, ev] <;> constructor <;> linarith
  have hmeas : ∀ ε : Fin q → Bool, MeasurableSet (aff ε '' cube q) := fun ε => by
    rw [aff_image_cube]
    have e : {y : Fin q → ℝ | y ∈ cube q ∧ ∀ i, ev (ε i) / 2 ≤ y i ∧ y i ≤ (1 + ev (ε i)) / 2} =
        cube q ∩ ⋂ i, ({y : Fin q → ℝ | ev (ε i) / 2 ≤ y i} ∩ {y | y i ≤ (1 + ev (ε i)) / 2}) := by
      ext y; simp
    rw [e]
    refine (measurableSet_Icc).inter ?_
    exact MeasurableSet.iInter fun i =>
      (measurableSet_le measurable_const (measurable_pi_apply i)).inter
        (measurableSet_le (measurable_pi_apply i) measurable_const)
  have hdisj : Pairwise (Function.onFun (AEDisjoint volume)
      fun ε : Fin q → Bool => aff ε '' cube q) := by
    intro ε ε' hne
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hne
    refine measure_mono_null ?_ (volume_coord_eq i (1 / 2))
    rintro y ⟨h1, h2⟩
    change y ∈ aff ε '' cube q at h1
    change y ∈ aff ε' '' cube q at h2
    rw [aff_image_cube] at h1 h2
    have a1 := h1.2 i; have a2 := h2.2 i
    show y i = 1 / 2
    cases hε : ε i <;> cases hε' : ε' i <;> simp_all [ev] <;> linarith
  conv_lhs => rw [← hU]
  rw [integral_iUnion_ae (fun ε => (hmeas ε).nullMeasurableSet) hdisj (by rw [hU]; exact hg),
    tsum_fintype]
  refine Finset.sum_congr rfl fun ε _ => ?_
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume
    (show MeasurableSet (cube q) from measurableSet_Icc)
    (fun x _ => (hasFDerivAt_aff ε x).hasFDerivWithinAt)
    (fun x _ y _ hxy => by
      funext i
      have := congrFun hxy i
      simp only [aff] at this; linarith)]
  rw [integral_smul]
  congr 1
  rw [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_smul, LinearMap.det_smul,
    ContinuousLinearMap.coe_id, LinearMap.det_id, Module.finrank_fin_fun]
  rw [mul_one, abs_of_nonneg (by positivity)]

variable (𝔇)

theorem integral_resDens_split {c : Cub 𝔇.q 𝔇.N}
    (hc : ContinuousOn (resDens 𝔇 c) (cube 𝔇.q)) :
    ∫ x in cube 𝔇.q, resDens 𝔇 c x =
      ∑ ε : Fin 𝔇.q → Bool, ∫ x in cube 𝔇.q, resDens 𝔇 (c ∘ aff ε) x := by
  rw [integral_cube_eq_sum_aff (hc.integrableOn_compact isCompact_Icc)]
  refine Finset.sum_congr rfl fun ε _ => ?_
  rw [show (fun x => resDens 𝔇 (c ∘ aff ε) x) =
      fun x => ((1 / 2 : ℂ)) ^ 𝔇.q * resDens 𝔇 c (aff ε x) from
    funext fun x => resDens_comp_aff 𝔇 c ε x, integral_const_mul, Complex.real_smul]
  push_cast; ring

theorem continuousOn_resDens_comp_aff {c : Cub 𝔇.q 𝔇.N}
    (hc : ContinuousOn (resDens 𝔇 c) (cube 𝔇.q)) (ε : Fin 𝔇.q → Bool) :
    ContinuousOn (resDens 𝔇 (c ∘ aff ε)) (cube 𝔇.q) := by
  have : resDens 𝔇 (c ∘ aff ε) = fun x => ((1 / 2 : ℂ)) ^ 𝔇.q * resDens 𝔇 c (aff ε x) := by
    funext x; exact resDens_comp_aff 𝔇 c ε x
  rw [this]
  exact continuousOn_const.mul (hc.comp (continuous_aff ε).continuousOn
    fun x hx => aff_mem_cube ε hx)

theorem fibPerC_Sd {X : Chain 𝔇.q 𝔇.N}
    (hX : ∀ c ∈ X.support, ContinuousOn (resDens 𝔇 c) (cube 𝔇.q)) :
    fibPerC 𝔇 (Sd X) = fibPerC 𝔇 X := by
  classical
  conv_lhs => rw [← Finsupp.sum_single X]
  rw [Finsupp.sum, map_sum, fibPerC_sum]
  refine Finset.sum_congr rfl fun c hc => ?_
  rw [Sd_single, fibPerC_zsmul, sdCube, fibPerC_sum]
  show _ = (X c : ℂ) * ∫ x in cube 𝔇.q, resDens 𝔇 c x
  rw [integral_resDens_split 𝔇 (hX c hc)]
  simp only [fibPerC_single, Int.cast_one, one_mul]

theorem fibPerC_Sd_iter (k : ℕ) {X : Chain 𝔇.q 𝔇.N}
    (hX : ∀ c ∈ X.support, ContinuousOn (resDens 𝔇 c) (cube 𝔇.q)) :
    fibPerC 𝔇 (Sd^[k] X) = fibPerC 𝔇 X := by
  induction k generalizing X with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih, fibPerC_Sd 𝔇 hX]
    intro c' hc'
    obtain ⟨c, hc, ε, rfl⟩ := mem_support_Sd hc'
    exact continuousOn_resDens_comp_aff 𝔇 (hX c hc) ε

end SemialgMoments.ArithVar.VarN.RayTop
