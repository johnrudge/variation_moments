module

public import SemialgMoments.Families.BernDeriv3

/-!
# Continuity of the fibre period under `C¹` convergence

* `integral_resDens_tendsto`: if `φ_n → c` in `C¹` on the cube, with `c([0,1]^q) ⊆ G`, then
  `∫ resDens φ_n → ∫ resDens c`.
* **`fibPerC_bern_tendsto`**: for `s ∉ K₀`, a face retraction `R` and a smooth chain `X` in
  `F_s ∩ V`, `fibPerC (π ∘ bern n X) → fibPerC X`.
-/

@[expose] public section
noncomputable section

open Set Filter Topology Metric MeasureTheory Matrix
open scoped ContDiff

namespace SemialgMoments.ArithVar.VarN

open CubeDatum LerayCalc ExplLift SemialgMoments.Families.Bern TrivChains FibStokes

variable (𝔇 : CubeDatum)

/-- The residue density as a function of the point and the partial derivatives. -/
def Rf (y : Fin 𝔇.N → ℂ) (m : Fin 𝔇.q → Fin 𝔇.N → ℂ) : ℂ :=
  MvPolynomial.eval y 𝔇.b *
    (Matrix.of fun i : Fin (𝔇.q + 1) => Fin.cases (vres 𝔇 y i)
      (fun j : Fin 𝔇.q => m j (Fin.castAdd 𝔇.k i))).det

theorem resDens_eq_Rf {φ : Cub 𝔇.q 𝔇.N} {x : Fin 𝔇.q → ℝ} (hφ : DifferentiableAt ℝ φ x) :
    resDens 𝔇 φ x = Rf 𝔇 (φ x) (fun j => fderiv ℝ φ x (Pi.single j 1)) := by
  unfold resDens Rf
  congr 2
  ext i j
  refine Fin.cases ?_ (fun j => ?_) j
  · simp
  · simp only [Matrix.of_apply, Fin.cases_succ]
    exact fderiv_coord hφ _ _

theorem continuousOn_Rf :
    ContinuousOn (fun p : (Fin 𝔇.N → ℂ) × (Fin 𝔇.q → Fin 𝔇.N → ℂ) => Rf 𝔇 p.1 p.2)
      (G 𝔇 ×ˢ univ) := by
  unfold Rf
  refine ((hev 𝔇 𝔇.b).continuous.comp continuous_fst).continuousOn.mul ?_
  refine ((continuous_id.matrix_det).comp_continuousOn ?_)
  refine continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => ?_
  refine Fin.cases ?_ (fun j => ?_) j
  · simp only [Matrix.of_apply, Fin.cases_zero]
    exact ((contDiffOn_vres 𝔇 i).continuousOn).comp continuousOn_fst fun p hp => hp.1
  · simp only [Matrix.of_apply, Fin.cases_succ]
    exact ((continuous_apply _).comp ((continuous_apply j).comp continuous_snd)).continuousOn

theorem volume_cube_real (q : ℕ) : volume.real (cube q) = 1 := by
  simp [cube, Measure.real, Real.volume_Icc_pi]

/-- **The residue integral is continuous under `C¹` convergence.** -/
theorem integral_resDens_tendsto {c : Cub 𝔇.q 𝔇.N} (hc : ContDiff ℝ 1 c)
    (hcG : ∀ x ∈ cube 𝔇.q, c x ∈ G 𝔇) {φ : ℕ → Cub 𝔇.q 𝔇.N} (hφ : ∀ n, ContDiff ℝ 1 (φ n))
    (hconv : ∀ ε > 0, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ x ∈ cube 𝔇.q, ‖φ n x - c x‖ ≤ ε ∧
      ∀ j : Fin 𝔇.q, ‖fderiv ℝ (φ n) x (Pi.single j 1) - fderiv ℝ c x (Pi.single j 1)‖ ≤ ε) :
    Tendsto (fun n => ∫ x in cube 𝔇.q, resDens 𝔇 (φ n) x) atTop
      (𝓝 (∫ x in cube 𝔇.q, resDens 𝔇 c x)) := by
  set Dm : Cub 𝔇.q 𝔇.N → (Fin 𝔇.q → ℝ) → (Fin 𝔇.N → ℂ) × (Fin 𝔇.q → Fin 𝔇.N → ℂ) :=
    fun ψ x => (ψ x, fun j => fderiv ℝ ψ x (Pi.single j 1)) with hDm
  have hDmc : ∀ ψ : Cub 𝔇.q 𝔇.N, ContDiff ℝ 1 ψ → Continuous (Dm ψ) := fun ψ hψ =>
    hψ.continuous.prodMk (continuous_pi fun j =>
      (hψ.continuous_fderiv one_ne_zero).clm_apply continuous_const)
  have hcube : IsCompact (cube 𝔇.q) := isCompact_Icc
  set K := Dm c '' cube 𝔇.q
  have hK : IsCompact K := hcube.image (hDmc c hc)
  have hKG : K ⊆ G 𝔇 ×ˢ univ := by
    rintro _ ⟨x, hx, rfl⟩; exact ⟨hcG x hx, mem_univ _⟩
  obtain ⟨r, hr, hrK⟩ := hK.exists_cthickening_subset_open ((isOpen_G 𝔇).prod isOpen_univ) hKG
  have hK' : IsCompact (cthickening r K) := hK.cthickening
  have hRu := hK'.uniformContinuousOn_of_continuous ((continuousOn_Rf 𝔇).mono hrK)
  have hRes : ∀ ψ : Cub 𝔇.q 𝔇.N, ContDiff ℝ 1 ψ → (∀ x ∈ cube 𝔇.q, Dm ψ x ∈ cthickening r K) →
      IntegrableOn (resDens 𝔇 ψ) (cube 𝔇.q) := fun ψ hψ hin => by
    have hcont : ContinuousOn (resDens 𝔇 ψ) (cube 𝔇.q) := by
      have : ContinuousOn (fun x => Rf 𝔇 (Dm ψ x).1 (Dm ψ x).2) (cube 𝔇.q) :=
        ((continuousOn_Rf 𝔇).mono hrK).comp (hDmc ψ hψ).continuousOn hin
      refine this.congr fun x _ => ?_
      exact resDens_eq_Rf 𝔇 ((hψ.differentiable one_ne_zero) x)
    exact hcont.integrableOn_compact hcube
  have hcin : ∀ x ∈ cube 𝔇.q, Dm c x ∈ cthickening r K := fun x hx =>
    self_subset_cthickening _ ⟨x, hx, rfl⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, hδc⟩ := Metric.uniformContinuousOn_iff.1 hRu (ε / 2) (half_pos hε)
  set ρ := min r (δ / 2)
  have hρ : 0 < ρ := lt_min hr (half_pos hδ)
  obtain ⟨n₀, hn₀⟩ := hconv ρ hρ
  refine ⟨n₀, fun n hn => ?_⟩
  have hclose : ∀ x ∈ cube 𝔇.q, dist (Dm (φ n) x) (Dm c x) ≤ ρ := fun x hx => by
    obtain ⟨h1, h2⟩ := hn₀ n hn x hx
    rw [Prod.dist_eq]
    refine max_le (by rw [dist_eq_norm]; exact h1) ?_
    refine (dist_pi_le_iff hρ.le).2 fun j => ?_
    rw [dist_eq_norm]; exact h2 j
  have hin : ∀ x ∈ cube 𝔇.q, Dm (φ n) x ∈ cthickening r K := fun x hx =>
    mem_cthickening_of_dist_le _ (Dm c x) _ _ ⟨x, hx, rfl⟩
      ((hclose x hx).trans (min_le_left _ _))
  have hpt : ∀ x ∈ cube 𝔇.q, ‖resDens 𝔇 (φ n) x - resDens 𝔇 c x‖ ≤ ε / 2 := fun x hx => by
    rw [resDens_eq_Rf 𝔇 (((hφ n).differentiable one_ne_zero) x),
      resDens_eq_Rf 𝔇 ((hc.differentiable one_ne_zero) x), ← dist_eq_norm]
    exact (hδc _ (hin x hx) _ (hcin x hx)
      (lt_of_le_of_lt ((hclose x hx).trans (min_le_right _ _)) (half_lt_self hδ))).le
  rw [dist_eq_norm, ← integral_sub (hRes _ (hφ n) hin) (hRes _ hc hcin)]
  calc ‖∫ x in cube 𝔇.q, (resDens 𝔇 (φ n) x - resDens 𝔇 c x)‖
      ≤ ε / 2 * volume.real (cube 𝔇.q) :=
        norm_setIntegral_le_of_norm_le_const (by
          rw [show cube 𝔇.q = Icc 0 1 from rfl, Real.volume_Icc_pi]
          simp) hpt
    _ < ε := by rw [volume_cube_real, mul_one]; exact half_lt_self hε

/-- **Bernstein smoothing followed by a face retraction converges in fibre period**, cube by
cube. -/
theorem integral_bern_tendsto {s : ℂ} (hs : s ∉ K₀ 𝔇) {V : Set (Fin 𝔇.N → ℂ)}
    (R : RayTop.FaceRetr 𝔇 s V) {c : Cub 𝔇.q 𝔇.N} (hc2 : ContDiff ℝ 2 c)
    (hcF : ∀ x ∈ cube 𝔇.q, c x ∈ 𝔇.F s ∧ c x ∈ V) :
    Tendsto (fun n => ∫ x in cube 𝔇.q, resDens 𝔇 (R.π ∘ bern n c) x) atTop
      (𝓝 (∫ x in cube 𝔇.q, resDens 𝔇 c x)) := by
  have hc1 : ContDiff ℝ 1 c := hc2.of_le (by norm_num)
  have hπ1 : ContDiff ℝ 1 R.π := R.smooth.of_le (by exact_mod_cast le_top)
  have hcG : ∀ x ∈ cube 𝔇.q, (R.π ∘ c) x ∈ G 𝔇 := fun x hx => by
    obtain ⟨hF, hV⟩ := hcF x hx
    simp only [Function.comp_apply, R.id _ hV hF]
    exact ⟨dJ_ne_of_mem_Y 𝔇 hF.1, RayTop.gradSq_ne_zero_of 𝔇 hF.1 (by rw [hF.2]; exact hs)⟩
  have hlim := integral_resDens_tendsto 𝔇 (hπ1.comp hc1) hcG
    (fun n => hπ1.comp ((contDiff_bern n c).of_le (by simp)))
    (fun ε hε => comp_partial_tendsto hc1 hπ1 hε)
  convert hlim using 2
  -- `π ∘ c = c` near interior points
  set B : Set (Fin 𝔇.q → ℝ) :=
    Set.pi univ fun j => Ioo ((0 : Fin 𝔇.q → ℝ) j) ((1 : Fin 𝔇.q → ℝ) j)
  have hBo : IsOpen B := isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo
  have hBc : B ⊆ cube 𝔇.q := fun x hx =>
    ⟨fun j => (hx j (mem_univ _)).1.le, fun j => (hx j (mem_univ _)).2.le⟩
  have hset : B =ᵐ[volume] Icc (0 : Fin 𝔇.q → ℝ) 1 := Measure.univ_pi_Ioo_ae_eq_Icc
  rw [show cube 𝔇.q = Icc 0 1 from rfl, ← setIntegral_congr_set hset,
    ← setIntegral_congr_set hset]
  refine setIntegral_congr_fun hBo.measurableSet fun x hx => ?_
  refine resDens_congr 𝔇 ?_
  filter_upwards [hBo.mem_nhds hx] with x' hx'
  obtain ⟨hF, hV⟩ := hcF x' (hBc hx')
  exact (R.id _ hV hF).symm

/-- **The fibre period of the smoothed chain converges to that of a smooth chain.** -/
theorem fibPerC_bern_tendsto {s : ℂ} (hs : s ∉ K₀ 𝔇) {V : Set (Fin 𝔇.N → ℂ)}
    (R : RayTop.FaceRetr 𝔇 s V) {X : Chain 𝔇.q 𝔇.N}
    (hX : ∀ c ∈ X.support, ContDiff ℝ 2 c ∧ ∀ x ∈ cube 𝔇.q, c x ∈ 𝔇.F s ∧ c x ∈ V) :
    Tendsto (fun n => fibPerC 𝔇 (push R.π (RayTop.bernC n X))) atTop (𝓝 (fibPerC 𝔇 X)) := by
  classical
  have hsplit : ∀ n, fibPerC 𝔇 (push R.π (RayTop.bernC n X)) =
      ∑ c ∈ X.support, (X c : ℂ) * ∫ x in cube 𝔇.q, resDens 𝔇 (R.π ∘ bern n c) x := fun n => by
    conv_lhs => rw [← Finsupp.sum_single X]
    rw [Finsupp.sum, map_sum, map_sum, fibPerC_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [RayTop.bernC, RayTop.opC_single, push_single, fibPerC_single]
  have hX0 : fibPerC 𝔇 X = ∑ c ∈ X.support, (X c : ℂ) * ∫ x in cube 𝔇.q, resDens 𝔇 c x := rfl
  simp only [hsplit, hX0]
  exact tendsto_finsetSum _ fun c hc =>
    (integral_bern_tendsto 𝔇 hs R (hX c hc).1 (hX c hc).2).const_mul _

end SemialgMoments.ArithVar.VarN
