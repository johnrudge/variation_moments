module

public import SemialgMoments.New.ConseqBase
public import SemialgMoments.ExpGen
public import SemialgMoments.MatrixThm
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Proposition 6: distance integrals, spectral invariants, Borel transforms

* `prop6_1`: the exponential integral `𝓔(t) = Σ_i ∫ exp(t f_i) h_i` is not the Borel transform
  `Σ_m Φ_m t^m/m!` of any algebraic power series `Σ Φ_m t^m`.
* `prop6_2`: for a finite union of polytopes `P ⊆ ℝⁿ`, `n ≥ 1`, the generating function of the
  even distance integrals `∫_{P×P} ‖x - y‖^{2m}` is transcendental.
* `prop6_3`: for a matrix `F` of polynomials, the generating function of `∫_A e_j(F)^m h`, where
  `e_j(F)` is a non-constant coefficient of the characteristic polynomial, is transcendental;
  in particular for `det F` (`prop6_3_det`).
-/

open MeasureTheory Set Filter Problem26
open scoped Nat

@[expose] public section
noncomputable section

namespace SemialgMoments

/-! ## (1) Borel transforms -/

/-- A power series which converges to `0` everywhere is zero. -/
theorem eq_zero_of_hasSum_zero {d : ℕ → ℂ} (h : ∀ t : ℂ, HasSum (fun m => d m * t ^ m) 0) :
    d = 0 := by
  have hsum : Summable fun m => ‖d m‖ := by
    have h1 := (h 2).summable.tendsto_atTop_zero
    have h2 : ∀ᶠ m in atTop, ‖d m‖ ≤ (1 / 2 : ℝ) ^ m := by
      filter_upwards [(h1.norm.eventually (gt_mem_nhds (show ‖(0 : ℂ)‖ < 1 by simp)))] with m hm
      rw [norm_mul, norm_pow, Complex.norm_two] at hm
      rw [div_pow, one_pow, le_div_iff₀ (by positivity)]
      exact hm.le
    have h3 : Summable fun m : ℕ => (1 / 2 : ℝ) ^ m :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    exact Summable.of_norm_bounded_eventually h3 (by simpa only [norm_norm, Nat.cofinite_eq_atTop] using h2)
  have h4 : HasFPowerSeriesAt (fun _ : ℂ => (0 : ℂ)) (FormalMultilinearSeries.ofScalars ℂ d) 0 := by
    refine ⟨1, ?_, by norm_num, fun {y} _ => ?_⟩
    · refine le_trans (by simp) (FormalMultilinearSeries.le_radius_of_summable_norm _ (r := 1) ?_)
      simpa [FormalMultilinearSeries.ofScalars_norm] using hsum
    · simpa [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_comm] using h y
  have h5 := h4.eq_zero
  funext m
  have := congrArg (fun p : FormalMultilinearSeries ℂ ℂ ℂ => p m) h5
  exact (FormalMultilinearSeries.ofScalars_eq_zero (E := ℂ) (c := d) m).1 this

/-- **Proposition 6 (1)**: `𝓔(t) = Σ_m M_m t^m/m!` is not the Borel transform of an algebraic power
series. -/
theorem prop6_1 {r : ℕ} {n : Fin r → ℕ} (f h : ∀ i, MvPolynomial (Fin (n i)) ℂ)
    (hf : ∀ i c, f i ≠ MvPolynomial.C c) (hne : ∃ m, polyMoment f h m ≠ 0) (Φ : PowerSeries ℂ)
    (hΦ : ∀ t : ℂ, HasSum (fun m => PowerSeries.coeff m Φ / (m ! : ℂ) * t ^ m)
      (∑ i, ∫ x in Icc (0 : Fin (n i) → ℝ) 1, Complex.exp (t * evR (f i) x) * evR (h i) x)) :
    ¬ IsAlgebraic (Polynomial ℂ) Φ := by
  -- the coefficients of an entire function are unique
  have h1 : Φ = PowerSeries.mk (polyMoment f h) := by
    have h2 : ∀ t : ℂ, HasSum (fun m => (PowerSeries.coeff m Φ / (m ! : ℂ) -
        polyMoment f h m / (m ! : ℂ)) * t ^ m) 0 := fun t => by
      have := (hΦ t).sub (expFun_hasSum f h t)
      rw [sub_self] at this
      simpa only [sub_mul] using this
    have h3 := eq_zero_of_hasSum_zero h2
    ext m
    have := congrFun h3 m
    rw [Pi.zero_apply, sub_eq_zero, div_left_inj' (by exact_mod_cast m.factorial_ne_zero)] at this
    rw [this, PowerSeries.coeff_mk]
  rw [h1]
  exact theorem_alg_ii f h hf hne

/-! ## (3) Spectral invariants of polynomial matrices -/

/-- **Proposition 6 (3)**: if a coefficient `e_j(F)` of the characteristic polynomial of a matrix `F`
of polynomials is not constant, then `Σ_m (∫_A e_j(F)^m h) t^m` is transcendental, for a finite union
of polytopes `A` and `∫_A h ≠ 0`. -/
theorem prop6_3 {n k : ℕ} {A : Set (Fin n → ℝ)} (hA : IsPolytopeUnion A)
    {h : MvPolynomial (Fin n) ℂ} (hh : ∫ x in A, evR h x ≠ 0)
    (F : Matrix (Fin k) (Fin k) (MvPolynomial (Fin n) ℂ)) (j : ℕ)
    (hj : ∀ c, F.charpoly.coeff j ≠ MvPolynomial.C c) :
    ¬ IsAlgebraic (Polynomial ℂ)
      (PowerSeries.mk fun m => ∫ x in A, evR (F.charpoly.coeff j) x ^ m * evR h x) :=
  alg_ii_polytope hA _ h hj ⟨0, by simpa using hh⟩

/-- **Proposition 6 (3)** for the determinant. -/
theorem prop6_3_det {n k : ℕ} {A : Set (Fin n → ℝ)} (hA : IsPolytopeUnion A)
    {h : MvPolynomial (Fin n) ℂ} (hh : ∫ x in A, evR h x ≠ 0)
    (F : Matrix (Fin k) (Fin k) (MvPolynomial (Fin n) ℂ)) (hF : ∀ c, F.det ≠ MvPolynomial.C c) :
    ¬ IsAlgebraic (Polynomial ℂ) (PowerSeries.mk fun m => ∫ x in A, evR F.det x ^ m * evR h x) :=
  alg_ii_polytope hA _ h hF ⟨0, by simpa using hh⟩

/-! ## (2) Distance integrals -/

section Prod

variable {n m : ℕ}

/-- `(x, y) ↦ (x, y) ∈ ℝ^{n+m}` as a linear map. -/
def appendL : ((Fin n → ℝ) × (Fin m → ℝ)) →ₗ[ℝ] (Fin (n + m) → ℝ) where
  toFun p := Fin.append p.1 p.2
  map_add' p q := by
    ext i; refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp
  map_smul' c p := by
    ext i; refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp

/-- `(x, y) ↦ (x, y) ∈ ℝ^{n+m}` as a measurable equivalence. -/
def appendE : ((Fin n → ℝ) × (Fin m → ℝ)) ≃ᵐ (Fin (n + m) → ℝ) :=
  (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin n ⊕ Fin m => ℝ)).symm.trans
    (MeasurableEquiv.piCongrLeft (fun _ => ℝ) finSumFinEquiv)

theorem appendE_apply (p : (Fin n → ℝ) × (Fin m → ℝ)) : appendE p = Fin.append p.1 p.2 := by
  ext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · have := MeasurableEquiv.piCongrLeft_apply_apply (e := finSumFinEquiv) (β := fun _ => ℝ)
      ((MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin n ⊕ Fin m => ℝ)).symm p) (Sum.inl i)
    simpa [appendE, MeasurableEquiv.coe_sumPiEquivProdPi_symm] using this
  · have := MeasurableEquiv.piCongrLeft_apply_apply (e := finSumFinEquiv) (β := fun _ => ℝ)
      ((MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin n ⊕ Fin m => ℝ)).symm p) (Sum.inr i)
    simpa [appendE, MeasurableEquiv.coe_sumPiEquivProdPi_symm] using this

theorem measurePreserving_appendE :
    MeasurePreserving (appendE (n := n) (m := m)) (volume.prod volume) volume :=
  (volume_measurePreserving_sumPiEquivProdPi_symm _).trans
    (volume_measurePreserving_piCongrLeft _ _)

/-- The product of two finite unions of polytopes. -/
theorem IsPolytopeUnion.append {A : Set (Fin n → ℝ)} {B : Set (Fin m → ℝ)} (hA : IsPolytopeUnion A)
    (hB : IsPolytopeUnion B) : IsPolytopeUnion (appendL '' A ×ˢ B) := by
  classical
  obtain ⟨⟨a, ha⟩, k, V, hV, rfl⟩ := hA
  obtain ⟨⟨b, hb⟩, l, W, hW, rfl⟩ := hB
  have hhom : ∀ S : Set ((Fin n → ℝ) × (Fin m → ℝ)), appendL '' S = Fin.appendHomeomorph n m '' S :=
    fun S => rfl
  refine ⟨⟨_, Set.mem_image_of_mem _ (show (a, b) ∈ _ from ⟨ha, hb⟩)⟩, k * l,
    fun q => (((V (finProdFinEquiv.symm q).1) ×ˢ (W (finProdFinEquiv.symm q).2)).image appendL),
    fun q => ?_, ?_⟩
  · rw [Finset.coe_image, ← LinearMap.image_convexHull, Finset.coe_product, convexHull_prod,
      hhom, ← Homeomorph.image_interior, interior_prod_eq]
    exact ((hV _).prod (hW _)).image _
  · rw [← Set.iUnion_prod, Set.image_iUnion,
      ← finProdFinEquiv.symm.surjective.iUnion_comp]
    refine Set.iUnion_congr fun q => ?_
    rw [Finset.coe_image, ← LinearMap.image_convexHull, Finset.coe_product, convexHull_prod]

/-- Fubini for a product of finite unions of polytopes. -/
theorem setIntegral_append {A : Set (Fin n → ℝ)} {B : Set (Fin m → ℝ)} (hA : IsCompact A)
    (hB : IsCompact B) {Φ : (Fin (n + m) → ℝ) → ℂ} (hΦ : Continuous Φ) :
    ∫ z in appendL '' A ×ˢ B, Φ z = ∫ x in A, ∫ y in B, Φ (Fin.append x y) := by
  have h1 : appendL '' A ×ˢ B = appendE '' A ×ˢ B := by
    ext z; simp only [Set.mem_image, appendE_apply]; rfl
  have hint : IntegrableOn (fun p : (Fin n → ℝ) × (Fin m → ℝ) => Φ (appendE p)) (A ×ˢ B)
      (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    refine ContinuousOn.integrableOn_compact (hA.prod hB) (Continuous.continuousOn ?_)
    have : (fun p : (Fin n → ℝ) × (Fin m → ℝ) => Φ (appendE p)) =
        Φ ∘ Fin.appendHomeomorph n m := by
      funext p; rw [appendE_apply]; rfl
    rw [this]; exact hΦ.comp (Fin.appendHomeomorph n m).continuous
  rw [h1, measurePreserving_appendE.setIntegral_image_emb appendE.measurableEmbedding,
    setIntegral_prod _ hint]
  simp only [appendE_apply]

end Prod

/-- `‖x - y‖²` on `ℝⁿ × ℝⁿ = ℝ^{n+n}`. -/
def distSq (n : ℕ) : MvPolynomial (Fin (n + n)) ℂ :=
  ∑ j : Fin n, (MvPolynomial.X (Fin.castAdd n j) - MvPolynomial.X (Fin.natAdd n j)) ^ 2

theorem evR_distSq {n : ℕ} (x y : Fin n → ℝ) :
    evR (distSq n) (Fin.append x y) = ((‖WithLp.toLp 2 (x - y)‖ ^ 2 : ℝ) : ℂ) := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp only [distSq, evR, map_sum, map_pow, map_sub, MvPolynomial.eval_X, Fin.append_left,
    Fin.append_right]
  push_cast
  simp [Pi.sub_apply]

theorem distSq_ne_C {n : ℕ} (hn : 1 ≤ n) (c : ℂ) : distSq n ≠ MvPolynomial.C c := fun h => by
  have h1 := evR_distSq (0 : Fin n → ℝ) 0
  have h2 := evR_distSq (1 : Fin n → ℝ) 0
  rw [h, evR, MvPolynomial.eval_C] at h1 h2
  rw [h1] at h2
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq] at h2
  simp at h2
  have : (n : ℂ) = 0 := by rw [h2]
  norm_cast at this
  omega

theorem IsPolytopeUnion.volume_pos {n : ℕ} {A : Set (Fin n → ℝ)} (hA : IsPolytopeUnion A) :
    0 < volume A := by
  obtain ⟨⟨a, ha⟩, k, V, hV, rfl⟩ := hA
  obtain ⟨i, -⟩ := Set.mem_iUnion.1 ha
  exact (Measure.measure_pos_of_nonempty_interior _ (hV i)).trans_le
    (measure_mono (Set.subset_iUnion (fun i => convexHull ℝ (V i : Set (Fin n → ℝ))) i))

/-- **Proposition 6 (2)**: for a finite union of polytopes `P ⊆ ℝⁿ`, `n ≥ 1`, the generating function
`Σ_m (∫_{P×P} ‖x - y‖^{2m} dx dy) t^m` (Euclidean norm) is transcendental over `ℂ(t)`. -/
theorem prop6_2 {n : ℕ} (hn : 1 ≤ n) {P : Set (Fin n → ℝ)} (hP : IsPolytopeUnion P) :
    ¬ IsAlgebraic (Polynomial ℂ) (PowerSeries.mk fun m =>
      ((∫ x in P, ∫ y in P, ‖WithLp.toLp 2 (x - y)‖ ^ (2 * m) : ℝ) : ℂ)) := by
  have key : ∀ m : ℕ, ((∫ x in P, ∫ y in P, ‖WithLp.toLp 2 (x - y)‖ ^ (2 * m) : ℝ) : ℂ) =
      ∫ z in appendL '' P ×ˢ P, evR (distSq n) z ^ m * evR 1 z := by
    intro m
    rw [setIntegral_append (Φ := fun z => evR (distSq n) z ^ m * evR 1 z) hP.isCompact
      hP.isCompact (((continuous_evR _).pow m).mul (continuous_evR _))]
    simp only [evR_distSq]
    simp only [evR, map_one, mul_one]
    rw [← integral_complex_ofReal]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only
    rw [← integral_complex_ofReal]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only
    push_cast
    rw [pow_mul]
  simp_rw [key]
  refine alg_ii_polytope (hP.append hP) _ _ (distSq_ne_C hn) ⟨0, ?_⟩
  rw [← key]
  simp only [mul_zero, pow_zero]
  simp only [mul_one, integral_const, smul_eq_mul, measureReal_restrict_apply MeasurableSet.univ,
    Set.univ_inter]
  have h1 := hP.volume_pos
  have h2 := hP.isCompact.measure_lt_top (μ := volume)
  have h3 : 0 < volume.real P := ENNReal.toReal_pos h1.ne' h2.ne
  exact_mod_cast (mul_pos h3 h3).ne'


end SemialgMoments

end
