module

public import SemialgMoments.Families.TubeMV5

/-!
# Two half-circles make a circle (for periods)

For a cube `c` reparametrised affinely in the first coordinate, `g v = (α v₀ + β, tail v)`,
`perDens (c ∘ g) = α · perDens c ∘ g` (`perDens_comp_lin`). With Fubini in the first coordinate,
the periods of the upper and lower half-circles add up to the period of the full circle
(`per_half_add`).
-/

@[expose] public section
noncomputable section

open Set Filter Topology Metric MeasureTheory Complex

namespace SemialgMoments.ArithVar.VarN.TubeOps

open CubeDatum TrivChains LerayCalc LerayTube

variable {𝔇 : CubeDatum}

/-- The affine change of the first coordinate. -/
def glin {q : ℕ} (α β : ℝ) (v : Fin (q + 1) → ℝ) : Fin (q + 1) → ℝ :=
  Fin.cons (α * v 0 + β) (Fin.tail v)

/-- Its linear part. -/
def Llin {q : ℕ} (α : ℝ) : (Fin (q + 1) → ℝ) →L[ℝ] (Fin (q + 1) → ℝ) :=
  ContinuousLinearMap.pi fun i : Fin (q + 1) =>
    if i = 0 then α • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (q + 1) => ℝ) 0
    else ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (q + 1) => ℝ) i

theorem glin_eq {q : ℕ} (α β : ℝ) (v : Fin (q + 1) → ℝ) :
    glin α β v = Llin α v + Fin.cons β 0 := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [glin, Llin]
  · simp [glin, Llin, Fin.tail, Fin.succ_ne_zero]

theorem hasFDerivAt_glin {q : ℕ} (α β : ℝ) (v : Fin (q + 1) → ℝ) :
    HasFDerivAt (glin α β) (Llin α) v := by
  have : glin (q := q) α β = fun v => Llin α v + Fin.cons β 0 := funext (glin_eq α β)
  rw [this]
  exact (Llin α).hasFDerivAt.add_const _

theorem Llin_single {q : ℕ} (α : ℝ) (j : Fin (q + 1)) :
    Llin α (Pi.single j 1) = (if j = 0 then α else 1) • Pi.single j 1 := by
  funext i
  by_cases hi : i = 0 <;> by_cases hj : j = 0 <;>
    simp [Llin, hi, hj, Pi.single_apply, eq_comm]

/-- **Affine reparametrisation of the first coordinate.** -/
theorem perDens_comp_lin {c : Cub (𝔇.q + 1) 𝔇.N} (hc : Differentiable ℝ c) (α β : ℝ) (s' : ℂ)
    (v : Fin (𝔇.q + 1) → ℝ) :
    𝔇.perDens (c ∘ glin α β) s' v = α * 𝔇.perDens c s' (glin α β v) := by
  unfold CubeDatum.perDens
  set d : Fin (𝔇.q + 1) → ℂ := fun j => if j = 0 then (α : ℂ) else 1 with hd
  set M : Matrix (Fin (𝔇.q + 1)) (Fin (𝔇.q + 1)) ℂ := Matrix.of fun i j =>
    fderiv ℝ (fun x' => 𝔇.z (c x') i) (glin α β v) (Pi.single j 1) with hM
  have hmat : (Matrix.of fun i j : Fin (𝔇.q + 1) =>
      fderiv ℝ (fun x' => 𝔇.z ((c ∘ glin α β) x') i) v (Pi.single j 1)) =
      M * Matrix.diagonal d := by
    ext i j
    rw [Matrix.mul_diagonal]
    simp only [Matrix.of_apply, hM, hd, Function.comp_apply]
    have hz : DifferentiableAt ℝ (fun x' => 𝔇.z (c x') i) (glin α β v) := by
      have : (fun x' => 𝔇.z (c x') i) = (fun y : Fin 𝔇.N → ℂ => y (Fin.castAdd 𝔇.k i)) ∘ c := rfl
      rw [this]; exact (differentiableAt_apply _ _).comp _ (hc _)
    have e : (fun x' => 𝔇.z (c (glin α β x')) i) = (fun x' => 𝔇.z (c x') i) ∘ glin α β := rfl
    rw [e, fderiv_comp v hz (hasFDerivAt_glin α β v).differentiableAt,
      (hasFDerivAt_glin α β v).fderiv, ContinuousLinearMap.comp_apply, Llin_single, map_smul]
    split_ifs <;> simp [Complex.real_smul, mul_comm]
  rw [hmat, Matrix.det_mul, Matrix.det_diagonal]
  have : ∏ j, d j = (α : ℂ) := by
    rw [Fin.prod_univ_succ]; simp [hd, Fin.succ_ne_zero]
  rw [this]; simp only [Function.comp_apply]; ring

/-- Fubini on the cube with continuity on the cube only. -/
theorem integral_cube_succ' {q : ℕ} (g : ℝ → (Fin q → ℝ) → ℂ)
    (hg : ContinuousOn (fun p : ℝ × (Fin q → ℝ) => g p.1 p.2) (Icc (0 : ℝ) 1 ×ˢ cube q)) :
    ∫ v in cube (q + 1), g (v 0) (Fin.tail v) =
      ∫ θ in Icc (0 : ℝ) 1, ∫ x in cube q, g θ x := by
  set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (q + 1) => ℝ) 0 with he
  have hmp : MeasurePreserving e volume ((volume : Measure ℝ).prod (volume : Measure (Fin q → ℝ))) :=
    volume_preserving_piFinSuccAbove (fun _ : Fin (q + 1) => ℝ) 0
  have hev : ∀ v, e v = (v 0, Fin.tail v) := fun v => by
    simp [he, MeasurableEquiv.piFinSuccAbove_apply]
  set S : Set (ℝ × (Fin q → ℝ)) := Icc (0 : ℝ) 1 ×ˢ cube q with hS
  have hpre : cube (q + 1) = e ⁻¹' S := by
    ext v
    simp only [cube, mem_preimage, hev, hS, mem_prod, mem_Icc, Pi.le_def, Fin.forall_fin_succ,
      Pi.zero_apply, Pi.one_apply, Fin.tail]
    tauto
  have h1 := hmp.setIntegral_preimage_emb e.measurableEmbedding (fun p => g p.1 p.2) S
  simp only [hev] at h1
  rw [hpre, h1, hS, setIntegral_prod]
  exact hg.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)

theorem cons_mem_cube {q : ℕ} {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) {x : Fin q → ℝ} (hx : x ∈ cube q) :
    (Fin.cons θ x : Fin (q + 1) → ℝ) ∈ cube (q + 1) := by
  refine ⟨fun i => ?_, fun i => ?_⟩ <;> refine Fin.cases ?_ (fun j => ?_) i
  · exact hθ.1
  · exact hx.1 j
  · exact hθ.2
  · exact hx.2 j

/-- The period of one cube as an iterated integral. -/
theorem integral_perDens_lin {c : Cub (𝔇.q + 1) 𝔇.N} (hc : Differentiable ℝ c) {s' : ℂ}
    (hcont : ContinuousOn (fun v => 𝔇.perDens c s' v) (cube (𝔇.q + 1))) {α β : ℝ}
    (hαβ : ∀ θ ∈ Icc (0 : ℝ) 1, α * θ + β ∈ Icc (0 : ℝ) 1) :
    ∫ v in cube (𝔇.q + 1), 𝔇.perDens (c ∘ glin α β) s' v =
      ∫ θ in Icc (0 : ℝ) 1, (α : ℂ) * ∫ x in cube 𝔇.q, 𝔇.perDens c s' (Fin.cons (α * θ + β) x) := by
  have e1 : ∀ v, 𝔇.perDens (c ∘ glin α β) s' v =
      (fun θ x => (α : ℂ) * 𝔇.perDens c s' (Fin.cons (α * θ + β) x)) (v 0) (Fin.tail v) :=
    fun v => perDens_comp_lin hc α β s' v
  rw [show (fun v => 𝔇.perDens (c ∘ glin α β) s' v) = fun v =>
      (fun θ x => (α : ℂ) * 𝔇.perDens c s' (Fin.cons (α * θ + β) x)) (v 0) (Fin.tail v)
    from funext e1]
  rw [integral_cube_succ' (fun θ x => (α : ℂ) * 𝔇.perDens c s' (Fin.cons (α * θ + β) x))]
  · simp_rw [integral_const_mul]
  · refine continuousOn_const.mul (hcont.comp (by fun_prop) fun p hp => cons_mem_cube
      (hαβ p.1 hp.1) hp.2)

/-- **Two half-circles make a circle.** -/
theorem per_half {c : Cub (𝔇.q + 1) 𝔇.N} (hc : Differentiable ℝ c) {s' : ℂ}
    (hcont : ContinuousOn (fun v => 𝔇.perDens c s' v) (cube (𝔇.q + 1))) :
    (∫ v in cube (𝔇.q + 1), 𝔇.perDens (c ∘ glin (1 / 2) 0) s' v) -
      (∫ v in cube (𝔇.q + 1), 𝔇.perDens (c ∘ glin (-1 / 2) 1) s' v) =
      ∫ v in cube (𝔇.q + 1), 𝔇.perDens c s' v := by
  set F : ℝ → ℂ := fun θ => ∫ x in cube 𝔇.q, 𝔇.perDens c s' (Fin.cons θ x) with hF
  have hg : ContinuousOn (fun p : ℝ × (Fin 𝔇.q → ℝ) => 𝔇.perDens c s' (Fin.cons p.1 p.2))
      (Icc (0 : ℝ) 1 ×ˢ cube 𝔇.q) :=
    hcont.comp (by fun_prop) fun p hp => cons_mem_cube hp.1 hp.2
  have hFint : IntegrableOn F (Icc (0 : ℝ) 1) := by
    have h : IntegrableOn (fun p : ℝ × (Fin 𝔇.q → ℝ) => 𝔇.perDens c s' (Fin.cons p.1 p.2))
        (Icc (0 : ℝ) 1 ×ˢ cube 𝔇.q) ((volume : Measure ℝ).prod (volume : Measure (Fin 𝔇.q → ℝ))) :=
      hg.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    rw [IntegrableOn, ← Measure.prod_restrict] at h
    exact h.integral_prod_left
  have hfull : ∫ v in cube (𝔇.q + 1), 𝔇.perDens c s' v = ∫ θ in Icc (0 : ℝ) 1, F θ := by
    have := integral_cube_succ' (fun θ x => 𝔇.perDens c s' (Fin.cons θ x)) hg
    simp only [Fin.cons_self_tail] at this
    exact this
  have h1 := integral_perDens_lin hc hcont (α := 1 / 2) (β := 0) fun θ hθ =>
    ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  have h2 := integral_perDens_lin hc hcont (α := -1 / 2) (β := 1) fun θ hθ =>
    ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
  rw [h1, h2, hfull]
  simp only [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  have e1 : (∫ θ in (0 : ℝ)..1, ((1 / 2 : ℝ) : ℂ) *
      ∫ x in cube 𝔇.q, 𝔇.perDens c s' (Fin.cons (1 / 2 * θ + 0) x)) =
      ∫ θ in (0 : ℝ)..1 / 2, F θ := by
    rw [intervalIntegral.integral_const_mul]
    have : (fun θ : ℝ => ∫ x in cube 𝔇.q, 𝔇.perDens c s' (Fin.cons (1 / 2 * θ + 0) x)) =
        fun θ => F (θ / 2) := by
      funext θ; simp only [hF]; rw [show (1 / 2 * θ + 0) = θ / 2 by ring]
    rw [this, intervalIntegral.integral_comp_div F (two_ne_zero)]
    norm_num
    ring
  have e2 : (∫ θ in (0 : ℝ)..1, ((-1 / 2 : ℝ) : ℂ) *
      ∫ x in cube 𝔇.q, 𝔇.perDens c s' (Fin.cons (-1 / 2 * θ + 1) x)) =
      -∫ θ in (1 / 2 : ℝ)..1, F θ := by
    rw [intervalIntegral.integral_const_mul]
    have : (fun θ : ℝ => ∫ x in cube 𝔇.q, 𝔇.perDens c s' (Fin.cons (-1 / 2 * θ + 1) x)) =
        fun θ => F (1 - θ / 2) := by
      funext θ; simp only [hF]; rw [show (-1 / 2 * θ + 1) = 1 - θ / 2 by ring]
    rw [this, intervalIntegral.integral_comp_sub_div F (two_ne_zero)]
    norm_num
    ring
  rw [e1, e2, sub_neg_eq_add, intervalIntegral.integral_add_adjacent_intervals]
  · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).2
      ((hFint.mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc le_rfl (by norm_num)))))
  · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).2
      ((hFint.mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc (by norm_num) le_rfl))))

end SemialgMoments.ArithVar.VarN.TubeOps
