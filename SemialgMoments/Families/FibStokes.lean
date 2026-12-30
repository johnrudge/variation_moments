module

public import SemialgMoments.Families.FibStokesForm

/-!
# Stokes' theorem for the residue form on a fibre

`fibPerC Z = Σ_c Z(c) ∫_{[0,1]^q} resDens c` is the integral of the residue form over a cubical
chain `Z` in a fibre `F_s` (no family in `s` needed).

**`fibPerC_bdry_eq_zero`**: if `e` is a smooth `(q+1)`-chain whose cubes map `[0,1]^{q+1}` into
`F_s ∩ Y` and avoid `∇_z U = 0`, then `fibPerC (∂e) = 0`.

Proof as in `LerayStokes`: the divergence theorem on `[0,1]^{q+1}` for the field built from
`c^* α`, whose divergence is `c^*(dα) = 0` (`extDeriv_α_eq_zero`).
-/

@[expose] public section
noncomputable section

open Set Filter Topology Matrix MeasureTheory
open scoped ContDiff

namespace SemialgMoments.ArithVar.VarN

open CubeDatum LerayCalc ExplLift

variable (𝔇 : CubeDatum)

/-- **The fibre period of a cubical chain.** -/
def fibPerC (Z : Chain 𝔇.q 𝔇.N) : ℂ := Z.sum fun c n => (n : ℂ) * ∫ x in cube 𝔇.q, resDens 𝔇 c x

theorem fibPerC_add (Z Z' : Chain 𝔇.q 𝔇.N) : fibPerC 𝔇 (Z + Z') = fibPerC 𝔇 Z + fibPerC 𝔇 Z' := by
  unfold fibPerC
  rw [Finsupp.sum_add_index']
  · intro c; simp
  · intro c n₁ n₂; push_cast; ring

theorem fibPerC_zero : fibPerC 𝔇 0 = 0 := by simp [fibPerC]

theorem fibPerC_single (c : Cub 𝔇.q 𝔇.N) (n : ℤ) :
    fibPerC 𝔇 (Finsupp.single c n) = n * ∫ x in cube 𝔇.q, resDens 𝔇 c x := by
  unfold fibPerC; rw [Finsupp.sum_single_index]; simp

theorem fibPerC_neg (Z : Chain 𝔇.q 𝔇.N) : fibPerC 𝔇 (-Z) = - fibPerC 𝔇 Z := by
  have := fibPerC_add 𝔇 Z (-Z)
  rw [add_neg_cancel, fibPerC_zero] at this
  linear_combination -this

theorem fibPerC_zsmul (n : ℤ) (Z : Chain 𝔇.q 𝔇.N) : fibPerC 𝔇 (n • Z) = n * fibPerC 𝔇 Z := by
  unfold fibPerC
  rw [Finsupp.sum_smul_index']
  · rw [Finsupp.sum, Finsupp.sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [smul_eq_mul, Int.cast_mul]; ring
  · intro c; simp

theorem fibPerC_sum {ι : Type*} (S : Finset ι) (Z : ι → Chain 𝔇.q 𝔇.N) :
    fibPerC 𝔇 (∑ i ∈ S, Z i) = ∑ i ∈ S, fibPerC 𝔇 (Z i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [fibPerC_zero]
  | insert a S ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, fibPerC_add, ih]

theorem det_cases_mul {q : ℕ} (t : ℂ) (v : Fin (q + 1) → ℂ) (C : Fin (q + 1) → Fin q → ℂ) :
    (Matrix.of fun i : Fin (q + 1) => Fin.cases (t * v i) (C i)).det =
      t * (Matrix.of fun i : Fin (q + 1) => Fin.cases (v i) (C i)).det := by
  set M : Matrix (Fin (q + 1)) (Fin (q + 1)) ℂ := Matrix.of fun i => Fin.cases (v i) (C i)
  have hu : ∀ w : Fin (q + 1) → ℂ, updateCol M 0 w = Matrix.of fun i => Fin.cases (w i) (C i) :=
    fun w => by
      ext i c
      refine Fin.cases ?_ (fun j => ?_) c
      · simp [updateCol_apply]
      · simp [updateCol_apply, M, Fin.succ_ne_zero]
  have e : (Matrix.of fun i : Fin (q + 1) => Fin.cases (t * v i) (C i)) = updateCol M 0 (t • v) := by
    rw [hu]; rfl
  rw [e, det_updateCol_smul, hu v]

namespace FibStokes

section cube

variable {𝔇} (c : Cub (𝔇.q + 1) 𝔇.N)

/-- The pull-back `c^* α`. -/
def η (x : Fin (𝔇.q + 1) → ℝ) : (Fin (𝔇.q + 1) → ℝ) [⋀^Fin 𝔇.q]→L[ℝ] ℂ :=
  (α 𝔇 (c x)).compContinuousLinearMap (fderiv ℝ c x)

theorem η_apply (x : Fin (𝔇.q + 1) → ℝ) (u : Fin 𝔇.q → Fin (𝔇.q + 1) → ℝ) :
    η c x u = (Matrix.of fun k : Fin (𝔇.q + 1) =>
      Fin.cases (hvec 𝔇 (c x) k) (fun j => fderiv ℝ c x (u j) (Fin.castAdd 𝔇.k k))).det := by
  simp only [η, ContinuousAlternatingMap.compContinuousLinearMap_apply, α_apply]
  rfl

/-- The components of the divergence-theorem field. -/
def fc (i : Fin (𝔇.q + 1)) (x : Fin (𝔇.q + 1) → ℝ) : ℂ :=
  (-1 : ℂ) ^ (i : ℕ) * η c x (Fin.removeNth i (LerayStokes.stdB (𝔇.q + 1)))

variable {c}

theorem fc_insertNth (hc : ContDiff ℝ 2 c) (i : Fin (𝔇.q + 1)) (ε : ℝ)
    (x : Fin 𝔇.q → ℝ) :
    fc c i (Fin.insertNth i ε x) = (-1 : ℂ) ^ (i : ℕ) * resDens 𝔇 (face i ε c) x := by
  rw [fc, η_apply, resDens]
  congr 1
  simp only [hvec]
  rw [det_cases_mul]
  congr 2
  ext k j
  refine Fin.cases ?_ (fun j => ?_) j
  · simp [face]
  · have hcomp : HasFDerivAt (fun x' => c (Fin.insertNth i ε x'))
        ((fderiv ℝ c (Fin.insertNth i ε x)).comp (LerayStokes.Lins i)) x :=
      (((hc.differentiable (by simp))) _).hasFDerivAt.comp x (LerayStokes.hasFDerivAt_insertNth i ε x)
    simp only [Matrix.of_apply, Fin.cases_succ, CubeDatum.z, face]
    rw [fderiv_coord hcomp.differentiableAt, hcomp.fderiv]
    simp only [ContinuousLinearMap.comp_apply, LerayStokes.Lins_single]
    rfl

theorem differentiableAt_η (hc : ContDiff ℝ 2 c) {x : Fin (𝔇.q + 1) → ℝ}
    (hG : c x ∈ G 𝔇) : DifferentiableAt ℝ (η c) x := by
  have hcd : DifferentiableAt ℝ c x := (hc.differentiable (by simp)) x
  have hfd : DifferentiableAt ℝ (fderiv ℝ c) x :=
    (hc.fderiv_right (m := 1) (by norm_cast)).differentiable (by simp) x
  exact ((differentiableAt_α 𝔇 hG).comp x hcd).continuousAlternatingMapCompContinuousLinearMap hfd

theorem differentiableAt_fc (hc : ContDiff ℝ 2 c) {x : Fin (𝔇.q + 1) → ℝ}
    (hG : c x ∈ G 𝔇) (i : Fin (𝔇.q + 1)) : DifferentiableAt ℝ (fc c i) x :=
  ((differentiableAt_η hc hG).continuousAlternatingMap_apply
    (fun _ => differentiableAt_const _)).const_mul _

/-- The divergence vanishes at interior points. -/
theorem div_eq_zero (hc : ContDiff ℝ 2 c) {x : Fin (𝔇.q + 1) → ℝ} {s : ℂ}
    (hY : ∀ᶠ x' in 𝓝 x, c x' ∈ 𝔇.Y ∧ MvPolynomial.eval (c x') 𝔇.U = s) (hG : c x ∈ G 𝔇) :
    ∑ i, fderiv ℝ (fc c i) x (Pi.single i 1) = 0 := by
  have hη := differentiableAt_η hc hG
  have key : extDeriv (η c) x (LerayStokes.stdB (𝔇.q + 1)) = ∑ i, fderiv ℝ (fc c i) x (Pi.single i 1) := by
    rw [extDeriv_apply hη]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show fc c i = fun x' => (-1 : ℂ) ^ (i : ℕ) * η c x' (Fin.removeNth i (LerayStokes.stdB _)) from rfl,
      fderiv_const_mul ((hη.continuousAlternatingMap_apply (fun _ => differentiableAt_const _)))]
    simp [zsmul_eq_mul, LerayStokes.stdB]
  rw [← key]
  have hcd : DifferentiableAt ℝ c x := (hc.differentiable (by simp)) x
  have hpull := extDeriv_pullback (f := c) (x := x) (r := 2)
    (differentiableAt_α 𝔇 hG) (hc.contDiffAt.of_le (by norm_cast)) (by simp)
  rw [show η c = fun x ↦ (α 𝔇 (c x)).compContinuousLinearMap (fderiv ℝ c x) from rfl, hpull,
    ContinuousAlternatingMap.compContinuousLinearMap_apply]
  refine extDeriv_α_eq_zero 𝔇 hY.self_of_nhds.1 hG _ (fun j i =>
    tangent_of_eventually_mem 𝔇 hcd (hY.mono fun _ h => h.1) _ i) fun j => ?_
  rw [Function.comp_apply, ← fderiv_eval_comp _ hcd]
  have : (fun x' => MvPolynomial.eval (c x') 𝔇.U) =ᶠ[𝓝 x] fun _ => s := hY.mono fun _ h => h.2
  rw [this.fderiv_eq]; simp

end cube

end FibStokes

open FibStokes in
/-- The fibre period of the boundary of one cube. -/
theorem fibPerC_bdryCube (c : Cub (𝔇.q + 1) 𝔇.N) :
    fibPerC 𝔇 (bdryCube c) = ∑ i : Fin (𝔇.q + 1), (-1 : ℂ) ^ (i : ℕ) *
      ((∫ x in cube 𝔇.q, resDens 𝔇 (face i 0 c) x) - ∫ x in cube 𝔇.q, resDens 𝔇 (face i 1 c) x) := by
  rw [bdryCube, fibPerC_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [fibPerC_zsmul, sub_eq_add_neg, fibPerC_add, fibPerC_neg, fibPerC_single, fibPerC_single]
  push_cast
  ring

open FibStokes in
/-- **Stokes on the fibre, one cube.** -/
theorem fibPerC_bdryCube_eq_zero (s : ℂ) (c : Cub (𝔇.q + 1) 𝔇.N) (hc : ContDiff ℝ 2 c)
    (hcube : ∀ x ∈ cube (𝔇.q + 1), c x ∈ 𝔇.Y ∧ MvPolynomial.eval (c x) 𝔇.U = s ∧
      gradSq 𝔇 (c x) ≠ 0) :
    fibPerC 𝔇 (bdryCube c) = 0 := by
  have hGc : ∀ x ∈ cube (𝔇.q + 1), c x ∈ G 𝔇 := fun x hx =>
    ⟨dJ_ne_of_mem_Y 𝔇 (hcube x hx).1, (hcube x hx).2.2⟩
  set B : Set (Fin (𝔇.q + 1) → ℝ) :=
    Set.pi univ fun i => Ioo ((0 : Fin (𝔇.q + 1) → ℝ) i) ((1 : Fin (𝔇.q + 1) → ℝ) i) with hB
  have hBo : IsOpen B := isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo
  have hBc : B ⊆ cube (𝔇.q + 1) := fun x hx =>
    ⟨fun i => (hx i (mem_univ _)).1.le, fun i => (hx i (mem_univ _)).2.le⟩
  have hBdiv : ∀ x ∈ B, ∑ i, fderiv ℝ (fc c i) x (Pi.single i 1) = 0 := fun x hx =>
    div_eq_zero hc (Filter.eventually_of_mem (hBo.mem_nhds hx) fun x' hx' =>
      ⟨(hcube x' (hBc hx')).1, (hcube x' (hBc hx')).2.1⟩) (hGc x (hBc hx))
  have hset : B =ᵐ[volume] Icc (0 : Fin (𝔇.q + 1) → ℝ) 1 := Measure.univ_pi_Ioo_ae_eq_Icc
  have hae : (fun x => ∑ i, fderiv ℝ (fc c i) x (Pi.single i 1)) =ᵐ[volume.restrict
      (Icc (0 : Fin (𝔇.q + 1) → ℝ) 1)] 0 := by
    rw [← Measure.restrict_congr_set hset]
    exact (ae_restrict_iff' hBo.measurableSet).2 (Eventually.of_forall hBdiv)
  have hfc : Continuous (fderiv ℝ c) := hc.continuous_fderiv (by simp)
  have hh : ∀ k, ContinuousOn (fun x => hvec 𝔇 (c x) k) (Icc 0 1) := fun k =>
    ((continuous_apply k).comp_continuousOn (contDiffOn_hvec 𝔇).continuousOn).comp
      hc.continuous.continuousOn hGc
  have Hc : ∀ i, ContinuousOn (fc c i) (Icc 0 1) := by
    intro i
    have hent : ∀ k j, ContinuousOn (fun x => (Matrix.of fun k : Fin (𝔇.q + 1) =>
        Fin.cases (hvec 𝔇 (c x) k) (fun j => fderiv ℝ c x (Fin.removeNth i (LerayStokes.stdB (𝔇.q + 1)) j)
          (Fin.castAdd 𝔇.k k))) k j) (Icc 0 1) := by
      intro k j
      refine Fin.cases ?_ (fun j => ?_) j
      · simpa using hh k
      · simp only [Matrix.of_apply, Fin.cases_succ]
        exact ((continuous_apply _).comp (hfc.clm_apply continuous_const)).continuousOn
    have hdet : ContinuousOn (fun x => (Matrix.of fun k : Fin (𝔇.q + 1) =>
        Fin.cases (hvec 𝔇 (c x) k) (fun j => fderiv ℝ c x (Fin.removeNth i (LerayStokes.stdB (𝔇.q + 1)) j)
          (Fin.castAdd 𝔇.k k))).det) (Icc 0 1) := by
      simp only [Matrix.det_apply']
      exact continuousOn_finsetSum _ fun σ _ => continuousOn_const.mul
        (continuousOn_finsetProd _ fun k _ => hent _ _)
    refine ((continuousOn_const (c := (-1 : ℂ) ^ (i : ℕ))).mul hdet).congr fun x _ => ?_
    rw [fc, η_apply]
    rfl
  have Hd : ∀ x ∈ B \ (∅ : Set (Fin (𝔇.q + 1) → ℝ)), ∀ i,
      HasFDerivAt (fc c i) (fderiv ℝ (fc c i) x) x := fun x hx i =>
    (differentiableAt_fc hc (hGc x (hBc hx.1)) i).hasFDerivAt
  have Hi : IntegrableOn (fun x => ∑ i, fderiv ℝ (fc c i) x (Pi.single i 1))
      (Icc (0 : Fin (𝔇.q + 1) → ℝ) 1) :=
    (integrable_zero _ _ _).congr hae.symm
  have hdiv := integral_divergence_of_hasFDerivAt_off_countable' (0 : Fin (𝔇.q + 1) → ℝ) 1
    zero_le_one (fc c) (fun i x => fderiv ℝ (fc c i) x) ∅ countable_empty Hc Hd Hi
  rw [integral_congr_ae hae] at hdiv
  simp only [Pi.zero_apply, integral_zero] at hdiv
  rw [fibPerC_bdryCube]
  have hface : ∀ i : Fin (𝔇.q + 1), Icc ((0 : Fin (𝔇.q + 1) → ℝ) ∘ i.succAbove)
      ((1 : Fin (𝔇.q + 1) → ℝ) ∘ i.succAbove) = cube 𝔇.q := fun _ => rfl
  simp only [hface, Pi.one_apply, fc_insertNth hc, integral_const_mul] at hdiv
  rw [← neg_eq_zero, ← Finset.sum_neg_distrib, hdiv]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- **Stokes on the fibre**: the fibre period of the boundary of a smooth chain in `F_s ∩ Y`
(off `∇_z U = 0`) vanishes. -/
theorem fibPerC_bdry_eq_zero (s : ℂ) (e : Chain (𝔇.q + 1) 𝔇.N)
    (he : ∀ c ∈ e.support, ContDiff ℝ 2 c ∧ ∀ x ∈ cube (𝔇.q + 1),
      c x ∈ 𝔇.Y ∧ MvPolynomial.eval (c x) 𝔇.U = s ∧ gradSq 𝔇 (c x) ≠ 0) :
    fibPerC 𝔇 (bdry e) = 0 := by
  have hb : bdry e = ∑ c ∈ e.support, e c • bdryCube c := by
    simp [bdry, Finsupp.liftAddHom_apply, Finsupp.sum]
  rw [hb, fibPerC_sum]
  refine Finset.sum_eq_zero fun c hc => ?_
  rw [fibPerC_zsmul, fibPerC_bdryCube_eq_zero 𝔇 s c (he c hc).1 (he c hc).2, mul_zero]

end SemialgMoments.ArithVar.VarN
