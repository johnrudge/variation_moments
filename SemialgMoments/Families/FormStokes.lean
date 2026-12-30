module

public import SemialgMoments.New.ArithVarNLerayStokes

/-!
# Stokes' theorem on cubes for arbitrary smooth forms

For a real `q`-form `ρ : ℂ^N → Alt^q_ℝ(ℂ^N; ℂ)` and a cube `c : ℝ^q → ℂ^N`, `fDens ρ c x` is the
coefficient of `c^*ρ` at `x` and `fPer ρ Z` the integral of `ρ` over a cubical chain.

**`fPer_bdryCube_eq_zero`**: if `c` is a smooth `(q+1)`-cube, `ρ` is `C¹` near `c([0,1]^{q+1})`
and `dρ` vanishes on the derivative frames of `c` at interior points, then `∫_{∂c} ρ = 0`.
-/

@[expose] public section
noncomputable section

open Filter Topology Metric Set MeasureTheory

namespace SemialgMoments.ArithVar.VarN

namespace FormStokes

open LerayStokes

variable {q N : ℕ}

/-- A real `q`-form on `ℂ^N` with complex values. -/
abbrev Form (q N : ℕ) : Type := (Fin N → ℂ) → (Fin N → ℂ) [⋀^Fin q]→L[ℝ] ℂ

/-- The coefficient of `c^*ρ` at `x`. -/
def fDens (ρ : Form q N) (c : Cub q N) (x : Fin q → ℝ) : ℂ :=
  ρ (c x) fun j => fderiv ℝ c x (Pi.single j 1)

/-- `∫_Z ρ`. -/
def fPer (ρ : Form q N) (Z : Chain q N) : ℂ :=
  Z.sum fun c n => (n : ℂ) * ∫ x in cube q, fDens ρ c x

theorem fPer_add (ρ : Form q N) (Z Z' : Chain q N) : fPer ρ (Z + Z') = fPer ρ Z + fPer ρ Z' := by
  unfold fPer
  rw [Finsupp.sum_add_index']
  · intro c; simp
  · intro c a b; push_cast; ring

theorem fPer_zero (ρ : Form q N) : fPer ρ 0 = 0 := by simp [fPer]

theorem fPer_single (ρ : Form q N) (c : Cub q N) (n : ℤ) :
    fPer ρ (Finsupp.single c n) = n * ∫ x in cube q, fDens ρ c x := by
  unfold fPer; rw [Finsupp.sum_single_index]; simp

theorem fPer_neg (ρ : Form q N) (Z : Chain q N) : fPer ρ (-Z) = - fPer ρ Z := by
  have := fPer_add ρ Z (-Z)
  rw [add_neg_cancel, fPer_zero] at this
  linear_combination -this

theorem fPer_sub (ρ : Form q N) (Z Z' : Chain q N) : fPer ρ (Z - Z') = fPer ρ Z - fPer ρ Z' := by
  rw [sub_eq_add_neg, fPer_add, fPer_neg, ← sub_eq_add_neg]

theorem fPer_sum {ι : Type*} (ρ : Form q N) (S : Finset ι) (Z : ι → Chain q N) :
    fPer ρ (∑ i ∈ S, Z i) = ∑ i ∈ S, fPer ρ (Z i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [fPer_zero]
  | insert a S ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, fPer_add, ih]

theorem fPer_zsmul (ρ : Form q N) (n : ℤ) (Z : Chain q N) : fPer ρ (n • Z) = n * fPer ρ Z := by
  induction Z using Finsupp.induction_linear with
  | zero => simp [fPer_zero]
  | add a b ha hb => rw [smul_add, fPer_add, fPer_add, ha, hb]; ring
  | single c m => rw [Finsupp.smul_single, fPer_single, fPer_single]; simp only [smul_eq_mul, Int.cast_mul]; ring

section cube

variable (ρ : Form q N) (c : Cub (q + 1) N)

/-- The pull-back `c^*ρ`. -/
def ηF (x : Fin (q + 1) → ℝ) : (Fin (q + 1) → ℝ) [⋀^Fin q]→L[ℝ] ℂ :=
  (ρ (c x)).compContinuousLinearMap (fderiv ℝ c x)

/-- The components of the divergence-theorem field. -/
def fcF (i : Fin (q + 1)) (x : Fin (q + 1) → ℝ) : ℂ :=
  (-1 : ℂ) ^ (i : ℕ) * ηF ρ c x (Fin.removeNth i (stdB (q + 1)))

end cube

section cube2

variable {ρ : Form q N} {c : Cub (q + 1) N}

theorem fc_insertNth (hc : ContDiff ℝ (⊤ : ℕ∞) c) (i : Fin (q + 1)) (ε : ℝ)
    (x : Fin q → ℝ) :
    fcF ρ c i (Fin.insertNth i ε x) = (-1 : ℂ) ^ (i : ℕ) * fDens ρ (face i ε c) x := by
  rw [fcF, fDens, ηF, ContinuousAlternatingMap.compContinuousLinearMap_apply]
  congr 2
  funext j
  have hcomp : HasFDerivAt (fun x' => c (Fin.insertNth i ε x'))
      ((fderiv ℝ c (Fin.insertNth i ε x)).comp (Lins i)) x :=
    ((hc.differentiable (by simp)) _).hasFDerivAt.comp x (hasFDerivAt_insertNth i ε x)
  rw [show face i ε c = fun x' => c (Fin.insertNth i ε x') from rfl, hcomp.fderiv]
  simp only [ContinuousLinearMap.comp_apply, Lins_single, Function.comp_apply, Fin.removeNth,
    stdB]

theorem differentiableAt_η (hc : ContDiff ℝ (⊤ : ℕ∞) c) {x : Fin (q + 1) → ℝ}
    (hρ : DifferentiableAt ℝ ρ (c x)) : DifferentiableAt ℝ (ηF ρ c) x := by
  have hcd : DifferentiableAt ℝ c x := hc.differentiable (by simp) x
  have hfd : DifferentiableAt ℝ (fderiv ℝ c) x :=
    (hc.fderiv_right (m := 1) (by norm_cast)).differentiable (by simp) x
  exact (hρ.comp x hcd).continuousAlternatingMapCompContinuousLinearMap hfd

theorem differentiableAt_fc (hc : ContDiff ℝ (⊤ : ℕ∞) c) {x : Fin (q + 1) → ℝ}
    (hρ : DifferentiableAt ℝ ρ (c x)) (i : Fin (q + 1)) : DifferentiableAt ℝ (fcF ρ c i) x :=
  ((differentiableAt_η hc hρ).continuousAlternatingMap_apply
    (fun _ => differentiableAt_const _)).const_mul _

/-- The divergence of the field is `dρ` on the frame of `c`. -/
theorem div_eq (hc : ContDiff ℝ (⊤ : ℕ∞) c) {x : Fin (q + 1) → ℝ}
    (hρ : DifferentiableAt ℝ ρ (c x)) :
    ∑ i, fderiv ℝ (fcF ρ c i) x (Pi.single i 1) =
      extDeriv ρ (c x) fun j => fderiv ℝ c x (Pi.single j 1) := by
  have hη := differentiableAt_η hc hρ
  have key : extDeriv (ηF ρ c) x (stdB (q + 1)) =
      ∑ i, fderiv ℝ (fcF ρ c i) x (Pi.single i 1) := by
    rw [extDeriv_apply hη]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show fcF ρ c i = fun x' => (-1 : ℂ) ^ (i : ℕ) * ηF ρ c x' (Fin.removeNth i (stdB _))
      from rfl, fderiv_const_mul ((hη.continuousAlternatingMap_apply
        (fun _ => differentiableAt_const _)))]
    simp [zsmul_eq_mul, stdB]
  rw [← key]
  have hpull := extDeriv_pullback (ω := ρ) (f := c) (x := x) (r := 2)
    hρ (hc.contDiffAt.of_le (by norm_cast)) (by simp)
  rw [show ηF ρ c = fun x ↦ (ρ (c x)).compContinuousLinearMap (fderiv ℝ c x) from rfl, hpull,
    ContinuousAlternatingMap.compContinuousLinearMap_apply]
  rfl

end cube2

/-- `∫_{∂c} ρ` as a sum over faces. -/
theorem fPer_bdryCube (ρ : Form q N) (c : Cub (q + 1) N) :
    fPer ρ (bdryCube c) = ∑ i : Fin (q + 1), (-1 : ℂ) ^ (i : ℕ) *
      ((∫ x in cube q, fDens ρ (face i 0 c) x) - ∫ x in cube q, fDens ρ (face i 1 c) x) := by
  rw [bdryCube, fPer_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [fPer_zsmul, sub_eq_add_neg, fPer_add, fPer_neg, fPer_single, fPer_single]
  push_cast
  ring

/-- **Stokes for one cube.** -/
theorem fPer_bdryCube_eq_zero (ρ : Form q N) (c : Cub (q + 1) N) (hc : ContDiff ℝ (⊤ : ℕ∞) c)
    {W : Set (Fin N → ℂ)} (hW : IsOpen W) (hρ : ContDiffOn ℝ 1 ρ W)
    (hcW : ∀ x ∈ cube (q + 1), c x ∈ W)
    (hclosed : ∀ x ∈ Set.pi univ (fun _ : Fin (q + 1) => Ioo (0 : ℝ) 1),
      extDeriv ρ (c x) (fun j => fderiv ℝ c x (Pi.single j 1)) = 0) :
    fPer ρ (bdryCube c) = 0 := by
  have hρd : ∀ y ∈ W, DifferentiableAt ℝ ρ y := fun y hy =>
    ((hρ.differentiableOn one_ne_zero) y hy).differentiableAt (hW.mem_nhds hy)
  set B : Set (Fin (q + 1) → ℝ) :=
    Set.pi univ fun i => Ioo ((0 : Fin (q + 1) → ℝ) i) ((1 : Fin (q + 1) → ℝ) i) with hB
  have hBo : IsOpen B := isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo
  have hBc : B ⊆ cube (q + 1) := fun x hx =>
    ⟨fun i => (hx i (mem_univ _)).1.le, fun i => (hx i (mem_univ _)).2.le⟩
  have hBdiv : ∀ x ∈ B, ∑ i, fderiv ℝ (fcF ρ c i) x (Pi.single i 1) = 0 := fun x hx => by
    rw [div_eq hc (hρd _ (hcW x (hBc hx)))]
    exact hclosed x hx
  have hset : B =ᵐ[volume] Icc (0 : Fin (q + 1) → ℝ) 1 := Measure.univ_pi_Ioo_ae_eq_Icc
  have hae : (fun x => ∑ i, fderiv ℝ (fcF ρ c i) x (Pi.single i 1)) =ᵐ[volume.restrict
      (Icc (0 : Fin (q + 1) → ℝ) 1)] 0 := by
    rw [← Measure.restrict_congr_set hset]
    exact (ae_restrict_iff' hBo.measurableSet).2 (Eventually.of_forall hBdiv)
  have hfc : Continuous (fderiv ℝ c) := hc.continuous_fderiv (by simp)
  have hρc : ContinuousOn (fun x => ρ (c x)) (Icc 0 1) :=
    hρ.continuousOn.comp hc.continuous.continuousOn fun x hx => hcW x hx
  have Hc : ∀ i, ContinuousOn (fcF ρ c i) (Icc 0 1) := fun i x hx =>
    (differentiableAt_fc hc (hρd _ (hcW x hx)) i).continuousAt.continuousWithinAt
  have Hd : ∀ x ∈ B \ (∅ : Set (Fin (q + 1) → ℝ)), ∀ i,
      HasFDerivAt (fcF ρ c i) (fderiv ℝ (fcF ρ c i) x) x := fun x hx i =>
    (differentiableAt_fc hc (hρd _ (hcW x (hBc hx.1))) i).hasFDerivAt
  have Hi : IntegrableOn (fun x => ∑ i, fderiv ℝ (fcF ρ c i) x (Pi.single i 1))
      (Icc (0 : Fin (q + 1) → ℝ) 1) :=
    (integrable_zero _ _ _).congr hae.symm
  have hdiv := integral_divergence_of_hasFDerivAt_off_countable' (0 : Fin (q + 1) → ℝ) 1
    zero_le_one (fcF ρ c) (fun i x => fderiv ℝ (fcF ρ c i) x) ∅ countable_empty Hc Hd Hi
  rw [integral_congr_ae hae] at hdiv
  simp only [Pi.zero_apply, integral_zero] at hdiv
  rw [fPer_bdryCube]
  have hface : ∀ i : Fin (q + 1), Icc ((0 : Fin (q + 1) → ℝ) ∘ i.succAbove)
      ((1 : Fin (q + 1) → ℝ) ∘ i.succAbove) = cube q := fun _ => rfl
  simp only [hface, Pi.one_apply, fc_insertNth hc, integral_const_mul] at hdiv
  rw [← neg_eq_zero, ← Finset.sum_neg_distrib, hdiv]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- **Stokes for chains.** -/
theorem fPer_bdry_eq_zero (ρ : Form q N) (e : Chain (q + 1) N)
    {W : Set (Fin N → ℂ)} (hW : IsOpen W) (hρ : ContDiffOn ℝ 1 ρ W)
    (he : ∀ c ∈ e.support, ContDiff ℝ (⊤ : ℕ∞) c ∧ (∀ x ∈ cube (q + 1), c x ∈ W) ∧
      ∀ x ∈ Set.pi univ (fun _ : Fin (q + 1) => Ioo (0 : ℝ) 1),
        extDeriv ρ (c x) (fun j => fderiv ℝ c x (Pi.single j 1)) = 0) :
    fPer ρ (bdry e) = 0 := by
  have hb : bdry e = ∑ c ∈ e.support, e c • bdryCube c := by
    simp [bdry, Finsupp.liftAddHom_apply, Finsupp.sum]
  rw [hb, fPer_sum]
  refine Finset.sum_eq_zero fun c hc => ?_
  rw [fPer_zsmul, fPer_bdryCube_eq_zero ρ c (he c hc).1 hW hρ (he c hc).2.1 (he c hc).2.2,
    mul_zero]

end FormStokes

end SemialgMoments.ArithVar.VarN
