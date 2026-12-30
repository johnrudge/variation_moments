module

public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.ContinuousMap.Units
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.MeasureTheory.Integral.TorusIntegral

/-!
# Towards Osgood's lemma (step 3 of Lemma lift, `p ≥ 2`)

* `clm_circleIntegral`: continuous linear maps commute with circle integrals.
* **`analyticOn_curry`**: if `F(z, w)` is continuous on `closedBall c R × K` (`K` compact) and
  holomorphic in `z` on `ball c R` for each `w`, then `z ↦ F(z, ·) ∈ C(K, ℂ)` is analytic on
  `ball c R`, as a Banach-space-valued function.
-/

@[expose] public section
noncomputable section

open Set Metric Real Complex

namespace SemialgMoments.Families.Osgood

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

theorem clm_circleIntegral (L : E →L[ℂ] F) {f : ℂ → E} {c : ℂ} {R : ℝ}
    (hf : CircleIntegrable f c R) :
    L (∮ z in C(c, R), f z) = ∮ z in C(c, R), L (f z) := by
  have hi : IntervalIntegrable (fun θ : ℝ => deriv (circleMap c R) θ • f (circleMap c R θ))
      MeasureTheory.volume 0 (2 * π) := by
    simp only [deriv_circleMap]
    exact IntervalIntegrable.continuousOn_smul (g := fun θ => f (circleMap c R θ)) hf
      ((continuous_circleMap 0 R).mul continuous_const).continuousOn
  simp only [circleIntegral]
  rw [← L.intervalIntegral_comp_comm hi]
  simp [map_smul]

variable {K : Type*} [TopologicalSpace K] [CompactSpace K]

theorem analyticOn_curry {F : ℂ → K → ℂ} {c : ℂ} {R : ℝ} (hR : 0 < R)
    (hcont : ContinuousOn (fun p : ℂ × K => F p.1 p.2) (closedBall c R ×ˢ univ))
    (hhol : ∀ w, DifferentiableOn ℂ (fun z => F z w) (ball c R)) :
    ∃ G : ℂ → C(K, ℂ), AnalyticOnNhd ℂ G (ball c R) ∧ ∀ z ∈ ball c R, ∀ w, G z w = F z w := by
  classical
  -- the slices as continuous maps
  have hsl : ∀ z ∈ closedBall c R, Continuous (F z) := fun z hz =>
    continuous_iff_continuousAt.2 fun w =>
      ((hcont (z, w) ⟨hz, mem_univ _⟩).comp (Continuous.prodMk_right z).continuousWithinAt
        (fun w' _ => ⟨hz, mem_univ _⟩)).continuousAt
        (Filter.univ_mem)
  let Gc : ℂ → C(K, ℂ) := fun z => if hz : z ∈ closedBall c R then ⟨F z, hsl z hz⟩ else 0
  have hGc : ContinuousOn Gc (closedBall c R) := by
    let H : C(closedBall c R × K, ℂ) := ⟨fun p => F p.1 p.2,
      hcont.comp_continuous ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
        fun p => ⟨p.1.2, mem_univ _⟩⟩
    have hc : Continuous fun z : closedBall c R => Gc z := by
      have : (fun z : closedBall c R => Gc z) = H.curry := by
        funext z; ext w
        change Gc (z : ℂ) w = F z.1 w
        simp only [Gc, dite_eq_left z.2]; rfl
      rw [this]; exact H.curry.continuous
    exact continuousOn_iff_continuous_domRestrict.2 hc
  set R' : NNReal := ⟨R, hR.le⟩
  have hint : CircleIntegrable Gc c R' :=
    (hGc.mono sphere_subset_closedBall).circleIntegrable hR.le
  have hps := hasFPowerSeriesOn_cauchy_integral hint (show 0 < R' from hR)
  refine ⟨fun z => (2 * π * I : ℂ)⁻¹ • ∮ ζ in C(c, R'), (ζ - z)⁻¹ • Gc ζ, fun z hz => ?_, ?_⟩
  · exact hps.analyticAt_of_mem (by rw [Metric.eball_coe]; exact hz)
  · intro z hz w
    have hint' : CircleIntegrable (fun ζ => (ζ - z)⁻¹ • Gc ζ) c R' :=
      hint.continuousOn_smul ((continuousOn_id.sub continuousOn_const).inv₀ fun ζ hζ =>
        sub_ne_zero.2 (by
          rintro rfl
          have hRR : |(R' : ℝ)| = R := abs_of_pos hR
          simp only [mem_sphere, mem_ball, dist_eq_norm, id, hRR] at hζ hz
          linarith))
    have h1 := clm_circleIntegral (ContinuousMap.evalCLM ℂ w) hint'
    change ContinuousMap.evalCLM ℂ w ((2 * π * I : ℂ)⁻¹ • ∮ ζ in C(c, R'), (ζ - z)⁻¹ • Gc ζ) = _
    rw [map_smul, h1]
    have hDC : DiffContOnCl ℂ (fun ζ => F ζ w) (ball c R) := by
      refine ⟨hhol w, ?_⟩
      rw [closure_ball c hR.ne']
      exact hcont.comp (continuous_id.prodMk continuous_const).continuousOn
        fun ζ hζ => ⟨hζ, mem_univ _⟩
    have hcf := hDC.two_pi_i_inv_smul_circleIntegral_sub_inv_smul hz
    rw [← hcf]
    simp only [R', NNReal.coe_mk]
    congr 1
    refine circleIntegral.integral_congr hR.le fun ζ hζ => ?_
    have hζ' : dist ζ c ≤ R := mem_closedBall.1 (sphere_subset_closedBall hζ)
    simp only [Gc, mem_closedBall, dite_eq_left hζ']
    rfl

section Kernel

variable {n : ℕ} (c : Fin n → ℂ) (R : Fin n → ℝ)

/-- The distinguished boundary torus `T = ∏ sphere (c j) (R j)`. -/
def torusSet : Set (Fin n → ℂ) := {ζ | ∀ j, ζ j ∈ sphere (c j) (R j)}

theorem isCompact_torusSet : IsCompact (torusSet c R) := by
  have : torusSet c R = Set.pi univ fun j => sphere (c j) (R j) := by
    ext ζ; simp [torusSet]
  rw [this]; exact isCompact_univ_pi fun j => isCompact_sphere _ _

instance : CompactSpace (torusSet c R) := isCompact_iff_compactSpace.1 (isCompact_torusSet c R)

/-- The coordinate `ζ ↦ ζ j` on `T`. -/
def coordT (j : Fin n) : C(torusSet c R, ℂ) :=
  ⟨fun ζ => ζ.1 j, (continuous_apply j).comp continuous_subtype_val⟩

/-- `ζ ↦ (ζ j - t)⁻¹` as an element of `C(T, ℂ)`. -/
def kfac (j : Fin n) (t : ℂ) : C(torusSet c R, ℂ) :=
  Ring.inverse (coordT c R j - algebraMap ℂ _ t)

variable {c R}

theorem isUnit_kfac {j : Fin n} {t : ℂ} (ht : t ∈ ball (c j) (R j)) :
    IsUnit (coordT c R j - algebraMap ℂ C(torusSet c R, ℂ) t) := by
  rw [ContinuousMap.isUnit_iff_forall_ne_zero]
  intro ζ h
  have hζ := ζ.2 j
  simp only [ContinuousMap.sub_apply, coordT, ContinuousMap.coe_mk, algebraMap_apply,
    Algebra.algebraMap_self, RingHom.id_apply, ContinuousMap.coe_one, Pi.one_apply,
    smul_eq_mul, mul_one, sub_eq_zero] at h
  rw [mem_sphere] at hζ; rw [mem_ball] at ht
  rw [h] at hζ; linarith

theorem kfac_apply {j : Fin n} {t : ℂ} (ht : t ∈ ball (c j) (R j)) (ζ : torusSet c R) :
    kfac c R j t ζ = (ζ.1 j - t)⁻¹ := by
  have hu := isUnit_kfac ht
  have h1 := Ring.mul_inverse_cancel _ hu
  have h2 := congrArg (fun f : C(torusSet c R, ℂ) => f ζ) h1
  simp only [ContinuousMap.mul_apply, ContinuousMap.one_apply] at h2
  have hv : (coordT c R j - algebraMap ℂ C(torusSet c R, ℂ) t) ζ = ζ.1 j - t := by
    simp [coordT, algebraMap_apply]
  rw [hv] at h2
  exact eq_inv_of_mul_eq_one_right h2

theorem analyticAt_kfac {j : Fin n} {t : ℂ} (ht : t ∈ ball (c j) (R j)) :
    AnalyticAt ℂ (kfac c R j) t := by
  have hu := isUnit_kfac ht
  have hinv := analyticAt_inverse (𝕜 := ℂ) hu.unit
  rw [hu.unit_spec] at hinv
  have hlin : AnalyticAt ℂ (fun s : ℂ => coordT c R j - algebraMap ℂ C(torusSet c R, ℂ) s) t := by
    simp_rw [Algebra.algebraMap_eq_smul_one]
    exact analyticAt_const.sub (analyticAt_id.smul analyticAt_const)
  exact AnalyticAt.comp (g := Ring.inverse)
    (f := fun s => coordT c R j - algebraMap ℂ C(torusSet c R, ℂ) s) hinv hlin

/-- The Cauchy kernel `w ↦ (ζ ↦ ∏ⱼ (ζⱼ - wⱼ)⁻¹)` in `C(T, ℂ)`. -/
def cker (c : Fin n → ℂ) (R : Fin n → ℝ) (w : Fin n → ℂ) : C(torusSet c R, ℂ) :=
  ∏ j, kfac c R j (w j)

theorem analyticAt_cker {w : Fin n → ℂ} (hw : ∀ j, w j ∈ ball (c j) (R j)) :
    AnalyticAt ℂ (cker c R) w := by
  unfold cker
  refine Finset.univ.analyticAt_fun_prod fun j _ => ?_
  exact AnalyticAt.comp (g := kfac c R j) (f := fun w : Fin n → ℂ => w j) (analyticAt_kfac (hw j))
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) j).analyticAt w)

theorem cker_apply {w : Fin n → ℂ} (hw : ∀ j, w j ∈ ball (c j) (R j)) (ζ : torusSet c R) :
    cker c R w ζ = ∏ j, (ζ.1 j - w j)⁻¹ := by
  simp only [cker, ContinuousMap.coe_prod, Finset.prod_apply]
  exact Finset.prod_congr rfl fun j _ => kfac_apply (hw j) ζ

end Kernel

section CauchyTorus

/-- The closed polydisc. -/
def cpoly {n : ℕ} (c : Fin n → ℂ) (R : Fin n → ℝ) : Set (Fin n → ℂ) :=
  {ζ | ∀ j, ζ j ∈ closedBall (c j) (R j)}

theorem torusMap_mem_torusSet {n : ℕ} (c : Fin n → ℂ) {R : Fin n → ℝ} (hR : ∀ j, 0 ≤ R j)
    (θ : Fin n → ℝ) : torusMap c R θ ∈ torusSet c R := fun j => by
  simp [torusMap, mem_sphere, dist_eq_norm, abs_of_nonneg (hR j)]

theorem torusIntegrable_of_continuousOn {n : ℕ} {c : Fin n → ℂ} {R : Fin n → ℝ}
    (hR : ∀ j, 0 ≤ R j) {f : (Fin n → ℂ) → ℂ} (hf : ContinuousOn f (torusSet c R)) :
    TorusIntegrable f c R := by
  refine ContinuousOn.integrableOn_compact isCompact_Icc ?_
  refine hf.comp_continuous ?_ (fun θ => torusMap_mem_torusSet c hR θ) |>.continuousOn
  exact continuous_pi fun j => continuous_const.add
    (continuous_const.mul (Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp (continuous_apply j)).mul continuous_const)))

theorem torusSet_subset_cpoly {n : ℕ} (c : Fin n → ℂ) (R : Fin n → ℝ) :
    torusSet c R ⊆ cpoly c R := fun _ h j => sphere_subset_closedBall (h j)

/-- **Iterated Cauchy formula** on a polydisc, for continuous separately holomorphic `F`. -/
theorem cauchy_torus : ∀ (n : ℕ) (c : Fin n → ℂ) (R : Fin n → ℝ), (∀ j, 0 < R j) →
    ∀ (F : (Fin n → ℂ) → ℂ), ContinuousOn F (cpoly c R) →
    (∀ ζ ∈ cpoly c R, ∀ j, DifferentiableOn ℂ (fun t => F (Function.update ζ j t))
      (ball (c j) (R j))) →
    ∀ w : Fin n → ℂ, (∀ j, w j ∈ ball (c j) (R j)) →
    (∯ ζ in T(c, R), (∏ j, (ζ j - w j)⁻¹) * F ζ) = (2 * π * I) ^ n * F w := by
  intro n
  induction n with
  | zero =>
    intro c R _ F _ _ w _
    rw [torusIntegral_dim0]
    simp [Subsingleton.elim c w]
  | succ n ih =>
    intro c R hR F hcont hhol w hw
    have hcw : ∀ ζ ∈ torusSet c R, ∀ j, ζ j - w j ≠ 0 := by
      intro ζ hζ j h
      have h1 := hζ j; have h2 := hw j
      rw [sub_eq_zero] at h; rw [h, mem_sphere] at h1; rw [mem_ball] at h2; linarith
    have hint : TorusIntegrable (fun ζ => (∏ j, (ζ j - w j)⁻¹) * F ζ) c R := by
      refine torusIntegrable_of_continuousOn (fun j => (hR j).le) ?_
      refine ContinuousOn.mul ?_ (hcont.mono (torusSet_subset_cpoly c R))
      refine continuousOn_finsetProd _ fun j _ => ?_
      exact ((continuous_apply j).sub continuous_const).continuousOn.inv₀ fun ζ hζ => hcw ζ hζ j
    rw [torusIntegral_succ hint]
    set wt : Fin n → ℂ := w ∘ Fin.succ
    have hwt : ∀ j, wt j ∈ ball ((c ∘ Fin.succ) j) ((R ∘ Fin.succ) j) := fun j => hw j.succ
    have inner : EqOn (fun x => ∯ y in T(c ∘ Fin.succ, R ∘ Fin.succ),
        (∏ j, ((Fin.cons x y : Fin (n + 1) → ℂ) j - w j)⁻¹) * F (Fin.cons x y))
        (fun x => (x - w 0)⁻¹ * ((2 * π * I) ^ n * F (Fin.cons x wt)))
        (sphere (c 0) (R 0)) := by
      intro x hx
      have hxb : x ∈ closedBall (c 0) (R 0) := sphere_subset_closedBall hx
      have hcons : ∀ y ∈ cpoly (c ∘ Fin.succ) (R ∘ Fin.succ),
          (Fin.cons x y : Fin (n + 1) → ℂ) ∈ cpoly c R := by
        intro y hy j
        induction j using Fin.cases with
        | zero => simpa using hxb
        | succ j => simpa using hy j
      have hIH := ih (c ∘ Fin.succ) (R ∘ Fin.succ) (fun j => hR j.succ)
        (fun y => F (Fin.cons x y))
        (hcont.comp (by fun_prop) hcons)
        (by
          intro y hy j
          have := hhol _ (hcons y hy) j.succ
          simpa [← Fin.cons_update] using this)
        wt hwt
      simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
      have e : ∀ y : Fin n → ℂ, ((x - w 0)⁻¹ * ∏ j : Fin n, (y j - w j.succ)⁻¹) *
          F (Fin.cons x y) = (x - w 0)⁻¹ * ((∏ j, (y j - wt j)⁻¹) * F (Fin.cons x y)) :=
        fun y => by simp only [wt, Function.comp]; ring
      simp_rw [e]
      rw [torusIntegral_const_mul, hIH]
    rw [circleIntegral.integral_congr (hR 0).le inner]
    simp_rw [← mul_assoc, mul_comm _ ((2 * π * I) ^ n), mul_assoc]
    rw [circleIntegral.integral_const_mul]
    have hDC : DiffContOnCl ℂ (fun x => F (Fin.cons x wt)) (ball (c 0) (R 0)) := by
      have hw' : w ∈ cpoly c R := fun j => ball_subset_closedBall (hw j)
      refine ⟨?_, ?_⟩
      · have := hhol w hw' 0
        have e : (fun t => F (Function.update w 0 t)) = fun x => F (Fin.cons x wt) := by
          funext t; congr 1
          rw [← Fin.cons_self_tail w, Fin.update_cons_zero]; rfl
        rwa [e] at this
      · rw [closure_ball _ (hR 0).ne']
        refine hcont.comp (by fun_prop) fun x hx j => ?_
        induction j using Fin.cases with
        | zero => simpa using hx
        | succ j => simpa [wt] using ball_subset_closedBall (hw j.succ)
    have hcf := hDC.two_pi_i_inv_smul_circleIntegral_sub_inv_smul (hw 0)
    simp only [smul_eq_mul] at hcf
    have hne : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
    have : (∮ x in C(c 0, R 0), (x - w 0)⁻¹ * F (Fin.cons x wt)) =
        2 * π * I * F (Fin.cons (w 0) wt) := by
      rw [← hcf, ← mul_assoc, mul_inv_cancel₀ hne, one_mul]
    have hw0 : (Fin.cons (w 0) wt : Fin (n + 1) → ℂ) = w := Fin.cons_self_tail w
    rw [this, hw0, pow_succ]
    ring

end CauchyTorus

section OsgoodMain

variable {n : ℕ} {c : Fin n → ℂ} {R : Fin n → ℝ}

open Classical in
/-- Extension by zero of a function on the torus. -/
def extT (g : C(torusSet c R, ℂ)) : (Fin n → ℂ) → ℂ :=
  fun ζ => if h : ζ ∈ torusSet c R then g ⟨ζ, h⟩ else 0

theorem continuous_torusMap (c : Fin n → ℂ) (R : Fin n → ℝ) : Continuous (torusMap c R) :=
  continuous_pi fun j => continuous_const.add
    (continuous_const.mul (Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp (continuous_apply j)).mul continuous_const)))

theorem extT_torusMap (hR : ∀ j, 0 ≤ R j) (g : C(torusSet c R, ℂ)) (θ : Fin n → ℝ) :
    extT g (torusMap c R θ) = g ⟨_, torusMap_mem_torusSet c hR θ⟩ := by
  simp [extT, torusMap_mem_torusSet c hR θ]

theorem torusIntegrable_extT (hR : ∀ j, 0 ≤ R j) (g : C(torusSet c R, ℂ)) :
    TorusIntegrable (extT g) c R := by
  unfold TorusIntegrable
  have : (fun θ => extT g (torusMap c R θ)) =
      fun θ => g ⟨_, torusMap_mem_torusSet c hR θ⟩ := funext (extT_torusMap hR g)
  rw [this]
  exact (g.continuous.comp ((continuous_torusMap c R).subtype_mk _)).continuousOn
    |>.integrableOn_compact isCompact_Icc

/-- Torus integration as a continuous linear functional on `C(T, ℂ)`. -/
def intT (hR : ∀ j, 0 ≤ R j) : C(torusSet c R, ℂ) →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun g => ∯ ζ in T(c, R), extT g ζ
      map_add' := fun g h => by
        rw [← torusIntegral_add (torusIntegrable_extT hR g) (torusIntegrable_extT hR h)]
        congr 1; funext ζ; by_cases h : ζ ∈ torusSet c R <;> simp [extT, h]
      map_smul' := fun a g => by
        rw [RingHom.id_apply, ← torusIntegral_smul]
        congr 1; funext ζ; by_cases h : ζ ∈ torusSet c R <;> simp [extT, h] }
    ((2 * π) ^ n * ∏ i, |R i|) fun g => by
      show ‖∯ ζ in T(c, R), extT g ζ‖ ≤ _
      refine norm_torusIntegral_le_of_norm_le_const fun θ => ?_
      rw [extT_torusMap hR]
      exact g.norm_coe_le_norm _

theorem intT_apply (hR : ∀ j, 0 ≤ R j) (g : C(torusSet c R, ℂ)) :
    intT hR g = ∯ ζ in T(c, R), extT g ζ := by
  simp [intT, LinearMap.mkContinuous_apply]

/-- **Osgood's lemma.** A function continuous on a closed polydisc and holomorphic in each
variable separately is analytic on the open polydisc. -/
theorem osgood (hR : ∀ j, 0 < R j) {F : (Fin n → ℂ) → ℂ} (hcont : ContinuousOn F (cpoly c R))
    (hhol : ∀ ζ ∈ cpoly c R, ∀ j, DifferentiableOn ℂ (fun t => F (Function.update ζ j t))
      (ball (c j) (R j)))
    {w : Fin n → ℂ} (hw : ∀ j, w j ∈ ball (c j) (R j)) : AnalyticAt ℂ F w := by
  have hR0 : ∀ j, 0 ≤ R j := fun j => (hR j).le
  let FT : C(torusSet c R, ℂ) := ⟨fun ζ => F ζ.1,
    (hcont.mono (torusSet_subset_cpoly c R)).comp_continuous continuous_subtype_val
      fun ζ => ζ.2⟩
  let L : C(torusSet c R, ℂ) →L[ℂ] ℂ :=
    ((2 * π * I : ℂ) ^ n)⁻¹ • (intT hR0).comp (ContinuousLinearMap.mul ℂ _ FT)
  set P : Set (Fin n → ℂ) := {v | ∀ j, v j ∈ ball (c j) (R j)} with hPd
  have hPo : IsOpen P := by
    have : P = Set.pi univ fun j => ball (c j) (R j) := by ext v; simp [hPd]
    rw [this]; exact isOpen_set_pi finite_univ fun j _ => isOpen_ball
  have hrep : ∀ v ∈ P, F v = L (cker c R v) := by
    intro v hv
    have hne : ((2 * π * I : ℂ) ^ n) ≠ 0 := pow_ne_zero _ (by simp [Real.pi_ne_zero, I_ne_zero])
    have hc := cauchy_torus n c R hR F hcont hhol v hv
    simp only [L, FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.mul_apply', intT_apply, smul_eq_mul]
    have e : (∯ ζ in T(c, R), extT (FT * cker c R v) ζ) =
        ∯ ζ in T(c, R), (∏ j, (ζ j - v j)⁻¹) * F ζ := by
      unfold torusIntegral
      congr 1; funext θ; congr 1
      show extT (FT * cker c R v) (torusMap c R θ) =
        (∏ j, (torusMap c R θ j - v j)⁻¹) * F (torusMap c R θ)
      rw [extT_torusMap hR0]
      simp only [ContinuousMap.mul_apply, cker_apply hv]
      exact mul_comm _ _
    rw [e, hc, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]
  have hA : AnalyticAt ℂ (fun v => L (cker c R v)) w :=
    L.analyticAt _ |>.comp (analyticAt_cker hw)
  exact hA.congr (Filter.eventuallyEq_of_mem (hPo.mem_nhds hw) fun v hv => (hrep v hv).symm)

end OsgoodMain

end SemialgMoments.Families.Osgood
