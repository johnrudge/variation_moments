module

public import SemialgMoments.Families.G1Det
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Pi
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Straightening a fibration on a box

Let `R = ∏ (lo i, hi i)` and let `φ` be `C¹` on `R` with `∂_j φ > 0`. Then
`Θ(y) = (φ(y), y ∘ j.succAbove)` is injective on `R`, `Θ(R)` is open, and the inverse
`G = Θ⁻¹ : Θ(R) → R` is differentiable with `|det DG| · ∂_jφ(G b) = 1`.
-/

@[expose] public section
noncomputable section

open Set Filter Topology

namespace SemialgMoments.Growth1Gen

variable {M : ℕ}

/-- The region `∏ (lo i, hi i)`. -/
def region (lo hi : Fin (M + 1) → ℝ) : Set (Fin (M + 1) → ℝ) := univ.pi fun i => Ioo (lo i) (hi i)

/-- The straightening map. -/
def straight (j : Fin (M + 1)) (φ : (Fin (M + 1) → ℝ) → ℝ) (y : Fin (M + 1) → ℝ) :
    Fin (M + 1) → ℝ := Fin.cons (φ y) fun k => y (j.succAbove k)

/-- The derivative of the straightening map. -/
def straightD (j : Fin (M + 1)) (ℓ : (Fin (M + 1) → ℝ) →L[ℝ] ℝ) :
    (Fin (M + 1) → ℝ) →L[ℝ] (Fin (M + 1) → ℝ) :=
  ContinuousLinearMap.pi fun i => Fin.cases (motive := fun _ => (Fin (M + 1) → ℝ) →L[ℝ] ℝ) ℓ
    (fun k => ContinuousLinearMap.proj (j.succAbove k)) i

theorem straightD_apply (j : Fin (M + 1)) (ℓ : (Fin (M + 1) → ℝ) →L[ℝ] ℝ) (v : Fin (M + 1) → ℝ) :
    straightD j ℓ v = Fin.cons (ℓ v) fun k => v (j.succAbove k) := by
  ext i
  refine Fin.cases ?_ (fun k => ?_) i <;> simp [straightD]

theorem isOpen_region (lo hi : Fin (M + 1) → ℝ) : IsOpen (region lo hi) :=
  isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo

theorem update_mem_region {lo hi : Fin (M + 1) → ℝ} {y : Fin (M + 1) → ℝ} (hy : y ∈ region lo hi)
    (j : Fin (M + 1)) {s : ℝ} (hs : s ∈ Ioo (lo j) (hi j)) : Function.update y j s ∈ region lo hi := by
  intro i _
  by_cases h : i = j
  · subst h; simpa using hs
  · simpa [Function.update_of_ne h] using hy i (mem_univ i)

theorem hasDerivAt_update (y : Fin (M + 1) → ℝ) (j : Fin (M + 1)) (s : ℝ) :
    HasDerivAt (fun s => Function.update y j s) (Pi.single j 1) s := by
  rw [hasDerivAt_pi]
  intro i
  by_cases h : i = j
  · subst h; simpa using hasDerivAt_id' s
  · simpa [Function.update_of_ne h, Pi.single_apply, h] using hasDerivAt_const s (y i)

section

variable {j : Fin (M + 1)} {φ : (Fin (M + 1) → ℝ) → ℝ} {lo hi : Fin (M + 1) → ℝ}

theorem straight_injOn (hφ : ContDiffOn ℝ 1 φ (region lo hi))
    (hpos : ∀ y ∈ region lo hi, 0 < fderiv ℝ φ y (Pi.single j 1)) :
    InjOn (straight j φ) (region lo hi) := by
  intro y hy y' hy' e
  have e0 : φ y = φ y' := by simpa [straight] using congrFun e 0
  have e1 : ∀ k, y (j.succAbove k) = y' (j.succAbove k) := fun k => by
    simpa [straight] using congrFun e k.succ
  have hy'eq : y' = Function.update y j (y' j) := by
    ext i
    by_cases h : i = j
    · subst h; simp
    · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq h
      rw [Function.update_of_ne h, e1]
  set g : ℝ → ℝ := fun s => φ (Function.update y j s)
  have hD : Convex ℝ (Ioo (lo j) (hi j)) := convex_Ioo _ _
  have hderiv : ∀ s ∈ Ioo (lo j) (hi j), HasDerivAt g (fderiv ℝ φ (Function.update y j s)
      (Pi.single j 1)) s := by
    intro s hs
    have hm := update_mem_region hy j hs
    have hd : DifferentiableAt ℝ φ (Function.update y j s) :=
      (hφ.contDiffAt ((isOpen_region lo hi).mem_nhds hm)).differentiableAt one_ne_zero
    exact hd.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_update y j s)
  have hmono : StrictMonoOn g (Ioo (lo j) (hi j)) := by
    refine strictMonoOn_of_deriv_pos hD (fun s hs => (hderiv s hs).continuousAt.continuousWithinAt)
      fun s hs => ?_
    rw [interior_Ioo] at hs
    rw [(hderiv s hs).deriv]
    exact hpos _ (update_mem_region hy j hs)
  have hyj : y j ∈ Ioo (lo j) (hi j) := hy j (mem_univ j)
  have hy'j : y' j ∈ Ioo (lo j) (hi j) := hy' j (mem_univ j)
  have : g (y j) = g (y' j) := by
    simp only [g, Function.update_eq_self]
    rw [← hy'eq]; exact e0
  have := hmono.injOn hyj hy'j this
  rw [hy'eq, ← this, Function.update_eq_self]

theorem straight_hasStrictFDerivAt (hφ : ContDiffOn ℝ 1 φ (region lo hi)) {y : Fin (M + 1) → ℝ}
    (hy : y ∈ region lo hi) :
    HasStrictFDerivAt (straight j φ) (straightD j (fderiv ℝ φ y)) y := by
  have hφy : HasStrictFDerivAt φ (fderiv ℝ φ y) y :=
    (hφ.contDiffAt ((isOpen_region lo hi).mem_nhds hy)).hasStrictFDerivAt one_ne_zero
  rw [hasStrictFDerivAt_pi']
  intro i
  refine Fin.cases ?_ (fun k => ?_) i
  · simpa [straight, straightD] using hφy
  · simpa [straight, straightD] using
      (hasStrictFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin (M + 1) => ℝ) (j.succAbove k) y)

theorem straightD_det_ne {ℓ : (Fin (M + 1) → ℝ) →L[ℝ] ℝ} (hpos : 0 < ℓ (Pi.single j 1)) :
    (straightD j ℓ).det ≠ 0 := by
  intro h
  have := abs_det_straight j ℓ (straightD j ℓ) (straightD_apply j ℓ)
  rw [h, abs_zero] at this
  exact (abs_pos.2 hpos.ne').ne this

/-- The derivative of the straightening map as an equivalence. -/
def straightE (j : Fin (M + 1)) (ℓ : (Fin (M + 1) → ℝ) →L[ℝ] ℝ)
    (hpos : 0 < ℓ (Pi.single j 1)) : (Fin (M + 1) → ℝ) ≃L[ℝ] (Fin (M + 1) → ℝ) :=
  ((straightD j ℓ : (Fin (M + 1) → ℝ) →ₗ[ℝ] (Fin (M + 1) → ℝ)).equivOfDetNeZero
    (straightD_det_ne hpos)).toContinuousLinearEquiv

theorem straightE_coe (j : Fin (M + 1)) (ℓ : (Fin (M + 1) → ℝ) →L[ℝ] ℝ)
    (hpos : 0 < ℓ (Pi.single j 1)) :
    (straightE j ℓ hpos : (Fin (M + 1) → ℝ) →L[ℝ] (Fin (M + 1) → ℝ)) = straightD j ℓ := by
  ext v i
  simp [straightE]

/-- The inverse of the straightening map. -/
def straightInv (j : Fin (M + 1)) (φ : (Fin (M + 1) → ℝ) → ℝ) (lo hi : Fin (M + 1) → ℝ) :
    (Fin (M + 1) → ℝ) → (Fin (M + 1) → ℝ) :=
  Function.invFunOn (straight j φ) (region lo hi)

/-- **Straightening.** -/
theorem straight_props (hφ : ContDiffOn ℝ 1 φ (region lo hi))
    (hpos : ∀ y ∈ region lo hi, 0 < fderiv ℝ φ y (Pi.single j 1)) :
    InjOn (straight j φ) (region lo hi) ∧ IsOpen (straight j φ '' region lo hi) ∧
    ∀ b ∈ straight j φ '' region lo hi,
      straightInv j φ lo hi b ∈ region lo hi ∧ straight j φ (straightInv j φ lo hi b) = b ∧
      ∃ Lg : (Fin (M + 1) → ℝ) →L[ℝ] (Fin (M + 1) → ℝ),
        HasStrictFDerivAt (straightInv j φ lo hi) Lg b ∧
        |Lg.det| * fderiv ℝ φ (straightInv j φ lo hi b) (Pi.single j 1) = 1 := by
  have hinj := straight_injOn hφ hpos
  have hleft : ∀ y ∈ region lo hi, straightInv j φ lo hi (straight j φ y) = y :=
    fun y hy => hinj.leftInvOn_invFunOn hy
  have hmem : ∀ b ∈ straight j φ '' region lo hi,
      straightInv j φ lo hi b ∈ region lo hi ∧ straight j φ (straightInv j φ lo hi b) = b := by
    rintro _ ⟨y, hy, rfl⟩
    rw [hleft y hy]
    exact ⟨hy, rfl⟩
  have hloc : ∀ y (hy : y ∈ region lo hi), HasStrictFDerivAt (straight j φ)
      ((straightE j (fderiv ℝ φ y) (hpos y hy) : (Fin (M + 1) → ℝ) →L[ℝ] (Fin (M + 1) → ℝ))) y :=
    fun y hy => by rw [straightE_coe]; exact straight_hasStrictFDerivAt hφ hy
  refine ⟨hinj, ?_, fun b hb => ⟨(hmem b hb).1, (hmem b hb).2, ?_⟩⟩
  · rw [isOpen_iff_mem_nhds]
    rintro _ ⟨y, hy, rfl⟩
    have h1 := (hloc y hy).eventually_right_inverse
    have h2 := (hloc y hy).localInverse_tendsto.eventually
      ((isOpen_region lo hi).mem_nhds hy)
    filter_upwards [h1, h2] with b e hb
    exact ⟨_, hb, e⟩
  · obtain ⟨y, hy, rfl⟩ := hb
    have hg : ∀ᶠ x in 𝓝 y, straightInv j φ lo hi (straight j φ x) = x := by
      filter_upwards [(isOpen_region lo hi).mem_nhds hy] with x hx
      exact hleft x hx
    refine ⟨_, (hloc y hy).to_local_left_inverse hg, ?_⟩
    rw [hleft y hy]
    set E := straightE j (fderiv ℝ φ y) (hpos y hy)
    have hcomp : ((E : (Fin (M + 1) → ℝ) →L[ℝ] (Fin (M + 1) → ℝ)).comp
        (E.symm : (Fin (M + 1) → ℝ) →L[ℝ] (Fin (M + 1) → ℝ))) = ContinuousLinearMap.id ℝ _ := by
      ext v; simp
    have hdet : (E : (Fin (M + 1) → ℝ) →L[ℝ] (Fin (M + 1) → ℝ)).det *
        (E.symm : (Fin (M + 1) → ℝ) →L[ℝ] (Fin (M + 1) → ℝ)).det = 1 := by
      have h1 := congrArg (fun f : (Fin (M + 1) → ℝ) →L[ℝ] (Fin (M + 1) → ℝ) =>
        LinearMap.det (f : (Fin (M + 1) → ℝ) →ₗ[ℝ] (Fin (M + 1) → ℝ))) hcomp
      simp only [ContinuousLinearMap.coe_id, LinearMap.det_id] at h1
      rw [← LinearMap.det_comp]
      exact h1
    have habs := abs_det_straight j (fderiv ℝ φ y) (straightD j (fderiv ℝ φ y))
      (straightD_apply j _)
    rw [← straightE_coe j _ (hpos y hy)] at habs
    rw [abs_of_pos (hpos y hy)] at habs
    rw [← habs, ← abs_mul, mul_comm, hdet, abs_one]

end

end SemialgMoments.Growth1Gen

end
