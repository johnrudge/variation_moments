module

public import SemialgMoments.Families.G1Straight
public import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Fibre integrals through a straightened chart

Let `Σ` be injective and differentiable on a region `R`, and `φ` as in `G1Straight`, with
`(Σ y)₀ = φ y` whenever either side lies in an open set `W`. For `r ∈ W` the fibre
`A(r) = {x : (r,x) ∈ Σ(R)}` is the image of `D(r) = {y' : (r,y') ∈ Θ(R)}` under
`χ_r(y') = tail Σ(G(r,y'))`, and

  `∫_{A(r)} g = ∫_{D(r)} |det DΣ| / ∂_jφ (G(r,y')) · g(χ_r y') dy'`.
-/

@[expose] public section
noncomputable section

open Set Filter Topology MeasureTheory

namespace SemialgMoments.Growth1Gen

variable {M : ℕ}

/-- `y' ↦ (0, y')`. -/
def consL (M : ℕ) : (Fin M → ℝ) →L[ℝ] (Fin (M + 1) → ℝ) :=
  ContinuousLinearMap.pi fun i => Fin.cases (motive := fun _ => (Fin M → ℝ) →L[ℝ] ℝ) 0
    (fun k => ContinuousLinearMap.proj k) i

/-- `y ↦ tail y`. -/
def tailL (M : ℕ) : (Fin (M + 1) → ℝ) →L[ℝ] (Fin M → ℝ) :=
  ContinuousLinearMap.pi fun k => ContinuousLinearMap.proj k.succ

theorem consL_apply (v : Fin M → ℝ) : consL M v = Fin.cons 0 v := by
  ext i; refine Fin.cases ?_ (fun k => ?_) i <;> simp [consL]

theorem tailL_apply (v : Fin (M + 1) → ℝ) : tailL M v = Fin.tail v := by
  ext k; simp [tailL, Fin.tail]

theorem hasFDerivAt_cons (r : ℝ) (y' : Fin M → ℝ) :
    HasFDerivAt (fun y' : Fin M → ℝ => (Fin.cons r y' : Fin (M + 1) → ℝ)) (consL M) y' := by
  rw [hasFDerivAt_pi']
  intro i
  refine Fin.cases ?_ (fun k => ?_) i
  · simpa [consL] using hasFDerivAt_const r y'
  · simpa [consL] using
      (hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin M => ℝ) k y')

/-- The fibre of the straightened domain. -/
def sdom (j : Fin (M + 1)) (φ : (Fin (M + 1) → ℝ) → ℝ) (lo hi : Fin (M + 1) → ℝ) (r : ℝ) :
    Set (Fin M → ℝ) := {y' | Fin.cons r y' ∈ straight j φ '' region lo hi}

/-- The fibre map. -/
def smap (j : Fin (M + 1)) (φ : (Fin (M + 1) → ℝ) → ℝ) (lo hi : Fin (M + 1) → ℝ)
    (Sg : (Fin (M + 1) → ℝ) → (Fin (M + 1) → ℝ)) (r : ℝ) (y' : Fin M → ℝ) : Fin M → ℝ :=
  Fin.tail (Sg (straightInv j φ lo hi (Fin.cons r y')))

section

variable {j : Fin (M + 1)} {φ : (Fin (M + 1) → ℝ) → ℝ} {lo hi : Fin (M + 1) → ℝ}
  {Sg : (Fin (M + 1) → ℝ) → (Fin (M + 1) → ℝ)} {W : Set ℝ}

theorem isOpen_sdom (hφ : ContDiffOn ℝ 1 φ (region lo hi))
    (hpos : ∀ y ∈ region lo hi, 0 < fderiv ℝ φ y (Pi.single j 1)) (r : ℝ) :
    IsOpen (sdom j φ lo hi r) :=
  (straight_props hφ hpos).2.1.preimage (continuous_const.finCons continuous_id)

theorem straight_zero (y : Fin (M + 1) → ℝ) : straight j φ y 0 = φ y := rfl

/-- **Fibre change of variables.** -/
theorem fibre_cov (hφ : ContDiffOn ℝ 1 φ (region lo hi))
    (hpos : ∀ y ∈ region lo hi, 0 < fderiv ℝ φ y (Pi.single j 1))
    (hSi : InjOn Sg (region lo hi))
    (hSd : ∀ y ∈ region lo hi, DifferentiableAt ℝ Sg y) (hW : IsOpen W)
    (hSφ : ∀ y ∈ region lo hi, (Sg y 0 ∈ W ∨ φ y ∈ W) → Sg y 0 = φ y)
    {r : ℝ} (hr : r ∈ W) (g : (Fin M → ℝ) → ℂ) :
    ∫ x in {x | Fin.cons r x ∈ Sg '' region lo hi}, g x =
      ∫ y' in sdom j φ lo hi r,
        ((|(fderiv ℝ Sg (straightInv j φ lo hi (Fin.cons r y'))).det| /
          fderiv ℝ φ (straightInv j φ lo hi (Fin.cons r y')) (Pi.single j 1) : ℝ) : ℂ) *
        g (smap j φ lo hi Sg r y') := by
  obtain ⟨_, hopen, hG⟩ := straight_props hφ hpos
  have hD : IsOpen (sdom j φ lo hi r) := isOpen_sdom hφ hpos r
  -- the inverse on the fibre
  have hGD : ∀ y' ∈ sdom j φ lo hi r, straightInv j φ lo hi (Fin.cons r y') ∈ region lo hi ∧
      φ (straightInv j φ lo hi (Fin.cons r y')) = r ∧
      Sg (straightInv j φ lo hi (Fin.cons r y')) = Fin.cons r (smap j φ lo hi Sg r y') := by
    intro y' hy'
    obtain ⟨h1, h2, -⟩ := hG _ hy'
    have hφr : φ (straightInv j φ lo hi (Fin.cons r y')) = r := by
      have := congrFun h2 0
      rwa [straight_zero, Fin.cons_zero] at this
    refine ⟨h1, hφr, ?_⟩
    have h0 : Sg (straightInv j φ lo hi (Fin.cons r y')) 0 = r :=
      (hSφ _ h1 (Or.inr (by rw [hφr]; exact hr))).trans hφr
    rw [smap]
    nth_rewrite 1 [← Fin.cons_self_tail (Sg (straightInv j φ lo hi (Fin.cons r y')))]
    rw [h0]
  -- the derivative of the fibre map
  have hderiv : ∀ y' ∈ sdom j φ lo hi r, ∃ L : (Fin M → ℝ) →L[ℝ] (Fin M → ℝ),
      HasFDerivAt (smap j φ lo hi Sg r) L y' ∧
      |L.det| = |(fderiv ℝ Sg (straightInv j φ lo hi (Fin.cons r y'))).det| /
        fderiv ℝ φ (straightInv j φ lo hi (Fin.cons r y')) (Pi.single j 1) := by
    intro y' hy'
    obtain ⟨h1, -, Lg, hLg, hdet⟩ := hG _ hy'
    set LΨ := (fderiv ℝ Sg (straightInv j φ lo hi (Fin.cons r y'))).comp Lg
    have hΨ : HasFDerivAt (fun w => Sg (straightInv j φ lo hi w)) LΨ (Fin.cons r y') :=
      HasFDerivAt.comp (g := Sg) (f := straightInv j φ lo hi) (Fin.cons r y')
        (hSd _ h1).hasFDerivAt hLg.hasFDerivAt
    -- the zeroth coordinate is preserved near `(r, y')`
    have hev : (fun w => Sg (straightInv j φ lo hi w) 0) =ᶠ[𝓝 (Fin.cons r y')] fun w => w 0 := by
      have hWb : ∀ᶠ w in 𝓝 (Fin.cons r y' : Fin (M + 1) → ℝ), w 0 ∈ W :=
        (continuous_apply 0).continuousAt.preimage_mem_nhds (by simpa using hW.mem_nhds hr)
      filter_upwards [hopen.mem_nhds hy', hWb] with w hw hw0
      obtain ⟨h1w, h2w, -⟩ := hG w hw
      have : φ (straightInv j φ lo hi w) = w 0 := by
        have := congrFun h2w 0
        rwa [straight_zero] at this
      rw [hSφ _ h1w (Or.inr (by rw [this]; exact hw0)), this]
    have h0 : ∀ v, LΨ v 0 = v 0 := by
      have hA : HasFDerivAt (fun w => Sg (straightInv j φ lo hi w) 0)
          ((ContinuousLinearMap.proj 0).comp LΨ) (Fin.cons r y') :=
        HasFDerivAt.comp (g := fun f : Fin (M + 1) → ℝ => f 0)
          (f := fun w => Sg (straightInv j φ lo hi w)) (Fin.cons r y')
          (hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin (M + 1) => ℝ) 0
          (Sg (straightInv j φ lo hi (Fin.cons r y')))) hΨ
      have hB : HasFDerivAt (fun w : Fin (M + 1) → ℝ => w 0) (ContinuousLinearMap.proj 0)
          (Fin.cons r y' : Fin (M + 1) → ℝ) :=
        hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin (M + 1) => ℝ) 0 _
      have := hA.unique (hB.congr_of_eventuallyEq hev)
      intro v
      simpa using congrArg (fun L : (Fin (M + 1) → ℝ) →L[ℝ] ℝ => L v) this
    set L := (tailL M).comp (LΨ.comp (consL M))
    refine ⟨L, ?_, ?_⟩
    · have e : smap j φ lo hi Sg r =
          fun y' => tailL M (Sg (straightInv j φ lo hi (Fin.cons r y'))) := by
        ext y' k; simp [smap, tailL_apply]
      rw [e]
      have h3 : HasFDerivAt (fun y' => Sg (straightInv j φ lo hi (Fin.cons r y')))
          (LΨ.comp (consL M)) y' := hΨ.comp y' (hasFDerivAt_cons r y')
      exact (tailL M).hasFDerivAt.comp y' h3
    · have hrow := det_row_zero LΨ L h0 fun v => by
        simp only [L, ContinuousLinearMap.coe_comp, Function.comp_apply, tailL_apply,
          consL_apply]
      have hpos' := hpos _ h1
      have hdet' : |Lg.det| = 1 / fderiv ℝ φ (straightInv j φ lo hi (Fin.cons r y'))
          (Pi.single j 1) := by
        rw [eq_div_iff hpos'.ne']; exact hdet
      have hc : LinearMap.det (LΨ : (Fin (M + 1) → ℝ) →ₗ[ℝ] (Fin (M + 1) → ℝ)) =
          (fderiv ℝ Sg (straightInv j φ lo hi (Fin.cons r y'))).det * Lg.det :=
        LinearMap.det_comp _ _
      rw [← hrow, ContinuousLinearMap.det, hc, abs_mul, hdet', mul_one_div]
  choose! L hL hLdet using hderiv
  -- injectivity and the image
  have hinj : InjOn (smap j φ lo hi Sg r) (sdom j φ lo hi r) := by
    intro y₁ h₁ y₂ h₂ e
    obtain ⟨a₁, -, e₁⟩ := hGD y₁ h₁
    obtain ⟨a₂, -, e₂⟩ := hGD y₂ h₂
    have : straightInv j φ lo hi (Fin.cons r y₁) = straightInv j φ lo hi (Fin.cons r y₂) :=
      hSi a₁ a₂ (by rw [e₁, e₂, e])
    have h := congrArg (straight j φ) this
    rw [(hG _ h₁).2.1, (hG _ h₂).2.1] at h
    simpa using congrArg Fin.tail h
  have himage : smap j φ lo hi Sg r '' sdom j φ lo hi r = {x | Fin.cons r x ∈ Sg '' region lo hi} := by
    ext x
    constructor
    · rintro ⟨y', hy', rfl⟩
      obtain ⟨a, -, e⟩ := hGD y' hy'
      exact ⟨_, a, e⟩
    · rintro ⟨y, hy, e⟩
      have h0 : Sg y 0 = r := by rw [e, Fin.cons_zero]
      have hφy : φ y = r := (hSφ y hy (Or.inl (h0 ▸ hr))).symm.trans h0
      set y' : Fin M → ℝ := fun k => y (j.succAbove k)
      have hΘ : straight j φ y = Fin.cons r y' := by
        simp only [straight, hφy, y']
      have hy'D : y' ∈ sdom j φ lo hi r := ⟨y, hy, hΘ⟩
      refine ⟨y', hy'D, ?_⟩
      have hGy : straightInv j φ lo hi (Fin.cons r y') = y := by
        rw [← hΘ]; exact (straight_injOn hφ hpos).leftInvOn_invFunOn hy
      simp only [smap, hGy, e, Fin.tail_cons]
  rw [← himage, integral_image_eq_integral_abs_det_fderiv_smul volume hD.measurableSet
    (fun y' hy' => (hL y' hy').hasFDerivWithinAt) hinj]
  refine setIntegral_congr_fun hD.measurableSet fun y' hy' => ?_
  simp only [hLdet y' hy', Complex.real_smul]

end

end SemialgMoments.Growth1Gen

end
