module

public import SemialgMoments.Families.Smooth2
public import SemialgMoments.New.ArithVarNTransportPoint
public import SemialgMoments.Families.Invariance

/-!
# Face-preserving retractions onto the fibres, I: `Y` is locally a graph over `z`

* `exists_local_graph`: near `y₀ ∈ Y`, `Y` is the graph `w = g(z)` of a smooth map (the complex
  implicit function theorem, with the étale condition).
* `exists_retrY`: near a compact `K ⊆ Y` there is a smooth retraction `p` onto `Y` keeping `z`
  (local graphs glued by uniqueness, via a Lebesgue number).
-/

@[expose] public section
noncomputable section

open Set Filter Topology Metric
open scoped ContDiff

namespace SemialgMoments.ArithVar.VarN.RayTop

open CubeDatum LerayCalc

/-! ## Splitting `y = (z, w)` -/

section split

variable {a b : ℕ}

theorem contDiff_appendC {n : WithTop ℕ∞} :
    ContDiff ℂ n fun v : (Fin a → ℂ) × (Fin b → ℂ) => (Fin.append v.1 v.2 : Fin (a + b) → ℂ) := by
  refine contDiff_pi.2 fun l => ?_
  induction l using Fin.addCases with
  | left i => simp only [Fin.append_left]; fun_prop
  | right j => simp only [Fin.append_right]; fun_prop

theorem contDiff_appendR {n : WithTop ℕ∞} :
    ContDiff ℝ n fun v : (Fin a → ℂ) × (Fin b → ℂ) => (Fin.append v.1 v.2 : Fin (a + b) → ℂ) :=
  (contDiff_appendC (n := n)).restrict_scalars ℝ

theorem dist_append_le (z z' : Fin a → ℂ) (w w' : Fin b → ℂ) :
    dist (Fin.append z w : Fin (a + b) → ℂ) (Fin.append z' w') ≤ max (dist z z') (dist w w') := by
  refine (dist_pi_le_iff (le_max_of_le_left dist_nonneg)).2 fun l => ?_
  induction l using Fin.addCases with
  | left i => simpa only [Fin.append_left] using le_max_of_le_left (dist_le_pi_dist z z' i)
  | right j => simpa only [Fin.append_right] using le_max_of_le_right (dist_le_pi_dist w w' j)

/-- The second block of coordinates. -/
def wv (y : Fin (a + b) → ℂ) : Fin b → ℂ := fun j => y (Fin.natAdd a j)

/-- The first block of coordinates. -/
def zv (y : Fin (a + b) → ℂ) : Fin a → ℂ := fun i => y (Fin.castAdd b i)

theorem zv_append (z : Fin a → ℂ) (w : Fin b → ℂ) : zv (Fin.append z w) = z := by
  funext i; simp [zv]

theorem wv_append (z : Fin a → ℂ) (w : Fin b → ℂ) : wv (Fin.append z w) = w := by
  funext j; simp [wv]

theorem append_zv_wv (y : Fin (a + b) → ℂ) : Fin.append (zv y) (wv y) = y :=
  Fin.append_castAdd_natAdd

theorem dist_zv_le (y y' : Fin (a + b) → ℂ) : dist (zv y) (zv y') ≤ dist y y' :=
  (dist_pi_le_iff dist_nonneg).2 fun i => dist_le_pi_dist y y' _

theorem dist_wv_le (y y' : Fin (a + b) → ℂ) : dist (wv y) (wv y') ≤ dist y y' :=
  (dist_pi_le_iff dist_nonneg).2 fun j => dist_le_pi_dist y y' _

theorem contDiff_zv {𝕜 : Type*} [RCLike 𝕜] [NormedSpace 𝕜 ℂ] {n : WithTop ℕ∞} :
    ContDiff 𝕜 n (zv : (Fin (a + b) → ℂ) → Fin a → ℂ) :=
  contDiff_pi.2 fun i => contDiff_apply 𝕜 ℂ _

/-- The affine embedding `w ↦ (0, w)`. -/
def appR : (Fin b → ℂ) →L[ℂ] (Fin (a + b) → ℂ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w => Fin.append (0 : Fin a → ℂ) w
      map_add' := fun w w' => by
        funext l; induction l using Fin.addCases <;> simp
      map_smul' := fun c w => by
        funext l; induction l using Fin.addCases <;> simp }

theorem appR_apply (w : Fin b → ℂ) : (appR : (Fin b → ℂ) →L[ℂ] (Fin (a + b) → ℂ)) w =
    Fin.append (0 : Fin a → ℂ) w := rfl

theorem append_eq_add (z : Fin a → ℂ) (w : Fin b → ℂ) :
    (Fin.append z w : Fin (a + b) → ℂ) = Fin.append z 0 + appR w := by
  funext l; induction l using Fin.addCases <;> simp [appR_apply]

end split

theorem contDiff_evalP {n : ℕ} (P : MvPolynomial (Fin n) ℂ) {m : WithTop ℕ∞} :
    ContDiff ℂ m fun y : Fin n → ℂ => MvPolynomial.eval y P := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using contDiff_const
  | add p q hp hq => simpa using hp.add hq
  | mul_X p i hp => simpa using hp.mul (contDiff_apply ℂ ℂ i)

variable (𝔇 : CubeDatum)

theorem z_eq_zv (y : Fin 𝔇.N → ℂ) : 𝔇.z y = zv y := rfl

/-! ## Local graphs -/

/-- **`Y` is locally a smooth graph over the étale coordinates.** -/
theorem exists_local_graph {y₀ : Fin 𝔇.N → ℂ} (hy₀ : y₀ ∈ 𝔇.Y) :
    ∃ ε > 0, ∃ g : (Fin (𝔇.q + 1) → ℂ) → (Fin 𝔇.k → ℂ), g (zv y₀) = wv y₀ ∧
      (∀ z, dist z (zv y₀) < ε → ContDiffAt ℝ (⊤ : ℕ∞) g z) ∧
      ∀ y, dist y y₀ < ε → (y ∈ 𝔇.Y ↔ g (zv y) = wv y) := by
  set f : (Fin (𝔇.q + 1) → ℂ) × (Fin 𝔇.k → ℂ) → (Fin 𝔇.k → ℂ) :=
    fun v i => MvPolynomial.eval (Fin.append v.1 v.2) (𝔇.eqs i) with hf
  have hfc : ContDiff ℂ ω f :=
    contDiff_pi.2 fun i => (contDiff_evalP _).comp contDiff_appendC
  set u : (Fin (𝔇.q + 1) → ℂ) × (Fin 𝔇.k → ℂ) := (zv y₀, wv y₀) with hu
  have hyu : (Fin.append u.1 u.2 : Fin 𝔇.N → ℂ) = y₀ := append_zv_wv y₀
  -- the partial derivative in `w`
  set L : (Fin 𝔇.k → ℂ) →L[ℂ] (Fin 𝔇.k → ℂ) :=
    ContinuousLinearMap.pi fun i => (polyD (𝔇.eqs i) y₀).comp appR with hL
  have hA : HasFDerivAt (fun w => (Fin.append u.1 w : Fin 𝔇.N → ℂ)) appR u.2 := by
    have : (fun w => (Fin.append u.1 w : Fin 𝔇.N → ℂ)) = fun w => Fin.append u.1 0 + appR w :=
      funext fun w => append_eq_add _ _
    rw [this]
    exact appR.hasFDerivAt.const_add _
  have hpart : HasFDerivAt (fun w => f (u.1, w)) L u.2 := by
    refine hasFDerivAt_pi.2 fun i => ?_
    have := (hasFDerivAt_eval (𝔇.eqs i) (Fin.append u.1 u.2)).comp u.2 hA
    rw [hyu] at this
    exact this
  have hinj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have hv' : ∀ i, dlin (𝔇.eqs i) y₀ (appR v) = 0 := fun i => by
      have := congrFun hv i
      simp only [hL, ContinuousLinearMap.coe_coe, ContinuousLinearMap.pi_apply,
        ContinuousLinearMap.coe_comp, Function.comp_apply, polyD_apply, Pi.zero_apply] at this
      exact this
    have h0 := ker_etale 𝔇 hy₀ hv' fun i => by simp [appR_apply]
    funext j
    have := congrFun h0 (Fin.natAdd _ j)
    simpa [appR_apply] using this
  have hi : (fderiv ℂ f u ∘L .inr ℂ _ _).IsInvertible := by
    have hcomp : HasFDerivAt (fun w => f (u.1, w)) (fderiv ℂ f u ∘L .inr ℂ _ _) u.2 :=
      ((hfc.differentiable (by simp)).differentiableAt.hasFDerivAt).comp u.2
        (hasFDerivAt_prodMk_right u.1 u.2)
    rw [hcomp.unique hpart]
    exact ⟨(LinearEquiv.ofInjectiveEndo _ hinj).toContinuousLinearEquiv, rfl⟩
  have hc : ContDiffAt ℂ ω f u := hfc.contDiffAt
  have pn : (ω : WithTop ℕ∞) ≠ 0 := by simp
  set ψ := hc.implicitFunction pn hi with hψ
  have hψ0 : ψ u.1 = u.2 := hc.implicitFunction_apply_self pn hi
  have hψs : ∀ᶠ z in 𝓝 u.1, ContDiffAt ℂ ω ψ z :=
    (hc.contDiffAt_implicitFunction pn hi).eventually (by simp)
  have hiff := hc.eventually_apply_eq_iff_implicitFunction pn hi
  have hfu : f u = 0 := funext fun i => by simp only [hf]; rw [hyu]; exact hy₀.1 i
  have hh : ∀ᶠ y in 𝓝 y₀, MvPolynomial.eval y 𝔇.h ≠ 0 :=
    (contDiff_evalP (m := 0) 𝔇.h).continuous.continuousAt.eventually_ne hy₀.2
  obtain ⟨ε₁, hε₁, h1⟩ := Metric.eventually_nhds_iff.1 hψs
  obtain ⟨ε₂, hε₂, h2⟩ := Metric.eventually_nhds_iff.1 hiff
  obtain ⟨ε₃, hε₃, h3⟩ := Metric.eventually_nhds_iff.1 hh
  refine ⟨min ε₁ (min ε₂ ε₃), lt_min hε₁ (lt_min hε₂ hε₃), ψ, hψ0, fun z hz => ?_,
    fun y hy => ?_⟩
  · exact ((h1 (lt_of_lt_of_le hz (min_le_left _ _))).of_le le_top).restrict_scalars ℝ
  · have hyv : dist (zv y, wv y) u < ε₂ := by
      rw [Prod.dist_eq]
      exact lt_of_le_of_lt (max_le (dist_zv_le y y₀) (dist_wv_le y y₀))
        (lt_of_lt_of_le hy ((min_le_right _ _).trans (min_le_left _ _)))
    have hfy : f (zv y, wv y) = fun i => MvPolynomial.eval y (𝔇.eqs i) := by
      simp only [hf]; rw [append_zv_wv]
    rw [← (h2 hyv), hfu, hfy]
    have hhy := h3 (lt_of_lt_of_le hy ((min_le_right _ _).trans (min_le_right _ _)))
    constructor
    · intro hY; funext i; exact hY.1 i
    · intro h0; exact ⟨fun i => congrFun h0 i, hhy⟩

end SemialgMoments.ArithVar.VarN.RayTop
