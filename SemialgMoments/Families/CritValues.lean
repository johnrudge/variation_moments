module

public import SemialgMoments.Families.Choice
public import SemialgMoments.Families.ExplicitLift

/-!
# Finiteness of the stratified critical values of `U` (semialgebraic generic smoothness)

For a cube datum and a stratum `Y_{I₀,I₁} = Y ∩ {z_j = 0, j ∈ I₀} ∩ {z_j = 1, j ∈ I₁}`, a point is
*critical* if `DU` vanishes on the tangent space `{v : D eqs (v) = 0, v_j = 0 (j ∈ I₀ ∪ I₁)}`.

* **`critVal_finite`**: the set of critical values `U(Crit I₀ I₁)` is finite.
  This is the generic smoothness step of Section 8.3 of the paper, proved by o-minimality.
  * Suppose `re U` (or `im U`) took infinitely many critical values.
  * By o-minimality, these values would fill an interval.
  * Definable choice then gives a semialgebraic curve of critical points along which `re U = t`.
  * By the monotonicity theorem and Lebesgue's theorem, this curve is differentiable somewhere.
  * Its velocity is tangent to the stratum, so `d(re U)/dt = re DU(γ') = 0`, contradicting
    `d t/dt = 1`.
* `phi_ne_zero_off`: off the finite set `K₀ = ⋃ U(Crit I₀ I₁)`, the function `Φ` of the explicit
  lift has no zeros on `Y`.
* **`malgrangeHyp_of_growth`**: `MalgrangeHyp` follows from `GrowthHyp`, which keeps only the
  growth bound of the explicit lift (the condition at infinity).
-/

@[expose] public section
noncomputable section

open Set Topology Filter Metric
open OAI.NumberTheory.Transcendence.Geo

namespace SemialgMoments.ArithVar.VarN

open CubeDatum LerayCalc SemialgMoments.Families SemialgMoments.Families.OMin

variable (𝔇 : CubeDatum)

/-- The derivative of a polynomial in the form used by definability proofs. -/
def pD (P : MvPolynomial (Fin 𝔇.N) ℂ) (y v : Fin 𝔇.N → ℂ) : ℂ :=
  ∑ l, MvPolynomial.eval y (MvPolynomial.pderiv l P) * v l

theorem pD_eq (P : MvPolynomial (Fin 𝔇.N) ℂ) (y v : Fin 𝔇.N → ℂ) :
    pD 𝔇 P y v = polyD P y v := (polyD_apply P y v).symm

/-- Stratified critical points of `U`. -/
def Crit (I₀ I₁ : Finset (Fin (𝔇.q + 1))) (y : Fin 𝔇.N → ℂ) : Prop :=
  ((∀ i, MvPolynomial.eval y (𝔇.eqs i) = 0) ∧ MvPolynomial.eval y 𝔇.h ≠ 0) ∧
    (∀ j ∈ I₀, y (Fin.castAdd 𝔇.k j) = 0) ∧ (∀ j ∈ I₁, y (Fin.castAdd 𝔇.k j) = 1) ∧
    ∀ v : Fin 𝔇.N → ℂ, (∀ i, pD 𝔇 (𝔇.eqs i) y v = 0) →
      (∀ j ∈ I₀ ∪ I₁, v (Fin.castAdd 𝔇.k j) = 0) → pD 𝔇 𝔇.U y v = 0

local notation "Uℝ" => (Set.univ : Set ℝ)

theorem sa_eval (P : MvPolynomial (Fin 𝔇.N) ℂ) :
    SA Uℝ fun y : Fin 𝔇.N → ℂ => MvPolynomial.eval y P :=
  SA.mv_eval P SA.self fun _ => SA.const_univ

theorem sa_crit (I₀ I₁ : Finset (Fin (𝔇.q + 1))) : SA Uℝ fun y => Crit 𝔇 I₀ I₁ y := by
  have hev := sa_eval 𝔇
  simp only [Crit, pD]
  sadef

theorem hasDerivAt_eval_comp (P : MvPolynomial (Fin 𝔇.N) ℂ) {c : ℝ → Fin 𝔇.N → ℂ}
    {v : Fin 𝔇.N → ℂ} {t : ℝ} (hc : HasDerivAt c v t) :
    HasDerivAt (fun t => MvPolynomial.eval (c t) P) (pD 𝔇 P (c t) v) t := by
  rw [pD_eq]
  exact ((hasFDerivAt_eval P (c t)).restrictScalars ℝ).comp_hasDerivAt t hc

/-- The real part or the imaginary part of the critical values is finite. -/
theorem critVal_lin_finite (I₀ I₁ : Finset (Fin (𝔇.q + 1))) (L : ℂ →L[ℝ] ℝ)
    (hL : SA Uℝ fun w : ℂ => L w) :
    ((fun y => L (MvPolynomial.eval y 𝔇.U)) '' {y | Crit 𝔇 I₀ I₁ y}).Finite := by
  by_contra hinf
  have hev := sa_eval 𝔇
  have hcr := sa_crit 𝔇 I₀ I₁
  have hsa : SA Uℝ fun t : ℝ =>
      t ∈ (fun y => L (MvPolynomial.eval y 𝔇.U)) '' {y | Crit 𝔇 I₀ I₁ y} := by
    simp only [mem_image, Set.mem_ofPred_eq]; sadef
  obtain ⟨a, b, hab, hsub⟩ := exists_Ioo_subset_of_infinite hsa hinf
  -- a semialgebraic curve of critical points with `L ∘ U = t`
  have hP : SA Uℝ fun p : ℝ × (Fin 𝔇.N → ℂ) =>
      Crit 𝔇 I₀ I₁ p.2 ∧ L (MvPolynomial.eval p.2 𝔇.U) = p.1 := by sadef
  obtain ⟨c, hre, him, hcP⟩ := choice_complex
    (P := fun t y => Crit 𝔇 I₀ I₁ y ∧ L (MvPolynomial.eval y 𝔇.U) = t) hP
  have hcI : ∀ t ∈ Ioo a b, Crit 𝔇 I₀ I₁ (c t) ∧ L (MvPolynomial.eval (c t) 𝔇.U) = t :=
    fun t ht => hcP t (by obtain ⟨y, hy, hyt⟩ := hsub ht; exact ⟨y, hy, hyt⟩)
  -- differentiability somewhere
  let γ : ℝ → Fin 𝔇.N × Bool → ℝ := fun t p => if p.2 then (c t p.1).im else (c t p.1).re
  have hγ : ∀ p, SA Uℝ fun t => γ t p := fun p => by
    rcases p with ⟨j, _ | _⟩
    · exact hre j
    · exact him j
  obtain ⟨t₀, ht₀, hd⟩ := exists_differentiableAt hγ hab
  let R : (Fin 𝔇.N × Bool → ℝ) →L[ℝ] (Fin 𝔇.N → ℂ) :=
    ContinuousLinearMap.pi fun j =>
      Complex.ofRealCLM.comp (ContinuousLinearMap.proj (j, false)) +
        Complex.I • Complex.ofRealCLM.comp (ContinuousLinearMap.proj (j, true))
  have hcR : c = fun t => R (γ t) := by
    funext t; funext j
    simp [R, γ, Complex.ext_iff]
  have hcd : DifferentiableAt ℝ c t₀ := by rw [hcR]; exact R.differentiableAt.comp t₀ hd
  set v := deriv c t₀
  have hv : HasDerivAt c v t₀ := hcd.hasDerivAt
  have hnhds : Ioo a b ∈ 𝓝 t₀ := isOpen_Ioo.mem_nhds ht₀
  set y₀ := c t₀
  -- the velocity is tangent to the stratum
  have htan : ∀ i, pD 𝔇 (𝔇.eqs i) y₀ v = 0 := fun i => by
    have h1 := hasDerivAt_eval_comp 𝔇 (𝔇.eqs i) hv
    have h2 : HasDerivAt (fun t => MvPolynomial.eval (c t) (𝔇.eqs i)) 0 t₀ :=
      (hasDerivAt_const t₀ (0 : ℂ)).congr_of_eventuallyEq
        (Filter.mem_of_superset hnhds fun t ht => (hcI t ht).1.1.1 i)
    exact h1.unique h2
  have hface : ∀ j ∈ I₀ ∪ I₁, v (Fin.castAdd 𝔇.k j) = 0 := fun j hj => by
    have h1 : HasDerivAt (fun t => c t (Fin.castAdd 𝔇.k j)) (v (Fin.castAdd 𝔇.k j)) t₀ :=
      (hasDerivAt_pi.1 hv) _
    rcases Finset.mem_union.1 hj with hj | hj
    · exact h1.unique ((hasDerivAt_const t₀ (0 : ℂ)).congr_of_eventuallyEq
        (Filter.mem_of_superset hnhds fun t ht => (hcI t ht).1.2.1 j hj))
    · exact h1.unique ((hasDerivAt_const t₀ (1 : ℂ)).congr_of_eventuallyEq
        (Filter.mem_of_superset hnhds fun t ht => (hcI t ht).1.2.2.1 j hj))
  have hU0 : pD 𝔇 𝔇.U y₀ v = 0 := (hcI t₀ ht₀).1.2.2.2 v htan hface
  -- but `L ∘ U ∘ c = id` near `t₀`
  have h1 : HasDerivAt (fun t => L (MvPolynomial.eval (c t) 𝔇.U)) (L (pD 𝔇 𝔇.U y₀ v)) t₀ :=
    L.hasFDerivAt.comp_hasDerivAt t₀ (hasDerivAt_eval_comp 𝔇 𝔇.U hv)
  have h2 : HasDerivAt (fun t => L (MvPolynomial.eval (c t) 𝔇.U)) 1 t₀ :=
    (hasDerivAt_id t₀).congr_of_eventuallyEq
      (Filter.mem_of_superset hnhds fun t ht => (hcI t ht).2)
  have := h1.unique h2
  rw [hU0, map_zero] at this
  exact zero_ne_one this

/-- **The stratified critical values of `U` form a finite set.** -/
theorem critVal_finite (I₀ I₁ : Finset (Fin (𝔇.q + 1))) :
    ((fun y => MvPolynomial.eval y 𝔇.U) '' {y | Crit 𝔇 I₀ I₁ y}).Finite := by
  have hre := critVal_lin_finite 𝔇 I₀ I₁ Complex.reCLM (by simp only [Complex.reCLM_apply]; sadef)
  have him := critVal_lin_finite 𝔇 I₀ I₁ Complex.imCLM (by simp only [Complex.imCLM_apply]; sadef)
  refine ((hre.prod him).image fun p : ℝ × ℝ => (⟨p.1, p.2⟩ : ℂ)).subset ?_
  rintro s ⟨y, hy, rfl⟩
  exact ⟨(_, _), ⟨⟨y, hy, rfl⟩, ⟨y, hy, rfl⟩⟩, by simp⟩

/-! ## The zeros of `Φ` lie over the critical values -/

open ExplLift Matrix in
/-- A tangent vector to the equations is the lift of its `z`-part. -/
theorem tangent_eq_liftv {y : Fin 𝔇.N → ℂ} (hd : dJ 𝔇 y ≠ 0) {v : Fin 𝔇.N → ℂ}
    (hv : ∀ i, polyD (𝔇.eqs i) y v = 0) : v = liftv 𝔇 y fun j => v (Fin.castAdd 𝔇.k j) := by
  set w := v - liftv 𝔇 y fun j => v (Fin.castAdd 𝔇.k j) with hw
  have hwz : ∀ j, w (Fin.castAdd 𝔇.k j) = 0 := fun j => by
    simp [hw, liftv, Fin.append_left]
  have hwt : ∀ i, polyD (𝔇.eqs i) y w = 0 := fun i => by
    rw [hw, map_sub, hv i, polyD_eqs_liftv 𝔇 hd, sub_zero]
  set A := (JwP 𝔇).map (MvPolynomial.eval y)
  have hA : A *ᵥ (fun j => w (Fin.natAdd (𝔇.q + 1) j)) = 0 := by
    funext i
    have := hwt i
    rw [polyD_apply, Fin.sum_univ_add] at this
    simp only [hwz, mul_zero, Finset.sum_const_zero, zero_add] at this
    simpa [mulVec, dotProduct, A, JwP, ExplLift.wi] using this
  have hww : (fun j => w (Fin.natAdd (𝔇.q + 1) j)) = 0 :=
    Matrix.eq_zero_of_mulVec_eq_zero (by rw [← dJ_eq]; exact hd) hA
  have hw0 : w = 0 := by
    funext l
    refine Fin.addCases (fun j => ?_) (fun j => ?_) l
    · exact hwz j
    · exact congrFun hww j
  rw [hw] at hw0
  exact sub_eq_zero.1 hw0

open ExplLift in
/-- A zero of `Φ` on `Y` is a critical point of its stratum. -/
theorem crit_of_phi_eq_zero {y : Fin 𝔇.N → ℂ} (hy : y ∈ 𝔇.Y) (hΦ : Φ 𝔇 y = 0) :
    Crit 𝔇 (Finset.univ.filter fun j => 𝔇.z y j = 0)
      (Finset.univ.filter fun j => 𝔇.z y j = 1) y := by
  have hterm : ∀ j, wt 𝔇 y j * grad 𝔇 y j = 0 := fun j => by
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => by positivity)).1 hΦ j
      (Finset.mem_univ j)
    simpa using h0
  refine ⟨hy, fun j hj => (Finset.mem_filter.1 hj).2, fun j hj => (Finset.mem_filter.1 hj).2,
    fun v htan hface => ?_⟩
  have hd := dJ_ne_of_mem_Y 𝔇 hy
  have htan' : ∀ i, polyD (𝔇.eqs i) y v = 0 := fun i => by rw [← pD_eq]; exact htan i
  rw [pD_eq, tangent_eq_liftv 𝔇 hd htan', polyD_U_liftv]
  refine Finset.sum_eq_zero fun j _ => ?_
  rcases mul_eq_zero.1 (hterm j) with h | h
  · have : 𝔇.z y j = 0 ∨ 𝔇.z y j = 1 := by
      simp only [wt] at h
      rcases mul_eq_zero.1 h with h | h
      · exact Or.inl h
      · exact Or.inr (sub_eq_zero.1 h)
    have hj : j ∈ (Finset.univ.filter fun j => 𝔇.z y j = 0) ∪
        (Finset.univ.filter fun j => 𝔇.z y j = 1) := by
      rcases this with h | h
      · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
    rw [hface j hj, zero_mul]
  · rw [h, mul_zero]

/-- The finite set of stratified critical values. -/
def K₀ : Set ℂ :=
  ⋃ I : Finset (Fin (𝔇.q + 1)) × Finset (Fin (𝔇.q + 1)),
    (fun y => MvPolynomial.eval y 𝔇.U) '' {y | Crit 𝔇 I.1 I.2 y}

theorem K₀_finite : (K₀ 𝔇).Finite := Set.finite_iUnion fun I => critVal_finite 𝔇 I.1 I.2

open ExplLift in
theorem phi_ne_zero_off {y : Fin 𝔇.N → ℂ} (hy : y ∈ 𝔇.Y)
    (hU : MvPolynomial.eval y 𝔇.U ∉ K₀ 𝔇) : Φ 𝔇 y ≠ 0 := fun hΦ =>
  hU (Set.mem_iUnion.2 ⟨(_, _), y, crit_of_phi_eq_zero 𝔇 hy hΦ, rfl⟩)

open ExplLift in
/-- **The growth condition at infinity**: `MalgrangeHyp` without the non-degeneracy part,
which is now a theorem. -/
def GrowthHyp : Prop :=
  ∃ E : Set ℂ, E.Finite ∧ ∀ s₀ ∉ E, ∃ r > 0, ∃ C : ℝ, ∀ y ∈ 𝔇.Y,
    dist (MvPolynomial.eval y 𝔇.U) s₀ ≤ 3 * r → Φ 𝔇 y ≠ 0 →
      ‖ξ 𝔇 y‖ + ‖(MvPolynomial.eval y 𝔇.h)⁻¹‖ ^ 2 * ‖polyD 𝔇.h y (ξ 𝔇 y)‖ ≤
        C * (1 + ‖y‖ + ‖(MvPolynomial.eval y 𝔇.h)⁻¹‖)

/-- **`MalgrangeHyp` from the growth condition**, using the finiteness of the stratified critical
values. -/
theorem malgrangeHyp_of_growth {𝔇 : CubeDatum} (h : GrowthHyp 𝔇) : MalgrangeHyp 𝔇 := by
  obtain ⟨E, hE, hG⟩ := h
  refine ⟨E ∪ K₀ 𝔇, hE.union (K₀_finite 𝔇), fun s₀ hs₀ => ?_⟩
  obtain ⟨r, hr, C, hC⟩ := hG s₀ fun h => hs₀ (Or.inl h)
  have hK : (K₀ 𝔇)ᶜ ∈ 𝓝 s₀ := (K₀_finite 𝔇).isClosed.isOpen_compl.mem_nhds fun h => hs₀ (Or.inr h)
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.1 hK
  refine ⟨min r (ρ / 4), lt_min hr (by positivity), C, fun y hy hd => ?_⟩
  have hd1 : dist (MvPolynomial.eval y 𝔇.U) s₀ ≤ 3 * r :=
    hd.trans (by have := min_le_left r (ρ / 4); linarith)
  have hΦ : ExplLift.Φ 𝔇 y ≠ 0 := by
    refine phi_ne_zero_off 𝔇 hy fun hK0 => hball ?_ hK0
    rw [Metric.mem_ball]
    have := min_le_right r (ρ / 4)
    linarith
  exact ⟨hΦ, hC y hy hd1 hΦ⟩

/-- **`LocTrivHyp` from the growth condition.** -/
theorem locTrivHyp_of_growth {𝔇 : CubeDatum} (h : GrowthHyp 𝔇) : LocTrivHyp 𝔇 :=
  locTrivHyp_of_malgrange (malgrangeHyp_of_growth h)

/-- **`∀ n, VarInclusion n` with the growth condition at infinity in place of the isotopy.** -/
theorem varInclusion_all_growth (hL : ∀ n, LiftHyp n) (hG : ∀ 𝔇 : CubeDatum, GrowthHyp 𝔇)
    (hTube : ∀ 𝔇 : CubeDatum, TubeHypAt 𝔇)
    (hP : ∀ 𝔇 : CubeDatum, 𝔇.q = 1 → RayOne.PlaneRepHyp 𝔇)
    (hRF : ∀ 𝔇 : CubeDatum, 2 ≤ 𝔇.q → RayFibHyp 𝔇) : ∀ n, VarInclusion n :=
  varInclusion_all_malgrange hL (fun 𝔇 => malgrangeHyp_of_growth (hG 𝔇)) hTube hP hRF

end SemialgMoments.ArithVar.VarN
