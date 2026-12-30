module

public import SemialgMoments.New.PolyOneVarCurve
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic

/-!
# The curve `t u(ξ) = 1` for a polynomial `u`: regular locus and uniformisation at `t = 0`

* `curvePoly u = t·u(ξ) - 1 ∈ ℂ[t][ξ]`; `spec_curvePoly`, `natDegree_curvePoly`,
  `regular_curvePoly` (`t ≠ 0` not the inverse of a critical value is regular).
* `exists_uniformiser` — for `d = deg u ≥ 1` there is `φ` holomorphic and injective on a disc
  about `0`, `φ 0 = 0`, with `s^d · u(1/φ(s)) = 1` for `s ≠ 0`: the roots of `u(ξ) = 1/t` near
  `t = 0` are `1/φ(ζ s)`, `s^d = t`, `ζ^d = 1` (total ramification at `t = 0`).
* `roots_curve_small` — for `0 < |s| < ε` these are all the roots.
-/

@[expose] public section
noncomputable section

open Filter Topology unitInterval Polynomial

namespace SemialgMoments

namespace BranchClaim

open Monodromy Submodule BranchSpace

/-- The polynomial `t·u(ξ) - 1`, as a polynomial in `ξ` over `ℂ[t]`. -/
def curvePoly (u : ℂ[X]) : ℂ[X][X] := C X * u.map C - 1

theorem spec_curvePoly (u : ℂ[X]) (t : ℂ) : spec (curvePoly u) t = C t * u - 1 := by
  simp only [spec, curvePoly, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_one,
    Polynomial.map_map, map_C, coe_evalRingHom, eval_X]
  congr 2
  have : (evalRingHom t).comp (C : ℂ →+* ℂ[X]) = RingHom.id ℂ := by
    ext; simp
  rw [this, Polynomial.map_id]

theorem eval_spec_curvePoly (u : ℂ[X]) (t ξ : ℂ) :
    (spec (curvePoly u) t).eval ξ = t * u.eval ξ - 1 := by
  simp [spec_curvePoly]

theorem natDegree_curvePoly {u : ℂ[X]} (_hd : 0 < u.natDegree) :
    (curvePoly u).natDegree = u.natDegree := by
  rw [curvePoly, show (1 : ℂ[X][X]) = C 1 from rfl, natDegree_sub_C,
    natDegree_C_mul X_ne_zero, natDegree_map_eq_of_injective C_injective]

theorem leadingCoeff_curvePoly {u : ℂ[X]} (hd : 0 < u.natDegree) :
    (curvePoly u).leadingCoeff = X * C u.leadingCoeff := by
  rw [leadingCoeff, natDegree_curvePoly hd, curvePoly, coeff_sub, coeff_C_mul, coeff_map,
    coeff_one, ite_eq_right hd.ne', sub_zero, coeff_natDegree]

theorem regular_curvePoly {u : ℂ[X]} (hd : 0 < u.natDegree) {t : ℂ} (ht : t ≠ 0)
    (h : ∀ β, u.derivative.eval β = 0 → t * u.eval β ≠ 1) : t ∈ Regular (curvePoly u) := by
  refine ⟨?_, ?_⟩
  · rw [leadingCoeff_curvePoly hd]
    rw [eval_mul, eval_X, eval_C]
    exact mul_ne_zero ht (leadingCoeff_ne_zero.2 fun h0 => by simp [h0] at hd)
  · rw [spec_curvePoly, separable_def, isCoprime_iff_aeval_ne_zero_of_isAlgClosed (k := ℂ) ℂ]
    intro β
    by_cases hβ : u.derivative.eval β = 0
    · left
      have := h β hβ
      simpa [sub_eq_zero] using this
    · right
      simpa using ⟨ht, hβ⟩

/-- For `v ≠ 0`: `u(1/v) = ũ(v) v^{-d}`, `ũ` the reversed polynomial. -/
theorem eval_inv_eq_reverse (u : ℂ[X]) {v : ℂ} (hv : v ≠ 0) :
    u.eval v⁻¹ = u.reverse.eval v * (v⁻¹) ^ u.natDegree := by
  let _ : Invertible (v⁻¹) := invertibleOfNonzero (inv_ne_zero hv)
  have := eval₂_reverse_mul_pow (RingHom.id ℂ) v⁻¹ u
  rw [invOf_eq_inv, inv_inv] at this
  simpa [eval₂_id] using this.symm

/-- **Uniformisation at `t = 0`.** -/
theorem exists_uniformiser {u : ℂ[X]} (hd : 0 < u.natDegree) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ φ : ℂ → ℂ, (∀ s, ‖s‖ < ε → AnalyticAt ℂ φ s) ∧
      (∀ s, ‖s‖ < ε → s ≠ 0 → φ s ≠ 0 ∧ s ^ u.natDegree * u.eval (φ s)⁻¹ = 1) ∧
      (∀ s s', ‖s‖ < ε → ‖s'‖ < ε → φ s = φ s' → s = s') := by
  set d := u.natDegree with hdd
  have hd' : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hd.ne'
  have hu0 : u ≠ 0 := fun h => by rw [hdd, h] at hd; simp at hd
  set c := u.leadingCoeff with hc
  have hc0 : c ≠ 0 := leadingCoeff_ne_zero.2 hu0
  obtain ⟨c₁, hc₁⟩ := IsAlgClosed.exists_pow_nat_eq c hd
  have hc₁0 : c₁ ≠ 0 := fun h => hc0 (by rw [← hc₁, h, zero_pow hd.ne'])
  set ut : ℂ → ℂ := fun v => u.reverse.eval v with hut
  have hut0 : ut 0 = c := by
    change u.reverse.eval 0 = c
    rw [← coeff_zero_eq_eval_zero, coeff_zero_reverse]
  have hut_an : ∀ v, AnalyticAt ℂ ut v := fun v =>
    AnalyticOnNhd.eval_polynomial u.reverse v trivial
  set κ : ℂ → ℂ := fun v => c₁⁻¹ * Complex.exp (-Complex.log (ut v / c) / d) with hκ
  set ψ : ℂ → ℂ := fun v => v * κ v with hψ
  have hκ_an : AnalyticAt ℂ κ 0 := by
    refine analyticAt_const.mul (AnalyticAt.cexp ?_)
    refine (AnalyticAt.neg (AnalyticAt.clog ((hut_an 0).div analyticAt_const hc0) ?_)).div
      analyticAt_const hd'
    change ut 0 / c ∈ Complex.slitPlane
    rw [hut0, div_self hc0]
    exact Complex.one_mem_slitPlane
  have hψ_an : AnalyticAt ℂ ψ 0 := analyticAt_id.mul hκ_an
  have hκ0 : κ 0 = c₁⁻¹ := by
    simp only [hκ]
    rw [hut0, div_self hc0]
    simp
  have hψ0 : ψ 0 = 0 := by simp [hψ]
  have hderiv : deriv ψ 0 = c₁⁻¹ := by
    have h1 : HasDerivAt ψ (1 * κ 0 + 0 * deriv κ 0) 0 :=
      (hasDerivAt_id (0 : ℂ)).mul hκ_an.differentiableAt.hasDerivAt
    rw [h1.deriv, hκ0]; ring
  have hderiv0 : deriv ψ 0 ≠ 0 := by rw [hderiv]; exact inv_ne_zero hc₁0
  set φ : ℂ → ℂ := hψ_an.hasStrictDerivAt.localInverse _ _ _ hderiv0 with hφ
  have hφ_an : AnalyticAt ℂ φ (ψ 0) := hψ_an.analyticAt_localInverse hderiv0
  have hright : ∀ᶠ s in 𝓝 (ψ 0), ψ (φ s) = s :=
    hψ_an.hasStrictDerivAt.eventually_right_inverse hderiv0
  have hφ0 : φ (ψ 0) = 0 := HasStrictFDerivAt.localInverse_apply_image ..
  rw [hψ0] at hφ_an hright hφ0
  -- the algebraic identity near `0`
  have hN : ∀ᶠ v in 𝓝 (0 : ℂ), ut v ≠ 0 ∧ ψ v ^ d * ut v = v ^ d := by
    have hne : ∀ᶠ v in 𝓝 (0 : ℂ), ut v ≠ 0 :=
      (hut_an 0).continuousAt.eventually_ne (by rw [hut0]; exact hc0)
    filter_upwards [hne] with v hv
    refine ⟨hv, ?_⟩
    have hw : ut v / c ≠ 0 := div_ne_zero hv hc0
    have e1 : Complex.exp (-Complex.log (ut v / c) / d) ^ d = (ut v / c)⁻¹ := by
      rw [← Complex.exp_nat_mul, mul_div_cancel₀ _ hd', Complex.exp_neg, Complex.exp_log hw]
    simp only [hψ, hκ]
    rw [mul_pow, mul_pow, e1, inv_pow, hc₁]
    field_simp
  have hN' : ∀ᶠ s in 𝓝 (0 : ℂ), ut (φ s) ≠ 0 ∧ ψ (φ s) ^ d * ut (φ s) = φ s ^ d := by
    have hcont : ContinuousAt φ 0 := hφ_an.continuousAt
    have : ∀ᶠ v in 𝓝 (φ 0), ut v ≠ 0 ∧ ψ v ^ d * ut v = v ^ d := by rw [hφ0]; exact hN
    exact hcont.eventually this
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1
    (hφ_an.eventually_analyticAt.and (hright.and hN'))
  have hb : ∀ s : ℂ, ‖s‖ < ε → s ∈ Metric.ball (0 : ℂ) ε := fun s hs => mem_ball_zero_iff.2 hs
  refine ⟨ε, hε, φ, fun s hs => (hball s (hb s hs)).1, fun s hs hs0 => ?_, fun s s' hs hs' h => ?_⟩
  · obtain ⟨-, h2, h3, h4⟩ := hball s (hb s hs)
    have hφs : φ s ≠ 0 := fun h => hs0 (by rw [← h2, h, hψ0])
    refine ⟨hφs, ?_⟩
    rw [eval_inv_eq_reverse u hφs, ← h2]
    rw [h2] at h4 ⊢
    have : s ^ d * (ut (φ s) * (φ s)⁻¹ ^ d) = (s ^ d * ut (φ s)) * (φ s)⁻¹ ^ d := by ring
    rw [show u.reverse.eval (φ s) = ut (φ s) from rfl, this, h4, inv_pow,
      mul_inv_cancel₀ (pow_ne_zero _ hφs)]
  · rw [← (hball s (hb s hs)).2.1, ← (hball s' (hb s' hs')).2.1, h]

theorem germ_finsetSum {κ : Type*} (s : Finset κ) {t₀ : ℂ} (f : κ → ℂ → ℂ) :
    ((fun z => ∑ i ∈ s, f i z : ℂ → ℂ) : GermAt t₀) = ∑ i ∈ s, ((f i : ℂ → ℂ) : GermAt t₀) := by
  have h1 : (fun z => ∑ i ∈ s, f i z : ℂ → ℂ) = ∑ i ∈ s, f i := by
    funext z
    simp [Finset.sum_apply]
  have h2 : ∀ g : ℂ → ℂ, ((g : ℂ → ℂ) : GermAt t₀) = Germ.coeRingHom (𝓝 t₀) g := fun _ => rfl
  rw [h1, h2, map_sum]
  rfl

/-- Summing over the orbit `ζ ωⁿ`, `n < d`, of a `d`-th root of unity is summing over all
`d`-th roots of unity. -/
theorem sum_range_rootOrbit {V : Type*} [AddCommMonoid V] {d : ℕ} (hd : 0 < d) {ζ : ℂ}
    (hζ : ζ ^ d = 1) (f : ℂ → V) :
    ∑ n ∈ Finset.range d, f (ζ * omega d ^ n) = ∑ η ∈ nthRootsFinset d (1 : ℂ), f η := by
  have hω := Complex.isPrimitiveRoot_exp d hd.ne'
  have hζ0 : ζ ≠ 0 := fun h => by simp [h, hd.ne'] at hζ
  have hinj : Set.InjOn (fun n : ℕ => ζ * omega d ^ n) (Finset.range d : Set ℕ) := by
    intro n hn m hm h
    exact hω.pow_inj (Finset.mem_range.1 hn) (Finset.mem_range.1 hm) (mul_left_cancel₀ hζ0 h)
  have himg : (Finset.range d).image (fun n : ℕ => ζ * omega d ^ n) = nthRootsFinset d (1 : ℂ) := by
    refine Finset.eq_of_subset_of_card_le (fun x hx => ?_) ?_
    · obtain ⟨n, -, rfl⟩ := Finset.mem_image.1 hx
      rw [mem_nthRootsFinset hd, mul_pow, hζ, one_mul]
      exact omega_pow_pow hd n
    · rw [Finset.card_image_of_injOn hinj, Finset.card_range, hω.card_nthRootsFinset]
  rw [← himg, Finset.sum_image hinj]

section Small

variable {u : ℂ[X]} {ε : ℝ} {φ : ℂ → ℂ}

/-- **The fibre over a small `t = s^d`**: the roots of `t u(ξ) = 1` are the `1/φ(ζ s)`,
`ζ^d = 1`, pairwise distinct. -/
theorem fibreSum_small (hd : 0 < u.natDegree)
    (hroot : ∀ s, ‖s‖ < ε → s ≠ 0 → φ s ≠ 0 ∧ s ^ u.natDegree * u.eval (φ s)⁻¹ = 1)
    (hinj : ∀ s s', ‖s‖ < ε → ‖s'‖ < ε → φ s = φ s' → s = s') {s : ℂ} (hs : ‖s‖ < ε)
    (hs0 : s ≠ 0) (F : ℂ → ℂ) :
    fibreSum (curvePoly u) F (s ^ u.natDegree) =
      ∑ ζ ∈ nthRootsFinset u.natDegree (1 : ℂ), F (φ (ζ * s))⁻¹ := by
  set d := u.natDegree with hdd
  have hω := Complex.isPrimitiveRoot_exp d hd.ne'
  have hnorm : ∀ ζ : ℂ, ζ ^ d = 1 → ‖ζ * s‖ < ε := fun ζ hζ => by
    rw [norm_mul, Complex.norm_eq_one_of_pow_eq_one hζ hd.ne', one_mul]; exact hs
  have hne : ∀ ζ : ℂ, ζ ^ d = 1 → ζ * s ≠ 0 := fun ζ hζ =>
    mul_ne_zero (fun h => by simp [h, hd.ne'] at hζ) hs0
  have hlead : (curvePoly u).leadingCoeff.eval (s ^ d) ≠ 0 := by
    rw [leadingCoeff_curvePoly hd, eval_mul, eval_X, eval_C]
    exact mul_ne_zero (pow_ne_zero _ hs0) (leadingCoeff_ne_zero.2 fun h0 => by
      rw [hdd, h0] at hd; simp at hd)
  have hI : Set.InjOn (fun ζ : ℂ => (φ (ζ * s))⁻¹) (nthRootsFinset d (1 : ℂ) : Set ℂ) := by
    intro ζ hζ ζ' hζ' h
    have h1 := (mem_nthRootsFinset hd 1).1 hζ
    have h2 := (mem_nthRootsFinset hd 1).1 hζ'
    exact mul_right_cancel₀ hs0 (hinj _ _ (hnorm ζ h1) (hnorm ζ' h2) (inv_injective h))
  have himg : (nthRootsFinset d (1 : ℂ)).image (fun ζ : ℂ => (φ (ζ * s))⁻¹) =
      (spec (curvePoly u) (s ^ d)).roots.toFinset := by
    refine Finset.eq_of_subset_of_card_le (fun x hx => ?_) ?_
    · obtain ⟨ζ, hζ, rfl⟩ := Finset.mem_image.1 hx
      have h1 := (mem_nthRootsFinset hd 1).1 hζ
      rw [Multiset.mem_toFinset, mem_roots (spec_ne_zero hlead), IsRoot.def,
        eval_spec_curvePoly]
      have := (hroot _ (hnorm ζ h1) (hne ζ h1)).2
      rw [mul_pow, h1, one_mul] at this
      rw [this, sub_self]
    · rw [Finset.card_image_of_injOn hI, hω.card_nthRootsFinset]
      refine (Multiset.toFinset_card_le _).trans ((card_roots' _).trans ?_)
      rw [natDegree_spec hlead, natDegree_curvePoly hd]
  rw [fibreSum, ← himg, Finset.sum_image hI]

/-- The local sheets near a small positive `t₀`: `z ↦ 1/φ(ζ z^{1/d})`. -/
def sheetFn (φ : ℂ → ℂ) (d : ℕ) (ζ : ℂ) : ℂ → ℂ := fun z => (φ (ζ * kroot d z))⁻¹

theorem eventually_kroot_small {d : ℕ} (hd : 0 < d) {ε : ℝ} (hε : 0 < ε) {t₀ : ℝ} (ht0 : 0 < t₀)
    (ht1 : t₀ < ε ^ d) :
    ∀ᶠ z in 𝓝 (t₀ : ℂ), z ≠ 0 ∧ kroot d z ^ d = z ∧ ‖kroot d z‖ < ε ∧ kroot d z ≠ 0 := by
  have h00 : (t₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht0.ne'
  have hlt : ∀ᶠ z in 𝓝 (t₀ : ℂ), ‖z‖ < ε ^ d :=
    continuous_norm.continuousAt.eventually_lt continuousAt_const (by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0]; exact ht1)
  filter_upwards [eventually_ne_nhds h00, hlt] with z hz hz'
  exact ⟨hz, kroot_pow hd hz, norm_lt_of_pow hε (kroot_pow hd hz) hz', kroot_ne_zero d z⟩

theorem fibreSum_eventuallyEq_sheetFn (hd : 0 < u.natDegree) (hε : 0 < ε)
    (hroot : ∀ s, ‖s‖ < ε → s ≠ 0 → φ s ≠ 0 ∧ s ^ u.natDegree * u.eval (φ s)⁻¹ = 1)
    (hinj : ∀ s s', ‖s‖ < ε → ‖s'‖ < ε → φ s = φ s' → s = s') {t₀ : ℝ} (ht0 : 0 < t₀)
    (ht1 : t₀ < ε ^ u.natDegree) (F : ℂ → ℂ) :
    fibreSum (curvePoly u) F =ᶠ[𝓝 (t₀ : ℂ)]
      fun z => ∑ ζ ∈ nthRootsFinset u.natDegree (1 : ℂ), F (sheetFn φ u.natDegree ζ z) := by
  filter_upwards [eventually_kroot_small hd hε ht0 ht1] with z hz
  have := fibreSum_small hd hroot hinj hz.2.2.1 hz.2.2.2 F
  rw [hz.2.1] at this
  exact this

theorem analyticAt_sheetFn (hd : 0 < u.natDegree) (hε : 0 < ε)
    (hφ : ∀ s, ‖s‖ < ε → AnalyticAt ℂ φ s)
    (hroot : ∀ s, ‖s‖ < ε → s ≠ 0 → φ s ≠ 0 ∧ s ^ u.natDegree * u.eval (φ s)⁻¹ = 1)
    {t₀ : ℝ} (ht0 : 0 < t₀) (ht1 : t₀ < ε ^ u.natDegree) {ζ : ℂ} (hζ : ζ ^ u.natDegree = 1) :
    AnalyticAt ℂ (sheetFn φ u.natDegree ζ) (t₀ : ℂ) := by
  obtain ⟨-, h2, h3, h4⟩ := (eventually_kroot_small hd hε ht0 ht1).self_of_nhds
  have hζ0 : ζ ≠ 0 := fun h => by simp [h, hd.ne'] at hζ
  have hn : ‖ζ * kroot u.natDegree (t₀ : ℂ)‖ < ε := by
    rw [norm_mul, Complex.norm_eq_one_of_pow_eq_one hζ hd.ne', one_mul]; exact h3
  have hk : AnalyticAt ℂ (fun z => ζ * kroot u.natDegree z) (t₀ : ℂ) :=
    analyticAt_const.mul (analyticAt_kroot _ (Complex.ofReal_mem_slitPlane.2 ht0))
  exact (AnalyticAt.comp (f := fun z => ζ * kroot u.natDegree z) (hφ _ hn) hk).inv
    (hroot _ hn (mul_ne_zero hζ0 h4)).1

/-- Every local root function at `t₀` is one of the `1/φ(ζ z^{1/d})`. -/
theorem exists_sheetFn (hd : 0 < u.natDegree) (hε : 0 < ε)
    (hφ : ∀ s, ‖s‖ < ε → AnalyticAt ℂ φ s)
    (hroot : ∀ s, ‖s‖ < ε → s ≠ 0 → φ s ≠ 0 ∧ s ^ u.natDegree * u.eval (φ s)⁻¹ = 1)
    (hinj : ∀ s s', ‖s‖ < ε → ‖s'‖ < ε → φ s = φ s' → s = s') {t₀ : ℝ} (ht0 : 0 < t₀)
    (ht1 : t₀ < ε ^ u.natDegree) (ht₀ : (t₀ : ℂ) ∈ Regular (curvePoly u))
    (j : Fin (curvePoly u).natDegree) :
    ∃ ζ : ℂ, ζ ^ u.natDegree = 1 ∧
      (localBranches ht₀).φ j =ᶠ[𝓝 (t₀ : ℂ)] sheetFn φ u.natDegree ζ := by
  set B := localBranches ht₀
  set d := u.natDegree with hdd
  obtain ⟨h1, h2, h3, h4⟩ := (eventually_kroot_small hd hε ht0 ht1).self_of_nhds
  -- the value of the sheet at `t₀` is one of the `1/φ(ζ s₀)`
  have hmem : B.φ j (t₀ : ℂ) ∈ (spec (curvePoly u) (t₀ : ℂ)).roots.toFinset := by
    rw [Multiset.mem_toFinset, mem_roots (spec_ne_zero ht₀.1)]
    exact B.root _ B.center_mem j
  have hsum := fibreSum_small hd hroot hinj h3 h4
    (fun ξ => if ξ = B.φ j (t₀ : ℂ) then (1 : ℂ) else 0)
  rw [← hdd, h2, fibreSum, Finset.sum_ite_eq' _ _ _, ite_eq_left hmem] at hsum
  obtain ⟨ζ, hζ, hζv⟩ : ∃ ζ ∈ nthRootsFinset d (1 : ℂ),
      (φ (ζ * kroot d (t₀ : ℂ)))⁻¹ = B.φ j (t₀ : ℂ) := by
    by_contra hcon
    push Not at hcon
    rw [Finset.sum_eq_zero fun ζ hζ => ite_eq_right (hcon ζ hζ)] at hsum
    exact one_ne_zero hsum
  have hζ' := (mem_nthRootsFinset hd 1).1 hζ
  refine ⟨ζ, hζ', (B.eventuallyEq_of_root B.center_mem
    (analyticAt_sheetFn hd hε hφ hroot ht0 ht1 hζ').continuousAt j hζv ?_).symm⟩
  filter_upwards [eventually_kroot_small hd hε ht0 ht1] with z hz
  have hn : ‖ζ * kroot d z‖ < ε := by
    rw [norm_mul, Complex.norm_eq_one_of_pow_eq_one hζ' hd.ne', one_mul]; exact hz.2.2.1
  have hζ0 : ζ ≠ 0 := fun h => by simp [h, hd.ne'] at hζ'
  have := (hroot _ hn (mul_ne_zero hζ0 hz.2.2.2)).2
  rw [mul_pow, hζ', one_mul, hz.2.1] at this
  rw [eval_spec_curvePoly]
  change z * u.eval (φ (ζ * kroot d z))⁻¹ - 1 = 0
  rw [this, sub_self]

/-- **The circle about `0` permutes the local sheets cyclically.**  Along a loop inside the
small disc whose root continuation ends with the factor `ω`, `Q(1/φ(ζ z^{1/d}))` continues to
`Q(1/φ(ζ ω z^{1/d}))`. -/
theorem cont_sheetFn (hd : 0 < u.natDegree) (hε : 0 < ε)
    (hφ : ∀ s, ‖s‖ < ε → AnalyticAt ℂ φ s)
    (hroot : ∀ s, ‖s‖ < ε → s ≠ 0 → φ s ≠ 0 ∧ s ^ u.natDegree * u.eval (φ s)⁻¹ = 1)
    {S : Set ℂ} {Q : ℂ → ℂ} (hQ : ∀ t ξ, t ∉ S → t * u.eval ξ = 1 → AnalyticAt ℂ Q ξ)
    {t₀ : ℂ} (γ : Loop S t₀) (hγ0 : ∀ s, γ.1 s ≠ 0) (hγ : ∀ s, ‖γ.1 s‖ < ε ^ u.natDegree)
    {ω : ℂ} (hre : RootEnd u.natDegree t₀ γ.1 ω) {ζ : ℂ} (hζ : ζ ^ u.natDegree = 1) :
    Cont γ.1 ((fun z => Q (sheetFn φ u.natDegree ζ z) : ℂ → ℂ) : GermAt t₀)
      ((fun z => Q (sheetFn φ u.natDegree (ζ * ω) z) : ℂ → ℂ) : GermAt t₀) := by
  set d := u.natDegree with hdd
  obtain ⟨r, hr, hrt, hr0, hr1⟩ := hre
  have hζ0 : ζ ≠ 0 := fun h => by simp [h, hd.ne'] at hζ
  have hr' : IsContinuation γ.1 (fun t z => ζ * r t z) :=
    hr.postcomp (φ := fun w => ζ * w) fun w => analyticAt_const.mul analyticAt_id
  have hq : IsContinuation (fun t => (fun t z => ζ * r t z) t (γ.1 t))
      (fun _ => fun s => Q (φ s)⁻¹) :=
    isContinuation_const fun t => by
      have hp : (ζ * r t (γ.1 t)) ^ d = γ.1 t := by
        rw [mul_pow, hζ, one_mul, (hrt t).self_of_nhds]
      have hn : ‖ζ * r t (γ.1 t)‖ < ε := norm_lt_of_pow hε hp (hγ t)
      have h0 : ζ * r t (γ.1 t) ≠ 0 := fun h => hγ0 t (by rw [← hp, h, zero_pow hd.ne'])
      obtain ⟨h1, h2⟩ := hroot _ hn h0
      rw [hp] at h2
      exact AnalyticAt.comp (f := fun s => (φ s)⁻¹) (hQ _ _ (γ.2 t) h2) ((hφ _ hn).inv h1)
  refine ⟨_, hr'.pullback hq, Germ.coe_eq.2 ?_, Germ.coe_eq.2 ?_⟩
  · filter_upwards [hr0] with z hz
    simp only [sheetFn]
    rw [hz]
  · filter_upwards [hr1] with z hz
    simp only [sheetFn]
    rw [hz, mul_assoc]

end Small

end BranchClaim

end SemialgMoments

end
end

#print axioms SemialgMoments.BranchClaim.exists_uniformiser
#print axioms SemialgMoments.BranchClaim.exists_sheetFn
#print axioms SemialgMoments.BranchClaim.cont_sheetFn
