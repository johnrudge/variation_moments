module

public import SemialgMoments.New.ArithVarNTransportCurve
public import SemialgMoments.New.ArithVarInclSA

/-!
# `TransportHyp 1`, unconditionally

For cube data of dimension `p = 1` (`q = 0`: `Y` is a curve) the fibre periods are algebraic
germs (`fibPer_algAt`).  Hence a function `g` which near `x₁` is `Σ_j z⁻¹ a_j(1/z)` with `a_j` in
the difference systems satisfies a polynomial relation `Q(z, g(z)/2πi) = 0` over `ℚ̄` near `x₁`;
the relation propagates along the segment `(0, x₁]` on which `g` is analytic, and a continuous
root of a non-zero polynomial over `ℚ̄` is semialgebraic near `0+` (`exists_sa_of_root`).  So
`g ∈ 2πi ℐ_0`.  No hypothesis is needed, and the exceptional set is empty: the segment may cross
singular values of the pieces.

* `inI_zero_of_algAt`: a function analytic along `(0, x₁]` whose germ at `x₁` is algebraic over
  `ℚ̄[z]` is in `ℐ_0`.
* `algAt_comp_inv`: algebraic germs are stable under `z ↦ 1/z`.
* `transport_curve`, `transportHyp_one : TransportHyp 1`.
-/

@[expose] public section
noncomputable section

open Filter Topology Polynomial Problem26 Set MeasureTheory

namespace SemialgMoments.ArithVar.VarN

open SemialgMoments.OneVar CubeDatum

theorem analyticAt_bev (Q : KZ.Qbar[X][X]) {G : ℂ → ℂ} {z : ℂ} (hG : AnalyticAt ℂ G z) :
    AnalyticAt ℂ (fun z => bev Q z (G z)) z := by
  simp only [bev_eq_sum]
  refine Finset.analyticAt_fun_sum _ fun i _ => ?_
  have hp : AnalyticAt ℂ (fun z => (Q.coeff i).eval₂ (algebraMap KZ.Qbar ℂ) z) z := by
    have e : (fun z => (Q.coeff i).eval₂ (algebraMap KZ.Qbar ℂ) z) =
        fun z => ((Q.coeff i).map (algebraMap KZ.Qbar ℂ)).eval z := by
      funext z; rw [eval_map]
    rw [e]
    exact ((Q.coeff i).map _).differentiable.analyticAt z
  exact hp.mul (hG.pow i)

/-- **An algebraic germ continued along `(0, x₁]` is in `ℐ_0`.** -/
theorem inI_zero_of_algAt {x₁ : ℝ} (hx₁ : 0 < x₁) {G : ℂ → ℂ}
    (han : ∀ x : ℝ, 0 < x → x ≤ x₁ → AnalyticAt ℂ G x) (halg : AlgAt (x₁ : ℂ) G) :
    InI 0 fun r => G r := by
  obtain ⟨Q, hQ0, hQ⟩ := algAt_iff.1 halg
  set D : ℂ → ℂ := fun z => bev Q z (G z) with hD
  have hDa : ∀ x : ℝ, 0 < x → x ≤ x₁ → AnalyticAt ℂ D x := fun x hx hx' =>
    analyticAt_bev Q (han x hx hx')
  have hD1 : ∀ᶠ z in 𝓝 (x₁ : ℂ), D z = 0 :=
    (hDa x₁ hx₁ le_rfl).frequently_zero_iff_eventually_zero.1 hQ.frequently
  have hseg := chk_segment hDa hD1 hx₁
  obtain ⟨k, hk, hev⟩ := Incl.exists_sa_of_root hQ0 (h := fun x : ℝ => G x) hx₁
    (fun x hx => ((han x hx.1 hx.2.le).continuousAt).comp Complex.continuous_ofReal.continuousAt)
    (fun x hx => hseg x hx.1 hx.2.le)
  exact (inI_zero_iff _).2 ⟨k, hk, hev⟩

/-- **Substitution `z ↦ 1/z`** for algebraic germs. -/
theorem algAt_comp_inv {s₁ : ℂ} (hs₁ : s₁ ≠ 0) {φ : ℂ → ℂ} (hφ : AlgAt s₁ φ) :
    AlgAt s₁⁻¹ fun z => φ z⁻¹ := by
  obtain ⟨P, hP0, hP⟩ := algAt_iff.1 hφ
  refine algAt_of_bev_inv (inv_ne_zero hs₁) hP0 ?_
  have ht : Tendsto (fun z : ℂ => z⁻¹) (𝓝[≠] s₁⁻¹) (𝓝[≠] s₁) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have := (continuousAt_inv₀ (inv_ne_zero hs₁)).tendsto
      rw [inv_inv] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with z hz
      intro h
      apply hz
      have h' : z⁻¹ = s₁ := h
      rw [← h', inv_inv]
      rfl
  exact ht.eventually hP

/-- **Transport for curve data**: no exceptional set at all. -/
theorem transport_curve {J : ℕ} (𝔇 : Fin J → CubeDatum) (halg : ∀ j, (𝔇 j).Alg)
    (hq : ∀ j, (𝔇 j).q = 0) {x₁ : ℝ}
    {g : ℂ → ℂ} {a : Fin J → ℂ → ℂ} (hx₁ : 0 < x₁) (ha : ∀ j, (𝔇 j).Afib (x₁ : ℂ)⁻¹ (a j))
    (hg : g =ᶠ[𝓝 (x₁ : ℂ)] (fun z => ∑ j, z⁻¹ * a j z⁻¹))
    (han : ∀ x : ℝ, 0 < x → x ≤ x₁ → AnalyticAt ℂ g x) : InTwoPiI 1 fun r => g r := by
  set c : ℂ := 2 * Real.pi * Complex.I with hc
  have hc0 : c ≠ 0 := by
    simp [hc, Real.pi_ne_zero, Complex.I_ne_zero]
  have hx₁0 : (x₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hx₁.ne'
  choose Φ hΦ using ha
  set φ : ℂ → ℂ := fun s => s * ∑ j, (𝔇 j).fibPer (Φ j) s with hφ
  have hφa : AlgAt (x₁ : ℂ)⁻¹ φ :=
    (algAt_id _).fun_mul (AlgAt.fun_sum _ fun j _ => fibPer_algAt (𝔇 j) (halg j) (hq j) (Φ j))
  have hψ : AlgAt (x₁ : ℂ) fun z => φ z⁻¹ := by
    have := algAt_comp_inv (inv_ne_zero hx₁0) hφa
    rwa [inv_inv] at this
  set G : ℂ → ℂ := fun z => g z / c with hG
  have hGe : G =ᶠ[𝓝 (x₁ : ℂ)] fun z => φ z⁻¹ := by
    have hall : ∀ᶠ z in 𝓝 (x₁ : ℂ), ∀ j,
        a j z⁻¹ = 2 * Real.pi * Complex.I * (𝔇 j).fibPer (Φ j) z⁻¹ := by
      have := (continuousAt_inv₀ hx₁0).tendsto.eventually (eventually_all.2 hΦ)
      exact this
    filter_upwards [hg, hall] with z h1 h2
    simp only [hG, hφ, h1, h2, Finset.mul_sum]
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hc]
    field_simp
  have hGa : ∀ x : ℝ, 0 < x → x ≤ x₁ → AnalyticAt ℂ G x := fun x hx hx' =>
    (han x hx hx').div analyticAt_const hc0
  have hI := inI_zero_of_algAt hx₁ hGa (hψ.congr (nhdsWithin_le_nhds hGe.symm))
  refine ⟨fun r => G r, hI, Eventually.of_forall fun r => ?_⟩
  simp only [hG, hc]
  field_simp

/-- **`TransportHyp 1`.** -/
theorem transportHyp_one : TransportHyp 1 := by
  intro J 𝔇 hdim halg
  exact ⟨∅, finite_empty, fun x₁ g a hx₁ _ ha hg han =>
    transport_curve 𝔇 halg (fun j => by have := hdim j; omega) hx₁ ha hg han⟩

end SemialgMoments.ArithVar.VarN
