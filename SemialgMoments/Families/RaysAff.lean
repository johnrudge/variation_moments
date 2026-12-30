module

public import SemialgMoments.Families.RaysInf
public import SemialgMoments.Bridge
public import SemialgMoments.Region

/-!
# Corollary `rays`(2) on the rays `s = a + ξ r`

For `a, ξ ∈ ℚ̄`, `ξ ≠ 0`, the substitution `s = a + ξ s'` turns the Cauchy transform of a
presentation into `ξ⁻¹` times the Cauchy transform of the presentation with observable
`(f - a)/ξ` (`shiftPair`), and the ray `s = a + ξ r` into the ray `s' = r`, which is
`RaysInf.varInclusionInf`.  In the variable `t = 1/s` the substitution is the Möbius map
`t = μ(t') = t'/(a t' + ξ)`, with inverse `t' = ν(t) = ξ t/(1 - a t)`, and

`G'(t') = ξ/(a t' + ξ) · G(μ t')`       (`hasSum_shift`, near `t' = 0`).

Branches are moved along `ν` (`isContinuation_mob`).

* `VarOfAff M a ξ Δ`: `Δ(r) = (a + ξ r)⁻¹ (Φ - Φ')((a + ξ r)⁻¹)`, a difference of two branches of
  `H(s) = G(1/s)/s` on the ray `s = a + ξ r`, for continuations of `G` from a base point `t₀`
  with `|a t₀| < 1` along paths which avoid `t = 1/a` (that is `s = a`).
* **`varInclusion_aff`**: for a presentation of dimension `≤ n`, `Δ ∈ 2πi ℐ_{n-1}`.
-/

open Filter Topology Set Metric unitInterval Complex MeasureTheory Problem26
open OAI.NumberTheory.Transcendence

@[expose] public section
noncomputable section

namespace SemialgMoments.ArithVar

/-! ## The series identity -/

/-- A power series converging on a disc converges absolutely inside it. -/
theorem summable_norm_of_hasSum_disc {M : ℕ → ℂ} {ρ : ℝ} {G : ℂ → ℂ}
    (hG : ∀ t : ℂ, ‖t‖ < ρ → HasSum (fun m => M m * t ^ m) (G t)) {r : ℝ} (hr0 : 0 ≤ r)
    (hr : r < ρ) : Summable fun k => ‖M k‖ * r ^ k := by
  obtain ⟨r₂, hr₂, hr₂ρ⟩ := exists_between hr
  have hr₂0 : 0 < r₂ := hr0.trans_lt hr₂
  have hs := (hG (r₂ : ℂ) (by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr₂0]; exact hr₂ρ)).summable
  have ht : Tendsto (fun k => ‖M k * (r₂ : ℂ) ^ k‖) atTop (𝓝 0) := by
    simpa using hs.tendsto_atTop_zero.norm
  obtain ⟨C, hC⟩ := ht.bddAbove_range
  have hq0 : 0 ≤ r / r₂ := div_nonneg hr0 hr₂0.le
  have hq1 : r / r₂ < 1 := (div_lt_one hr₂0).2 hr₂
  refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_)
    ((summable_geometric_of_lt_one hq0 hq1).mul_left C)
  have h1 : ‖M k * (r₂ : ℂ) ^ k‖ ≤ C := hC ⟨k, rfl⟩
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr₂0] at h1
  calc ‖M k‖ * r ^ k = (‖M k‖ * r₂ ^ k) * (r / r₂) ^ k := by
        rw [div_pow]; field_simp
    _ ≤ C * (r / r₂) ^ k := mul_le_mul_of_nonneg_right h1 (by positivity)

/-- **The shifted series.**  `Σ_m (Σ_{k ≤ m} C(m,k) x^{m-k} u^k M_k) = (1-x)⁻¹ Σ_k M_k (u/(1-x))^k`
when the right side converges absolutely. -/
theorem hasSum_shift {M : ℕ → ℂ} {R : ℝ}
    (hM : ∀ r, 0 ≤ r → r < R → Summable fun k => ‖M k‖ * r ^ k)
    {u x : ℂ} (hx : ‖x‖ < 1) (hux : ‖u‖ / (1 - ‖x‖) < R) :
    HasSum (fun m => ∑ k ∈ Finset.range (m + 1), (m.choose k : ℂ) * x ^ (m - k) * u ^ k * M k)
      ((1 - x)⁻¹ * ∑' k, M k * (u / (1 - x)) ^ k) := by
  set f : ℕ × ℕ → ℂ := fun p => M p.1 * u ^ p.1 * (((p.2 + p.1).choose p.1 : ℕ) : ℂ) * x ^ p.2
    with hfdef
  have hx1 : 0 < 1 - ‖x‖ := by linarith
  have hx1' : (1 : ℂ) - x ≠ 0 := by
    intro h
    have : x = 1 := by linear_combination -h
    rw [this, norm_one] at hx
    exact lt_irrefl _ hx
  set q : ℝ := ‖u‖ / (1 - ‖x‖) with hq
  have hq0 : 0 ≤ q := div_nonneg (norm_nonneg _) hx1.le
  have hgeo : ∀ k, HasSum (fun j : ℕ => (((j + k).choose k : ℕ) : ℝ) * ‖x‖ ^ j)
      (1 / (1 - ‖x‖) ^ (k + 1)) := fun k => by
    have := hasSum_choose_mul_geometric_of_norm_lt_one (𝕜 := ℝ) k (r := ‖x‖)
      (by rwa [norm_norm])
    simpa using this
  -- absolute summability
  have hfn : Summable fun p => ‖f p‖ := by
    rw [summable_prod_of_nonneg (fun p => norm_nonneg _)]
    have hfib : ∀ k, HasSum (fun j => ‖f (k, j)‖)
        ((1 - ‖x‖)⁻¹ * (‖M k‖ * q ^ k)) := fun k => by
      have := (hgeo k).mul_left (‖M k‖ * ‖u‖ ^ k)
      convert this using 1
      · funext j
        simp only [hfdef, norm_mul, norm_pow, Complex.norm_natCast]
        ring
      · rw [hq, div_pow]; field_simp; ring
    refine ⟨fun k => (hfib k).summable, ?_⟩
    have := ((hM q hq0 hux).mul_left (1 - ‖x‖)⁻¹)
    refine this.congr fun k => ?_
    exact ((hfib k).tsum_eq).symm
  have hf : Summable f := hfn.of_norm
  set S := ∑' p, f p with hS
  have hfS : HasSum f S := hf.hasSum
  -- summing over `j` first
  have hfib' : ∀ k, HasSum (fun j => f (k, j)) (M k * u ^ k * (1 / (1 - x) ^ (k + 1))) :=
    fun k => by
      have := (hasSum_choose_mul_geometric_of_norm_lt_one (𝕜 := ℂ) k hx).mul_left (M k * u ^ k)
      convert this using 1
      funext j; simp only [hfdef]; ring
  have h1 := hfS.prod_fiberwise hfib'
  have hnx : 1 - ‖x‖ ≤ ‖(1 : ℂ) - x‖ := by
    have := norm_sub_norm_le (1 : ℂ) x
    rw [norm_one] at this
    linarith
  have hRsum : Summable fun k => M k * (u / (1 - x)) ^ k := by
    refine Summable.of_norm_bounded (hM q hq0 hux) fun k => ?_
    rw [norm_mul, norm_pow, norm_div]
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ k) (norm_nonneg _)
    exact div_le_div_of_nonneg_left (norm_nonneg _) hx1 hnx
  have h2 : HasSum (fun k => M k * u ^ k * (1 / (1 - x) ^ (k + 1)))
      ((1 - x)⁻¹ * ∑' k, M k * (u / (1 - x)) ^ k) := by
    have := hRsum.hasSum.mul_left (1 - x)⁻¹
    convert this using 1
    funext k
    rw [div_pow, pow_succ]
    field_simp
  have hSeq : S = (1 - x)⁻¹ * ∑' k, M k * (u / (1 - x)) ^ k := h1.unique h2
  rw [← hSeq]
  -- regrouping along antidiagonals
  have h3 : HasSum (f ∘ Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd) S :=
    (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.hasSum_iff).2 hfS
  have h4 := h3.sigma fun m => hasSum_fintype _
  refine h4.congr_fun fun m => ?_
  simp only [Function.comp_apply]
  rw [show (∑ p : Finset.HasAntidiagonal.antidiagonal m,
      f (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd ⟨m, p⟩)) =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal m, f p from Finset.sum_coe_sort (Finset.HasAntidiagonal.antidiagonal m) f,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkm : k ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  simp only [hfdef, Nat.sub_add_cancel hkm]
  ring

/-! ## The shifted presentation -/

/-- The observables `c₁ f + c₀`, `c₀, c₁ ∈ ℚ̄`. -/
def shiftPair (P : SemialgPair) {c₁ c₀ : ℂ} (h₁ : c₁ ∈ KZ.Qbar) (h₀ : c₀ ∈ KZ.Qbar) :
    SemialgPair where
  r := P.r
  N := P.N
  f := fun i x => c₁ * P.f i x + c₀
  g := P.g
  semialg_f := fun i => by
    have h1 := semialgFun_iff.1 (P.semialg_f i)
    have h2 : Geo.SA ∅ (fun _ : Fin (P.N i) → ℝ => c₁) := sa_qbar h₁
    have h3 : Geo.SA ∅ (fun _ : Fin (P.N i) → ℝ => c₀) := sa_qbar h₀
    exact semialgFun_iff.2 (by sadef)
  semialg_g := P.semialg_g
  integrable := fun i m => by
    have : (fun x => (c₁ * P.f i x + c₀) ^ m * P.g i x) = fun x =>
        ∑ k ∈ Finset.range (m + 1), (c₁ ^ k * c₀ ^ (m - k) * (m.choose k : ℂ)) *
          (P.f i x ^ k * P.g i x) := by
      funext x
      rw [add_pow, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [mul_pow]; ring
    rw [this]
    exact integrable_finsetSum _ fun k _ => (P.integrable i k).const_mul _

theorem shiftPair_moment (P : SemialgPair) {c₁ c₀ : ℂ} (h₁ : c₁ ∈ KZ.Qbar) (h₀ : c₀ ∈ KZ.Qbar)
    (m : ℕ) : (shiftPair P h₁ h₀).moment m =
      ∑ k ∈ Finset.range (m + 1), (m.choose k : ℂ) * c₀ ^ (m - k) * c₁ ^ k * P.moment k := by
  change ∑ i : Fin P.r, ∫ x, (c₁ * P.f i x + c₀) ^ m * P.g i x = _
  simp only [SemialgPair.moment, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : (fun x => (c₁ * P.f i x + c₀) ^ m * P.g i x) = fun x =>
      ∑ k ∈ Finset.range (m + 1), (m.choose k : ℂ) * c₀ ^ (m - k) * c₁ ^ k *
        (P.f i x ^ k * P.g i x) := by
    funext x
    rw [add_pow, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_pow]; ring
  rw [e, integral_finsetSum _ fun k _ => ((P.integrable i k).const_mul _)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_const_mul]

theorem hasPres_shift {n : ℕ} {M : ℕ → ℂ} (h : HasPres n M) {c₁ c₀ : ℂ} (h₁ : c₁ ∈ KZ.Qbar)
    (h₀ : c₀ ∈ KZ.Qbar) :
    HasPres n fun m => ∑ k ∈ Finset.range (m + 1), (m.choose k : ℂ) * c₀ ^ (m - k) * c₁ ^ k * M k := by
  obtain ⟨P, hN, hM⟩ := h
  exact ⟨shiftPair P h₁ h₀, hN, fun m => by rw [shiftPair_moment]; simp only [hM]⟩

/-- The moments of `(f - a)/ξ`. -/
def affMom (M : ℕ → ℂ) (a ξ : ℂ) (m : ℕ) : ℂ :=
  ∑ k ∈ Finset.range (m + 1), (m.choose k : ℂ) * (-a / ξ) ^ (m - k) * ξ⁻¹ ^ k * M k

/-- **The generating function of `(f - a)/ξ`** near `0`: `G'(z) = ξ/(a z + ξ) · G(z/(a z + ξ))`. -/
theorem eventually_affMom {M : ℕ → ℂ} {ρ : ℝ} {G : ℂ → ℂ}
    (hG : ∀ t : ℂ, ‖t‖ < ρ → HasSum (fun m => M m * t ^ m) (G t)) (hρ : 0 < ρ) {a ξ : ℂ}
    (hξ : ξ ≠ 0) :
    ∀ᶠ z in 𝓝 (0 : ℂ), HasSum (fun m => affMom M a ξ m * z ^ m)
      (ξ / (a * z + ξ) * G (z / (a * z + ξ))) := by
  have hM := fun r (h0 : 0 ≤ r) (h : r < ρ) => summable_norm_of_hasSum_disc hG h0 h
  -- the three smallness conditions
  have hc1 : ContinuousAt (fun z : ℂ => ‖-a / ξ * z‖) 0 := by fun_prop
  have hc2 : ContinuousAt (fun z : ℂ => ‖ξ⁻¹ * z‖ / (1 - ‖-a / ξ * z‖)) 0 := by
    refine ContinuousAt.div (by fun_prop) (by fun_prop) (by simp)
  have hden : ∀ᶠ z in 𝓝 (0 : ℂ), a * z + ξ ≠ 0 :=
    (show ContinuousAt (fun z : ℂ => a * z + ξ) 0 by fun_prop).eventually_ne (by simpa using hξ)
  have hc3 : ContinuousAt (fun z : ℂ => ‖z / (a * z + ξ)‖) 0 := by
    refine ContinuousAt.norm (ContinuousAt.div (by fun_prop) (by fun_prop) (by simpa using hξ))
  filter_upwards [hc1.eventually_lt (continuousAt_const (y := (1 : ℝ))) (by simp),
    hc2.eventually_lt (continuousAt_const (y := ρ)) (by simpa using hρ),
    hc3.eventually_lt (continuousAt_const (y := ρ)) (by simpa using hρ), hden] with z h1 h2 h3 h4
  have hs := hasSum_shift hM (u := ξ⁻¹ * z) (x := -a / ξ * z) h1 h2
  have hGz := hG _ h3
  have e0 : (1 - -a / ξ * z) = (a * z + ξ) / ξ := by field_simp; ring
  have e1 : (1 - -a / ξ * z)⁻¹ = ξ / (a * z + ξ) := by rw [e0, inv_div]
  have e2 : ξ⁻¹ * z / (1 - -a / ξ * z) = z / (a * z + ξ) := by rw [e0]; field_simp
  rw [e1, e2, hGz.tsum_eq] at hs
  refine hs.congr_fun fun m => ?_
  simp only [affMom, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkm : k ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  rw [show z ^ m = z ^ (m - k) * z ^ k by rw [← pow_add, Nat.sub_add_cancel hkm]]
  rw [mul_pow, mul_pow]; ring

/-! ## Moving continuations by the Möbius map -/

theorem mob_den {a ξ t : ℂ} (ht : a * t ≠ 1) (hξ : ξ ≠ 0) :
    a * (ξ * t / (1 - a * t)) + ξ = ξ / (1 - a * t) := by
  have : 1 - a * t ≠ 0 := sub_ne_zero.2 (Ne.symm ht)
  field_simp; ring

theorem mob_inv {a ξ t : ℂ} (ht : a * t ≠ 1) (hξ : ξ ≠ 0) :
    ξ * t / (1 - a * t) / (a * (ξ * t / (1 - a * t)) + ξ) = t := by
  have : 1 - a * t ≠ 0 := sub_ne_zero.2 (Ne.symm ht)
  have h' : 1 - t * a ≠ 0 := by rwa [mul_comm]
  rw [mob_den ht hξ]; field_simp

theorem mob_den_ne {a ξ t : ℂ} (ht : a * t ≠ 1) (hξ : ξ ≠ 0) :
    a * (ξ * t / (1 - a * t)) + ξ ≠ 0 := by
  have : 1 - a * t ≠ 0 := sub_ne_zero.2 (Ne.symm ht)
  rw [mob_den ht hξ]; exact div_ne_zero hξ this

/-- **Continuations move along `ν(t) = ξ t/(1 - a t)`.** -/
theorem isContinuation_mob {γ : unitInterval → ℂ} {F : unitInterval → ℂ → ℂ}
    (hF : Monodromy.IsContinuation γ F) {a ξ : ℂ} (hξ : ξ ≠ 0) (hγ : ∀ τ, a * γ τ ≠ 1) :
    Monodromy.IsContinuation (fun τ => ξ * γ τ / (1 - a * γ τ))
      (fun τ z => ξ / (a * z + ξ) * F τ (z / (a * z + ξ))) where
  analyticAt τ := by
    have hd := mob_den_ne (hγ τ) hξ
    have hμ : AnalyticAt ℂ (fun z : ℂ => z / (a * z + ξ)) (ξ * γ τ / (1 - a * γ τ)) :=
      analyticAt_id.div (analyticAt_const.mul analyticAt_id |>.add analyticAt_const) hd
    refine (analyticAt_const.div (analyticAt_const.mul analyticAt_id |>.add analyticAt_const)
      hd).mul ?_
    exact (hF.analyticAt τ).comp_of_eq hμ (mob_inv (hγ τ) hξ)
  locally_eq τ := by
    filter_upwards [hF.locally_eq τ] with s hs
    have hd := mob_den_ne (hγ s) hξ
    have hc : ContinuousAt (fun z : ℂ => z / (a * z + ξ)) (ξ * γ s / (1 - a * γ s)) :=
      continuousAt_id.div (by fun_prop) hd
    have ht : Tendsto (fun z : ℂ => z / (a * z + ξ)) (𝓝 (ξ * γ s / (1 - a * γ s)))
        (𝓝 (γ s)) := by
      convert hc.tendsto using 2
      exact (mob_inv (hγ s) hξ).symm
    filter_upwards [ht.eventually hs] with z hz
    rw [hz]

namespace VarN

open SemialgMoments.OneVar Monodromy CubeDatum

/-- `Δ(r) = r⁻¹ (Φ(1/r) - Φ'(1/r))` for two continuations along paths from a point `t₀` at which
both initial germs belong to every branch system containing the moment series near `0`. -/
def VarOfStart (M : ℕ → ℂ) (Δ : ℝ → ℂ) : Prop :=
  ∃ (t₀ : ℂ) (t₁ : ℝ) (γ γ' : I → ℂ) (F F' : I → ℂ → ℂ) (Φ Φ' : ℂ → ℂ),
    0 < t₁ ∧ Continuous γ ∧ Continuous γ' ∧ γ 0 = t₀ ∧ γ' 0 = t₀ ∧ γ 1 = (t₁ : ℂ)⁻¹ ∧
    γ' 1 = (t₁ : ℂ)⁻¹ ∧ IsContinuation γ F ∧ IsContinuation γ' F' ∧
    (∀ (Ω : Set ℂ) (B : ℂ → (ℂ → ℂ) → Prop), Ωᶜ.Finite → BranchSys Ω B →
      (∀ᶠ s in 𝓝[≠] (0 : ℂ), B s fun t => ∑' m, M m * t ^ m) →
      (∀ᶠ s in 𝓝[≠] t₀, B s (F 0)) ∧ (∀ᶠ s in 𝓝[≠] t₀, B s (F' 0))) ∧
    (∀ x : ℝ, 0 < x → x ≤ t₁ → AnalyticAt ℂ Φ (x : ℂ)⁻¹ ∧ AnalyticAt ℂ Φ' (x : ℂ)⁻¹) ∧
    Φ =ᶠ[𝓝 ((t₁ : ℂ)⁻¹)] F 1 ∧ Φ' =ᶠ[𝓝 ((t₁ : ℂ)⁻¹)] F' 1 ∧
    ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), Δ r = ((r : ℂ))⁻¹ * (Φ ((r : ℂ))⁻¹ - Φ' ((r : ℂ))⁻¹)

/-- **The analytic glue from a start point.** -/
theorem inTwoPiI_of_start {Ω : Set ℂ} {B : ℂ → (ℂ → ℂ) → Prop} {n : ℕ} {Δ : ℝ → ℂ} {t₀ : ℂ}
    {t₁ : ℝ} {γ γ' : I → ℂ} {F F' : I → ℂ → ℂ} {Φ Φ' : ℂ → ℂ} (ht₁ : 0 < t₁)
    (hγ : Continuous γ) (hγ' : Continuous γ') (h0 : γ 0 = t₀) (h0' : γ' 0 = t₀)
    (h1 : γ 1 = (t₁ : ℂ)⁻¹) (h1' : γ' 1 = (t₁ : ℂ)⁻¹) (hF : IsContinuation γ F)
    (hF' : IsContinuation γ' F') (hs1 : ∀ᶠ s in 𝓝[≠] t₀, B s (F 0))
    (hs2 : ∀ᶠ s in 𝓝[≠] t₀, B s (F' 0))
    (hΦ : ∀ x : ℝ, 0 < x → x ≤ t₁ → AnalyticAt ℂ Φ (x : ℂ)⁻¹ ∧ AnalyticAt ℂ Φ' (x : ℂ)⁻¹)
    (hΦ1 : Φ =ᶠ[𝓝 ((t₁ : ℂ)⁻¹)] F 1) (hΦ1' : Φ' =ᶠ[𝓝 ((t₁ : ℂ)⁻¹)] F' 1)
    (hΔ : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), Δ r = ((r : ℂ))⁻¹ * (Φ ((r : ℂ))⁻¹ - Φ' ((r : ℂ))⁻¹))
    (hfin : Ωᶜ.Finite) {A : ℂ → (ℂ → ℂ) → Prop} (hB : BranchSys Ω B)
    (hAc : ∀ {s : ℂ} {g g' : ℂ → ℂ}, A s g → g =ᶠ[𝓝 s] g' → A s g')
    (hdiff : ∀ s ∈ Ω, ∀ f g : ℂ → ℂ, B s f → B s g → A s fun z => f z - g z)
    (hray : ∀ (g : ℂ → ℂ) (x₁ : ℝ), 0 < x₁ → (x₁ : ℂ)⁻¹ ∈ Ω → A ((x₁ : ℂ)⁻¹) g →
      (∀ x : ℝ, 0 < x → x ≤ x₁ → AnalyticAt ℂ g (x : ℂ)⁻¹) →
      InTwoPiI n fun r => ((r : ℂ))⁻¹ * g ((r : ℂ))⁻¹) :
    InTwoPiI n Δ := by
  have hpath : ∀ {γ : I → ℂ} {F : I → ℂ → ℂ}, Continuous γ → γ 0 = t₀ → γ 1 = (t₁ : ℂ)⁻¹ →
      IsContinuation γ F → (∀ᶠ s in 𝓝[≠] t₀, B s (F 0)) →
      ∀ᶠ s in 𝓝[≠] ((t₁ : ℂ)⁻¹), B s (F 1) := by
    intro γ F hγ h0 h1 hF hst
    have := IsContinuation.branch_punctured hB hfin hγ hF (by rw [h0]; exact hst) 1
    rwa [h1] at this
  have hev : ∀ᶠ s in 𝓝[≠] ((t₁ : ℂ)⁻¹), (B s (F 1) ∧ B s (F' 1)) ∧ s ∈ Ω ∧
      (Φ =ᶠ[𝓝 s] F 1 ∧ Φ' =ᶠ[𝓝 s] F' 1) :=
    ((hpath hγ h0 h1 hF hs1).and (hpath hγ' h0' h1' hF' hs2)).and
      ((Incl.eventually_mem_of_finite_compl hfin ((t₁ : ℂ)⁻¹)).and
      (((eventually_eventually_nhds.2 hΦ1).and (eventually_eventually_nhds.2 hΦ1')).filter_mono
        nhdsWithin_le_nhds))
  have hpos : ∀ᶠ x : ℝ in 𝓝[<] t₁, 0 < x :=
    nhdsWithin_le_nhds ((lt_mem_nhds ht₁))
  obtain ⟨x₁, ⟨⟨hb1, hb2⟩, hxΩ, he1, he2⟩, hx0, hxt⟩ :=
    (((tendsto_inv_left ht₁).eventually hev).and (hpos.and self_mem_nhdsWithin)).exists
  have hxt' : x₁ < t₁ := hxt
  have hA : A ((x₁ : ℂ)⁻¹) fun z => Φ z - Φ' z := by
    refine hAc (hdiff _ hxΩ _ _ hb1 hb2) ?_
    filter_upwards [he1, he2] with z e1 e2
    rw [e1, e2]
  have := hray (fun z => Φ z - Φ' z) x₁ hx0 hxΩ hA fun x hx hx' =>
    ((hΦ x hx (hx'.trans hxt'.le)).1.sub (hΦ x hx (hx'.trans hxt'.le)).2)
  refine InTwoPiI.congr_eventually this ?_
  filter_upwards [hΔ] with t ht using ht.symm

theorem varInclusionStart_of_hyps {n : ℕ} (hL : LiftHyp n)
    (hLoc : ∀ 𝔇 : CubeDatum, 𝔇.q + 1 ≤ n → LocSysHyp 𝔇)
    (hLer : ∀ 𝔇 : CubeDatum, 𝔇.q + 1 ≤ n → LerayHyp 𝔇)
    (hFib : ∀ 𝔇 : CubeDatum, 𝔇.q + 1 ≤ n → FibLocSysHyp 𝔇)
    {M : ℕ → ℂ} (hM : HasPres n M) {Δ : ℝ → ℂ} (hV : VarOfStart M Δ) : InTwoPiI n Δ := by
  obtain ⟨J, 𝔇, Pn, Pd, hPd, hdim, halg, hser⟩ := hL M hM
  have hLoc' := fun j => hLoc (𝔇 j) (hdim j)
  have hLer' := fun j => hLer (𝔇 j) (hdim j)
  choose E₁ hE₁ hB using hLoc'
  choose E₂ hE₂ hLe using hLer'
  haveI : ∀ j, (𝔇 j).CoeffK ∅ := fun j => (halg j).coeffK
  obtain ⟨ET, hET, hTr⟩ := transport0_of_fib (kp := ∅) 𝔇 hdim fun j => hFib (𝔇 j) (hdim j)
  set R : ℂ → ℂ := fun z => Pn.eval z / Pd.eval z with hRdef
  set Ω : Set ℂ := {t | t ≠ 0 ∧ Pd.eval t ≠ 0 ∧ t⁻¹ ∉ ET ∧ ∀ j, t⁻¹ ∉ E₁ j ∪ E₂ j} with hΩ
  have hroots : {t : ℂ | Pd.eval t = 0}.Finite := Polynomial.finite_setOfPred_isRoot hPd
  have hinvfin : ∀ S : Set ℂ, S.Finite → {t : ℂ | t⁻¹ ∈ S}.Finite := fun S hS => by
    refine (hS.image fun w => w⁻¹).subset fun t ht => ⟨t⁻¹, ht, inv_inv t⟩
  have hfin : Ωᶜ.Finite := by
    refine ((((finite_singleton (0 : ℂ)).union hroots).union (hinvfin ET hET)).union
      (finite_iUnion fun j => hinvfin _ ((hE₁ j).union (hE₂ j)))).subset ?_
    intro t ht
    simp only [hΩ, mem_compl_iff, mem_ofPred_eq, not_and_or, not_not, not_forall] at ht
    rcases ht with h | h | h | ⟨j, h⟩
    · exact Or.inl (Or.inl (Or.inl h))
    · exact Or.inl (Or.inl (Or.inr h))
    · exact Or.inl (Or.inr h)
    · exact Or.inr (mem_iUnion.2 ⟨j, h⟩)
  have hΩo : IsOpen Ω := by
    have : Ω = (Ωᶜ)ᶜ := (compl_compl Ω).symm
    rw [this]; exact hfin.isClosed.isOpen_compl
  have hR : ∀ z, z ∈ Ω → AnalyticAt ℂ R z := fun z hz =>
    (Polynomial.differentiable Pn).analyticAt z |>.div
      ((Polynomial.differentiable Pd).analyticAt z) hz.2.1
  have hBt : BranchSys Ω (tB 𝔇 R) :=
    tB_branchSys (E := fun j => E₁ j ∪ E₂ j)
      (fun j => (hB j).mono (compl_subset_compl.2 subset_union_left)) hR hΩo
      fun t ht => ⟨ht.1, ht.2.2.2⟩
  -- the seed
  have hfar := fun j => bper_σc_far (𝔇 j)
  choose K hK using hfar
  have hseed : ∀ᶠ t in 𝓝[≠] (0 : ℂ), tB 𝔇 R t fun t => ∑' m, M m * t ^ m := by
    set K' : ℝ := ∑ j, |K j| + 1 with hK'
    have hK'p : 0 < K' := by positivity
    have hKj : ∀ j, K j < K' := fun j => by
      have : |K j| ≤ ∑ j, |K j| :=
        Finset.single_le_sum (f := fun j => |K j|) (fun j _ => abs_nonneg _) (Finset.mem_univ j)
      linarith [le_abs_self (K j)]
    have hsmall : ∀ᶠ t in 𝓝[≠] (0 : ℂ), ‖t‖ < K'⁻¹ := nhdsWithin_le_nhds
      (continuous_norm.continuousAt.eventually_lt continuousAt_const (by simpa using hK'p))
    filter_upwards [eventually_nhdsNE_germ hser, hsmall, self_mem_nhdsWithin] with t ht hts ht0
    refine ⟨fun j => (𝔇 j).per (𝔇 j).σc, fun j => hK j _ ?_, ht⟩
    have ht0' : t ≠ 0 := ht0
    have hnt : 0 < ‖t‖ := norm_pos_iff.2 ht0'
    rw [norm_inv]
    calc K j < K' := hKj j
      _ = (K'⁻¹)⁻¹ := (inv_inv K').symm
      _ < ‖t‖⁻¹ := (inv_lt_inv₀ (inv_pos.2 hK'p) hnt).2 hts
  -- the comparison of two branches
  have hdiff : ∀ s ∈ Ω, ∀ f g : ℂ → ℂ, tB 𝔇 R s f → tB 𝔇 R s g → tA 𝔇 s fun z => f z - g z :=
    fun s hs f g hf hg => tB_diff (E := fun j => E₁ j ∪ E₂ j)
      (fun j s' hs' => hLe j s' fun h => hs' (Or.inr h)) hs.1 hs.2.2.2 hf hg
  have hAc : ∀ {s : ℂ} {g g' : ℂ → ℂ}, tA 𝔇 s g → g =ᶠ[𝓝 s] g' → tA 𝔇 s g' := by
    rintro s g g' ⟨a, ha, hg⟩ he
    exact ⟨a, ha, he.symm.trans hg⟩
  -- the ray
  have hray : ∀ (g : ℂ → ℂ) (x₁ : ℝ), 0 < x₁ → (x₁ : ℂ)⁻¹ ∈ Ω → tA 𝔇 ((x₁ : ℂ)⁻¹) g →
      (∀ x : ℝ, 0 < x → x ≤ x₁ → AnalyticAt ℂ g (x : ℂ)⁻¹) →
      InTwoPiI n fun r => ((r : ℂ))⁻¹ * g ((r : ℂ))⁻¹ := by
    rintro g x₁ hx₁ hxΩ ⟨a, ha, hg⟩ han
    have hx0 : (x₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hx₁.ne'
    rw [inv_inv] at ha
    have hh : (fun s : ℂ => s⁻¹ * g s⁻¹) =ᶠ[𝓝 (x₁ : ℂ)] fun z => ∑ j, a j z := by
      have h1 := eventuallyEq_comp_inv hx0 hg
      filter_upwards [h1, continuousAt_id.eventually_ne hx0] with z h1 h2
      rw [h1, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hz : z ≠ 0 := h2
      rw [inv_inv, ← mul_assoc, inv_mul_cancel₀ hz, one_mul]
    have hxE : (x₁ : ℂ) ∉ ET := by
      have := hxΩ.2.2.1
      rwa [inv_inv] at this
    exact hTr x₁ _ a hx₁ hxE ha hh fun x hx hx' => by
      have hx0' : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hx.ne'
      exact (analyticAt_inv hx0').mul ((han x hx hx').comp (analyticAt_inv hx0'))
  obtain ⟨t₀, t₁, γ, γ', F, F', Φ, Φ', ht₁, hγ, hγ', h0, h0', h1, h1', hF, hF', hst, hΦ, hΦ1,
    hΦ1', hΔ⟩ := hV
  obtain ⟨hs1, hs2⟩ := hst Ω (tB 𝔇 R) hfin hBt hseed
  exact inTwoPiI_of_start ht₁ hγ hγ' h0 h0' h1 h1' hF hF' hs1 hs2 hΦ hΦ1 hΦ1' hΔ hfin hBt hAc
    hdiff hray

/-- **Theorem A on the ray `s = r`, from a start point.** -/
theorem varInclusionStart {n : ℕ} {M : ℕ → ℂ} (hM : HasPres n M) {Δ : ℝ → ℂ}
    (hV : VarOfStart M Δ) : InTwoPiI n Δ :=
  varInclusionStart_of_hyps (LiftProof.liftHyp n)
    (fun 𝔇 _ => TrivHyp.locSysHyp_of_locTriv (WKOS.locTrivHyp 𝔇))
    (fun 𝔇 _ => TubeOps.lerayHyp 𝔇)
    (fun 𝔇 _ => fibLocSysHyp_of_locTriv (WKOS.locTrivHyp 𝔇)) hM hV

/-- The version of `VarOfStart` with the difference `D` of the two branches. -/
def VarOfStartD (M : ℕ → ℂ) (Δ : ℝ → ℂ) : Prop :=
  ∃ (t₀ : ℂ) (t₁ : ℝ) (γ γ' : I → ℂ) (F F' : I → ℂ → ℂ) (D : ℂ → ℂ),
    0 < t₁ ∧ Continuous γ ∧ Continuous γ' ∧ γ 0 = t₀ ∧ γ' 0 = t₀ ∧ γ 1 = (t₁ : ℂ)⁻¹ ∧
    γ' 1 = (t₁ : ℂ)⁻¹ ∧ IsContinuation γ F ∧ IsContinuation γ' F' ∧
    (∀ (Ω : Set ℂ) (B : ℂ → (ℂ → ℂ) → Prop), Ωᶜ.Finite → BranchSys Ω B →
      (∀ᶠ s in 𝓝[≠] (0 : ℂ), B s fun t => ∑' m, M m * t ^ m) →
      (∀ᶠ s in 𝓝[≠] t₀, B s (F 0)) ∧ (∀ᶠ s in 𝓝[≠] t₀, B s (F' 0))) ∧
    (∀ x : ℝ, 0 < x → x ≤ t₁ → AnalyticAt ℂ D (x : ℂ)⁻¹) ∧
    (D =ᶠ[𝓝 ((t₁ : ℂ)⁻¹)] fun z => F 1 z - F' 1 z) ∧
    ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), Δ r = ((r : ℂ))⁻¹ * D ((r : ℂ))⁻¹

/-- **The analytic glue from a start point**, for the difference `D` of the two branches. -/
theorem inTwoPiI_of_startD {Ω : Set ℂ} {B : ℂ → (ℂ → ℂ) → Prop} {n : ℕ} {Δ : ℝ → ℂ} {t₀ : ℂ}
    {t₁ : ℝ} {γ γ' : I → ℂ} {F F' : I → ℂ → ℂ} {D : ℂ → ℂ} (ht₁ : 0 < t₁)
    (hγ : Continuous γ) (hγ' : Continuous γ') (h0 : γ 0 = t₀) (h0' : γ' 0 = t₀)
    (h1 : γ 1 = (t₁ : ℂ)⁻¹) (h1' : γ' 1 = (t₁ : ℂ)⁻¹) (hF : IsContinuation γ F)
    (hF' : IsContinuation γ' F') (hs1 : ∀ᶠ s in 𝓝[≠] t₀, B s (F 0))
    (hs2 : ∀ᶠ s in 𝓝[≠] t₀, B s (F' 0))
    (hD : ∀ x : ℝ, 0 < x → x ≤ t₁ → AnalyticAt ℂ D (x : ℂ)⁻¹)
    (hD1 : D =ᶠ[𝓝 ((t₁ : ℂ)⁻¹)] fun z => F 1 z - F' 1 z)
    (hΔ : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), Δ r = ((r : ℂ))⁻¹ * D ((r : ℂ))⁻¹)
    (hfin : Ωᶜ.Finite) {A : ℂ → (ℂ → ℂ) → Prop} (hB : BranchSys Ω B)
    (hAc : ∀ {s : ℂ} {g g' : ℂ → ℂ}, A s g → g =ᶠ[𝓝 s] g' → A s g')
    (hdiff : ∀ s ∈ Ω, ∀ f g : ℂ → ℂ, B s f → B s g → A s fun z => f z - g z)
    (hray : ∀ (g : ℂ → ℂ) (x₁ : ℝ), 0 < x₁ → (x₁ : ℂ)⁻¹ ∈ Ω → A ((x₁ : ℂ)⁻¹) g →
      (∀ x : ℝ, 0 < x → x ≤ x₁ → AnalyticAt ℂ g (x : ℂ)⁻¹) →
      InTwoPiI n fun r => ((r : ℂ))⁻¹ * g ((r : ℂ))⁻¹) :
    InTwoPiI n Δ := by
  have hpath : ∀ {γ : I → ℂ} {F : I → ℂ → ℂ}, Continuous γ → γ 0 = t₀ → γ 1 = (t₁ : ℂ)⁻¹ →
      IsContinuation γ F → (∀ᶠ s in 𝓝[≠] t₀, B s (F 0)) →
      ∀ᶠ s in 𝓝[≠] ((t₁ : ℂ)⁻¹), B s (F 1) := by
    intro γ F hγ h0 h1 hF hst
    have := IsContinuation.branch_punctured hB hfin hγ hF (by rw [h0]; exact hst) 1
    rwa [h1] at this
  have hev : ∀ᶠ s in 𝓝[≠] ((t₁ : ℂ)⁻¹), (B s (F 1) ∧ B s (F' 1)) ∧ s ∈ Ω ∧
      (D =ᶠ[𝓝 s] fun z => F 1 z - F' 1 z) :=
    ((hpath hγ h0 h1 hF hs1).and (hpath hγ' h0' h1' hF' hs2)).and
      ((Incl.eventually_mem_of_finite_compl hfin ((t₁ : ℂ)⁻¹)).and
      ((eventually_eventually_nhds.2 hD1).filter_mono nhdsWithin_le_nhds))
  have hpos : ∀ᶠ x : ℝ in 𝓝[<] t₁, 0 < x :=
    nhdsWithin_le_nhds ((lt_mem_nhds ht₁))
  obtain ⟨x₁, ⟨⟨hb1, hb2⟩, hxΩ, he⟩, hx0, hxt⟩ :=
    (((tendsto_inv_left ht₁).eventually hev).and (hpos.and self_mem_nhdsWithin)).exists
  have hxt' : x₁ < t₁ := hxt
  have hA : A ((x₁ : ℂ)⁻¹) D := hAc (hdiff _ hxΩ _ _ hb1 hb2) (EventuallyEq.symm he)
  have := hray D x₁ hx0 hxΩ hA fun x hx hx' => hD x hx (hx'.trans hxt'.le)
  refine InTwoPiI.congr_eventually this ?_
  filter_upwards [hΔ] with t ht using ht.symm

theorem varInclusionStartD_of_hyps {n : ℕ} (hL : LiftHyp n)
    (hLoc : ∀ 𝔇 : CubeDatum, 𝔇.q + 1 ≤ n → LocSysHyp 𝔇)
    (hLer : ∀ 𝔇 : CubeDatum, 𝔇.q + 1 ≤ n → LerayHyp 𝔇)
    (hFib : ∀ 𝔇 : CubeDatum, 𝔇.q + 1 ≤ n → FibLocSysHyp 𝔇)
    {M : ℕ → ℂ} (hM : HasPres n M) {Δ : ℝ → ℂ} (hV : VarOfStartD M Δ) : InTwoPiI n Δ := by
  obtain ⟨J, 𝔇, Pn, Pd, hPd, hdim, halg, hser⟩ := hL M hM
  have hLoc' := fun j => hLoc (𝔇 j) (hdim j)
  have hLer' := fun j => hLer (𝔇 j) (hdim j)
  choose E₁ hE₁ hB using hLoc'
  choose E₂ hE₂ hLe using hLer'
  haveI : ∀ j, (𝔇 j).CoeffK ∅ := fun j => (halg j).coeffK
  obtain ⟨ET, hET, hTr⟩ := transport0_of_fib (kp := ∅) 𝔇 hdim fun j => hFib (𝔇 j) (hdim j)
  set R : ℂ → ℂ := fun z => Pn.eval z / Pd.eval z with hRdef
  set Ω : Set ℂ := {t | t ≠ 0 ∧ Pd.eval t ≠ 0 ∧ t⁻¹ ∉ ET ∧ ∀ j, t⁻¹ ∉ E₁ j ∪ E₂ j} with hΩ
  have hroots : {t : ℂ | Pd.eval t = 0}.Finite := Polynomial.finite_setOfPred_isRoot hPd
  have hinvfin : ∀ S : Set ℂ, S.Finite → {t : ℂ | t⁻¹ ∈ S}.Finite := fun S hS => by
    refine (hS.image fun w => w⁻¹).subset fun t ht => ⟨t⁻¹, ht, inv_inv t⟩
  have hfin : Ωᶜ.Finite := by
    refine ((((finite_singleton (0 : ℂ)).union hroots).union (hinvfin ET hET)).union
      (finite_iUnion fun j => hinvfin _ ((hE₁ j).union (hE₂ j)))).subset ?_
    intro t ht
    simp only [hΩ, mem_compl_iff, mem_ofPred_eq, not_and_or, not_not, not_forall] at ht
    rcases ht with h | h | h | ⟨j, h⟩
    · exact Or.inl (Or.inl (Or.inl h))
    · exact Or.inl (Or.inl (Or.inr h))
    · exact Or.inl (Or.inr h)
    · exact Or.inr (mem_iUnion.2 ⟨j, h⟩)
  have hΩo : IsOpen Ω := by
    have : Ω = (Ωᶜ)ᶜ := (compl_compl Ω).symm
    rw [this]; exact hfin.isClosed.isOpen_compl
  have hR : ∀ z, z ∈ Ω → AnalyticAt ℂ R z := fun z hz =>
    (Polynomial.differentiable Pn).analyticAt z |>.div
      ((Polynomial.differentiable Pd).analyticAt z) hz.2.1
  have hBt : BranchSys Ω (tB 𝔇 R) :=
    tB_branchSys (E := fun j => E₁ j ∪ E₂ j)
      (fun j => (hB j).mono (compl_subset_compl.2 subset_union_left)) hR hΩo
      fun t ht => ⟨ht.1, ht.2.2.2⟩
  -- the seed
  have hfar := fun j => bper_σc_far (𝔇 j)
  choose K hK using hfar
  have hseed : ∀ᶠ t in 𝓝[≠] (0 : ℂ), tB 𝔇 R t fun t => ∑' m, M m * t ^ m := by
    set K' : ℝ := ∑ j, |K j| + 1 with hK'
    have hK'p : 0 < K' := by positivity
    have hKj : ∀ j, K j < K' := fun j => by
      have : |K j| ≤ ∑ j, |K j| :=
        Finset.single_le_sum (f := fun j => |K j|) (fun j _ => abs_nonneg _) (Finset.mem_univ j)
      linarith [le_abs_self (K j)]
    have hsmall : ∀ᶠ t in 𝓝[≠] (0 : ℂ), ‖t‖ < K'⁻¹ := nhdsWithin_le_nhds
      (continuous_norm.continuousAt.eventually_lt continuousAt_const (by simpa using hK'p))
    filter_upwards [eventually_nhdsNE_germ hser, hsmall, self_mem_nhdsWithin] with t ht hts ht0
    refine ⟨fun j => (𝔇 j).per (𝔇 j).σc, fun j => hK j _ ?_, ht⟩
    have ht0' : t ≠ 0 := ht0
    have hnt : 0 < ‖t‖ := norm_pos_iff.2 ht0'
    rw [norm_inv]
    calc K j < K' := hKj j
      _ = (K'⁻¹)⁻¹ := (inv_inv K').symm
      _ < ‖t‖⁻¹ := (inv_lt_inv₀ (inv_pos.2 hK'p) hnt).2 hts
  -- the comparison of two branches
  have hdiff : ∀ s ∈ Ω, ∀ f g : ℂ → ℂ, tB 𝔇 R s f → tB 𝔇 R s g → tA 𝔇 s fun z => f z - g z :=
    fun s hs f g hf hg => tB_diff (E := fun j => E₁ j ∪ E₂ j)
      (fun j s' hs' => hLe j s' fun h => hs' (Or.inr h)) hs.1 hs.2.2.2 hf hg
  have hAc : ∀ {s : ℂ} {g g' : ℂ → ℂ}, tA 𝔇 s g → g =ᶠ[𝓝 s] g' → tA 𝔇 s g' := by
    rintro s g g' ⟨a, ha, hg⟩ he
    exact ⟨a, ha, he.symm.trans hg⟩
  -- the ray
  have hray : ∀ (g : ℂ → ℂ) (x₁ : ℝ), 0 < x₁ → (x₁ : ℂ)⁻¹ ∈ Ω → tA 𝔇 ((x₁ : ℂ)⁻¹) g →
      (∀ x : ℝ, 0 < x → x ≤ x₁ → AnalyticAt ℂ g (x : ℂ)⁻¹) →
      InTwoPiI n fun r => ((r : ℂ))⁻¹ * g ((r : ℂ))⁻¹ := by
    rintro g x₁ hx₁ hxΩ ⟨a, ha, hg⟩ han
    have hx0 : (x₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hx₁.ne'
    rw [inv_inv] at ha
    have hh : (fun s : ℂ => s⁻¹ * g s⁻¹) =ᶠ[𝓝 (x₁ : ℂ)] fun z => ∑ j, a j z := by
      have h1 := eventuallyEq_comp_inv hx0 hg
      filter_upwards [h1, continuousAt_id.eventually_ne hx0] with z h1 h2
      rw [h1, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hz : z ≠ 0 := h2
      rw [inv_inv, ← mul_assoc, inv_mul_cancel₀ hz, one_mul]
    have hxE : (x₁ : ℂ) ∉ ET := by
      have := hxΩ.2.2.1
      rwa [inv_inv] at this
    exact hTr x₁ _ a hx₁ hxE ha hh fun x hx hx' => by
      have hx0' : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hx.ne'
      exact (analyticAt_inv hx0').mul ((han x hx hx').comp (analyticAt_inv hx0'))
  obtain ⟨t₀, t₁, γ, γ', F, F', D, ht₁, hγ, hγ', h0, h0', h1, h1', hF, hF', hst, hD, hD1,
    hΔ⟩ := hV
  obtain ⟨hs1, hs2⟩ := hst Ω (tB 𝔇 R) hfin hBt hseed
  exact inTwoPiI_of_startD ht₁ hγ hγ' h0 h0' h1 h1' hF hF' hs1 hs2 hD hD1 hΔ hfin hBt hAc
    hdiff hray

/-- **Theorem A on the ray `s = r`, from a start point**, for the difference of two branches. -/
theorem varInclusionStartD {n : ℕ} {M : ℕ → ℂ} (hM : HasPres n M) {Δ : ℝ → ℂ}
    (hV : VarOfStartD M Δ) : InTwoPiI n Δ :=
  varInclusionStartD_of_hyps (LiftProof.liftHyp n)
    (fun 𝔇 _ => TrivHyp.locSysHyp_of_locTriv (WKOS.locTrivHyp 𝔇))
    (fun 𝔇 _ => TubeOps.lerayHyp 𝔇)
    (fun 𝔇 _ => fibLocSysHyp_of_locTriv (WKOS.locTrivHyp 𝔇)) hM hV

end VarN

/-! ## Scaling by an algebraic number -/

theorem InI.qbar_mul {q : ℕ} {P : ℝ → ℂ} {c : ℂ} (hc : c ∈ KZ.Qbar) (h : InI q P) :
    InI q (fun r => c * P r) := by
  obtain ⟨K, hK⟩ := h
  have s1 := hK.sa
  have s2 : Geo.SA ∅ (fun _ : Fin (q + 1) → ℝ => c) := sa_qbar hc
  have hsa : Geo.SA ∅ (fun y => c * K y) := by sadef
  refine ⟨fun y => c * K y, hsa, ?_⟩
  filter_upwards [hK.ev] with r h1
  refine ⟨h1.1.const_mul _, ?_⟩
  rw [h1.2, ← integral_const_mul]
  rfl

theorem InTwoPiI.qbar_mul {n : ℕ} {Δ : ℝ → ℂ} {c : ℂ} (hc : c ∈ KZ.Qbar) (h : InTwoPiI n Δ) :
    InTwoPiI n (fun r => c * Δ r) := by
  cases n with
  | zero =>
    change ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), c * Δ t = 0
    filter_upwards [(h : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), Δ t = 0)] with t ht
    rw [ht, mul_zero]
  | succ q =>
    obtain ⟨P, hP, hPe⟩ := h
    refine ⟨fun r => c * P r, InI.qbar_mul hc hP, ?_⟩
    filter_upwards [hPe] with t ht
    rw [ht]; ring

/-! ## Branches on the ray `s = a + ξ r` -/

/-- `Δ(r) = (a + ξ r)⁻¹ (Φ - Φ')((a + ξ r)⁻¹)`: a difference of two branches of `H(s) = G(1/s)/s`
on the ray `s = a + ξ r`, obtained by continuing `G` from a base point `t₀` with `|a t₀| < 1`
(near `s = ∞`) along two paths which avoid `t = 1/a` (that is `s = a`). -/
def VarOfAff (M : ℕ → ℂ) (a ξ : ℂ) (Δ : ℝ → ℂ) : Prop :=
  ∃ (G : ℂ → ℂ) (ρ : ℝ) (t₀ : ℂ) (t₁ : ℝ) (γ γ' : unitInterval → ℂ)
    (F F' : unitInterval → ℂ → ℂ) (Φ Φ' : ℂ → ℂ),
    (∀ t : ℂ, ‖t‖ < ρ → HasSum (fun m => M m * t ^ m) (G t)) ∧ ‖t₀‖ < ρ ∧ ‖a * t₀‖ < 1 ∧
    0 < t₁ ∧ Continuous γ ∧ Continuous γ' ∧ γ 0 = t₀ ∧ γ' 0 = t₀ ∧
    γ 1 = (a + ξ * t₁)⁻¹ ∧ γ' 1 = (a + ξ * t₁)⁻¹ ∧ (∀ τ, a * γ τ ≠ 1) ∧ (∀ τ, a * γ' τ ≠ 1) ∧
    Monodromy.IsContinuation γ F ∧ Monodromy.IsContinuation γ' F' ∧
    F 0 =ᶠ[𝓝 t₀] G ∧ F' 0 =ᶠ[𝓝 t₀] G ∧
    (∀ x : ℝ, 0 < x → x ≤ t₁ → a + ξ * x ≠ 0 ∧ AnalyticAt ℂ Φ (a + ξ * x)⁻¹ ∧
      AnalyticAt ℂ Φ' (a + ξ * x)⁻¹) ∧
    Φ =ᶠ[𝓝 ((a + ξ * t₁)⁻¹)] F 1 ∧ Φ' =ᶠ[𝓝 ((a + ξ * t₁)⁻¹)] F' 1 ∧
    ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), Δ r = (a + ξ * r)⁻¹ * (Φ (a + ξ * r)⁻¹ - Φ' (a + ξ * r)⁻¹)

theorem aff_den {a ξ : ℂ} {x : ℝ} (hx : x ≠ 0) (h : a + ξ * x ≠ 0) :
    a * (x : ℂ)⁻¹ + ξ ≠ 0 := by
  have hx' : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hx
  rw [show a * (x : ℂ)⁻¹ + ξ = (a + ξ * x) / x by field_simp]
  exact div_ne_zero h hx'

theorem aff_pt {a ξ : ℂ} {x : ℝ} (hx : x ≠ 0) (h : a + ξ * x ≠ 0) :
    (x : ℂ)⁻¹ / (a * (x : ℂ)⁻¹ + ξ) = (a + ξ * x)⁻¹ := by
  have hx' : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hx
  rw [show a * (x : ℂ)⁻¹ + ξ = (a + ξ * x) / x by field_simp]
  field_simp

/-- The moved germ `ξ/(a z + ξ) · Φ(z/(a z + ξ))`. -/
def mobG (a ξ : ℂ) (Φ : ℂ → ℂ) (z : ℂ) : ℂ := ξ / (a * z + ξ) * Φ (z / (a * z + ξ))

theorem analyticAt_mobG {a ξ : ℂ} {Φ : ℂ → ℂ} {z : ℂ} (hd : a * z + ξ ≠ 0)
    (h : AnalyticAt ℂ Φ (z / (a * z + ξ))) : AnalyticAt ℂ (mobG a ξ Φ) z := by
  have hμ : AnalyticAt ℂ (fun z : ℂ => z / (a * z + ξ)) z :=
    analyticAt_id.div (analyticAt_const.mul analyticAt_id |>.add analyticAt_const) hd
  exact (analyticAt_const.div (analyticAt_const.mul analyticAt_id |>.add analyticAt_const)
    hd).mul (h.comp_of_eq hμ rfl)

theorem mobG_congr {a ξ : ℂ} {Φ Ψ : ℂ → ℂ} {z w : ℂ} (hd : a * z + ξ ≠ 0)
    (hw : z / (a * z + ξ) = w) (h : Φ =ᶠ[𝓝 w] Ψ) : mobG a ξ Φ =ᶠ[𝓝 z] mobG a ξ Ψ := by
  have hc : ContinuousAt (fun z : ℂ => z / (a * z + ξ)) z :=
    continuousAt_id.div (by fun_prop) hd
  have ht : Tendsto (fun z : ℂ => z / (a * z + ξ)) (𝓝 z) (𝓝 w) := by
    rw [← hw]; exact hc.tendsto
  filter_upwards [ht.eventually h] with y hy
  simp only [mobG, hy]

/-- **Corollary `rays`(2) on the rays `s = a + ξ r`.**  For a presentation of dimension at most
`n` and `a, ξ ∈ ℚ̄`, `ξ ≠ 0`, a difference of two branches of `H` on the ray `s = a + ξ r` lies in
`2πi ℐ_{n-1}`. -/
theorem varInclusion_aff {n : ℕ} {M : ℕ → ℂ} (hM : HasPres n M) {a ξ : ℂ} (ha : a ∈ KZ.Qbar)
    (hξq : ξ ∈ KZ.Qbar) (hξ : ξ ≠ 0) {Δ : ℝ → ℂ} (h : VarOfAff M a ξ Δ) : InTwoPiI n Δ := by
  obtain ⟨G, ρ, t₀, t₁, γ, γ', F, F', Φ, Φ', hG, ht₀, hat₀, ht₁, hγ, hγ', h0, h0', h1, h1',
    hγa, hγa', hF, hF', hF0, hF0', hΦ, hΦ1, hΦ1', hΔ⟩ := h
  have hρ : 0 < ρ := (norm_nonneg _).trans_lt ht₀
  have hGa := chk_analytic hρ hG
  have hM' : HasPres n (affMom M a ξ) := by
    exact hasPres_shift hM (inv_mem hξq) (div_mem (neg_mem ha) hξq)
  have hat₀' : a * t₀ ≠ 1 := fun h => by rw [h, norm_one] at hat₀; exact lt_irrefl _ hat₀
  have ht₁0 : t₁ ≠ 0 := ht₁.ne'
  obtain ⟨hd₁, -, -⟩ := hΦ t₁ ht₁ le_rfl
  set ν : ℂ → ℂ := fun t => ξ * t / (1 - a * t) with hν
  have hγt : ∀ {γ : unitInterval → ℂ}, Continuous γ → (∀ τ, a * γ τ ≠ 1) →
      Continuous fun τ => ν (γ τ) := fun {γ} hγ hγa =>
    (continuous_const.mul hγ).div (continuous_const.sub (continuous_const.mul hγ))
      fun τ => sub_ne_zero.2 (Ne.symm (hγa τ))
  have hν1 : ν (a + ξ * t₁)⁻¹ = (t₁ : ℂ)⁻¹ := by
    have ht₁' : (t₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht₁0
    simp only [hν]
    field_simp
    ring
  -- the start condition
  have hstart : ∀ {F : unitInterval → ℂ → ℂ}, F 0 =ᶠ[𝓝 t₀] G →
      ∀ (Ω : Set ℂ) (B : ℂ → (ℂ → ℂ) → Prop), Ωᶜ.Finite → VarN.BranchSys Ω B →
      (∀ᶠ s in 𝓝[≠] (0 : ℂ), B s fun t => ∑' m, affMom M a ξ m * t ^ m) →
      ∀ᶠ s in 𝓝[≠] (ν t₀), B s (mobG a ξ (F 0)) := by
    intro F hF0 Ω B hfin hB hseed
    have hid := eventually_affMom hG hρ (a := a) hξ
    have hseedG : ∀ᶠ s in 𝓝[≠] (0 : ℂ), B s (mobG a ξ G) := by
      filter_upwards [hseed, (eventually_eventually_nhds.2 hid).filter_mono nhdsWithin_le_nhds]
        with s hs hid'
      refine hB.congr hs ?_
      filter_upwards [hid'] with z hz
      exact hz.tsum_eq
    obtain ⟨ε, hε, hεB⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hseedG)
    -- a small starting point on the segment `[0, t₀]`
    have hcont : ContinuousAt (fun c : ℝ => ν ((c : ℂ) * t₀)) 0 := by
      simp only [hν]
      exact ContinuousAt.div (by fun_prop) (by fun_prop) (by simp)
    have hsmall : ∀ᶠ c : ℝ in 𝓝[>] (0 : ℝ), ‖ν ((c : ℂ) * t₀)‖ < ε ∧ c < 1 :=
      nhdsWithin_le_nhds ((hcont.norm.eventually_lt continuousAt_const (by simpa [hν] using hε)).and
        (eventually_lt_nhds one_pos))
    obtain ⟨c, ⟨hcε, hc1⟩, hc0⟩ := (hsmall.and self_mem_nhdsWithin).exists
    have hc0' : (0 : ℝ) < c := hc0
    set lam : unitInterval → ℝ := fun τ => c + (τ : ℝ) * (1 - c) with hlam
    have hlam0 : ∀ τ, 0 ≤ lam τ := fun τ => by
      have := τ.2.1; simp only [hlam]; nlinarith
    have hlam1 : ∀ τ, lam τ ≤ 1 := fun τ => by
      have := τ.2.2; simp only [hlam]; nlinarith
    set w : unitInterval → ℂ := fun τ => (lam τ : ℂ) * t₀ with hw
    have hwn : ∀ τ, ‖w τ‖ ≤ ‖t₀‖ := fun τ => by
      simp only [hw, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hlam0 τ)]
      exact mul_le_of_le_one_left (norm_nonneg _) (hlam1 τ)
    have hwa : ∀ τ, a * w τ ≠ 1 := fun τ h => by
      have : ‖a * w τ‖ ≤ ‖a * t₀‖ := by
        simp only [hw, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hlam0 τ)]
        nlinarith [norm_nonneg a, norm_nonneg t₀, hlam1 τ, hlam0 τ,
          mul_nonneg (norm_nonneg a) (norm_nonneg t₀)]
      rw [h, norm_one] at this
      exact lt_irrefl _ (this.trans_lt hat₀)
    set κ : unitInterval → ℂ := fun τ => ν (w τ) with hκ
    have hwc : Continuous w := by
      simp only [hw, hlam]; fun_prop
    have hκc : Continuous κ := hγt hwc hwa
    have hκan : ∀ τ, AnalyticAt ℂ (mobG a ξ G) (κ τ) := fun τ =>
      analyticAt_mobG (mob_den_ne (hwa τ) hξ) (by
        rw [mob_inv (hwa τ) hξ]
        exact hGa _ (mem_ball_zero_iff.2 ((hwn τ).trans_lt ht₀)))
    have hκ0 : κ 0 = ν ((c : ℂ) * t₀) := by simp [hκ, hw, hlam]
    have hκ1 : κ 1 = ν t₀ := by simp [hκ, hw, hlam]
    have hst0 : ∀ᶠ s in 𝓝[≠] (κ 0), B s (mobG a ξ G) := by
      have hne : ∀ᶠ s in 𝓝[≠] (κ 0), s ≠ 0 := by
        by_cases hk : κ 0 = 0
        · rw [hk]; exact self_mem_nhdsWithin
        · exact nhdsWithin_le_nhds (continuousAt_id.eventually_ne hk)
      have hball : ∀ᶠ s in 𝓝[≠] (κ 0), dist s 0 < ε := by
        refine nhdsWithin_le_nhds (isOpen_ball.mem_nhds ?_)
        rw [mem_ball, dist_zero_right, hκ0]; exact hcε
      filter_upwards [hne, hball] with s h1 h2 using hεB h2 h1
    have hP := VarN.IsContinuation.branch_punctured hB hfin hκc
      (Monodromy.isContinuation_const hκan) hst0 1
    rw [hκ1] at hP
    have heq : mobG a ξ (F 0) =ᶠ[𝓝 (ν t₀)] mobG a ξ G :=
      mobG_congr (mob_den_ne hat₀' hξ) (mob_inv hat₀' hξ) hF0
    filter_upwards [hP, (eventually_eventually_nhds.2 heq).filter_mono nhdsWithin_le_nhds]
      with s hs he
    exact hB.congr hs (EventuallyEq.symm he)
  -- the moved data
  have hV : VarN.VarOfStart (affMom M a ξ) (fun r => ξ * Δ r) := by
    refine ⟨ν t₀, t₁, fun τ => ν (γ τ), fun τ => ν (γ' τ),
      fun τ z => ξ / (a * z + ξ) * F τ (z / (a * z + ξ)),
      fun τ z => ξ / (a * z + ξ) * F' τ (z / (a * z + ξ)), mobG a ξ Φ, mobG a ξ Φ', ht₁,
      hγt hγ hγa, hγt hγ' hγa', by simp only [h0], by simp only [h0'],
      by simp only [h1]; exact hν1, by simp only [h1']; exact hν1,
      isContinuation_mob hF hξ hγa, isContinuation_mob hF' hξ hγa',
      fun Ω B hfin hB hseed => ⟨hstart hF0 Ω B hfin hB hseed, hstart hF0' Ω B hfin hB hseed⟩,
      fun x hx hx' => ?_, ?_, ?_, ?_⟩
    · obtain ⟨hd, hΦa, hΦa'⟩ := hΦ x hx hx'
      have hd' := aff_den hx.ne' hd
      exact ⟨analyticAt_mobG hd' (by rw [aff_pt hx.ne' hd]; exact hΦa),
        analyticAt_mobG hd' (by rw [aff_pt hx.ne' hd]; exact hΦa')⟩
    · exact mobG_congr (aff_den ht₁0 hd₁) (aff_pt ht₁0 hd₁) hΦ1
    · exact mobG_congr (aff_den ht₁0 hd₁) (aff_pt ht₁0 hd₁) hΦ1'
    · filter_upwards [hΔ, Ioc_mem_nhdsGT ht₁] with r hr hr'
      obtain ⟨hd, -, -⟩ := hΦ r hr'.1 hr'.2
      have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr'.1.ne'
      simp only [mobG, aff_pt hr'.1.ne' hd, hr]
      rw [show a * (r : ℂ)⁻¹ + ξ = (a + ξ * r) / r by field_simp]
      field_simp
  have := (VarN.varInclusionStart hM' hV).qbar_mul (inv_mem hξq)
  refine VarN.InTwoPiI.congr_eventually this (Eventually.of_forall fun r => ?_)
  show ξ⁻¹ * (ξ * Δ r) = Δ r
  rw [← mul_assoc, inv_mul_cancel₀ hξ, one_mul]

/-- The version of `VarOfAff` with the difference `D` of the two branches:
`Δ(r) = (a + ξ r)⁻¹ D((a + ξ r)⁻¹)`: a difference of two branches of `H(s) = G(1/s)/s`
on the ray `s = a + ξ r`, obtained by continuing `G` from a base point `t₀` with `|a t₀| < 1`
(near `s = ∞`) along two paths which avoid `t = 1/a` (that is `s = a`). -/
def VarOfAffD (M : ℕ → ℂ) (a ξ : ℂ) (Δ : ℝ → ℂ) : Prop :=
  ∃ (G : ℂ → ℂ) (ρ : ℝ) (t₀ : ℂ) (t₁ : ℝ) (γ γ' : unitInterval → ℂ)
    (F F' : unitInterval → ℂ → ℂ) (D : ℂ → ℂ),
    (∀ t : ℂ, ‖t‖ < ρ → HasSum (fun m => M m * t ^ m) (G t)) ∧ ‖t₀‖ < ρ ∧ ‖a * t₀‖ < 1 ∧
    0 < t₁ ∧ Continuous γ ∧ Continuous γ' ∧ γ 0 = t₀ ∧ γ' 0 = t₀ ∧
    γ 1 = (a + ξ * t₁)⁻¹ ∧ γ' 1 = (a + ξ * t₁)⁻¹ ∧ (∀ τ, a * γ τ ≠ 1) ∧ (∀ τ, a * γ' τ ≠ 1) ∧
    Monodromy.IsContinuation γ F ∧ Monodromy.IsContinuation γ' F' ∧
    F 0 =ᶠ[𝓝 t₀] G ∧ F' 0 =ᶠ[𝓝 t₀] G ∧
    (∀ x : ℝ, 0 < x → x ≤ t₁ → a + ξ * x ≠ 0 ∧ AnalyticAt ℂ D (a + ξ * x)⁻¹) ∧
    (D =ᶠ[𝓝 ((a + ξ * t₁)⁻¹)] fun z => F 1 z - F' 1 z) ∧
    ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), Δ r = (a + ξ * r)⁻¹ * D (a + ξ * r)⁻¹

/-- **Corollary `rays`(2) on the rays `s = a + ξ r`**, for the difference of two branches. -/
theorem varInclusion_affD {n : ℕ} {M : ℕ → ℂ} (hM : HasPres n M) {a ξ : ℂ} (ha : a ∈ KZ.Qbar)
    (hξq : ξ ∈ KZ.Qbar) (hξ : ξ ≠ 0) {Δ : ℝ → ℂ} (h : VarOfAffD M a ξ Δ) : InTwoPiI n Δ := by
  obtain ⟨G, ρ, t₀, t₁, γ, γ', F, F', D, hG, ht₀, hat₀, ht₁, hγ, hγ', h0, h0', h1, h1',
    hγa, hγa', hF, hF', hF0, hF0', hΦ, hD1, hΔ⟩ := h
  have hρ : 0 < ρ := (norm_nonneg _).trans_lt ht₀
  have hGa := chk_analytic hρ hG
  have hM' : HasPres n (affMom M a ξ) := by
    exact hasPres_shift hM (inv_mem hξq) (div_mem (neg_mem ha) hξq)
  have hat₀' : a * t₀ ≠ 1 := fun h => by rw [h, norm_one] at hat₀; exact lt_irrefl _ hat₀
  have ht₁0 : t₁ ≠ 0 := ht₁.ne'
  obtain ⟨hd₁, -⟩ := hΦ t₁ ht₁ le_rfl
  set ν : ℂ → ℂ := fun t => ξ * t / (1 - a * t) with hν
  have hγt : ∀ {γ : unitInterval → ℂ}, Continuous γ → (∀ τ, a * γ τ ≠ 1) →
      Continuous fun τ => ν (γ τ) := fun {γ} hγ hγa =>
    (continuous_const.mul hγ).div (continuous_const.sub (continuous_const.mul hγ))
      fun τ => sub_ne_zero.2 (Ne.symm (hγa τ))
  have hν1 : ν (a + ξ * t₁)⁻¹ = (t₁ : ℂ)⁻¹ := by
    have ht₁' : (t₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht₁0
    simp only [hν]
    field_simp
    ring
  -- the start condition
  have hstart : ∀ {F : unitInterval → ℂ → ℂ}, F 0 =ᶠ[𝓝 t₀] G →
      ∀ (Ω : Set ℂ) (B : ℂ → (ℂ → ℂ) → Prop), Ωᶜ.Finite → VarN.BranchSys Ω B →
      (∀ᶠ s in 𝓝[≠] (0 : ℂ), B s fun t => ∑' m, affMom M a ξ m * t ^ m) →
      ∀ᶠ s in 𝓝[≠] (ν t₀), B s (mobG a ξ (F 0)) := by
    intro F hF0 Ω B hfin hB hseed
    have hid := eventually_affMom hG hρ (a := a) hξ
    have hseedG : ∀ᶠ s in 𝓝[≠] (0 : ℂ), B s (mobG a ξ G) := by
      filter_upwards [hseed, (eventually_eventually_nhds.2 hid).filter_mono nhdsWithin_le_nhds]
        with s hs hid'
      refine hB.congr hs ?_
      filter_upwards [hid'] with z hz
      exact hz.tsum_eq
    obtain ⟨ε, hε, hεB⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hseedG)
    -- a small starting point on the segment `[0, t₀]`
    have hcont : ContinuousAt (fun c : ℝ => ν ((c : ℂ) * t₀)) 0 := by
      simp only [hν]
      exact ContinuousAt.div (by fun_prop) (by fun_prop) (by simp)
    have hsmall : ∀ᶠ c : ℝ in 𝓝[>] (0 : ℝ), ‖ν ((c : ℂ) * t₀)‖ < ε ∧ c < 1 :=
      nhdsWithin_le_nhds ((hcont.norm.eventually_lt continuousAt_const (by simpa [hν] using hε)).and
        (eventually_lt_nhds one_pos))
    obtain ⟨c, ⟨hcε, hc1⟩, hc0⟩ := (hsmall.and self_mem_nhdsWithin).exists
    have hc0' : (0 : ℝ) < c := hc0
    set lam : unitInterval → ℝ := fun τ => c + (τ : ℝ) * (1 - c) with hlam
    have hlam0 : ∀ τ, 0 ≤ lam τ := fun τ => by
      have := τ.2.1; simp only [hlam]; nlinarith
    have hlam1 : ∀ τ, lam τ ≤ 1 := fun τ => by
      have := τ.2.2; simp only [hlam]; nlinarith
    set w : unitInterval → ℂ := fun τ => (lam τ : ℂ) * t₀ with hw
    have hwn : ∀ τ, ‖w τ‖ ≤ ‖t₀‖ := fun τ => by
      simp only [hw, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hlam0 τ)]
      exact mul_le_of_le_one_left (norm_nonneg _) (hlam1 τ)
    have hwa : ∀ τ, a * w τ ≠ 1 := fun τ h => by
      have : ‖a * w τ‖ ≤ ‖a * t₀‖ := by
        simp only [hw, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hlam0 τ)]
        nlinarith [norm_nonneg a, norm_nonneg t₀, hlam1 τ, hlam0 τ,
          mul_nonneg (norm_nonneg a) (norm_nonneg t₀)]
      rw [h, norm_one] at this
      exact lt_irrefl _ (this.trans_lt hat₀)
    set κ : unitInterval → ℂ := fun τ => ν (w τ) with hκ
    have hwc : Continuous w := by
      simp only [hw, hlam]; fun_prop
    have hκc : Continuous κ := hγt hwc hwa
    have hκan : ∀ τ, AnalyticAt ℂ (mobG a ξ G) (κ τ) := fun τ =>
      analyticAt_mobG (mob_den_ne (hwa τ) hξ) (by
        rw [mob_inv (hwa τ) hξ]
        exact hGa _ (mem_ball_zero_iff.2 ((hwn τ).trans_lt ht₀)))
    have hκ0 : κ 0 = ν ((c : ℂ) * t₀) := by simp [hκ, hw, hlam]
    have hκ1 : κ 1 = ν t₀ := by simp [hκ, hw, hlam]
    have hst0 : ∀ᶠ s in 𝓝[≠] (κ 0), B s (mobG a ξ G) := by
      have hne : ∀ᶠ s in 𝓝[≠] (κ 0), s ≠ 0 := by
        by_cases hk : κ 0 = 0
        · rw [hk]; exact self_mem_nhdsWithin
        · exact nhdsWithin_le_nhds (continuousAt_id.eventually_ne hk)
      have hball : ∀ᶠ s in 𝓝[≠] (κ 0), dist s 0 < ε := by
        refine nhdsWithin_le_nhds (isOpen_ball.mem_nhds ?_)
        rw [mem_ball, dist_zero_right, hκ0]; exact hcε
      filter_upwards [hne, hball] with s h1 h2 using hεB h2 h1
    have hP := VarN.IsContinuation.branch_punctured hB hfin hκc
      (Monodromy.isContinuation_const hκan) hst0 1
    rw [hκ1] at hP
    have heq : mobG a ξ (F 0) =ᶠ[𝓝 (ν t₀)] mobG a ξ G :=
      mobG_congr (mob_den_ne hat₀' hξ) (mob_inv hat₀' hξ) hF0
    filter_upwards [hP, (eventually_eventually_nhds.2 heq).filter_mono nhdsWithin_le_nhds]
      with s hs he
    exact hB.congr hs (EventuallyEq.symm he)
  -- the moved data
  have hV : VarN.VarOfStartD (affMom M a ξ) (fun r => ξ * Δ r) := by
    refine ⟨ν t₀, t₁, fun τ => ν (γ τ), fun τ => ν (γ' τ),
      fun τ z => ξ / (a * z + ξ) * F τ (z / (a * z + ξ)),
      fun τ z => ξ / (a * z + ξ) * F' τ (z / (a * z + ξ)), mobG a ξ D, ht₁,
      hγt hγ hγa, hγt hγ' hγa', by simp only [h0], by simp only [h0'],
      by simp only [h1]; exact hν1, by simp only [h1']; exact hν1,
      isContinuation_mob hF hξ hγa, isContinuation_mob hF' hξ hγa',
      fun Ω B hfin hB hseed => ⟨hstart hF0 Ω B hfin hB hseed, hstart hF0' Ω B hfin hB hseed⟩,
      fun x hx hx' => ?_, ?_, ?_⟩
    · obtain ⟨hd, hDa⟩ := hΦ x hx hx'
      exact analyticAt_mobG (aff_den hx.ne' hd) (by rw [aff_pt hx.ne' hd]; exact hDa)
    · refine (mobG_congr (aff_den ht₁0 hd₁) (aff_pt ht₁0 hd₁) hD1).trans
        (Eventually.of_forall fun z => ?_)
      simp only [mobG]; ring
    · filter_upwards [hΔ, Ioc_mem_nhdsGT ht₁] with r hr hr'
      obtain ⟨hd, -⟩ := hΦ r hr'.1 hr'.2
      have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr'.1.ne'
      simp only [mobG, aff_pt hr'.1.ne' hd, hr]
      rw [show a * (r : ℂ)⁻¹ + ξ = (a + ξ * r) / r by field_simp]
      field_simp
  have := (VarN.varInclusionStartD hM' hV).qbar_mul (inv_mem hξq)
  refine VarN.InTwoPiI.congr_eventually this (Eventually.of_forall fun r => ?_)
  show ξ⁻¹ * (ξ * Δ r) = Δ r
  rw [← mul_assoc, inv_mul_cancel₀ hξ, one_mul]

end SemialgMoments.ArithVar
