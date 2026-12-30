module

public import SemialgMoments.Families.LiftProof
public import SemialgMoments.Bridge
public import SemialgMoments.Region

/-!
# Corollary `rays`(2) on the rays `s = ξ/r`

A ray `s(r) = ξ/r` (`ξ ∈ ℚ̄`, `ξ ≠ 0`) in the `s`-plane is the ray `t = ζ r` (`ζ = ξ⁻¹`) in the
`t = 1/s` plane.  Scaling the observables of a presentation by `ζ` gives a presentation of the
same dimension with moments `ζ^m M_m` (`scalePair`), whose generating function is `G(ζ t)`.  So
branches of `G` on the ray `t = ζ r` are branches of the new generating function on the positive
ray, and Theorem A (`LiftProof.varInclusion_all`) applies.

* `VarOfRay M ζ Δ`: `Δ(r) = Φ(ζ r) - Φ'(ζ r)` for two continuations `Φ, Φ'` of `G` to the ray.
* **`varInclusion_ray`**: for a presentation of dimension `≤ n` and algebraic `ζ ≠ 0`, every
  such `Δ` lies in `2πi ℐ_{n-1}` (as a germ in `r`).  This is Corollary `rays`(2), stated for `G`,
  on the rays `s = ξ/r`; `ζ = 1` is Theorem A.
-/

open MeasureTheory Filter Topology Set Complex Problem26 OAI.NumberTheory.Transcendence

@[expose] public section
noncomputable section

namespace SemialgMoments.ArithVar

/-- Scaling the observables of a semialgebraic pair by an algebraic constant. -/
def scalePair (P : SemialgPair) {c : ℂ} (hc : c ∈ KZ.Qbar) : SemialgPair where
  r := P.r
  N := P.N
  f := fun i x => c * P.f i x
  g := P.g
  semialg_f := fun i => by
    have h1 := semialgFun_iff.1 (P.semialg_f i)
    have h2 : Geo.SA ∅ (fun _ : Fin (P.N i) → ℝ => c) := sa_qbar hc
    exact semialgFun_iff.2 (by sadef)
  semialg_g := P.semialg_g
  integrable := fun i m => by
    have := (P.integrable i m).const_mul (c ^ m)
    refine this.congr (Eventually.of_forall fun x => ?_)
    simp only [mul_pow]; ring

theorem scalePair_moment (P : SemialgPair) {c : ℂ} (hc : c ∈ KZ.Qbar) (m : ℕ) :
    (scalePair P hc).moment m = c ^ m * P.moment m := by
  simp only [SemialgPair.moment, scalePair, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← integral_const_mul]
  congr 1; funext x; rw [mul_pow]; ring

theorem hasPres_scale {n : ℕ} {M : ℕ → ℂ} (h : HasPres n M) {c : ℂ} (hc : c ∈ KZ.Qbar) :
    HasPres n fun m => c ^ m * M m := by
  obtain ⟨P, hN, hM⟩ := h
  exact ⟨scalePair P hc, hN, fun m => by rw [scalePair_moment, hM]⟩

/-- Continuation is transported by a linear change of variable. -/
theorem isContinuation_scale {γ : unitInterval → ℂ} {F : unitInterval → ℂ → ℂ}
    (hF : Monodromy.IsContinuation γ F) {ζ : ℂ} (hζ : ζ ≠ 0) :
    Monodromy.IsContinuation (fun s => ζ⁻¹ * γ s) (fun s z => F s (ζ * z)) where
  analyticAt t := by
    have h := hF.analyticAt t
    rw [show γ t = ζ * (ζ⁻¹ * γ t) by field_simp] at h
    exact h.comp_of_eq (analyticAt_const.mul analyticAt_id) rfl
  locally_eq t := by
    have hc : Continuous fun z : ℂ => ζ * z := continuous_const.mul continuous_id
    filter_upwards [hF.locally_eq t] with s hs
    have : Tendsto (fun z : ℂ => ζ * z) (𝓝 (ζ⁻¹ * γ s)) (𝓝 (γ s)) := by
      have := hc.tendsto (ζ⁻¹ * γ s)
      rwa [show ζ * (ζ⁻¹ * γ s) = γ s by field_simp] at this
    exact this.eventually hs

/-- `Δ` is the germ at `r = 0⁺` of a difference of two branches of `G = Σ M_m t^m` on the ray
`t = ζ r`. -/
def VarOfRay (M : ℕ → ℂ) (ζ : ℂ) (Δ : ℝ → ℂ) : Prop :=
  ∃ (G : ℂ → ℂ) (ρ : ℝ) (t₀ : ℂ) (t₁ : ℝ) (γ γ' : unitInterval → ℂ)
    (F F' : unitInterval → ℂ → ℂ) (Φ Φ' : ℂ → ℂ),
    (∀ t : ℂ, ‖t‖ < ρ → HasSum (fun m => M m * t ^ m) (G t)) ∧ ‖t₀‖ < ρ ∧ 0 < t₁ ∧
    Continuous γ ∧ Continuous γ' ∧ γ 0 = t₀ ∧ γ' 0 = t₀ ∧ γ 1 = ζ * t₁ ∧ γ' 1 = ζ * t₁ ∧
    Monodromy.IsContinuation γ F ∧ Monodromy.IsContinuation γ' F' ∧
    F 0 =ᶠ[𝓝 t₀] G ∧ F' 0 =ᶠ[𝓝 t₀] G ∧
    (∀ x : ℝ, 0 < x → x ≤ t₁ → AnalyticAt ℂ Φ (ζ * x) ∧ AnalyticAt ℂ Φ' (ζ * x)) ∧
    Φ =ᶠ[𝓝 (ζ * t₁)] F 1 ∧ Φ' =ᶠ[𝓝 (ζ * t₁)] F' 1 ∧
    ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), Δ t = Φ (ζ * t) - Φ' (ζ * t)

theorem varOf_of_varOfRay {M : ℕ → ℂ} {ζ : ℂ} (hζ : ζ ≠ 0) {Δ : ℝ → ℂ} (h : VarOfRay M ζ Δ) :
    VarOf (fun m => ζ ^ m * M m) Δ := by
  obtain ⟨G, ρ, t₀, t₁, γ, γ', F, F', Φ, Φ', hG, ht₀, ht₁, hγ, hγ', hγ0, hγ'0, hγ1, hγ'1,
    hF, hF', hF0, hF'0, hΦa, hΦ, hΦ', hΔ⟩ := h
  have hζn : 0 < ‖ζ‖ := norm_pos_iff.2 hζ
  have hmul : ∀ z : ℂ, Tendsto (fun w : ℂ => ζ * w) (𝓝 z) (𝓝 (ζ * z)) := fun z =>
    (continuous_const.mul continuous_id).tendsto z
  refine ⟨fun t => G (ζ * t), ρ / ‖ζ‖, ζ⁻¹ * t₀, t₁, fun s => ζ⁻¹ * γ s, fun s => ζ⁻¹ * γ' s,
    fun s z => F s (ζ * z), fun s z => F' s (ζ * z), fun z => Φ (ζ * z), fun z => Φ' (ζ * z),
    fun t ht => ?_, ?_, ht₁, continuous_const.mul hγ, continuous_const.mul hγ', by beta_reduce; rw [hγ0],
    by beta_reduce; rw [hγ'0], by beta_reduce; rw [hγ1]; field_simp, by beta_reduce; rw [hγ'1]; field_simp,
    isContinuation_scale hF hζ, isContinuation_scale hF' hζ, ?_, ?_, fun x hx hx' => ?_, ?_, ?_,
    ?_⟩
  · have := hG (ζ * t) (by
      rw [norm_mul]; rwa [lt_div_iff₀ hζn, mul_comm] at ht)
    refine this.congr_fun fun m => ?_
    simp only [mul_pow]; ring
  · rw [norm_mul, norm_inv, inv_mul_lt_iff₀ hζn, mul_div_cancel₀ _ hζn.ne']; exact ht₀
  · have e : ζ * (ζ⁻¹ * t₀) = t₀ := by field_simp
    have := hmul (ζ⁻¹ * t₀)
    rw [e] at this
    exact this.eventually hF0
  · have e : ζ * (ζ⁻¹ * t₀) = t₀ := by field_simp
    have := hmul (ζ⁻¹ * t₀)
    rw [e] at this
    exact this.eventually hF'0
  · obtain ⟨h1, h2⟩ := hΦa x hx hx'
    exact ⟨h1.comp_of_eq (analyticAt_const.mul analyticAt_id) rfl,
      h2.comp_of_eq (analyticAt_const.mul analyticAt_id) rfl⟩
  · exact (hmul (t₁ : ℂ)).eventually hΦ
  · exact (hmul (t₁ : ℂ)).eventually hΦ'
  · exact hΔ

/-- **Corollary `rays`(2) on the rays `s = ξ/r`.**  For a presentation of dimension at most `n`
and `ζ = ξ⁻¹ ∈ ℚ̄`, `ζ ≠ 0`, the difference of two branches of the generating function on the ray
`t = ζ r` lies in `2πi ℐ_{n-1}`. -/
theorem varInclusion_ray {n : ℕ} {M : ℕ → ℂ} (hM : HasPres n M) {ζ : ℂ} (hζq : ζ ∈ KZ.Qbar)
    (hζ : ζ ≠ 0) {Δ : ℝ → ℂ} (h : VarOfRay M ζ Δ) : InTwoPiI n Δ :=
  LiftProof.varInclusion_all n Δ ⟨_, hasPres_scale hM hζq, varOf_of_varOfRay hζ h⟩

end SemialgMoments.ArithVar
