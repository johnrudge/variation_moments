module

public import SemialgMoments.Families.Rays1
public import SemialgMoments.Families.RaysInv

/-!
# Packaged statements: Proposition moving and Corollary rays (2) for `H`

* `prop_moving_full`: Proposition moving for every `P ∈ ℐ_q`, with the mass bound of Lemma growth(3)
  discharged (`massHyp`).
* `rays2_ray_H`: Corollary rays (2) on the rays `s = ξ/r` for the function `H(s) = G(1/s)/s`
  itself: the difference of two branches of `H` on the ray, `ζ r Δ(r)`, lies in `2πi ℐ_{n-1}`.
-/

@[expose] public section
noncomputable section

open Complex Filter Topology Set Problem26
open OAI.NumberTheory.Transcendence

namespace SemialgMoments.ArithVar

open VarN

/-- **Proposition moving.** Let `P ∈ ℐ_q` with expansion `Σ c_{k,j} r^{k/e} (log r)^j`. Then
`c_{k,j} ∈ 𝒮_{q-j}`, and `c_{k,j} = 0` for `j > q`. -/
theorem prop_moving_full {q : ℕ} {P : ℝ → ℂ} (hP : InI q P) {e : ℕ} {k₀ : ℤ} {J : ℕ}
    {c : ℤ → ℕ → ℂ} (h : PLExp' P e k₀ J c) (k : ℤ) (hk : k₀ ≤ k) (j : ℕ) (hj : j ≤ J) :
    c k j ∈ saSpan (q - j) ∧ (q < j → c k j = 0) := by
  obtain ⟨K, hK⟩ := hP
  exact prop_moving hK (massHyp q K P hK) h k hk j hj

/-- **Corollary rays (2) for `H` on the rays `s = ξ/r`.** If `Δ` is the difference of two
branches of `G` on the ray `t = ζ r` (so `ζ r Δ(r)` is the difference of the two corresponding
branches of `H(s) = G(1/s)/s` on `s = ζ⁻¹/r`), then `ζ r Δ(r) ∈ 2πi ℐ_{n-1}`. -/
theorem rays2_ray_H {n : ℕ} {M : ℕ → ℂ} (hM : HasPres n M) {ζ : ℂ} (hζq : ζ ∈ KZ.Qbar)
    (hζ : ζ ≠ 0) {Δ : ℝ → ℂ} (h : VarOfRay M ζ Δ) :
    InTwoPiI n (fun r => ζ * ((r : ℝ) : ℂ) * Δ r) := by
  have hΔ := varInclusion_ray hM hζq hζ h
  cases n with
  | zero =>
    show ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), _ = 0
    filter_upwards [show ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), Δ t = 0 from hΔ] with r hr
    rw [hr, mul_zero]
  | succ q =>
    obtain ⟨P, hP, hPe⟩ := hΔ
    obtain ⟨K, hK⟩ := hP
    have hM' := massHyp q K P hK
    have h1 := (InIM.mul_rpowQ 1 ⟨K, hK, hM'⟩).inI
    refine ⟨_, InI.qbar_mul hζq h1, ?_⟩
    filter_upwards [hPe, self_mem_nhdsWithin] with r hr hr'
    have hr0 : (0 : ℝ) < r := hr'
    rw [hr, rpowQ_of_pos 1 hr0, Rat.cast_one, Real.rpow_one]
    ring

end SemialgMoments.ArithVar

end
