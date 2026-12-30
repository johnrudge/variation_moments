module

public import SemialgMoments.New.AlgGen4

/-!
# The mass of a nice pair with meromorphic Cauchy transform

`piP_mom_zero`: if the Cauchy transform of a nice pair agrees near `∞` with a function which is
holomorphic off a finite set of algebraic numbers, meromorphic there, and if the pair has no atoms,
then the total mass `∫ g` lies in `π𝒫`.
-/

open MeasureTheory Metric Set Filter Bornology Topology Problem26 Problem26.Thimble
open OAI.NumberTheory.Transcendence

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false

@[expose] public section
noncomputable section

namespace SemialgMoments

theorem piP_sum {ι : Type*} (S : Finset ι) {z : ι → ℂ} (h : ∀ i ∈ S, piP (z i)) :
    piP (∑ i ∈ S, z i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using piP_zero
  | insert a S ha ih =>
    rw [Finset.sum_insert ha]
    exact piP_add (h a (Finset.mem_insert_self _ _))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

variable {N : ℕ} {f g : (Fin N → ℝ) → ℂ} {R : ℝ}

/-! ## The Cauchy transform at infinity -/

theorem tendsto_Phi_cobounded (hn : Nice f g R) :
    Tendsto (Phi volume f g) (cobounded ℂ) (𝓝 0) := by
  have hfar : ∀ᶠ s : ℂ in cobounded ℂ, R < ‖s‖ :=
    tendsto_norm_cobounded_atTop.eventually_gt_atTop R
  have h3 : ∀ᶠ s : ℂ in cobounded ℂ, ‖Phi volume f g s‖ ≤ (‖s‖ - R)⁻¹ * ∫ x, ‖g x‖ := by
    filter_upwards [hfar] with s hs
    rw [Phi, ← integral_const_mul]
    refine norm_integral_le_of_norm_le (hn.int_g.norm.const_mul _) (ae_of_all _ fun x => ?_)
    rw [norm_mul, norm_inv]
    have hx := sub_norm_pos hn.bd (s := s) x
    have h0 : 0 < ‖s‖ - R := by linarith
    gcongr
  have h4 : Tendsto (fun s : ℂ => (‖s‖ - R)⁻¹ * ∫ x, ‖g x‖) (cobounded ℂ) (𝓝 0) := by
    have := (tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_right _ (-R) (tendsto_norm_cobounded_atTop (E := ℂ)))).mul_const
        (∫ x, ‖g x‖)
    rw [zero_mul] at this
    exact this
  exact squeeze_zero_norm' h3 h4

/-- `s Φ(s) → M_0` at infinity. -/
theorem tendsto_mul_Phi (hn : Nice f g R) :
    Tendsto (fun s => s * Phi volume f g s) (cobounded ℂ) (𝓝 (mom f g 0)) := by
  have h1 := tendsto_Phi_cobounded (hn.pow_mul 1)
  have h2 : (fun s : ℂ => s * Phi volume f g s - mom f g 0) =ᶠ[cobounded ℂ]
      Phi volume f (fun x => f x ^ 1 * g x) := by
    filter_upwards [tendsto_norm_cobounded_atTop.eventually_gt_atTop R] with s hs
    rw [Phi_pow_mul hn 1 hs]
    simp
  have h3 := h1.congr' h2.symm
  have h4 := h3.add_const (mom f g 0)
  simpa using h4

/-! ## The limit of `s` times a principal part -/

theorem tendsto_mul_pp (a : ℂ) (c : ℕ → ℂ) (n : ℕ) :
    Tendsto (fun s : ℂ => s * ∑ k ∈ Finset.range (n + 1), c k * (s - a)⁻¹ ^ (k + 1))
      (cobounded ℂ) (𝓝 (c 0)) := by
  have hsplit : ∀ s : ℂ, s * ∑ k ∈ Finset.range (n + 1), c k * (s - a)⁻¹ ^ (k + 1) =
      (∑ k ∈ Finset.range n, c (k + 1) * ((s - a)⁻¹) ^ (k + 1) * (s * (s - a)⁻¹)) +
        c 0 * (s * (s - a)⁻¹) := by
    intro s
    rw [Finset.mul_sum, Finset.sum_range_succ']
    congr 1
    · exact Finset.sum_congr rfl fun k _ => by ring
    · ring
  simp_rw [hsplit]
  have h1 : Tendsto (fun s : ℂ =>
      ∑ k ∈ Finset.range n, c (k + 1) * ((s - a)⁻¹) ^ (k + 1) * (s * (s - a)⁻¹))
      (cobounded ℂ) (𝓝 (∑ _k ∈ Finset.range n, (0 : ℂ))) := by
    refine tendsto_finsetSum _ fun k _ => ?_
    have h2 := ((tendsto_sub_inv_cobounded a).pow (k + 1)).const_mul (c (k + 1))
    have h3 := h2.mul (tendsto_mul_sub_inv a)
    simpa using h3
  rw [Finset.sum_const_zero] at h1
  have h4 := (tendsto_mul_sub_inv a).const_mul (c 0)
  have h5 := h1.add h4
  simpa using h5

/-! ## The total mass -/

/-- **The total mass of an atom-free nice pair with meromorphic Cauchy transform lies in `π𝒫`.** -/
theorem piP_mom_zero (hn : Nice f g R) {r : ℂ → ℂ} {Z : Finset ℂ}
    (hZQ : ∀ a ∈ Z, a ∈ KZ.Qbar) (hr : ∀ s ∉ (Z : Set ℂ), DifferentiableAt ℂ r s)
    (hmero : ∀ a ∈ Z, MeromorphicAt r a) {R₂ : ℝ}
    (hfar : ∀ s, R₂ < ‖s‖ → Phi volume f g s = r s)
    (hatom : ∀ a, ∫ x in f ⁻¹' {a}, g x = 0) : piP (mom f g 0) := by
  classical
  -- principal parts
  have hex : ∀ a : ℂ, a ∈ Z → ∃ (c : ℕ → ℂ) (n : ℕ), (∀ k, n ≤ k → c k = 0) ∧
      ∃ h : ℂ → ℂ, AnalyticAt ℂ h a ∧ ∀ᶠ s in 𝓝[≠] a,
        r s = (∑ k ∈ Finset.range n, c k * (s - a)⁻¹ ^ (k + 1)) + h s := by
    intro a ha
    obtain ⟨c, n, hc, h, hh, hps⟩ := exists_isPrincipalPart (hmero a ha)
    exact ⟨c, n, hc, h, hh, hps⟩
  choose! c n hcz hfun hfa hpps using hex
  -- the expansion with one extra (vanishing) term
  have hpp1 : ∀ a ∈ Z, ∀ᶠ s in 𝓝[≠] a,
      r s = (∑ k ∈ Finset.range (n a + 1), c a k * (s - a)⁻¹ ^ (k + 1)) + hfun a s := by
    intro a ha
    filter_upwards [hpps a ha] with s hs
    rw [hs, Finset.sum_range_succ, hcz a ha (n a) le_rfl, zero_mul, add_zero]
  -- the coefficients are in `π𝒫`
  have hcP : ∀ a ∈ Z, piP (c a 0) := by
    intro a ha
    have h1 := (principal_parts_at hn Z.finite_toSet hr hfar (hZQ a ha)
      (hfa a ha).continuousAt (hpps a ha) (hcz a ha)).1
    rw [hatom a, sub_zero] at h1
    exact h1
  -- the partial fraction expansion
  have htend : Tendsto r (cocompact ℂ) (𝓝 0) := by
    rw [← Metric.cobounded_eq_cocompact]
    refine (tendsto_Phi_cobounded hn).congr' ?_
    filter_upwards [tendsto_norm_cobounded_atTop.eventually_gt_atTop R₂] with s hs
    exact hfar s hs
  have hsum := eq_sum_principal_parts (r := r) (Z := Z) hr (n := fun a => n a + 1) (c := c)
    (hf := hfun) hfa hpp1 htend
  -- the limit
  obtain ⟨C, hC⟩ := Z.finite_toSet.isBounded.exists_norm_le
  have hfarZ : ∀ᶠ s : ℂ in cobounded ℂ, s ∉ (Z : Set ℂ) := by
    filter_upwards [tendsto_norm_cobounded_atTop.eventually_gt_atTop C] with s hs h
    exact absurd (hC s h) (not_le.2 hs)
  have hlim : Tendsto (fun s : ℂ => s * Phi volume f g s) (cobounded ℂ)
      (𝓝 (∑ a ∈ Z, c a 0)) := by
    have h1 : Tendsto (fun s : ℂ =>
        ∑ a ∈ Z, s * ∑ k ∈ Finset.range (n a + 1), c a k * (s - a)⁻¹ ^ (k + 1))
        (cobounded ℂ) (𝓝 (∑ a ∈ Z, c a 0)) :=
      tendsto_finsetSum _ fun a _ => tendsto_mul_pp a (c a) (n a)
    refine h1.congr' ?_
    filter_upwards [hfarZ, tendsto_norm_cobounded_atTop.eventually_gt_atTop R₂] with s h1 h2
    rw [hfar s h2, hsum s h1, Finset.mul_sum]
  have := tendsto_nhds_unique (tendsto_mul_Phi hn) hlim
  rw [this]
  exact piP_sum Z (fun a ha => hcP a ha)

end SemialgMoments

end
