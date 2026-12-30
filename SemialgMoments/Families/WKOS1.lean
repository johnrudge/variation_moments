module

public import SemialgMoments.Families.WLength

/-!
# The weighted KOS theorem, I: reductions

The weighted Malgrange condition fails exactly on
`Kbad = {s₀ | ∀ δ r, ∃ y ∈ Y, |U y - s₀| ≤ 3r, √NQ(y) ρ(y) < δ}`, `ρ = 1 + ‖y‖ + |h|⁻¹`
(`wmalgrange_of_finite`). Its images under `Re` and `Im` lie in finitely many sets
`Kσ κ σ` of real levels, one for each face stratum `σ` (`image_Kbad_sub`, `Kbad_finite_of`).
Also: the face antiderivatives `ΓRe`, `ΓIm` and the bounds they need.
-/

@[expose] public section
noncomputable section

open Set Filter Topology ComplexConjugate

namespace SemialgMoments.ArithVar.VarN.WKOS

open CubeDatum LerayCalc ExplLift QLin QLift SemialgMoments.Families.OMin

variable (𝔇 : CubeDatum)

/-- The size `ρ = 1 + ‖y‖ + |h(y)|⁻¹`. -/
def ρ (y : Fin 𝔇.N → ℂ) : ℝ := 1 + ‖y‖ + ‖(MvPolynomial.eval y 𝔇.h)⁻¹‖

theorem one_le_ρ (y : Fin 𝔇.N → ℂ) : 1 ≤ ρ 𝔇 y := by
  unfold ρ; linarith [norm_nonneg y, norm_nonneg (MvPolynomial.eval y 𝔇.h)⁻¹]

/-- Face strata: `none` = free, `some false` = `{z_j = 0}`, `some true` = `{z_j = 1}`. -/
abbrev Strat := Fin (𝔇.q + 1) → Option Bool

/-- Membership in a stratum. -/
def inStrat (σ : Strat 𝔇) (y : Fin 𝔇.N → ℂ) : Prop :=
  ∀ j, (σ j = none → 𝔇.z y j ≠ 0 ∧ 𝔇.z y j ≠ 1) ∧ (σ j = some false → 𝔇.z y j = 0) ∧
    (σ j = some true → 𝔇.z y j = 1)

open Classical in
/-- The stratum of a point. -/
def stratOf (y : Fin 𝔇.N → ℂ) : Strat 𝔇 := fun j =>
  if 𝔇.z y j = 0 then some false else if 𝔇.z y j = 1 then some true else none

theorem inStrat_stratOf (y : Fin 𝔇.N → ℂ) : inStrat 𝔇 (stratOf 𝔇 y) y := fun j => by
  classical
  by_cases h0 : 𝔇.z y j = 0
  · simp [stratOf, h0]
  · by_cases h1 : 𝔇.z y j = 1
    · simp [stratOf, h1]
    · simp [stratOf, h0, h1]

open Classical in
/-- The face weight of a stratum. -/
def φσ (σ : Strat 𝔇) (y : Fin 𝔇.N → ℂ) : ℝ :=
  ∑ j, if σ j = none then ‖𝔇.z y j‖⁻¹ + ‖𝔇.z y j - 1‖⁻¹ else 0

theorem φσ_nonneg (σ : Strat 𝔇) (y : Fin 𝔇.N → ℂ) : 0 ≤ φσ 𝔇 σ y :=
  Finset.sum_nonneg fun j _ => by split_ifs <;> positivity

/-- A real projection of a value. -/
def Lκ (κ s : ℂ) : ℝ := (κ * s).re

theorem abs_Lκ_sub_le {κ : ℂ} (hκ : ‖κ‖ = 1) (s t : ℂ) : |Lκ κ s - Lκ κ t| ≤ ‖s - t‖ := by
  unfold Lκ
  rw [← Complex.sub_re, ← mul_sub]
  exact (Complex.abs_re_le_norm _).trans (by rw [norm_mul, hκ, one_mul])

/-- The failure set of the weighted Malgrange condition. -/
def Kbad : Set ℂ :=
  {s₀ | ∀ δ > 0, ∀ r > 0, ∃ y ∈ 𝔇.Y, dist (MvPolynomial.eval y 𝔇.U) s₀ ≤ 3 * r ∧
    Real.sqrt (NQy 𝔇 y) * ρ 𝔇 y < δ}

theorem wmalgrange_of_finite (h : (Kbad 𝔇).Finite) : WMalgrangeHyp 𝔇 := by
  refine ⟨Kbad 𝔇, h, fun s₀ hs₀ => ?_⟩
  simp only [Kbad, Set.mem_ofPred_eq, not_forall, not_exists, not_and, not_lt] at hs₀
  obtain ⟨δ, hδ, r, hr, hall⟩ := hs₀
  exact ⟨r, hr, δ, hδ, fun y hy hd => hall y hy hd⟩

/-- The real levels of the stratum `σ` for the projection `Lκ κ`. -/
def Kσ (κ : ℂ) (σ : Strat 𝔇) : Set ℝ :=
  {c | ∀ ε > 0, ∀ R₀ : ℝ, ∃ R ≥ R₀, ∃ y, y ∈ 𝔇.Y ∧ inStrat 𝔇 σ y ∧ ρ 𝔇 y ≤ R ∧
    R * Real.sqrt (NQy 𝔇 y) < ε ∧ |Lκ κ (MvPolynomial.eval y 𝔇.U) - c| < ε}

theorem image_Kbad_sub {κ : ℂ} (hκ : ‖κ‖ = 1) : Lκ κ '' Kbad 𝔇 ⊆ ⋃ σ, Kσ 𝔇 κ σ := by
  rintro _ ⟨s₀, hs₀, rfl⟩
  by_contra hcon
  simp only [mem_iUnion, not_exists, Kσ, Set.mem_ofPred_eq, not_forall, not_exists, not_and,
    not_lt] at hcon
  choose ε' hε' R₀' hR₀' using hcon
  set ε := Finset.univ.inf' ⟨fun _ => none, Finset.mem_univ _⟩ ε'
  have hεpos : 0 < ε := by
    obtain ⟨σ0, -, hσ0⟩ := Finset.exists_mem_eq_inf' ⟨fun _ => none, Finset.mem_univ _⟩ ε'
    have e : ε = ε' σ0 := hσ0
    rw [e]; exact hε' σ0
  have hεle : ∀ σ, ε ≤ ε' σ := fun σ => Finset.inf'_le _ (Finset.mem_univ σ)
  set R₀ := 1 + ∑ σ, |R₀' σ|
  have hR₀1 : 1 ≤ R₀ := by
    have : 0 ≤ ∑ σ, |R₀' σ| := Finset.sum_nonneg fun σ _ => abs_nonneg (R₀' σ)
    simp only [R₀]; linarith
  have hR₀σ : ∀ σ, R₀' σ ≤ R₀ := fun σ => by
    have := Finset.single_le_sum (f := fun σ => |R₀' σ|) (fun σ _ => abs_nonneg _)
      (Finset.mem_univ σ)
    simp only [R₀]; linarith [le_abs_self (R₀' σ)]
  obtain ⟨y, hy, hd, hsm⟩ := hs₀ (ε / R₀) (by positivity) (ε / 6) (by positivity)
  set σ := stratOf 𝔇 y
  set R := max (ρ 𝔇 y) R₀
  have hρ1 := one_le_ρ 𝔇 y
  have hRle : R ≤ ρ 𝔇 y * R₀ := max_le (le_mul_of_one_le_right (by linarith) hR₀1)
    (le_mul_of_one_le_left (by linarith) hρ1)
  have hNQ := Real.sqrt_nonneg (NQy 𝔇 y)
  have hRN : R * Real.sqrt (NQy 𝔇 y) < ε' σ := by
    calc R * Real.sqrt (NQy 𝔇 y) ≤ ρ 𝔇 y * R₀ * Real.sqrt (NQy 𝔇 y) :=
          mul_le_mul_of_nonneg_right hRle hNQ
      _ = R₀ * (Real.sqrt (NQy 𝔇 y) * ρ 𝔇 y) := by ring
      _ < R₀ * (ε / R₀) := mul_lt_mul_of_pos_left hsm (by linarith)
      _ = ε := by field_simp
      _ ≤ ε' σ := hεle σ
  have hL : |Lκ κ (MvPolynomial.eval y 𝔇.U) - Lκ κ s₀| < ε' σ := by
    calc |Lκ κ (MvPolynomial.eval y 𝔇.U) - Lκ κ s₀| ≤ ‖MvPolynomial.eval y 𝔇.U - s₀‖ :=
          abs_Lκ_sub_le hκ _ _
      _ = dist (MvPolynomial.eval y 𝔇.U) s₀ := (dist_eq_norm _ _).symm
      _ ≤ 3 * (ε / 6) := hd
      _ < ε := by linarith
      _ ≤ ε' σ := hεle σ
  exact absurd (hR₀' σ R ((hR₀σ σ).trans (le_max_right _ _)) y hy (inStrat_stratOf 𝔇 y)
    (le_max_left _ _) hRN) (not_le.2 hL)

theorem Kbad_finite_of (h1 : ∀ σ, (Kσ 𝔇 1 σ).Finite) (h2 : ∀ σ, (Kσ 𝔇 (-Complex.I) σ).Finite) :
    (Kbad 𝔇).Finite := by
  have hA : (Lκ 1 '' Kbad 𝔇).Finite :=
    (finite_iUnion h1).subset (image_Kbad_sub 𝔇 (by simp))
  have hB : (Lκ (-Complex.I) '' Kbad 𝔇).Finite :=
    (finite_iUnion h2).subset (image_Kbad_sub 𝔇 (by simp))
  refine ((hA.prod hB).image fun p : ℝ × ℝ => (⟨p.1, p.2⟩ : ℂ)).subset fun s hs => ?_
  refine ⟨(s.re, s.im), ⟨⟨s, hs, by simp [Lκ]⟩, ⟨s, hs, by simp [Lκ]⟩⟩, ?_⟩
  simp

/-! ## Face antiderivatives -/

theorem arsinh_le_log {x : ℝ} (hx : 0 ≤ x) : Real.arsinh x ≤ Real.log (1 + 2 * x) := by
  rw [Real.arsinh]
  refine Real.log_le_log (by positivity) ?_
  have : Real.sqrt (1 + x ^ 2) ≤ 1 + x := by
    rw [Real.sqrt_le_left (by positivity)]; nlinarith
  linarith

/-- The real-part face antiderivative. -/
def ΓRe (m x : ℝ) : ℝ :=
  5 * x + 5 * Real.sqrt 2 * Real.arsinh (x / m) + 5 * Real.sqrt 2 * Real.arsinh ((x - 1) / m)

/-- Its derivative. -/
def ΓRe' (m x : ℝ) : ℝ :=
  5 * (1 + Real.sqrt 2 / Real.sqrt (m ^ 2 + x ^ 2) + Real.sqrt 2 / Real.sqrt (m ^ 2 + (x - 1) ^ 2))

/-- The imaginary-part face antiderivative. -/
def ΓIm (m x : ℝ) : ℝ := 5 * x + 10 * Real.sqrt 2 * Real.arsinh (x / m)

/-- Its derivative. -/
def ΓIm' (m x : ℝ) : ℝ := 5 * (1 + 2 * Real.sqrt 2 / Real.sqrt (m ^ 2 + x ^ 2))

theorem hasDerivAt_ΓRe {m : ℝ} (hm : 0 < m) (x : ℝ) : HasDerivAt (ΓRe m) (ΓRe' m x) x := by
  have h1 := arsinh_speed (s := fun t => t) (c := x) hm (hasDerivAt_id x)
  have h2 := arsinh_speed (s := fun t => t - 1) (c := x) hm ((hasDerivAt_id x).sub_const 1)
  have := (((hasDerivAt_id' x).const_mul 5).add (h1.const_mul (5 * Real.sqrt 2))).add
    (h2.const_mul (5 * Real.sqrt 2))
  refine this.congr_deriv ?_
  simp only [ΓRe']; ring

theorem hasDerivAt_ΓIm {m : ℝ} (hm : 0 < m) (x : ℝ) : HasDerivAt (ΓIm m) (ΓIm' m x) x := by
  have h1 := arsinh_speed (s := fun t => t) (c := x) hm (hasDerivAt_id x)
  have := ((hasDerivAt_id' x).const_mul 5).add (h1.const_mul (10 * Real.sqrt 2))
  refine this.congr_deriv ?_
  simp only [ΓIm']; ring

theorem ΓRe'_nonneg (m x : ℝ) : 0 ≤ ΓRe' m x := by unfold ΓRe'; positivity

theorem ΓIm'_nonneg (m x : ℝ) : 0 ≤ ΓIm' m x := by unfold ΓIm'; positivity

/-- `1/|z| ≤ √2/√(m² + a²)` when `|z| ≥ m` and `|a| ≤ |z|`. -/
theorem inv_norm_le_of {z : ℂ} {m a : ℝ} (hm : 0 < m) (hz : m ≤ ‖z‖) (ha : |a| ≤ ‖z‖) :
    ‖z‖⁻¹ ≤ Real.sqrt 2 / Real.sqrt (m ^ 2 + a ^ 2) := by
  have hz0 : 0 < ‖z‖ := hm.trans_le hz
  have hma : 0 < Real.sqrt (m ^ 2 + a ^ 2) := Real.sqrt_pos.2 (by positivity)
  rw [inv_eq_one_div, div_le_div_iff₀ hz0 hma, one_mul]
  have h1 : m ^ 2 + a ^ 2 ≤ 2 * ‖z‖ ^ 2 := by
    have := sq_abs a
    nlinarith [abs_nonneg a]
  calc Real.sqrt (m ^ 2 + a ^ 2) ≤ Real.sqrt (2 * ‖z‖ ^ 2) := Real.sqrt_le_sqrt h1
    _ = Real.sqrt 2 * ‖z‖ := by rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hz0.le]

/-- The face term of `speed_bound` is dominated by the antiderivative weights. -/
theorem face_term_le {z z' : ℂ} {m : ℝ} (hm : 0 < m) (hz : m ≤ ‖z‖) (hz1 : m ≤ ‖z - 1‖) :
    ‖z'‖ * (5 * (1 + ‖z‖⁻¹ + ‖z - 1‖⁻¹)) ≤
      ΓRe' m z.re * |z'.re| + ΓIm' m z.im * |z'.im| := by
  have hn : ‖z'‖ ≤ |z'.re| + |z'.im| := Complex.norm_le_abs_re_add_abs_im z'
  have a1 := inv_norm_le_of hm hz (Complex.abs_re_le_norm z)
  have a2 := inv_norm_le_of hm hz (Complex.abs_im_le_norm z)
  have b1 : ‖z - 1‖⁻¹ ≤ Real.sqrt 2 / Real.sqrt (m ^ 2 + (z.re - 1) ^ 2) := by
    have := inv_norm_le_of hm hz1 (Complex.abs_re_le_norm (z - 1)); simpa using this
  have b2 : ‖z - 1‖⁻¹ ≤ Real.sqrt 2 / Real.sqrt (m ^ 2 + z.im ^ 2) := by
    have := inv_norm_le_of hm hz1 (Complex.abs_im_le_norm (z - 1)); simpa using this
  have hw : 0 ≤ 5 * (1 + ‖z‖⁻¹ + ‖z - 1‖⁻¹) := by positivity
  calc ‖z'‖ * (5 * (1 + ‖z‖⁻¹ + ‖z - 1‖⁻¹)) ≤ (|z'.re| + |z'.im|) * (5 * (1 + ‖z‖⁻¹ + ‖z - 1‖⁻¹)) :=
        mul_le_mul_of_nonneg_right hn hw
    _ = |z'.re| * (5 * (1 + ‖z‖⁻¹ + ‖z - 1‖⁻¹)) + |z'.im| * (5 * (1 + ‖z‖⁻¹ + ‖z - 1‖⁻¹)) := by ring
    _ ≤ |z'.re| * ΓRe' m z.re + |z'.im| * ΓIm' m z.im := by
        have e1 : 5 * (1 + ‖z‖⁻¹ + ‖z - 1‖⁻¹) ≤ ΓRe' m z.re := by unfold ΓRe'; linarith
        have e2 : 5 * (1 + ‖z‖⁻¹ + ‖z - 1‖⁻¹) ≤ ΓIm' m z.im := by
          unfold ΓIm'
          have : 2 * Real.sqrt 2 / Real.sqrt (m ^ 2 + z.im ^ 2) =
              Real.sqrt 2 / Real.sqrt (m ^ 2 + z.im ^ 2) + Real.sqrt 2 / Real.sqrt (m ^ 2 + z.im ^ 2) := by
            ring
          linarith
        exact add_le_add (mul_le_mul_of_nonneg_left e1 (abs_nonneg _))
          (mul_le_mul_of_nonneg_left e2 (abs_nonneg _))
    _ = _ := by ring

/-- A finite set leaves a subinterval free. -/
theorem exists_Ioo_avoid {Z : Set ℝ} (hZ : Z.Finite) {c1 c2 : ℝ} (hc : c1 < c2) :
    ∃ c1' c2', c1' < c2' ∧ Ioo c1' c2' ⊆ Ioo c1 c2 ∧ ∀ c ∈ Ioo c1' c2', c ∉ Z := by
  obtain ⟨u, v, hu, huv, hv, -, hfree⟩ := long_gap _ hZ.toFinset le_rfl c1 c2 hc
  exact ⟨u, v, huv, Ioo_subset_Ioo hu hv, fun c hc hcZ => hfree c (hZ.mem_toFinset.2 hcZ) hc⟩

end SemialgMoments.ArithVar.VarN.WKOS
