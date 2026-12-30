module

public import SemialgMoments.Families.ExpReduce
public import SemialgMoments.Families.CubeGrid

/-!
# The conclusion of the monomial core, as a predicate

`GoodI Ψ`: the functional `φ ↦ Ψ φ` is given, on test functions supported in some `(0, ρ)`,
by integration against a germ with a convergent Nilsson expansion.
-/

@[expose] public section
noncomputable section

open Complex Filter Topology Set MeasureTheory
open OAI.NumberTheory.Transcendence Geo Rect Problem26

namespace SemialgMoments.ArithVar

/-- Test functions supported in `(0, ρ)`. -/
def TestFn (ρ : ℝ) (φ : ℝ → ℝ) : Prop :=
  Measurable φ ∧ (∃ B, ∀ r, |φ r| ≤ B) ∧ ∀ r ∉ Ioo 0 ρ, φ r = 0

/-- A functional represented by a Nilsson germ near `0`. -/
def GoodI (Ψ : (ℝ → ℝ) → ℂ) : Prop :=
  ∃ ρ > 0, ∃ F : ℝ → ℂ, NilGerm F ∧ ContinuousOn F (Ioo 0 ρ) ∧ IntegrableOn F (Ioo 0 ρ) ∧
    ∀ φ, TestFn ρ φ → Ψ φ = ∫ r in Ioo 0 ρ, (φ r : ℂ) * F r

/-- The functional of the pair `(u, w)` on the open cube. -/
def GoodW {N : ℕ} (u : BoxSpace N → ℝ) (w : BoxSpace N → ℂ) : Prop :=
  GoodI fun φ => ∫ x in box, ((φ (u x) : ℝ) : ℂ) * w x

theorem TestFn.mono {ρ ρ' : ℝ} {φ : ℝ → ℝ} (h : TestFn ρ φ) (hρ : ρ ≤ ρ') : TestFn ρ' φ :=
  ⟨h.1, h.2.1, fun r hr => h.2.2 r fun h' => hr ⟨h'.1, h'.2.trans_le hρ⟩⟩

theorem GoodI.shrink {Ψ : (ℝ → ℝ) → ℂ} (h : GoodI Ψ) :
    ∃ ρ₀ > 0, ∃ F : ℝ → ℂ, NilGerm F ∧ ∀ ρ, 0 < ρ → ρ ≤ ρ₀ →
      ContinuousOn F (Ioo 0 ρ) ∧ IntegrableOn F (Ioo 0 ρ) ∧
      ∀ φ, TestFn ρ φ → Ψ φ = ∫ r in Ioo 0 ρ, (φ r : ℂ) * F r := by
  obtain ⟨ρ₀, hρ₀, F, hF, hc, hi, he⟩ := h
  refine ⟨ρ₀, hρ₀, F, hF, fun ρ hρ hρρ => ⟨hc.mono (Ioo_subset_Ioo_right hρρ),
    hi.mono_set (Ioo_subset_Ioo_right hρρ), fun φ hφ => ?_⟩⟩
  rw [he φ (hφ.mono hρρ), int_supp hφ.2.2 F (Ioo_subset_Ioo_right hρρ),
    int_supp hφ.2.2 F subset_rfl]

theorem GoodI.congr {Ψ Ψ' : (ℝ → ℝ) → ℂ} (h : GoodI Ψ)
    (he : ∃ ρ > 0, ∀ φ, TestFn ρ φ → Ψ φ = Ψ' φ) : GoodI Ψ' := by
  obtain ⟨ρ₀, hρ₀, F, hF, H⟩ := h.shrink
  obtain ⟨ρ₁, hρ₁, he⟩ := he
  obtain ⟨hc, hi, hr⟩ := H (min ρ₀ ρ₁) (lt_min hρ₀ hρ₁) (min_le_left _ _)
  exact ⟨min ρ₀ ρ₁, lt_min hρ₀ hρ₁, F, hF, hc, hi, fun φ hφ => by
    rw [← he φ (hφ.mono (min_le_right _ _)), hr φ hφ]⟩

theorem GoodI.add {Ψ Ψ' : (ℝ → ℝ) → ℂ} (h : GoodI Ψ) (h' : GoodI Ψ') :
    GoodI fun φ => Ψ φ + Ψ' φ := by
  obtain ⟨ρ₀, hρ₀, F, hF, H⟩ := h.shrink
  obtain ⟨ρ₁, hρ₁, F', hF', H'⟩ := h'.shrink
  set ρ := min ρ₀ ρ₁
  have hρ : 0 < ρ := lt_min hρ₀ hρ₁
  obtain ⟨hc, hi, hr⟩ := H ρ hρ (min_le_left _ _)
  obtain ⟨hc', hi', hr'⟩ := H' ρ hρ (min_le_right _ _)
  refine ⟨ρ, hρ, fun r => F r + F' r, hF.add hF', hc.add hc', hi.add hi', fun φ hφ => ?_⟩
  beta_reduce
  rw [hr φ hφ, hr' φ hφ, ← integral_add]
  · congr 1; funext r; ring
  · obtain ⟨B, hB⟩ := hφ.2.1
    exact hi.bdd_mul (Complex.measurable_ofReal.comp hφ.1).aestronglyMeasurable
      (Eventually.of_forall fun r => by rw [Complex.norm_real, Real.norm_eq_abs]; exact hB r)
  · obtain ⟨B, hB⟩ := hφ.2.1
    exact hi'.bdd_mul (Complex.measurable_ofReal.comp hφ.1).aestronglyMeasurable
      (Eventually.of_forall fun r => by rw [Complex.norm_real, Real.norm_eq_abs]; exact hB r)

theorem GoodI.const_mul {Ψ : (ℝ → ℝ) → ℂ} (h : GoodI Ψ) (c : ℂ) : GoodI fun φ => c * Ψ φ := by
  obtain ⟨ρ, hρ, F, hF, hc, hi, hr⟩ := h
  refine ⟨ρ, hρ, fun r => c * F r, hF.const_mul c, continuousOn_const.mul hc, hi.const_mul c,
    fun φ hφ => ?_⟩
  beta_reduce
  rw [hr φ hφ, ← integral_const_mul]
  congr 1; funext r; ring

theorem goodI_zero : GoodI fun _ => 0 :=
  ⟨1, one_pos, fun _ => 0, nilGerm_zero, continuousOn_const, integrableOn_zero,
    fun φ _ => by simp⟩

theorem GoodI.sum {ι : Type*} (s : Finset ι) {Ψ : ι → (ℝ → ℝ) → ℂ} (h : ∀ i ∈ s, GoodI (Ψ i)) :
    GoodI fun φ => ∑ i ∈ s, Ψ i φ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using goodI_zero
  | @insert i s hi ih =>
    simp only [Finset.forall_mem_insert] at h
    simpa only [Finset.sum_insert hi] using h.1.add (ih h.2)

/-- A pair whose `u` avoids `(0, c)` on the cube is good. -/
theorem goodW_of_avoid {N : ℕ} {u : BoxSpace N → ℝ} (w : BoxSpace N → ℂ) {c : ℝ} (hc : 0 < c)
    (hu : ∀ x ∈ box, u x ∉ Ioo 0 c) : GoodW u w :=
  goodI_zero.congr ⟨c, hc, fun φ hφ => by
    beta_reduce
    rw [setIntegral_eq_zero_of_forall_eq_zero fun x hx => by
      rw [hφ.2.2 _ (hu x hx), Complex.ofReal_zero, zero_mul]]⟩

/-- **Goodness is local on grid cells.** -/
theorem goodW_of_cells {N L : ℕ} (hL : 0 < L) {u : BoxSpace N → ℝ} {w : BoxSpace N → ℂ}
    (hu : Measurable u) (hw : IntegrableOn w box)
    (h : ∀ k : Fin N → Fin L, GoodW (fun x => u (Ana.aff L k x)) (fun x => w (Ana.aff L k x))) :
    GoodW u w := by
  have hs := (GoodI.sum Finset.univ fun k _ => h k).const_mul (((L : ℝ) ^ N)⁻¹ : ℝ)
  refine hs.congr ⟨1, one_pos, fun φ hφ => ?_⟩
  beta_reduce
  obtain ⟨B, hB⟩ := hφ.2.1
  have hint : IntegrableOn (fun x => ((φ (u x) : ℝ) : ℂ) * w x) box :=
    hw.bdd_mul (Complex.measurable_ofReal.comp (hφ.1.comp hu)).aestronglyMeasurable
      (Eventually.of_forall fun x => by rw [Complex.norm_real, Real.norm_eq_abs]; exact hB _)
  rw [Ana.integral_subdiv hL hint, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Complex.real_smul]

end SemialgMoments.ArithVar
