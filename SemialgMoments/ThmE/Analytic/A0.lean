module

public import SemialgMoments.ThmE.Analytic.LaurentRel

/-!
# Injectivity of `χ`, and the field `A₀` of elements with algebraic expansions

* `χ_injective`: an element of `FN` with zero expansion is zero.
* `LRel.inv`: the expansion of `x⁻¹` is the inverse of the expansion of `x`.
* `A0N`: the elements of `FN` whose expansion at `0` has algebraic coefficients. It is a subfield.
-/

@[expose] public section
noncomputable section

open Filter Topology Set Metric Complex unitInterval LaurentSeries
open scoped Classical

namespace SemialgMoments.ThmE.Analytic

open SemialgMoments.Monodromy

variable {S : Set ℂ} (hS : S.Finite) {τ : ℝ} (hray : ∀ s : ℝ, 0 < s → s ≤ τ → (s : ℂ) ∉ S)
  (hτ : 0 < τ)

local notation "FNτ" => FN (t₀ := (τ : ℂ)) hS
local notation "NRτ" => NR (τ : ℂ) hS

theorem mem_punctured {r s : ℝ} (hs : 0 < s) (hsr : s < r) : (s : ℂ) ∈ punctured r :=
  ⟨by exact_mod_cast hs.ne', by simpa [abs_of_pos hs] using hsr⟩

/-- A Laurent series whose sum vanishes near a point of its punctured disc is zero. -/
theorem eq_zero_of_sumAt {α : ℂ⸨X⸩} {r : ℝ} (hr : 0 < r) (hα : Represents α r α.sumAt) {s : ℝ}
    (hs : 0 < s) (hsr : s < r) (h : α.sumAt =ᶠ[𝓝 (s : ℂ)] 0) : α = 0 := by
  obtain ⟨g, hg, hfg, -⟩ := hα.normal
  have hmem := mem_punctured hs hsr
  have hg0 : g =ᶠ[𝓝 (s : ℂ)] 0 := by
    filter_upwards [h, isOpen_punctured.mem_nhds hmem] with z hz hzp
    have := hfg hzp
    rw [hz] at this
    simp only [Pi.zero_apply] at this ⊢
    exact (mul_eq_zero.1 this.symm).resolve_left (zpow_ne_zero _ hzp.1)
  have hball := hg.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_ball 0 r).isPreconnected
    (by simpa [abs_of_pos hs] using hsr) hg0
  have hrep : Represents α r 0 := hα.congr fun z hz => by
    rw [hfg hz]; simp [hball (by simpa using hz.2 : z ∈ ball (0 : ℂ) r)]
  exact hrep.unique (Represents.zero) hr

/-- **`χ` is injective.** -/
theorem χ_injective : Function.Injective (χ hS hray hτ) := by
  rw [injective_iff_map_eq_zero]
  intro α hα
  obtain ⟨a, b, hb, hx, r, hr, hrep, s, hs, hsτ, hsr, h⟩ := χ_spec hS hray hτ α
  rw [hα] at hx
  have ha : a = 0 := by
    have := hx.symm
    rw [div_eq_zero_iff] at this
    rcases this with h1 | h1
    · exact (IsFractionRing.to_map_eq_zero_iff).1 h1
    · exact absurd h1 (algebraMap_ne_zero hS hb)
  have h0' : ctr hray hs hsτ ((0 : NRτ) : O S (τ : ℂ)) = 0 := by
    rw [ZeroMemClass.coe_zero, ← ctrHom_apply hray hs hsτ, map_zero]
  rw [ha, h0'] at h
  -- the denominator is a nonzero analytic germ
  obtain ⟨hF, -⟩ := ctrF_spec hray hs hsτ (b : O S (τ : ℂ))
  have hBa : AnalyticAt ℂ (ctrF hray hs hsτ (b : O S (τ : ℂ)) 1) (s : ℂ) := by
    simpa [ray] using hF.analyticAt 1
  have hBne : ¬ ctrF hray hs hsτ (b : O S (τ : ℂ)) 1 =ᶠ[𝓝 (s : ℂ)] 0 := by
    intro h0
    have : ctrHom hray hs hsτ (b : O S (τ : ℂ)) = 0 := Germ.coe_eq.2 h0
    exact coe_ne_zero hS hb ((injective_iff_map_eq_zero _).1 (ctr_injective hray hs hsτ) _ this)
  have hBev := hBa.eventually_eq_zero_or_eventually_ne_zero.resolve_left hBne
  have hprod : ctrF hray hs hsτ (b : O S (τ : ℂ)) 1 * α.1.sumAt =ᶠ[𝓝 (s : ℂ)] 0 := Germ.coe_eq.1 h
  have hαa := represents_analyticAt hrep hs hsr
  have hzero : α.1.sumAt =ᶠ[𝓝 (s : ℂ)] 0 := by
    rcases hαa.eventually_eq_zero_or_eventually_ne_zero with h1 | h1
    · exact h1
    · exfalso
      obtain ⟨z, ⟨h2, h3⟩, h4⟩ := ((hBev.and h1).and (nhdsWithin_le_nhds hprod)).exists
      exact mul_ne_zero h2 h3 h4
  exact Subtype.ext (eq_zero_of_sumAt hr hrep hs hsr hzero)

/-- **The expansion of an inverse.** -/
theorem LRel.inv {x : FNτ} {α : ℂ⸨X⸩} (hx : LRel hS hray x α) (hx0 : x ≠ 0) :
    LRel hS hray x⁻¹ α⁻¹ := by
  obtain ⟨a, b, hb, rfl, r, hr, hrep, s, hs, hsτ, hsr, h⟩ := hx
  have ha : a ≠ 0 := by
    rintro rfl; simp at hx0
  have hα : α ≠ 0 := by
    rintro rfl
    apply coe_ne_zero hS ha
    apply (injective_iff_map_eq_zero _).1 (ctr_injective hray hs hsτ)
    rw [ctrHom_apply, ← h]
    have : ((0 : ℂ⸨X⸩).sumAt : Germ (𝓝 (s : ℂ)) ℂ) = 0 := by
      apply Germ.coe_eq.2; exact Eventually.of_forall fun z => by simp [LaurentSeries.sumAt]
    rw [this, mul_zero]
  -- a punctured disc without zeros
  obtain ⟨r₁, hr₁, hne⟩ : ∃ r₁ > 0, ∀ z ∈ punctured r₁, α.sumAt z ≠ 0 := by
    have := (hrep.atZero hr).eventually_ne hα
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.1 this
    exact ⟨ε, hε, fun z hz => hball ⟨by simpa using hz.2, hz.1⟩⟩
  set r' := min r r₁
  have hr' : 0 < r' := lt_min hr hr₁
  have hrep' := hrep.mono (min_le_left r r₁)
  have hne' : ∀ z ∈ punctured r', α.sumAt z ≠ 0 := fun z hz =>
    hne z ⟨hz.1, lt_of_lt_of_le hz.2 (min_le_right _ _)⟩
  have hinv := (hrep'.inv hne').canonical
  set s' := min s (r' / 2)
  have hs' : 0 < s' := lt_min hs (by linarith)
  have hs'τ : s' ≤ τ := le_trans (min_le_left _ _) hsτ
  have hs'r : s' < r' := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have h' := lrel_down hray hrep hs hsτ hsr h hs' (min_le_left _ _)
  refine ⟨b, a, ha, by rw [inv_div], r', hr', hinv, s', hs', hs'τ, hs'r, ?_⟩
  have hprod : (α.sumAt : Germ (𝓝 (s' : ℂ)) ℂ) * (α⁻¹.sumAt : Germ (𝓝 (s' : ℂ)) ℂ) = 1 := by
    rw [← Germ.coe_mul]
    apply Germ.coe_eq.2
    filter_upwards [isOpen_punctured.mem_nhds (mem_punctured hs' hs'r)] with z hz
    have e := ((hrep'.inv hne') hz.1 hz.2).sumAt
    simp only [Pi.mul_apply, Pi.one_apply, Pi.inv_apply] at e ⊢
    rw [e, mul_inv_cancel₀ (hne' z hz)]
  rw [← h', mul_assoc, hprod, mul_one]

/-! ### Laurent series with algebraic coefficients -/

/-- All coefficients algebraic. -/
def AlgL (α : ℂ⸨X⸩) : Prop := ∀ n, α.coeff n ∈ 𝔸

/-- Laurent series over `𝔸` inside `ℂ((t))`. -/
def mapA : LaurentSeries 𝔸 →+* ℂ⸨X⸩ where
  toFun x := x.map (algebraMap 𝔸 ℂ)
  map_one' := by ext n; simp [HahnSeries.coeff_one]
  map_mul' x y := HahnSeries.map_mul (algebraMap 𝔸 ℂ).toNonUnitalRingHom
  map_zero' := by ext n; simp
  map_add' x y := by ext n; simp

theorem mapA_coeff (x : LaurentSeries 𝔸) (n : ℤ) : (mapA x).coeff n = (x.coeff n : ℂ) := rfl

theorem algL_mapA (x : LaurentSeries 𝔸) : AlgL (mapA x) := fun n => by
  rw [mapA_coeff]; exact (x.coeff n).2

theorem exists_mapA {α : ℂ⸨X⸩} (h : AlgL α) : ∃ x : LaurentSeries 𝔸, mapA x = α := by
  refine ⟨⟨fun n => ⟨α.coeff n, h n⟩, α.isPWO_support.mono fun n hn => ?_⟩, ?_⟩
  · simp only [Function.mem_support, ne_eq] at hn ⊢
    exact fun h0 => hn (Subtype.ext h0)
  · ext n; rfl

theorem AlgL.inv {α : ℂ⸨X⸩} (h : AlgL α) : AlgL α⁻¹ := by
  obtain ⟨x, rfl⟩ := exists_mapA h
  rw [← map_inv₀]
  exact algL_mapA _

theorem AlgL.add {α β : ℂ⸨X⸩} (h : AlgL α) (h' : AlgL β) : AlgL (α + β) := by
  obtain ⟨x, rfl⟩ := exists_mapA h
  obtain ⟨y, rfl⟩ := exists_mapA h'
  rw [← map_add]; exact algL_mapA _

theorem AlgL.mul {α β : ℂ⸨X⸩} (h : AlgL α) (h' : AlgL β) : AlgL (α * β) := by
  obtain ⟨x, rfl⟩ := exists_mapA h
  obtain ⟨y, rfl⟩ := exists_mapA h'
  rw [← map_mul]; exact algL_mapA _

theorem AlgL.neg {α : ℂ⸨X⸩} (h : AlgL α) : AlgL (-α) := by
  obtain ⟨x, rfl⟩ := exists_mapA h
  rw [← map_neg]; exact algL_mapA _

theorem algL_zero : AlgL 0 := fun n => by simp

theorem algL_single (m : ℤ) {c : ℂ} (hc : c ∈ 𝔸) : AlgL (HahnSeries.single m c) := fun n => by
  rw [HahnSeries.coeff_single]; split_ifs
  · exact hc
  · exact Subalgebra.zero_mem _

theorem algL_sum {ι : Type*} (T : Finset ι) (f : ι → ℂ⸨X⸩) (h : ∀ i ∈ T, AlgL (f i)) :
    AlgL (∑ i ∈ T, f i) := by
  induction T using Finset.cons_induction with
  | empty => simpa using algL_zero
  | cons a T ha ih =>
    rw [Finset.sum_cons]
    exact (h a (Finset.mem_cons_self _ _)).add (ih fun i hi => h i (Finset.mem_cons_of_mem hi))

theorem algL_polyL {P : Polynomial ℂ} (hP : ∀ m, P.coeff m ∈ 𝔸) : AlgL (polyL P) := by
  rw [P.as_sum_support, map_sum]
  exact algL_sum _ _ fun m _ => by rw [polyL_monomial]; exact algL_single _ (hP m)

theorem algL_one : AlgL 1 := by
  have := algL_single 0 (c := 1) (Subalgebra.one_mem _)
  simpa using this

include hτ in
/-- **`A₀`**: elements of `FN` with an algebraic expansion at `0`. -/
def A0N : Subfield FNτ where
  carrier := {x | ∃ α, LRel hS hray x α ∧ AlgL α}
  zero_mem' := ⟨0, LRel.zero hS hray hτ, algL_zero⟩
  one_mem' := ⟨1, LRel.one hS hray hτ, algL_one⟩
  add_mem' := by
    rintro x y ⟨α, h, ha⟩ ⟨β, h', hb⟩; exact ⟨_, h.add hS hray h', ha.add hb⟩
  mul_mem' := by
    rintro x y ⟨α, h, ha⟩ ⟨β, h', hb⟩; exact ⟨_, h.mul hS hray h', ha.mul hb⟩
  neg_mem' := by
    rintro x ⟨α, h, ha⟩; exact ⟨_, h.neg hS hray, ha.neg⟩
  inv_mem' := by
    rintro x ⟨α, h, ha⟩
    by_cases hx : x = 0
    · subst hx; exact ⟨0, by simpa using LRel.zero hS hray hτ, algL_zero⟩
    · exact ⟨_, h.inv hS hray hx, ha.inv⟩

end SemialgMoments.ThmE.Analytic
