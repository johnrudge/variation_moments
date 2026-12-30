module

public import SemialgMoments.ThmE.Analytic.Ray
public import SemialgMoments.ThmE.ConstantsProof

/-!
# Laurent expansions at `0` of elements of the Nilsson field

`LRel x α`: `x = a/b ∈ FN` and, after continuing `a` and `b` along the ray to a small `s > 0`,
`b · α = a` near `s`, where `α` is a convergent Laurent series. The series with such an `x` form a
subring `SL` of `ℂ((t))` (`SL`), `x` is determined by `α` (`LRel.unique`), and `χ : SL → FN` is an
injective ring homomorphism (`χ`, `χ_injective`) sending polynomials to polynomials.
-/

@[expose] public section
noncomputable section

open Filter Topology Set Metric Complex unitInterval LaurentSeries
open scoped Classical

namespace SemialgMoments.ThmE.Analytic

open SemialgMoments.Monodromy

variable {S : Set ℂ} (hS : S.Finite) {τ : ℝ} (hray : ∀ s : ℝ, 0 < s → s ≤ τ → (s : ℂ) ∉ S)

local notation "FNτ" => FN (t₀ := (τ : ℂ)) hS
local notation "NRτ" => NR (τ : ℂ) hS

/-- `α` is the Laurent expansion at `0` of `x`, reached along the ray. -/
def LRel (x : FNτ) (α : ℂ⸨X⸩) : Prop :=
  ∃ (a b : NRτ), b ≠ 0 ∧ x = algebraMap NRτ FNτ a / algebraMap NRτ FNτ b ∧
    ∃ r > 0, Represents α r α.sumAt ∧ ∃ (s : ℝ) (hs : 0 < s) (hsτ : s ≤ τ), s < r ∧
      ctr hray hs hsτ (b : O S (τ : ℂ)) * (α.sumAt : Germ (𝓝 (s : ℂ)) ℂ) =
        ctr hray hs hsτ (a : O S (τ : ℂ))

theorem represents_analyticAt {α : ℂ⸨X⸩} {r : ℝ} (hα : Represents α r α.sumAt) {x : ℝ}
    (hx : 0 < x) (hxr : x < r) : AnalyticAt ℂ α.sumAt (x : ℂ) :=
  hα.analyticOnNhd _ ⟨by exact_mod_cast hx.ne', by simpa [abs_of_pos hx] using hxr⟩

/-- Relations move down the ray. -/
theorem lrel_down {a b : O S (τ : ℂ)} {α : ℂ⸨X⸩} {r : ℝ} (hα : Represents α r α.sumAt)
    {s : ℝ} (hs : 0 < s) (hsτ : s ≤ τ) (hsr : s < r)
    (h : ctr hray hs hsτ b * (α.sumAt : Germ (𝓝 (s : ℂ)) ℂ) = ctr hray hs hsτ a)
    {s₁ : ℝ} (hs₁ : 0 < s₁) (h1s : s₁ ≤ s) :
    ctr hray hs₁ (le_trans h1s hsτ) b * (α.sumAt : Germ (𝓝 (s₁ : ℂ)) ℂ) =
      ctr hray hs₁ (le_trans h1s hsτ) a :=
  ctr_move hray hs hsτ hs₁ h1s (fun x hx1 hx2 =>
    represents_analyticAt hα (lt_of_lt_of_le hs₁ hx1) (lt_of_le_of_lt hx2 hsr)) h

theorem algebraMap_ne_zero {b : NRτ} (hb : b ≠ 0) : algebraMap NRτ FNτ b ≠ 0 := by
  rw [ne_eq, IsFractionRing.to_map_eq_zero_iff]; exact hb

theorem coe_ne_zero {b : NRτ} (hb : b ≠ 0) : (b : O S (τ : ℂ)) ≠ 0 :=
  fun h => hb (Subtype.ext h)

/-- **Uniqueness**: the expansion determines the element. -/
theorem LRel.unique {x y : FNτ} {α : ℂ⸨X⸩} (hx : LRel hS hray x α) (hy : LRel hS hray y α) :
    x = y := by
  obtain ⟨a, b, hb, rfl, r, hr, hα, s, hs, hsτ, hsr, h⟩ := hx
  obtain ⟨a', b', hb', rfl, r', hr', hα', s', hs', hsτ', hsr', h'⟩ := hy
  set s₁ := min s s'
  have hs₁ : 0 < s₁ := lt_min hs hs'
  have h1 := lrel_down hray hα hs hsτ hsr h hs₁ (min_le_left _ _)
  have h2 := lrel_down hray hα' hs' hsτ' hsr' h' hs₁ (min_le_right _ _)
  have hτ1 : s₁ ≤ τ := le_trans (min_le_left _ _) hsτ
  have key : ctrHom hray hs₁ hτ1 ((a : O S (τ : ℂ)) * b' - a' * b) = 0 := by
    simp only [map_sub, map_mul, ctrHom_apply]
    rw [← h1, ← h2]; ring
  have hO := (injective_iff_map_eq_zero _).1 (ctr_injective hray hs₁ hτ1) _ key
  have hN : a * b' = a' * b := Subtype.ext (sub_eq_zero.1 hO)
  rw [div_eq_div_iff (algebraMap_ne_zero hS hb) (algebraMap_ne_zero hS hb'), ← map_mul, ← map_mul,
    hN]

theorem sumAt_add_eventually {α β : ℂ⸨X⸩} {r : ℝ} (hα : Represents α r α.sumAt)
    (hβ : Represents β r β.sumAt) {s : ℝ} (hs : 0 < s) (hsr : s < r) :
    ((α + β).sumAt : Germ (𝓝 (s : ℂ)) ℂ) = (α.sumAt : Germ (𝓝 (s : ℂ)) ℂ) + β.sumAt := by
  rw [← Germ.coe_add]
  apply Germ.coe_eq.2
  have hmem : (s : ℂ) ∈ punctured r := ⟨by exact_mod_cast hs.ne', by simpa [abs_of_pos hs] using hsr⟩
  filter_upwards [isOpen_punctured.mem_nhds hmem] with z hz
  exact ((hα hz.1 hz.2).add (hβ hz.1 hz.2)).sumAt

theorem sumAt_mul_eventually {α β : ℂ⸨X⸩} {r : ℝ} (hα : Represents α r α.sumAt)
    (hβ : Represents β r β.sumAt) {s : ℝ} (hs : 0 < s) (hsr : s < r) :
    ((α * β).sumAt : Germ (𝓝 (s : ℂ)) ℂ) = (α.sumAt : Germ (𝓝 (s : ℂ)) ℂ) * β.sumAt := by
  rw [← Germ.coe_mul]
  apply Germ.coe_eq.2
  have hmem : (s : ℂ) ∈ punctured r := ⟨by exact_mod_cast hs.ne', by simpa [abs_of_pos hs] using hsr⟩
  filter_upwards [isOpen_punctured.mem_nhds hmem] with z hz
  exact ((hα hz.1 hz.2).mul (hβ hz.1 hz.2) hz.1).sumAt

theorem sumAt_neg_eventually {α : ℂ⸨X⸩} {r : ℝ} (hα : Represents α r α.sumAt)
    {s : ℝ} (hs : 0 < s) (hsr : s < r) :
    ((-α).sumAt : Germ (𝓝 (s : ℂ)) ℂ) = -(α.sumAt : Germ (𝓝 (s : ℂ)) ℂ) := by
  rw [← Germ.coe_neg]
  apply Germ.coe_eq.2
  have hmem : (s : ℂ) ∈ punctured r := ⟨by exact_mod_cast hs.ne', by simpa [abs_of_pos hs] using hsr⟩
  filter_upwards [isOpen_punctured.mem_nhds hmem] with z hz
  exact (hα hz.1 hz.2).neg.sumAt

theorem LRel.add {x y : FNτ} {α β : ℂ⸨X⸩} (hx : LRel hS hray x α) (hy : LRel hS hray y β) :
    LRel hS hray (x + y) (α + β) := by
  obtain ⟨a, b, hb, rfl, r, hr, hα, s, hs, hsτ, hsr, h⟩ := hx
  obtain ⟨a', b', hb', rfl, r', hr', hβ, s', hs', hsτ', hsr', h'⟩ := hy
  set s₁ := min s s'
  have hs₁ : 0 < s₁ := lt_min hs hs'
  have hτ1 : s₁ ≤ τ := le_trans (min_le_left _ _) hsτ
  have h1 := lrel_down hray hα hs hsτ hsr h hs₁ (min_le_left _ _)
  have h2 := lrel_down hray hβ hs' hsτ' hsr' h' hs₁ (min_le_right _ _)
  set r'' := min r r'
  have hα'' := hα.mono (min_le_left r r')
  have hβ'' := hβ.mono (min_le_right r r')
  have hs₁r : s₁ < r'' := lt_min (lt_of_le_of_lt (min_le_left _ _) hsr)
    (lt_of_le_of_lt (min_le_right _ _) hsr')
  refine ⟨a * b' + a' * b, b * b', mul_ne_zero hb hb', ?_, r'', lt_min hr hr',
    (hα''.add hβ'').canonical, s₁, hs₁, hτ1, hs₁r, ?_⟩
  · rw [div_add_div _ _ (algebraMap_ne_zero hS hb) (algebraMap_ne_zero hS hb')]
    simp only [map_add, map_mul]; ring
  · rw [sumAt_add_eventually hα'' hβ'' hs₁ hs₁r]
    have e := fun φ => (ctrHom_apply hray hs₁ hτ1 φ).symm
    simp only [Subring.coe_add, Subring.coe_mul] at *
    rw [e, e, map_mul, map_add, map_mul, map_mul]
    simp only [ctrHom_apply]
    linear_combination (ctr hray hs₁ hτ1 (b' : O S (τ : ℂ))) * h1 +
      (ctr hray hs₁ hτ1 (b : O S (τ : ℂ))) * h2

theorem LRel.mul {x y : FNτ} {α β : ℂ⸨X⸩} (hx : LRel hS hray x α) (hy : LRel hS hray y β) :
    LRel hS hray (x * y) (α * β) := by
  obtain ⟨a, b, hb, rfl, r, hr, hα, s, hs, hsτ, hsr, h⟩ := hx
  obtain ⟨a', b', hb', rfl, r', hr', hβ, s', hs', hsτ', hsr', h'⟩ := hy
  set s₁ := min s s'
  have hs₁ : 0 < s₁ := lt_min hs hs'
  have hτ1 : s₁ ≤ τ := le_trans (min_le_left _ _) hsτ
  have h1 := lrel_down hray hα hs hsτ hsr h hs₁ (min_le_left _ _)
  have h2 := lrel_down hray hβ hs' hsτ' hsr' h' hs₁ (min_le_right _ _)
  set r'' := min r r'
  have hα'' := hα.mono (min_le_left r r')
  have hβ'' := hβ.mono (min_le_right r r')
  have hs₁r : s₁ < r'' := lt_min (lt_of_le_of_lt (min_le_left _ _) hsr)
    (lt_of_le_of_lt (min_le_right _ _) hsr')
  refine ⟨a * a', b * b', mul_ne_zero hb hb', ?_, r'', lt_min hr hr',
    (hα''.mul hβ'').canonical, s₁, hs₁, hτ1, hs₁r, ?_⟩
  · rw [div_mul_div_comm, ← map_mul, ← map_mul]
  · rw [sumAt_mul_eventually hα'' hβ'' hs₁ hs₁r]
    have e := fun φ => (ctrHom_apply hray hs₁ hτ1 φ).symm
    simp only [Subring.coe_mul] at *
    rw [e, e, map_mul, map_mul]
    simp only [ctrHom_apply]
    linear_combination (ctr hray hs₁ hτ1 (b' : O S (τ : ℂ)) * (β.sumAt : Germ (𝓝 (s₁ : ℂ)) ℂ)) * h1 +
      (ctr hray hs₁ hτ1 (a : O S (τ : ℂ))) * h2

theorem LRel.neg {x : FNτ} {α : ℂ⸨X⸩} (hx : LRel hS hray x α) : LRel hS hray (-x) (-α) := by
  obtain ⟨a, b, hb, rfl, r, hr, hα, s, hs, hsτ, hsr, h⟩ := hx
  refine ⟨-a, b, hb, by rw [map_neg, neg_div], r, hr, hα.neg.canonical, s, hs, hsτ, hsr, ?_⟩
  rw [sumAt_neg_eventually hα hs hsr]
  have e := fun φ => (ctrHom_apply hray hs hsτ φ).symm
  simp only [NegMemClass.coe_neg]
  rw [e (-(a : O S (τ : ℂ))), map_neg, ctrHom_apply, ← h]; ring

variable (hτ : 0 < τ)

theorem represents_polyL (P : Polynomial ℂ) (r : ℝ) :
    Represents (polyL P) r (fun z => P.eval z) := fun z _ _ => HasSumAt.polynomial P z

include hτ in
theorem LRel.poly (P : Polynomial ℂ) :
    LRel hS hray (algebraMap NRτ FNτ (polyN hS P)) (polyL P) := by
  set s := min τ (1 / 2)
  have hs : 0 < s := lt_min hτ (by norm_num)
  have hsτ : s ≤ τ := min_le_left _ _
  have hs1 : s < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hrep := (represents_polyL P 1).canonical
  refine ⟨polyN hS P, 1, one_ne_zero, by rw [map_one, div_one], 1, one_pos, hrep, s, hs, hsτ,
    hs1, ?_⟩
  have hsum : ((polyL P).sumAt : Germ (𝓝 (s : ℂ)) ℂ) = ((fun z => P.eval z : ℂ → ℂ) : Germ _ ℂ) := by
    apply Germ.coe_eq.2
    have hmem : (s : ℂ) ∈ punctured 1 :=
      ⟨by exact_mod_cast hs.ne', by simpa [abs_of_pos hs] using hs1⟩
    filter_upwards [isOpen_punctured.mem_nhds hmem] with z hz
    exact (HasSumAt.polynomial P z).sumAt
  rw [hsum]
  simp only [OneMemClass.coe_one]
  rw [← ctrHom_apply hray hs hsτ 1, map_one, one_mul]
  exact (ctr_polyO hray hs hsτ P).symm

theorem polyN_zero : polyN (t₀ := (τ : ℂ)) hS 0 = 0 :=
  Subtype.ext (Subtype.ext (Germ.coe_eq.2 (Eventually.of_forall fun z => by simp)))

theorem polyN_one : polyN (t₀ := (τ : ℂ)) hS 1 = 1 :=
  Subtype.ext (Subtype.ext (Germ.coe_eq.2 (Eventually.of_forall fun z => by simp)))

include hτ in
theorem LRel.zero : LRel hS hray 0 0 := by
  have h := LRel.poly hS hray hτ 0
  rwa [map_zero, polyN_zero, map_zero] at h

include hτ in
theorem LRel.one : LRel hS hray 1 1 := by
  have h := LRel.poly hS hray hτ 1
  rwa [map_one, polyN_one, map_one] at h

include hτ in
/-- The Laurent series which are expansions of elements of `FN`. -/
def SL : Subring ℂ⸨X⸩ where
  carrier := {α | ∃ x, LRel hS hray x α}
  zero_mem' := ⟨0, LRel.zero hS hray hτ⟩
  one_mem' := ⟨1, LRel.one hS hray hτ⟩
  add_mem' := by
    rintro α β ⟨x, hx⟩ ⟨y, hy⟩; exact ⟨_, hx.add hS hray hy⟩
  mul_mem' := by
    rintro α β ⟨x, hx⟩ ⟨y, hy⟩; exact ⟨_, hx.mul hS hray hy⟩
  neg_mem' := by
    rintro α ⟨x, hx⟩; exact ⟨_, hx.neg hS hray⟩

/-- The element of `FN` with a given expansion. -/
def χfun (α : SL hS hray hτ) : FNτ := Classical.choose α.2

theorem χfun_spec (α : SL hS hray hτ) : LRel hS hray (χfun hS hray hτ α) α :=
  Classical.choose_spec α.2

/-- **`χ`**, the inverse of "expansion at `0` along the ray". -/
def χ : SL hS hray hτ →+* FNτ where
  toFun := χfun hS hray hτ
  map_one' := (χfun_spec hS hray hτ 1).unique hS hray (LRel.one hS hray hτ)
  map_mul' α β := ((χfun_spec hS hray hτ (α * β)).unique hS hray
    ((χfun_spec hS hray hτ α).mul hS hray (χfun_spec hS hray hτ β)))
  map_zero' := (χfun_spec hS hray hτ 0).unique hS hray (LRel.zero hS hray hτ)
  map_add' α β := ((χfun_spec hS hray hτ (α + β)).unique hS hray
    ((χfun_spec hS hray hτ α).add hS hray (χfun_spec hS hray hτ β)))

theorem χ_spec (α : SL hS hray hτ) : LRel hS hray (χ hS hray hτ α) α := χfun_spec hS hray hτ α

theorem χ_eq {α : SL hS hray hτ} {x : FNτ} (h : LRel hS hray x α) : χ hS hray hτ α = x :=
  (χ_spec hS hray hτ α).unique hS hray h

theorem polyL_mem (P : Polynomial ℂ) : polyL P ∈ SL hS hray hτ := ⟨_, LRel.poly hS hray hτ P⟩

theorem χ_polyL (P : Polynomial ℂ) :
    χ hS hray hτ ⟨polyL P, polyL_mem hS hray hτ P⟩ = algebraMap NRτ FNτ (polyN hS P) :=
  χ_eq hS hray hτ (LRel.poly hS hray hτ P)

end SemialgMoments.ThmE.Analytic
