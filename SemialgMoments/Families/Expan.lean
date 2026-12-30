module

public import SemialgMoments.Families.Growth2
public import Mathlib.RingTheory.HahnSeries.Summable
public import Mathlib.Algebra.Order.Monoid.Prod
public import Mathlib.Algebra.Order.Field.Rat

/-!
# Expansions (eqB) as Hahn series

The monomial `r^β (log r)^j` is the Hahn monomial with exponent `toLex (β, -j)` in the field
`HahnSeries (ℚ ×ₗ ℤ) ℂ`.

* `puis e`: the ring hom `ℂ⟦X⟧ → HahnSeries (ℚ ×ₗ ℤ) ℂ`, `X ↦ r^{1/e}`.
* `hahnOf e k₀ J g = ∑_{j ≤ J} r^{k₀/e} (log r)^j (taylor g_j)(r^{1/e})`.
* `hahnOf_coeff`: its coefficients are the `expCoeff`; so `hahnOf_unique`: two expansions of one
  germ give the same Hahn series.
-/

@[expose] public section
noncomputable section

namespace SemialgMoments.ArithVar

open Complex Filter Topology Set Finset Problem26

/-- The value group of expansions. -/
abbrev Ex := ℚ ×ₗ ℤ

/-- The Hahn series field of expansions. -/
abbrev HS := HahnSeries Ex ℂ

/-- `k ↦ toLex (k/e, 0)`. -/
def phiE (e : ℕ) : ℤ →+ Ex where
  toFun k := toLex ((k : ℚ) / e, 0)
  map_zero' := by simp
  map_add' a b := by
    simp only [Int.cast_add, add_div]
    rfl

theorem phiE_apply (e : ℕ) (k : ℤ) : phiE e k = toLex ((k : ℚ) / e, 0) := rfl

theorem phiE_le {e : ℕ} (he : 0 < e) (a b : ℤ) : phiE e a ≤ phiE e b ↔ a ≤ b := by
  rw [phiE_apply, phiE_apply, Prod.Lex.toLex_le_toLex]
  have he' : (0 : ℚ) < e := by exact_mod_cast he
  constructor
  · rintro (h | ⟨h, -⟩)
    · have := (div_lt_div_iff_of_pos_right he').1 h
      exact_mod_cast this.le
    · have := (div_left_inj' he'.ne').1 h
      exact_mod_cast this.le
  · intro h
    rcases h.lt_or_eq with h | h
    · left; exact (div_lt_div_iff_of_pos_right he').2 (by exact_mod_cast h)
    · right; exact ⟨by rw [h], le_rfl⟩

theorem phiE_injective {e : ℕ} (he : 0 < e) : Function.Injective (phiE e) := fun a b h =>
  le_antisymm ((phiE_le he a b).1 h.le) ((phiE_le he b a).1 h.ge)

/-- `ℂ⟦X⟧ → HS`, `X ↦ r^{1/e}`. -/
def puis {e : ℕ} (he : 0 < e) : PowerSeries ℂ →+* HS :=
  (HahnSeries.embDomainRingHom (phiE e) (phiE_injective he) (phiE_le he)).comp
    (HahnSeries.ofPowerSeries ℤ ℂ)

theorem puis_coeff_nat {e : ℕ} (he : 0 < e) (T : PowerSeries ℂ) (n : ℕ) :
    (puis he T).coeff (phiE e n) = PowerSeries.coeff n T := by
  simp only [puis, RingHom.coe_comp, Function.comp_apply, HahnSeries.embDomainRingHom_apply]
  rw [HahnSeries.embDomain_mk_coeff, HahnSeries.ofPowerSeries_apply_coeff]

theorem puis_coeff_neg {e : ℕ} (he : 0 < e) (T : PowerSeries ℂ) {k : ℤ} (hk : k < 0) :
    (puis he T).coeff (phiE e k) = 0 := by
  simp only [puis, RingHom.coe_comp, Function.comp_apply, HahnSeries.embDomainRingHom_apply]
  rw [HahnSeries.embDomain_mk_coeff, HahnSeries.ofPowerSeries_apply]
  apply HahnSeries.embDomain_of_notMem_range
  rintro ⟨n, hn⟩
  have : ((n : ℕ) : ℤ) = k := hn
  omega

theorem puis_coeff_notMem {e : ℕ} (he : 0 < e) (T : PowerSeries ℂ) {x : Ex}
    (hx : x ∉ Set.range (phiE e)) : (puis he T).coeff x = 0 := by
  simp only [puis, RingHom.coe_comp, Function.comp_apply, HahnSeries.embDomainRingHom_apply]
  exact HahnSeries.embDomain_of_notMem_range hx

/-- The Taylor series at `0`. -/
def taylor (f : ℂ → ℂ) : PowerSeries ℂ := PowerSeries.mk fun n => opsT n f

/-- The Hahn series of an expansion (eqB). -/
def hahnOf (e : ℕ) (he : 0 < e) (k₀ : ℤ) (J : ℕ) (g : ℕ → ℂ → ℂ) : HS :=
  ∑ j ∈ range (J + 1), HahnSeries.single (toLex ((k₀ : ℚ) / e, -(j : ℤ))) (1 : ℂ) *
    puis he (taylor (g j))

theorem convCoeff_padG_of_gt {J : ℕ} (g : ℕ → ℂ → ℂ) (k₀ k : ℤ) {j : ℕ} (hj : J < j) :
    convCoeff (padG J g) k₀ k j = 0 := by
  have : padG J g j = fun _ => 0 := by funext w; simp [padG, show ¬ j ≤ J by omega]
  rw [convCoeff_eq_opsT, this]
  split_ifs
  · simp [opsT]
  · rfl

/-- The coefficients of `hahnOf` are the `expCoeff`. -/
theorem hahnOf_coeff {e : ℕ} (he : 0 < e) (k₀ : ℤ) (J : ℕ) (g : ℕ → ℂ → ℂ) (β : ℚ) (j : ℕ) :
    (hahnOf e he k₀ J g).coeff (toLex (β, -(j : ℤ))) = expCoeff e k₀ J g β j := by
  have he' : (e : ℚ) ≠ 0 := by exact_mod_cast he.ne'
  rw [hahnOf, HahnSeries.coeff_sum]
  simp only [HahnSeries.coeff_single_mul, one_mul]
  have hsub : ∀ j' : ℕ, toLex (β, -(j : ℤ)) - toLex ((k₀ : ℚ) / e, -(j' : ℤ)) =
      toLex (β - k₀ / e, (j' : ℤ) - j) := by
    intro j'
    show toLex ((β, -(j : ℤ)) - ((k₀ : ℚ) / e, -(j' : ℤ))) = _
    congr 1
    ext <;> simp; ring
  simp only [hsub]
  have hoff : ∀ j' : ℕ, j' ≠ j → (puis he (taylor (g j'))).coeff
      (toLex (β - k₀ / e, (j' : ℤ) - j)) = 0 := by
    intro j' hj'
    apply puis_coeff_notMem
    rintro ⟨k, hk⟩
    rw [phiE_apply] at hk
    have := congrArg (fun x => (ofLex x).2) hk
    simp at this
    omega
  by_cases hjJ : j ≤ J
  · rw [Finset.sum_eq_single j (fun j' _ hj' => hoff j' hj')
      (fun h => absurd (Finset.mem_range.2 (by omega)) h)]
    simp only [sub_self]
    by_cases hb : ∃ n : ℤ, β * e = n
    · obtain ⟨n, hn⟩ := hb
      rw [expCoeff_of he _ _ _ hn, convCoeff_eq_opsT]
      have hx : toLex (β - k₀ / e, (0 : ℤ)) = phiE e (n - k₀) := by
        have hq : β - k₀ / e = ((n - k₀ : ℤ) : ℚ) / e := by
          rw [eq_div_iff he']; push_cast; rw [sub_mul, hn, div_mul_cancel₀ _ he']
        rw [phiE_apply, hq]
      rw [hx]
      split_ifs with hk
      · have : n - k₀ = (((n - k₀).toNat : ℕ) : ℤ) := (Int.toNat_of_nonneg (by omega)).symm
        have hp : padG J g j = g j := by funext w; simp [padG, hjJ]
        rw [this, puis_coeff_nat, taylor, PowerSeries.coeff_mk, Int.toNat_natCast, hp]
      · exact puis_coeff_neg he _ (by omega)
    · rw [expCoeff_of_not _ _ _ hb]
      apply puis_coeff_notMem
      rintro ⟨k, hk⟩
      rw [phiE_apply] at hk
      have := congrArg (fun x => (ofLex x).1) hk
      simp only [ofLex_toLex] at this
      apply hb
      refine ⟨k + k₀, ?_⟩
      push_cast
      have h2 : (k : ℚ) = β * e - k₀ := by
        rw [div_eq_iff he'] at this; rw [this, sub_mul, div_mul_cancel₀ _ he']
      linarith
  · rw [Finset.sum_eq_zero (fun j' hj' => hoff j' (by rw [Finset.mem_range] at hj'; omega))]
    by_cases hb : ∃ n : ℤ, β * e = n
    · obtain ⟨n, hn⟩ := hb
      rw [expCoeff_of he _ _ _ hn, convCoeff_padG_of_gt _ _ _ (by omega)]
    · rw [expCoeff_of_not _ _ _ hb]

/-- The coefficients at positive powers of `log⁻¹` vanish. -/
theorem hahnOf_coeff_pos {e : ℕ} (he : 0 < e) (k₀ : ℤ) (J : ℕ) (g : ℕ → ℂ → ℂ) (β : ℚ) {i : ℤ}
    (hi : 0 < i) : (hahnOf e he k₀ J g).coeff (toLex (β, i)) = 0 := by
  rw [hahnOf, HahnSeries.coeff_sum]
  refine Finset.sum_eq_zero fun j' _ => ?_
  rw [HahnSeries.coeff_single_mul, one_mul]
  apply puis_coeff_notMem
  rintro ⟨k, hk⟩
  rw [phiE_apply] at hk
  have := congrArg (fun x => (ofLex x).2) hk
  simp at this
  omega

/-- **Expansions of one germ give one Hahn series.** -/
theorem hahnOf_unique {P : ℝ → ℂ} {e e' : ℕ} {k₀ k₀' : ℤ} {J J' : ℕ} {g g' : ℕ → ℂ → ℂ}
    (h1 : ConvExp P e k₀ J g) (h2 : ConvExp P e' k₀' J' g') :
    hahnOf e h1.pos k₀ J g = hahnOf e' h2.pos k₀' J' g' := by
  ext x
  obtain ⟨β, i⟩ := x
  rcases le_or_gt i 0 with hi | hi
  · have : i = -((-i).toNat : ℤ) := by omega
    rw [this]
    show (hahnOf e h1.pos k₀ J g).coeff (toLex (β, -((-i).toNat : ℤ))) =
      (hahnOf e' h2.pos k₀' J' g').coeff (toLex (β, -((-i).toNat : ℤ)))
    rw [hahnOf_coeff, hahnOf_coeff, expCoeff_unique h1 h2]
  · show (hahnOf e h1.pos k₀ J g).coeff (toLex (β, i)) =
      (hahnOf e' h2.pos k₀' J' g').coeff (toLex (β, i))
    rw [hahnOf_coeff_pos _ _ _ _ _ hi, hahnOf_coeff_pos _ _ _ _ _ hi]

end SemialgMoments.ArithVar
