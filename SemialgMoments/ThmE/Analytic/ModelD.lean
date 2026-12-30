module

public import SemialgMoments.ThmE.Analytic.A0

/-!
# The concrete algebraic-case data

`algCaseDataN` builds the data `AlgCaseData₁` of Lemma constants on the Nilsson field `FN`:
`K = ℂ(t)` (`KN`), `K₀ = ℚ̄(t)` (`K0N`), `A₀` (`A0N`), the expansion map `χ`, the facts that `K` is
fixed by the monodromy and is the whole fixed field (Lemma invariants(1)). The only inputs left are
the period rings `Pz ⊆ Pp`, `Vπ`, `VB` and their axioms (`PeriodRings`), which come from
Lemma invpi and Theorem B.
-/

@[expose] public section
noncomputable section

open Filter Topology Set Complex LaurentSeries Polynomial
open scoped Classical

namespace SemialgMoments.ThmE.Analytic

open SemialgMoments.Monodromy

variable {S : Set ℂ} (hS : S.Finite) {τ : ℝ} (hray : ∀ s : ℝ, 0 < s → s ≤ τ → (s : ℂ) ∉ S)
  (hτ : 0 < τ)

local notation "FNτ" => FN (t₀ := (τ : ℂ)) hS
local notation "NRτ" => NR (τ : ℂ) hS

/-- The image of a polynomial in `FN`. -/
def polyF (P : ℂ[X]) : FNτ := algebraMap NRτ FNτ (polyN hS P)

theorem polyF_ne_zero {P : ℂ[X]} (hP : P ≠ 0) : polyF hS (τ := τ) P ≠ 0 := by
  unfold polyF
  rw [ne_eq, IsFractionRing.to_map_eq_zero_iff]
  intro h
  exact polyO_ne_zero hP (congrArg Subtype.val h)


/-- `P ↦ polyF P` is a ring homomorphism. -/
def polyFHom : ℂ[X] →+* FNτ := (algebraMap NRτ FNτ).comp
    ⟨⟨⟨polyN hS, Subtype.ext (Subtype.ext (Germ.coe_eq.2 (Eventually.of_forall fun z => by simp)))⟩,
      fun P Q => Subtype.ext (Subtype.ext (Germ.coe_eq.2 (Eventually.of_forall fun z => by
        simp)))⟩,
      Subtype.ext (Subtype.ext (Germ.coe_eq.2 (Eventually.of_forall fun z => by simp))),
      fun P Q => Subtype.ext (Subtype.ext (Germ.coe_eq.2 (Eventually.of_forall fun z => by
        simp)))⟩

theorem polyFHom_apply (P : ℂ[X]) : polyFHom hS (τ := τ) P = polyF hS P := rfl

/-- `K₀ = ℚ̄(t)`. -/
def K0N : Subfield FNτ :=
  Subfield.closure (range fun P : {P : ℂ[X] // ∀ m, IsAlgebraic ℚ (P.coeff m)} => polyF hS P.1)

theorem K0N_le_KN : K0N hS (τ := τ) ≤ KN (t₀ := (τ : ℂ)) hS :=
  Subfield.closure_mono (by rintro _ ⟨P, rfl⟩; exact ⟨P.1, rfl⟩)

/-- Every element of `K` is a quotient of polynomials. -/
theorem KN_frac (x : FNτ) (hx : x ∈ KN (t₀ := (τ : ℂ)) hS) :
    ∃ p q : ℂ[X], polyF hS (τ := τ) q ≠ 0 ∧ x = polyF hS p / polyF hS q := by
  have h1 : polyF hS (τ := τ) 1 = 1 := by rw [← polyFHom_apply, map_one]
  induction hx using Subfield.closure_induction with
  | mem x hx =>
    obtain ⟨P, rfl⟩ := hx
    exact ⟨P, 1, by rw [h1]; exact one_ne_zero, by rw [h1, div_one]; rfl⟩
  | one => exact ⟨1, 1, by rw [h1]; exact one_ne_zero, by rw [h1, div_one]⟩
  | add x y _ _ hx hy =>
    obtain ⟨p, q, hq, rfl⟩ := hx
    obtain ⟨p', q', hq', rfl⟩ := hy
    refine ⟨p * q' + p' * q, q * q', ?_, ?_⟩
    · rw [← polyFHom_apply, map_mul]; exact mul_ne_zero hq hq'
    · simp only [← polyFHom_apply, map_add, map_mul] at *
      rw [div_add_div _ _ hq hq']; ring
  | neg x _ hx =>
    obtain ⟨p, q, hq, rfl⟩ := hx
    exact ⟨-p, q, hq, by simp only [← polyFHom_apply, map_neg] at *; rw [neg_div]⟩
  | inv x _ hx =>
    obtain ⟨p, q, hq, rfl⟩ := hx
    by_cases hp : polyF hS (τ := τ) p = 0
    · refine ⟨0, 1, by rw [h1]; exact one_ne_zero, ?_⟩
      rw [hp, zero_div, inv_zero, ← polyFHom_apply, map_zero, zero_div]
    · exact ⟨q, p, hp, by rw [inv_div]⟩
  | mul x y _ _ hx hy =>
    obtain ⟨p, q, hq, rfl⟩ := hx
    obtain ⟨p', q', hq', rfl⟩ := hy
    refine ⟨p * p', q * q', ?_, ?_⟩
    · rw [← polyFHom_apply, map_mul]; exact mul_ne_zero hq hq'
    · simp only [← polyFHom_apply, map_mul] at *
      rw [div_mul_div_comm]

include hτ in
theorem polyF_mem_A0N {P : ℂ[X]} (hP : ∀ m, IsAlgebraic ℚ (P.coeff m)) :
    polyF hS P ∈ A0N hS hray hτ :=
  ⟨polyL P, LRel.poly hS hray hτ P, algL_polyL fun m => mem_algebraicClosure_iff.2 (hP m)⟩

theorem K0N_le_A0N : K0N hS (τ := τ) ≤ A0N hS hray hτ :=
  Subfield.closure_le.2 (by rintro _ ⟨P, rfl⟩; exact polyF_mem_A0N hS hray hτ P.2)

/-- The period rings and their axioms (Lemma invpi, Theorem B). -/
structure PeriodRings (K0 A0 : Subfield FNτ) where
  Pz : Subring FNτ
  A0_le_Pz : ∀ x ∈ A0, x ∈ Pz
  alg_mem_Pz : ∀ x : FNτ, IsAlgebraic K0 x → x ∈ Pz
  Pp : Subring FNτ
  Pz_le_Pp : ∀ x ∈ Pz, x ∈ Pp
  Vpi : AddSubgroup FNτ
  Vpi_le_Pp : ∀ x ∈ Vpi, x ∈ Pp
  Vpi_mul : ∀ a ∈ Pp, ∀ v ∈ Vpi, a * v ∈ Vpi
  VB : AddSubgroup FNτ
  VB_mul : ∀ a ∈ Pz, ∀ v ∈ VB, a * v ∈ VB
  pi_B : ∀ x ∈ Vpi, x ∈ VB → x = 0
  pi_Pz : ∀ x ∈ Vpi, x ∈ Pz → x = 0

variable (ht₀ : (τ : ℂ) ∉ S)

/-- **The concrete data of the algebraic case.** -/
def algCaseDataN (P : PeriodRings hS (K0N hS) (A0N hS hray hτ)) :
    AlgCaseData₁ FNτ (Γ S (τ : ℂ)) where
  K0 := K0N hS
  K := KN hS
  K0_le_K := K0N_le_KN hS
  fixK := fixKN hS
  fixed := fixedN hS ht₀
  A0 := A0N hS hray hτ
  K0_le_A0 := K0N_le_A0N hS hray hτ
  S := SL hS hray hτ
  χ := χ hS hray hτ
  χ_inj := χ_injective hS hray hτ
  poly_mem := polyL_mem hS hray hτ
  K_frac x hx := by
    obtain ⟨p, q, hq, rfl⟩ := KN_frac hS x hx
    refine ⟨p, q, ?_, ?_⟩
    · rw [χ_polyL]; exact hq
    · rw [χ_polyL, χ_polyL]; rfl
  K0_poly r hr := by
    rw [χ_polyL]; exact Subfield.subset_closure ⟨⟨r, hr⟩, rfl⟩
  A0_alg a ha := by
    obtain ⟨α, h, hα⟩ := ha
    exact ⟨α, ⟨a, h⟩, fun n => mem_algebraicClosure_iff.1 (hα n), χ_eq hS hray hτ h⟩
  Pz := P.Pz
  A0_le_Pz := P.A0_le_Pz
  alg_mem_Pz := P.alg_mem_Pz
  Pp := P.Pp
  Pz_le_Pp := P.Pz_le_Pp
  Vpi := P.Vpi
  Vpi_le_Pp := P.Vpi_le_Pp
  Vpi_mul := P.Vpi_mul
  VB := P.VB
  VB_mul := P.VB_mul
  pi_B := P.pi_B
  pi_Pz := P.pi_Pz

end SemialgMoments.ThmE.Analytic
