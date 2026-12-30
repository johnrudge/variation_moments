module

public import SemialgMoments.Families.DiffFN
public import SemialgMoments.Families.DiffLat
public import OAI.NumberTheory.Transcendence.Fields.Automorphism
public import Problem26.KZPeriods

/-!
# Operators with coefficients in `ℂ(t)` acting on the Nilsson field

* `ψ : ℂ(t) → FN`, the embedding of rational functions, with image `K` (`range_ψ`).
* `EK`: the derivation `d/dt` of `ℂ(t)`, transported from `dF` (`ψ_δK`, `δK_div`).
* `τσ σ`: the action of a field automorphism `σ` of `ℂ` on `ℂ(t)` through the coefficients; it
  commutes with `d/dt` (`commutes_τσ`).
* `actHyp`: the monodromy group of the Nilsson field satisfies the hypotheses `ActHyp` of
  `DiffLat`, so Lemma operators holds for its invariant subspaces.
* `qbar_of_fixed`: a rational function fixed by all `τσ`, `σ ∈ Aut(ℂ/ℚ̄)`, is a quotient of
  polynomials with algebraic coefficients (the last step of Lemma descent).
-/

@[expose] public section
noncomputable section

open Filter Topology Set Complex Polynomial
open scoped Classical

namespace SemialgMoments.ThmE.Analytic

open SemialgMoments.Monodromy SemialgMoments.DiffWr

section K

variable {S : Set ℂ} (hS : S.Finite) {τ : ℝ}

local notation "FNτ" => FN (t₀ := (τ : ℂ)) hS
local notation "NRτ" => NR (τ : ℂ) hS
local notation "ιN" => algebraMap NRτ FNτ

theorem polyFHom_injective : Function.Injective (polyFHom hS (τ := τ)) := by
  rw [injective_iff_map_eq_zero]
  intro P hP
  by_contra h
  exact polyF_ne_zero hS h (by rw [← polyFHom_apply]; exact hP)

/-- The embedding `ℂ(t) → FN`. -/
def ψ : RatFunc ℂ →+* FNτ := IsFractionRing.lift (polyFHom_injective hS (τ := τ))

theorem ψ_algebraMap (p : ℂ[X]) : ψ hS (τ := τ) (algebraMap ℂ[X] (RatFunc ℂ) p) = polyF hS p :=
  IsFractionRing.lift_algebraMap _ _

theorem ψ_injective : Function.Injective (ψ hS (τ := τ)) := (ψ hS).injective

theorem derivN_polyN (p : ℂ[X]) : derivN hS (polyN hS p : NRτ) = polyN hS (derivative p) := by
  apply Subtype.ext
  apply O_ext
  have h1 : rep (polyO (S := S) (t₀ := (τ : ℂ)) p) =ᶠ[𝓝 (τ : ℂ)] fun z => p.eval z :=
    rep_mk (Cont.entire (S := S) (t₀ := (τ : ℂ)) p.differentiable)
  have h2 : rep (polyO (S := S) (t₀ := (τ : ℂ)) (derivative p)) =ᶠ[𝓝 (τ : ℂ)]
      fun z => (derivative p).eval z :=
    rep_mk (Cont.entire (S := S) (t₀ := (τ : ℂ)) (derivative p).differentiable)
  have h3 := rep_deriv_of_eq h1
  show rep (derivO (polyO p)) =ᶠ[𝓝 (τ : ℂ)] rep (polyO (derivative p))
  filter_upwards [h3, h2] with z hz1 hz2
  rw [hz1, hz2]
  exact Polynomial.deriv p

theorem dF_polyF (p : ℂ[X]) : dF hS (polyF hS (τ := τ) p) = polyF hS (derivative p) := by
  unfold polyF; rw [dF_ι, derivN_polyN]

theorem polyF_ne_zero' {q : ℂ[X]} (hq : q ∈ nonZeroDivisors ℂ[X]) : polyF hS (τ := τ) q ≠ 0 :=
  polyF_ne_zero hS (nonZeroDivisors.ne_zero hq)

theorem ψ_div (p q : ℂ[X]) :
    ψ hS (τ := τ) (algebraMap ℂ[X] (RatFunc ℂ) p / algebraMap ℂ[X] (RatFunc ℂ) q) =
      polyF hS p / polyF hS q := by
  rw [map_div₀, ψ_algebraMap, ψ_algebraMap]

/-- The quotient rule in `FN` for quotients of polynomials. -/
theorem dF_polyF_div (p q : ℂ[X]) (hq : q ≠ 0) :
    dF hS (polyF hS (τ := τ) p / polyF hS q) =
      polyF hS (derivative p * q - p * derivative q) / polyF hS (q ^ 2) := by
  have hqN : (polyN hS q : NRτ) ≠ 0 := fun h => polyF_ne_zero hS hq (by unfold polyF; rw [h, map_zero])
  have e : ∀ r : ℂ[X], ιN (polyN hS r) = polyFHom hS (τ := τ) r := fun r => rfl
  unfold polyF
  rw [dF_div hS _ _ hqN, derivN_polyN, derivN_polyN]
  simp only [e, map_sub, map_mul, map_pow]

theorem exists_δK (a : RatFunc ℂ) : ∃ b : RatFunc ℂ, ψ hS (τ := τ) b = dF hS (ψ hS a) := by
  obtain ⟨p, q, hq, rfl⟩ := IsFractionRing.div_surjective (A := ℂ[X]) a
  have hq0 : q ≠ 0 := nonZeroDivisors.ne_zero hq
  refine ⟨algebraMap ℂ[X] (RatFunc ℂ) (derivative p * q - p * derivative q) /
    algebraMap ℂ[X] (RatFunc ℂ) (q ^ 2), ?_⟩
  rw [ψ_div, ψ_div, dF_polyF_div hS p q hq0]

/-- `d/dt` on `ℂ(t)`. -/
def δK (a : RatFunc ℂ) : RatFunc ℂ := Classical.choose (exists_δK hS (τ := τ) a)

theorem ψ_δK (a : RatFunc ℂ) : ψ hS (τ := τ) (δK hS (τ := τ) a) = dF hS (ψ hS a) :=
  Classical.choose_spec (exists_δK hS a)

theorem δK_div (p q : ℂ[X]) (hq : q ≠ 0) :
    δK hS (τ := τ) (algebraMap ℂ[X] (RatFunc ℂ) p / algebraMap ℂ[X] (RatFunc ℂ) q) =
      algebraMap ℂ[X] (RatFunc ℂ) (derivative p * q - p * derivative q) /
        algebraMap ℂ[X] (RatFunc ℂ) (q ^ 2) := by
  apply ψ_injective hS (τ := τ)
  rw [ψ_δK, ψ_div, ψ_div, dF_polyF_div hS p q hq]

omit hS in
/-- The derivation of `ℂ(t)`. -/
def EK {S : Set ℂ} (hS : S.Finite) (τ : ℝ) : DK (RatFunc ℂ) where
  δ := ⟨⟨δK hS (τ := τ), ψ_injective hS (τ := τ) (by
      rw [ψ_δK, map_zero]
      exact (dfN hS (τ := τ)).δ.map_zero)⟩, fun a b => ψ_injective hS (τ := τ) (by
      show ψ hS (τ := τ) (δK hS (τ := τ) (a + b)) =
        ψ hS (τ := τ) (δK hS (τ := τ) a + δK hS (τ := τ) b)
      rw [ψ_δK, map_add, map_add, dF_add, ψ_δK, ψ_δK])⟩
  leib a b := ψ_injective hS (τ := τ) (by
    show ψ hS (τ := τ) (δK hS (τ := τ) (a * b)) =
      ψ hS (τ := τ) (δK hS (τ := τ) a * b + a * δK hS (τ := τ) b)
    rw [ψ_δK, map_add, map_mul, map_mul, map_mul, dF_mul, ψ_δK, ψ_δK])

theorem EK_δ (a : RatFunc ℂ) : (EK hS τ).δ a = δK hS (τ := τ) a := rfl

theorem hι_EK (a : RatFunc ℂ) :
    ψ hS (τ := τ) ((EK hS τ).δ a) = (dfN hS (τ := τ)).δ (ψ hS a) := ψ_δK hS a

theorem range_ψ : Set.range (ψ hS (τ := τ)) = (KN (t₀ := (τ : ℂ)) hS : Set FNτ) := by
  ext x
  constructor
  · rintro ⟨a, rfl⟩
    obtain ⟨p, q, hq, rfl⟩ := IsFractionRing.div_surjective (A := ℂ[X]) a
    rw [ψ_div]
    exact div_mem (Subfield.subset_closure ⟨p, rfl⟩) (Subfield.subset_closure ⟨q, rfl⟩)
  · intro hx
    obtain ⟨p, q, -, rfl⟩ := KN_frac hS x hx
    exact ⟨_, ψ_div hS p q⟩

/-- **The monodromy group satisfies the hypotheses of `DiffLat`.** -/
theorem actHyp (ht₀ : (τ : ℂ) ∉ S) :
    ActHyp (dfN hS (τ := τ)) (EK hS τ) (ψ hS (τ := τ)) (Γ S (τ : ℂ)) where
  hι := hι_EK hS
  δ_comm := smul_dF hS
  fix_k := smul_algebraMap_FN hS
  fix_K g a := fixKN hS g _ (by rw [← SetLike.mem_coe, ← range_ψ]; exact ⟨a, rfl⟩)
  fixed x hx := by rw [range_ψ]; exact fixedN hS ht₀ x hx

end K

/-! ### Automorphisms of `ℂ` acting on `ℂ(t)` -/

section Aut

/-- `σ` acting on `ℂ(t)` through the coefficients. -/
def τσ (σ : ℂ ≃+* ℂ) : RatFunc ℂ ≃+* RatFunc ℂ :=
  IsLocalization.ringEquivOfRingEquiv (M := nonZeroDivisors ℂ[X]) (T := nonZeroDivisors ℂ[X])
    (RatFunc ℂ) (RatFunc ℂ) (Polynomial.mapEquiv σ)
    (MulEquivClass.map_nonZeroDivisors (Polynomial.mapEquiv σ))

theorem τσ_algebraMap (σ : ℂ ≃+* ℂ) (p : ℂ[X]) :
    τσ σ (algebraMap ℂ[X] (RatFunc ℂ) p) = algebraMap ℂ[X] (RatFunc ℂ) (p.map (σ : ℂ →+* ℂ)) :=
  IsLocalization.ringEquivOfRingEquiv_eq _ p

variable {S : Set ℂ} (hS : S.Finite) {τ : ℝ}

theorem commutes_τσ (σ : ℂ ≃+* ℂ) : Commutes (EK hS τ) (τσ σ) := by
  intro a
  obtain ⟨p, q, hq, rfl⟩ := IsFractionRing.div_surjective (A := ℂ[X]) a
  have hq0 : q ≠ 0 := nonZeroDivisors.ne_zero hq
  have hqσ : q.map (σ : ℂ →+* ℂ) ≠ 0 := (Polynomial.map_ne_zero_iff σ.injective).2 hq0
  rw [EK_δ, EK_δ, map_div₀, τσ_algebraMap, τσ_algebraMap, δK_div hS p q hq0, δK_div hS _ _ hqσ,
    map_div₀, τσ_algebraMap, τσ_algebraMap]
  simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, derivative_map]

end Aut

/-! ### Rational functions fixed by `Aut(ℂ/ℚ̄)` -/

section Fixed

open OAI.NumberTheory.Transcendence Problem26

theorem coeff_mem_Qbar_of_fixed {p : ℂ[X]}
    (h : ∀ σ : ℂ ≃ₐ[KZ.Qbar] ℂ, p.map (σ.toRingEquiv : ℂ →+* ℂ) = p) (n : ℕ) :
    p.coeff n ∈ KZ.Qbar := by
  rw [← Fields.fixed_iff_mem]
  intro σ
  have := congrArg (fun r => r.coeff n) (h σ)
  simpa [coeff_map] using this

/-- **The last step of Lemma descent.** A rational function fixed by every automorphism of `ℂ`
over `ℚ̄` is a quotient of polynomials with algebraic coefficients. -/
theorem qbar_of_fixed (a : RatFunc ℂ)
    (h : ∀ σ : ℂ ≃ₐ[KZ.Qbar] ℂ, τσ σ.toRingEquiv a = a) :
    ∃ p q : ℂ[X], q ≠ 0 ∧ (∀ n, p.coeff n ∈ KZ.Qbar) ∧ (∀ n, q.coeff n ∈ KZ.Qbar) ∧
      a = algebraMap ℂ[X] (RatFunc ℂ) p / algebraMap ℂ[X] (RatFunc ℂ) q := by
  -- polynomials clearing the denominator of `a`
  have hex : ∃ d : ℕ, ∃ r : ℂ[X], r ≠ 0 ∧ r.natDegree = d ∧
      algebraMap ℂ[X] (RatFunc ℂ) r * a ∈ Set.range (algebraMap ℂ[X] (RatFunc ℂ)) := by
    obtain ⟨p, q, hq, rfl⟩ := IsFractionRing.div_surjective (A := ℂ[X]) a
    have hq0 : q ≠ 0 := nonZeroDivisors.ne_zero hq
    refine ⟨q.natDegree, q, hq0, rfl, p, ?_⟩
    have : algebraMap ℂ[X] (RatFunc ℂ) q ≠ 0 :=
      (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hq)
    field_simp
  set d := Nat.find hex with hd
  obtain ⟨r, hr0, hrd, ⟨s, hs⟩⟩ := Nat.find_spec hex
  set q : ℂ[X] := C r.leadingCoeff⁻¹ * r with hqdef
  have hlc : r.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hr0
  have hqmon : q.Monic := monic_C_mul_of_mul_leadingCoeff_eq_one (inv_mul_cancel₀ hlc)
  have hqd : q.natDegree = d := by rw [hqdef, natDegree_C_mul (inv_ne_zero hlc), hrd]
  have hqa : algebraMap ℂ[X] (RatFunc ℂ) q * a =
      algebraMap ℂ[X] (RatFunc ℂ) (C r.leadingCoeff⁻¹ * s) := by
    rw [hqdef, map_mul, map_mul, mul_assoc, ← hs]
  have hq0 : q ≠ 0 := hqmon.ne_zero
  -- the denominator is fixed
  have hqfix : ∀ σ : ℂ ≃ₐ[KZ.Qbar] ℂ, q.map (σ.toRingEquiv : ℂ →+* ℂ) = q := by
    intro σ
    set q' := q.map (σ.toRingEquiv : ℂ →+* ℂ)
    have hq'mon : q'.Monic := hqmon.map _
    have hq'd : q'.natDegree = d := by
      rw [natDegree_map_eq_of_injective σ.toRingEquiv.injective, hqd]
    have hq'a : algebraMap ℂ[X] (RatFunc ℂ) q' * a ∈ Set.range (algebraMap ℂ[X] (RatFunc ℂ)) := by
      refine ⟨(C r.leadingCoeff⁻¹ * s).map (σ.toRingEquiv : ℂ →+* ℂ), ?_⟩
      have := congrArg (τσ σ.toRingEquiv) hqa
      rw [map_mul, τσ_algebraMap, h σ, τσ_algebraMap] at this
      exact this.symm
    by_contra hne
    have hdiff0 : q - q' ≠ 0 := sub_ne_zero.2 (Ne.symm hne)
    have hlt : (q - q').natDegree < d := by
      have hdeg := degree_sub_lt_left (p := q) (q := q') (by
        rw [degree_eq_natDegree hq0, degree_eq_natDegree hq'mon.ne_zero, hqd, hq'd]) hq0
        (by rw [hqmon.leadingCoeff, hq'mon.leadingCoeff])
      rw [← hqd]
      exact natDegree_lt_natDegree hdiff0 hdeg
    have hmem : algebraMap ℂ[X] (RatFunc ℂ) (q - q') * a ∈
        Set.range (algebraMap ℂ[X] (RatFunc ℂ)) := by
      obtain ⟨u, hu⟩ := hq'a
      refine ⟨C r.leadingCoeff⁻¹ * s - u, ?_⟩
      rw [map_sub, map_sub, sub_mul, hu, hqa]
    exact Nat.find_min hex hlt ⟨q - q', hdiff0, rfl, hmem⟩
  -- the numerator is fixed
  set p := C r.leadingCoeff⁻¹ * s
  have hpfix : ∀ σ : ℂ ≃ₐ[KZ.Qbar] ℂ, p.map (σ.toRingEquiv : ℂ →+* ℂ) = p := by
    intro σ
    have := congrArg (τσ σ.toRingEquiv) hqa
    rw [map_mul, τσ_algebraMap, h σ, τσ_algebraMap, hqfix σ, hqa] at this
    exact (IsFractionRing.injective ℂ[X] (RatFunc ℂ) this).symm
  refine ⟨p, q, hq0, coeff_mem_Qbar_of_fixed hpfix, coeff_mem_Qbar_of_fixed hqfix, ?_⟩
  have hqF : algebraMap ℂ[X] (RatFunc ℂ) q ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective ℂ[X] (RatFunc ℂ))).2 hq0
  rw [← hqa]; field_simp

end Fixed

end SemialgMoments.ThmE.Analytic
