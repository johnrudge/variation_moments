module

public import SemialgMoments.Monodromy.Singular
public import Mathlib.RingTheory.Radical.Basic
public import Mathlib.FieldTheory.Perfect

/-!
# Squarefree part with cleared denominators

For a nonzero `C ∈ ℂ[t][x]` there are `S, V, W ∈ ℂ[t][x]`, nonzero `e, e' ∈ ℂ[t]` and `M ≥ 1` with
`S` separable over `ℂ(t)`, `S V = e' C` and `e S^M = C W`.
-/

@[expose] public section
noncomputable section

open Polynomial
open scoped Classical

namespace SemialgMoments.ThmE.Furst

local notation "Kt" => RatFunc ℂ
local notation "ιt" => algebraMap ℂ[X] (RatFunc ℂ)

theorem clear_den (p : Kt[X]) : ∃ (q : ℂ[X][X]) (b : ℂ[X]), b ≠ 0 ∧ q.map ιt = C (ιt b) * p := by
  obtain ⟨b, hb, h⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℂ[X]) p
  exact ⟨_, b, nonZeroDivisors.ne_zero hb, by rw [h, Algebra.smul_def, Polynomial.algebraMap_apply]⟩

theorem ιt_ne {b : ℂ[X]} (hb : b ≠ 0) : ιt b ≠ 0 := fun h =>
  hb ((IsFractionRing.injective ℂ[X] Kt) (h.trans (map_zero ιt).symm))

theorem map_inj' {p q : ℂ[X][X]} (h : p.map ιt = q.map ιt) : p = q :=
  Polynomial.map_injective _ (IsFractionRing.injective ℂ[X] Kt) h

theorem exists_sqfree {Cp : ℂ[X][X]} (hC : Cp ≠ 0) :
    ∃ (S V W : ℂ[X][X]) (e e' : ℂ[X]) (M : ℕ), 1 ≤ M ∧ e ≠ 0 ∧ e' ≠ 0 ∧
      (S.map ιt).Separable ∧ S * V = C e' * Cp ∧ C e * S ^ M = Cp * W := by
  set CK := Cp.map ιt
  have hCK : CK ≠ 0 := (Polynomial.map_ne_zero_iff (IsFractionRing.injective ℂ[X] Kt)).2 hC
  set R := UniqueFactorizationMonoid.radical CK
  have hRsep : R.Separable :=
    (PerfectField.separable_iff_squarefree).2 UniqueFactorizationMonoid.squarefree_radical
  obtain ⟨VK, hVK⟩ : R ∣ CK := UniqueFactorizationMonoid.radical_dvd_self
  obtain ⟨n, WK, hWK⟩ : ∃ n, CK ∣ R ^ n :=
    (UniqueFactorizationMonoid.exists_dvd_pow_iff_radical_dvd hCK).2 dvd_rfl
  obtain ⟨S, b, hb, hS⟩ := clear_den R
  obtain ⟨V, b₂, hb₂, hV⟩ := clear_den VK
  obtain ⟨W, b₃, hb₃, hW⟩ := clear_den (R * WK)
  refine ⟨S, V, C (b ^ (n + 1)) * W, b₃, b * b₂, n + 1, by omega, hb₃, mul_ne_zero hb hb₂, ?_, ?_, ?_⟩
  · rw [hS, mul_comm]; exact hRsep.mul_unit (isUnit_C.2 (Ne.isUnit (ιt_ne hb)))
  · apply map_inj'
    simp only [Polynomial.map_mul, hS, hV, map_C, map_mul]
    rw [show Cp.map ιt = CK from rfl, hVK]; ring
  · apply map_inj'
    simp only [Polynomial.map_mul, Polynomial.map_pow, hS, hW, map_C, map_mul, map_pow, C_mul,
      C_pow]
    rw [show Cp.map ιt = CK from rfl, mul_pow, pow_succ R, hWK]; ring_nf

end SemialgMoments.ThmE.Furst
