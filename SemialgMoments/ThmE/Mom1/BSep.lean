module

public import SemialgMoments.Monodromy.Singular
public import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# The equation `1 - t F(x) = 0`

For a nonconstant `F ∈ ℂ[x]`, `B = 1 - t F(x) ∈ ℂ[t][x]` is separable over `ℂ(t)` (`Bp_sep`): a
common factor of `B` and `∂B/∂x = -t F'` would have a root `a ∈ ℂ` with `F'(a) = 0` and
`1 - t F(a) = 0`, impossible.
-/

@[expose] public section
noncomputable section

open Polynomial
open scoped Classical

namespace SemialgMoments.ThmE.Mom1

open SemialgMoments.Monodromy

local notation "Kt" => RatFunc ℂ
local notation "ιt" => algebraMap ℂ[X] (RatFunc ℂ)

/-- Constants into `ℂ(t)`. -/
def aC : ℂ →+* RatFunc ℂ := (algebraMap ℂ[X] (RatFunc ℂ)).comp Polynomial.C

/-- `B = 1 - t F(x)`. -/
def Bp (F : ℂ[X]) : ℂ[X][X] := 1 - C X * F.map C

theorem spec_Bp (F : ℂ[X]) (z : ℂ) : spec (Bp F) z = 1 - C z * F := by
  have h : (evalRingHom z).comp C = RingHom.id ℂ := by ext; simp
  simp [Bp, spec, Polynomial.map_map, h]

theorem derivative_Bp (F : ℂ[X]) : derivative (Bp F) = -(C X * (derivative F).map C) := by
  simp [Bp, derivative_map]

theorem Bp_map (F : ℂ[X]) : (Bp F).map ιt = 1 - C (ιt X) * F.map (aC) := by
  rw [Bp, Polynomial.map_sub, Polynomial.map_one, Polynomial.map_mul, map_C, Polynomial.map_map]
  rfl

theorem one_sub_ne (v : ℂ) : 1 - ιt X * ιt (C v) ≠ 0 := by
  intro h
  rw [← map_mul, ← map_one ιt, ← map_sub] at h
  have h2 := (IsFractionRing.injective ℂ[X] Kt) (h.trans (map_zero ιt).symm)
  have := congrArg (eval 0) h2
  simp at this

theorem ιt_X_ne : ιt X ≠ 0 := fun h =>
  X_ne_zero ((IsFractionRing.injective ℂ[X] Kt) (h.trans (map_zero ιt).symm))

/-- **`1 - t F(x)` is separable over `ℂ(t)`.** -/
theorem Bp_sep {F : ℂ[X]} (hF : 0 < F.natDegree) : ((Bp F).map ιt).Separable := by
  set a := aC
  have hF' : derivative F ≠ 0 := by
    intro h
    have := derivative_eq_zero.1 h
    omega
  have hd : derivative ((Bp F).map ιt) = -(C (ιt X) * (derivative F).map a) := by
    rw [Bp_map, derivative_sub, derivative_one, zero_sub, derivative_C_mul, derivative_map]
  have hB0 : (Bp F).map ιt ≠ 0 := by
    intro h
    have := congrArg (fun q => q.eval 0) h
    simp only [Bp_map, eval_sub, eval_one, eval_mul, eval_C, eval_map, eval_zero] at this
    rw [show (0 : Kt) = aC 0 from (map_zero _).symm, eval₂_at_apply, map_zero] at this
    exact one_sub_ne _ this
  refine isCoprime_of_irreducible_dvd (fun h => hB0 h.1) fun g hg hgB hgD => ?_
  have hu : IsUnit (C (ιt X)) := isUnit_C.2 (Ne.isUnit ιt_X_ne)
  have hgF : g ∣ (derivative F).map a := by
    rw [hd] at hgD
    have := (dvd_neg.1 hgD)
    exact (hu.dvd_mul_left).1 this
  have hspl : ((derivative F).map a).Splits := (IsAlgClosed.splits _).map a
  have hgs : g.Splits := hspl.of_dvd (map_ne_zero hF') hgF
  obtain ⟨r, hr⟩ := hgs.exists_eval_eq_zero (degree_pos_of_irreducible hg).ne'
  have hrF : ((derivative F).map a).IsRoot r := by
    obtain ⟨q, hq⟩ := hgF; rw [IsRoot, hq, eval_mul, hr, zero_mul]
  obtain ⟨c, rfl⟩ := (IsAlgClosed.splits (derivative F)).mem_range_of_isRoot hF' hrF
  have hrB : ((Bp F).map ιt).eval (a c) = 0 := by
    obtain ⟨q, hq⟩ := hgB; rw [hq, eval_mul, hr, zero_mul]
  rw [Bp_map] at hrB
  simp only [eval_sub, eval_one, eval_mul, eval_C, eval_map, a] at hrB
  rw [eval₂_at_apply] at hrB
  exact one_sub_ne _ hrB

end SemialgMoments.ThmE.Mom1
