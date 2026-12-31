module

public import SemialgMoments.New.MassHypAll
public import SemialgMoments.New.ArithVarCor
public import SemialgMoments.New.ArithVarNTubeTriv

/-!
# Consequences of `massHyp_all`

With Lemma growth (3) proved in every dimension (`MassHypAll.massHyp_all`), the hypothesis `hM`
drops out of the variation theorems. What remains is:

* the variation inclusion `VarInclusion n` (Theorem A, `𝒱_n ⊆ 2πi·ℐ_{n-1}`), proved from the
  geometric inputs in `varInclusion_all_current'''`;
* for the expansion statements only, `ExpHyp q` (Lemma growth (1)).
-/

@[expose] public section
noncomputable section

namespace SemialgMoments.ArithVar

open Complex Filter Topology Set MeasureTheory Problem26 Asymptotics
open OAI.NumberTheory.Transcendence

/-- Lemma growth (3) in every dimension (re-exported). -/
theorem massHyp (q : ℕ) : MassHyp q := MassHypAll.massHyp_all q

theorem massHyp_succ (n : ℕ) : ∀ q, n = q + 1 → MassHyp q := fun q _ => massHyp q

/-- **Theorem B (coefficients)**, given only `VarInclusion n`. -/
theorem thmB_coeff_of_var {n : ℕ} (hV : VarInclusion n)
    {Δ : ℝ → ℂ} (hΔ : InV n Δ) {e : ℕ} {k₀ : ℤ} {J : ℕ} {c : ℤ → ℕ → ℂ}
    (h : PLExp' Δ e k₀ J c) (k : ℤ) (hk : k₀ ≤ k) (j : ℕ) (hj : j ≤ J) :
    FiltVar.piSA n j (c k j) :=
  thmB_coeff hV (massHyp_succ n) hΔ h k hk j hj

/-- **Theorem B**, given `VarInclusion (q+1)` and `ExpHyp q`. -/
theorem thmB_of_var {q : ℕ} (hV : VarInclusion (q + 1)) (hE : ExpHyp q)
    {Δ : ℝ → ℂ} (hΔ : InV (q + 1) Δ) :
    ∃ (e : ℕ) (k₀ : ℤ) (J : ℕ) (g : ℕ → ℂ → ℂ), ConvExp Δ e k₀ J g ∧
      ∀ (k : ℤ) (j : ℕ), j ≤ J → FiltVar.piSA (q + 1) j (convCoeff g k₀ k j) :=
  thmB hV (massHyp q) hE hΔ

/-- **Theorem B for finite Nilsson sums**, given only `VarInclusion n`. -/
theorem thmB_finite_iff_of_var {n : ℕ} (hV : VarInclusion n)
    (T : Finset (ℚ × ℕ)) (c : ℚ × ℕ → ℂ) :
    InV n (nilR T c) ↔ ∀ p ∈ T, FiltVar.piSA n p.2 (c p) :=
  thmB_finite_iff hV (massHyp_succ n) T c

/-- **Corollary recip (eqC), presentation form** (`thmC_iff` in Lean's older numbering), given only
`VarInclusion n`. -/
theorem thmC_iff_of_var {n : ℕ} (hV : VarInclusion n)
    (E : Finset (ℚ × ℕ)) (A : ℚ × ℕ → ℂ) (hE : ∀ p ∈ E, 0 < p.1 ∧ 1 ≤ p.2)
    (hA : ∀ p ∈ E, A p ≠ 0) :
    HasPres n (fun m : ℕ => ∑ p ∈ E, A p / ((m : ℂ) + ((p.1 : ℚ) : ℂ)) ^ p.2) ↔
      ∀ p ∈ E, p.2 ≤ n ∧ A p ∈ saSpan (n - p.2) :=
  thmC_iff hV (massHyp_succ n) E A hE hA

/-- **Corollary recip (eqC)**, `mdim = max (d + ℓ(A))` (`thmC` in Lean's older numbering), given
only `VarInclusion n` for all `n`. -/
theorem thmC_of_var (hV : ∀ n, VarInclusion n)
    (E : Finset (ℚ × ℕ)) (A : ℚ × ℕ → ℂ) (hE : ∀ p ∈ E, 0 < p.1 ∧ 1 ≤ p.2)
    (hA : ∀ p ∈ E, A p ≠ 0) :
    mdim (fun m : ℕ => ∑ p ∈ E, A p / ((m : ℂ) + ((p.1 : ℚ) : ℂ)) ^ p.2) =
      E.sup (fun p => (p.2 : ℕ∞) + ell (A p)) :=
  thmC hV massHyp E A hE hA

/-- **(exactrecip)**: `π^k/(m+1)^d` has a presentation in `n` variables iff `k + d ≤ n`, given only
`VarInclusion n`. -/
theorem min_dim_iff_of_var {n : ℕ} (hV : VarInclusion n) (k : ℕ) {d : ℕ} (hd : 1 ≤ d) :
    HasPres n (fun m : ℕ => (Real.pi : ℂ) ^ k / ((m : ℂ) + 1) ^ d) ↔ k + d ≤ n :=
  min_dim_iff' hV (massHyp_succ n) k hd

/-- Coefficients in `π`-filtered subspaces, given `VarInclusion (q+1)` and `ExpHyp q`. -/
theorem thmB_coeffIn_of_var {q : ℕ} (hV : VarInclusion (q + 1)) (hE : ExpHyp q)
    {Δ : ℝ → ℂ} (hΔ : InV (q + 1) Δ) : CoeffIn (piSub (q + 1)) Δ :=
  thmB_coeffIn hV (massHyp q) hE hΔ

/-- Corollary 13.1 at `t = 0` (log degree `< n`), given only `VarInclusion n`. -/
theorem cor61_zero_of_var {n : ℕ} (hV : VarInclusion n)
    {Δ : ℝ → ℂ} (hΔ : InV n Δ) {e : ℕ} {k₀ : ℤ} {J : ℕ} {c : ℤ → ℕ → ℂ}
    (h : PLExp' Δ e k₀ J c) (k : ℤ) (hk : k₀ ≤ k) (j : ℕ) (hj : j ≤ J) (hjn : n ≤ j) :
    c k j = 0 :=
  cor61_zero hV (massHyp_succ n) hΔ h k hk j hj hjn

/-- Taylor truncations, given only `VarInclusion n`. -/
theorem inV_truncation_iff_of_var {n : ℕ} (hV : VarInclusion n)
    (T : Finset (ℚ × ℕ)) (hT : T.Nonempty) (hT0 : ∀ p ∈ T, p.2 = 0) (A : ℂ) (hA : A ≠ 0)
    (ρ : ℚ × ℕ → ℚ) (hρ : ∀ p ∈ T, ρ p ≠ 0) :
    InV n (nilR T (fun p => 2 * Real.pi * I * ((ρ p : ℂ) * A))) ↔ 1 ≤ n ∧ A ∈ saSpan (n - 1) :=
  inV_truncation_iff hV (massHyp_succ n) T hT hT0 A hA ρ hρ

/-- **Corollary recip (eqC) from the geometric inputs of Theorem A alone.** -/
theorem thmC_of_geom (hL : ∀ n, VarN.LiftHyp n)
    (hLoc : ∀ 𝔇 : VarN.CubeDatum, VarN.LocTrivHyp 𝔇)
    (hTube : ∀ 𝔇 : VarN.CubeDatum, VarN.TubeHypAt 𝔇)
    (hP : ∀ 𝔇 : VarN.CubeDatum, 𝔇.q = 1 → VarN.RayOne.PlaneRepHyp 𝔇)
    (hRF : ∀ 𝔇 : VarN.CubeDatum, 2 ≤ 𝔇.q → VarN.RayFibHyp 𝔇)
    (E : Finset (ℚ × ℕ)) (A : ℚ × ℕ → ℂ) (hE : ∀ p ∈ E, 0 < p.1 ∧ 1 ≤ p.2)
    (hA : ∀ p ∈ E, A p ≠ 0) :
    mdim (fun m : ℕ => ∑ p ∈ E, A p / ((m : ℂ) + ((p.1 : ℚ) : ℂ)) ^ p.2) =
      E.sup (fun p => (p.2 : ℕ∞) + ell (A p)) :=
  thmC_of_var (VarN.varInclusion_all_current''' hL hLoc hTube hP (fun 𝔇 _ => hRF 𝔇)) E A hE hA

end SemialgMoments.ArithVar

end
