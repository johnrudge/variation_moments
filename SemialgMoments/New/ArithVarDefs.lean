module

public import SemialgMoments.New.FiltVarCases
public import SemialgMoments.New.FiltVarUnique

/-!
# Arithmetic variation: definitions

Definitions for the formalisation of `paper/arithmetic_variation.tex`.

* `ParamRep q K P`, `InI q P`: the class `ℐ_q` of germs on `0 < r ≪ 1` of parameter integrals
  `P(r) = ∫_{ℝ^q} K(r, x) dx`, `K` jointly semialgebraic over the real algebraic numbers, every
  sufficiently small positive fibre absolutely integrable.  (The paper integrates over the unit
  cube `Q_q`; a function on the cube is extended by zero, and conversely `ℝ^q` is mapped to the
  cube by a coordinatewise semialgebraic change of variables, as in the paper's remark on
  unbounded domains.)
* `MassBound K`: the weighted mass bound of Lemma 2.1, `∫_0^ε ∫ r^L |K(r,x)| dx dr < ∞`.
* `HasPres n M`: the sequence `M` has a presentation of dimension at most `n`; `mdim`.
* `ell A`: the level `ℓ(A) = min {q : A ∈ 𝒮_q}`.
* `VarOf M Δ`, `InV n Δ`: the class `𝒱_n` of germs on `0 < t ≪ 1` of differences of two
  branches of the moment generating function.
* `PLExp`, `ConvExp`: asymptotic, resp. convergent, Puiseux–log expansions on the positive ray.
* `HolExt P`: `P` extends holomorphically to a slit disc.
* `InTwoPiI n Δ`: `Δ ∈ 2πi ℐ_{n-1}` (zero space for `n = 0`); `VarInclusion n`: the geometric
  inclusion `𝒱_n ⊆ 2πi ℐ_{n-1}` of Theorem A, stated here as a `Prop`; it is **proved** for every
  `n` in `Families/LiftProof.lean` (`LiftProof.varInclusion_all`).
* `MassHyp q`, `ExpHyp q`: the two conclusions of Lemma 2.1 (Cluckers–Miller), stated as `Prop`s.
  `MassHyp q` is proved for every `q` (`massHyp`, in `MassHypCor`).  `ExpHyp q` is proved for `q = 0`
  (`expHyp_zero`); for presentations with a continuous germ the expansion is proved for every `q`
  (`ExpHypC`, via `Families/CoreMProof.lean`), which is what Theorem B needs (`thmB_uncond`).
-/

@[expose] public section
noncomputable section

namespace SemialgMoments.ArithVar

open Complex Filter Topology Set MeasureTheory Problem26
open OAI.NumberTheory.Transcendence

/-! ## Parameter integrals: the class `ℐ_q` -/

/-- The fibre of `K` over the parameter `r` (the parameter is coordinate `0`). -/
def fib {q : ℕ} (K : (Fin (q + 1) → ℝ) → ℂ) (r : ℝ) (x : Fin q → ℝ) : ℂ := K (Fin.cons r x)

/-- `P(r) = ∫ K(r, x) dx` for all sufficiently small `r > 0`, with `K` semialgebraic over the
parameters `k` on `ℝ × ℝ^q` and every small positive fibre absolutely integrable. -/
structure ParamRepK (k : Set ℝ) (q : ℕ) (K : (Fin (q + 1) → ℝ) → ℂ) (P : ℝ → ℂ) : Prop where
  sa : Geo.SA k K
  ev : ∀ᶠ r in 𝓝[>] (0 : ℝ), Integrable (fib K r) ∧ P r = ∫ x, fib K r x

/-- `ParamRepK` with `K` semialgebraic over the real algebraic numbers (no parameters). -/
def ParamRep (q : ℕ) (K : (Fin (q + 1) → ℝ) → ℂ) (P : ℝ → ℂ) : Prop := ParamRepK ∅ q K P

/-- `P ∈ ℐ_q` over the parameters `k` (as a germ at `0+`). -/
def InIK (k : Set ℝ) (q : ℕ) (P : ℝ → ℂ) : Prop := ∃ K : (Fin (q + 1) → ℝ) → ℂ, ParamRepK k q K P

/-- `P ∈ ℐ_q` (as a germ at `0+`). -/
def InI (q : ℕ) (P : ℝ → ℂ) : Prop := InIK ∅ q P

/-- The weighted mass bound of Lemma 2.1: for some `L` and `ε > 0`,
`∫_0^ε ∫ r^L |K(r, x)| dx dr < ∞` (joint integrability on `ℝ^{q+1}`, the same by Tonelli). -/
def MassBound {q : ℕ} (K : (Fin (q + 1) → ℝ) → ℂ) : Prop :=
  ∃ (L : ℕ) (ε : ℝ), 0 < ε ∧
    Integrable (fun y : Fin (q + 1) → ℝ => if 0 < y 0 ∧ y 0 < ε then y 0 ^ L * ‖K y‖ else 0)

/-- `P ∈ ℐ_q` through a presentation that satisfies the mass bound. -/
def InIM (q : ℕ) (P : ℝ → ℂ) : Prop :=
  ∃ K : (Fin (q + 1) → ℝ) → ℂ, ParamRep q K P ∧ MassBound K

/-- **Lemma 2.1, mass bound** (Cluckers–Miller): every presentation of an element of `ℐ_q`
satisfies the weighted mass bound.  Proved for every `q` in `massHyp` (`MassHypCor`). -/
def MassHyp (q : ℕ) : Prop :=
  ∀ (K : (Fin (q + 1) → ℝ) → ℂ) (P : ℝ → ℂ), ParamRep q K P → MassBound K

/-! ## Expansions on the positive ray -/

/-- The partial sum over exponents `k/e`, `k₀ ≤ k < K`, and log degrees `≤ J`. -/
def plPartial (e : ℕ) (k₀ K : ℤ) (J : ℕ) (c : ℤ → ℕ → ℂ) (r : ℝ) : ℂ :=
  ∑ k ∈ Finset.Ico k₀ K, ∑ j ∈ Finset.range (J + 1),
    c k j * ((r ^ ((k : ℝ) / (e : ℝ)) : ℝ) : ℂ) * ((Real.log r : ℝ) : ℂ) ^ j

/-- `P(r) ~ Σ_{k ≥ k₀} Σ_{j ≤ J} c_{k,j} r^{k/e} (log r)^j` as `r → 0+`: an asymptotic expansion of
the shape (eqB).  The coefficient of `r^β (log r)^j` is `c (e β) j`.

WARNING: this remainder condition `O(r^{K/e})` is too strong when a logarithm occurs at the
exponent `K/e` (`cex_not_plExp` in `ArithVarConv`: `r log r` has no `PLExp`).  The notion used in
all theorems is `PLExp'` (`ArithVarConv`), with remainder `O(r^{(K-1/2)/e})`; `PLExp` implies
`PLExp'`. -/
structure PLExp (P : ℝ → ℂ) (e : ℕ) (k₀ : ℤ) (J : ℕ) (c : ℤ → ℕ → ℂ) : Prop where
  pos : 0 < e
  asymp : ∀ K : ℤ, (fun r : ℝ => P r - plPartial e k₀ K J c r) =O[𝓝[>] (0 : ℝ)]
    fun r : ℝ => r ^ ((K : ℝ) / (e : ℝ))

/-- A convergent expansion of the shape (eqB): `P(r) = Σ_{j ≤ J} (log r)^j r^{k₀/e} g_j(r^{1/e})`
with each `g_j` holomorphic at `0`, i.e. each coefficient of `(log r)^j` is a convergent Laurent
series in `r^{1/e}`. -/
structure ConvExp (P : ℝ → ℂ) (e : ℕ) (k₀ : ℤ) (J : ℕ) (g : ℕ → ℂ → ℂ) : Prop where
  pos : 0 < e
  an : ∀ j, AnalyticAt ℂ (g j) 0
  eq : ∀ᶠ r in 𝓝[>] (0 : ℝ), P r = ∑ j ∈ Finset.range (J + 1),
    ((Real.log r : ℝ) : ℂ) ^ j * ((r ^ ((k₀ : ℝ) / (e : ℝ)) : ℝ) : ℂ) *
      g j ((r ^ ((1 : ℝ) / (e : ℝ)) : ℝ) : ℂ)

/-- The coefficient of `r^{k/e} (log r)^j` in a convergent expansion. -/
def convCoeff (g : ℕ → ℂ → ℂ) (k₀ : ℤ) (k : ℤ) (j : ℕ) : ℂ :=
  if k₀ ≤ k then iteratedDeriv (k - k₀).toNat (g j) 0 / ((k - k₀).toNat.factorial : ℂ) else 0

/-- **Lemma 2.1, expansion** (Cluckers–Miller, Puiseux), as a `Prop`: every element of `ℐ_q`
has a convergent expansion of the shape (eqB).  Proved for `q = 0` (`expHyp_zero`).  The variant
`ExpHypC` (continuous germ), which suffices for Theorem B, is proved for every `q`
(`Families/CoreMProof.lean`). -/
def ExpHyp (q : ℕ) : Prop :=
  ∀ (K : (Fin (q + 1) → ℝ) → ℂ) (P : ℝ → ℂ), ParamRep q K P →
    ∃ (e : ℕ) (k₀ : ℤ) (J : ℕ) (g : ℕ → ℂ → ℂ), ConvExp P e k₀ J g

/-- `P` is the restriction to a short positive ray of a function holomorphic on a slit disc. -/
def HolExt (P : ℝ → ℂ) : Prop :=
  ∃ (ρ : ℝ) (Pc : ℂ → ℂ), 0 < ρ ∧ (∀ z : ℂ, z ∈ slitPlane → ‖z‖ < ρ → AnalyticAt ℂ Pc z) ∧
    ∀ r : ℝ, 0 < r → r < ρ → Pc (r : ℂ) = P r

/-! ## Presentations, `mdim`, and the level -/

/-- `M` has a presentation of dimension at most `n`. -/
def HasPres (n : ℕ) (M : ℕ → ℂ) : Prop :=
  ∃ P : SemialgPair, (∀ i, P.N i ≤ n) ∧ ∀ m, P.moment m = M m

/-- `mdim(M)`: the least dimension of a presentation, `⊤` if there is none. -/
def mdim (M : ℕ → ℂ) : ℕ∞ := ⨅ n ∈ {n : ℕ | HasPres n M}, (n : ℕ∞)

/-- `ℓ(A) = min {q : A ∈ 𝒮_q}`, `⊤` if there is none. -/
def ell (A : ℂ) : ℕ∞ := ⨅ q ∈ {q : ℕ | A ∈ saSpan q}, (q : ℕ∞)

/-! ## Variations: the class `𝒱_n` -/

/-- `Δ` is the germ on `0 < t ≪ 1` of a difference of two branches of `G(t) = Σ M_m t^m`: the
series converges on a disc `‖t‖ < ρ`; from a common point `t₀` of that disc the germ of `G` is
continued along two paths `γ, γ'` to a common positive point `t₁`; both end germs continue
analytically down the ray `(0, t₁]` (to `Φ`, `Φ'`), and `Δ = Φ - Φ'` near `0+`. -/
def VarOf (M : ℕ → ℂ) (Δ : ℝ → ℂ) : Prop :=
  ∃ (G : ℂ → ℂ) (ρ : ℝ) (t₀ : ℂ) (t₁ : ℝ) (γ γ' : unitInterval → ℂ)
    (F F' : unitInterval → ℂ → ℂ) (Φ Φ' : ℂ → ℂ),
    (∀ t : ℂ, ‖t‖ < ρ → HasSum (fun m => M m * t ^ m) (G t)) ∧ ‖t₀‖ < ρ ∧ 0 < t₁ ∧
    Continuous γ ∧ Continuous γ' ∧ γ 0 = t₀ ∧ γ' 0 = t₀ ∧ γ 1 = (t₁ : ℂ) ∧ γ' 1 = (t₁ : ℂ) ∧
    Monodromy.IsContinuation γ F ∧ Monodromy.IsContinuation γ' F' ∧
    F 0 =ᶠ[𝓝 t₀] G ∧ F' 0 =ᶠ[𝓝 t₀] G ∧
    (∀ x : ℝ, 0 < x → x ≤ t₁ → AnalyticAt ℂ Φ (x : ℂ) ∧ AnalyticAt ℂ Φ' (x : ℂ)) ∧
    Φ =ᶠ[𝓝 (t₁ : ℂ)] F 1 ∧ Φ' =ᶠ[𝓝 (t₁ : ℂ)] F' 1 ∧
    ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), Δ t = Φ (t : ℂ) - Φ' (t : ℂ)

/-- `Δ ∈ 𝒱_n`: a difference of two branches for a presentation of dimension at most `n`. -/
def InV (n : ℕ) (Δ : ℝ → ℂ) : Prop := ∃ M : ℕ → ℂ, HasPres n M ∧ VarOf M Δ

/-- `Δ ∈ 2πi ℐ_{n-1}` over the parameters `k`, the zero space when `n = 0`. -/
def InTwoPiIK (k : Set ℝ) : ℕ → (ℝ → ℂ) → Prop
  | 0, Δ => ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), Δ t = 0
  | q + 1, Δ => ∃ P : ℝ → ℂ, InIK k q P ∧ ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), Δ t = 2 * Real.pi * I * P t

/-- `Δ ∈ 2πi ℐ_{n-1}`, the zero space when `n = 0`. -/
def InTwoPiI (n : ℕ) (Δ : ℝ → ℂ) : Prop := InTwoPiIK ∅ n Δ

/-- **The geometric inclusion of Theorem A**, `𝒱_n ⊆ 2πi ℐ_{n-1}`.  Proved for every `n` in
`Families/LiftProof.lean` (`LiftProof.varInclusion_all`), which imports this file. -/
def VarInclusion (n : ℕ) : Prop := ∀ Δ : ℝ → ℂ, InV n Δ → InTwoPiI n Δ

/-- The positive circuit about `a` of radius `r`, based at `a - r`. -/
def circA (a r : ℝ) (s : unitInterval) : ℂ :=
  (a : ℂ) - r * exp (2 * Real.pi * I * ((s : ℝ) : ℂ))

/-! ## The Mellin side (interface between the analytic and the semialgebraic halves of Prop. 3.2) -/

/-- The truncated Mellin transform `∫_0^ε r^{w-β-1} P(r) dr`. -/
def mellinTr (P : ℝ → ℂ) (β : ℚ) (ε : ℝ) (w : ℝ) : ℂ :=
  ∫ r in Ioo (0 : ℝ) ε, ((r ^ (w - (β : ℝ) - 1) : ℝ) : ℂ) * P r

/-- The polar part `Σ_{j ≤ J} A_j (-1)^j j! / w^{j+1}`. -/
def polarPart (A : ℕ → ℂ) (J : ℕ) (w : ℝ) : ℂ :=
  ∑ j ∈ Finset.range (J + 1), A j * ((-1) ^ j * (j.factorial : ℂ)) / (w : ℂ) ^ (j + 1)

/-- The truncated Mellin transform of `P` at exponent `β` continues to `H/D₂` on `(0, ∞)`
(`D₂ ∈ ℚ[w]`, `D₂(0) ≠ 0`, `H` real-analytic) and has polar part `polarPart A J` at `0+`. -/
def MellinSide (P : ℝ → ℂ) (β : ℚ) (A : ℕ → ℂ) (J : ℕ) : Prop :=
  ∀ (ε : ℝ) (L : ℕ), 0 < ε → AEStronglyMeasurable P (volume.restrict (Ioo (0 : ℝ) ε)) →
    IntegrableOn (fun r : ℝ => r ^ L * ‖P r‖) (Ioo (0 : ℝ) ε) →
    ∃ (w₁ : ℝ) (D₂ : Polynomial ℚ) (H : ℝ → ℂ), D₂.coeff 0 ≠ 0 ∧ AnalyticOnNhd ℝ H (Ioi 0) ∧
      (∀ w : ℝ, w₁ ≤ w →
        (D₂.map (algebraMap ℚ ℂ)).eval (w : ℂ) * mellinTr P β ε w = H w) ∧
      (fun w : ℝ => H w / (D₂.map (algebraMap ℚ ℂ)).eval (w : ℂ) - polarPart A J w)
        =O[𝓝[>] (0 : ℝ)] fun _ : ℝ => (1 : ℝ)

end SemialgMoments.ArithVar
