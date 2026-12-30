module

public import Mathlib.Analysis.Meromorphic.Basic
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import Mathlib.FieldTheory.LinearDisjoint
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.Analysis.CStarAlgebra.Classes

/-!
# Monodromy, integration variables and diagonals of moment series

The headline theorems of the paper in `paper/`, with the definitions needed to state them. Only
Mathlib is used.

Semialgebraic sets and functions are taken over the field of real algebraic numbers
`algebraicClosure ℚ ℝ`, and `ℚ̄ = algebraicClosure ℚ ℂ`. Integrals are Mathlib's Bochner integrals
for Lebesgue measure on `Fin n → ℝ`. The paper integrates over cubes `[0,1]^p`; integrals over `ℝ^p`
give the same class of sequences (paper, Section 1), and are used here.
-/

open MeasureTheory Filter Topology
open scoped PowerSeries

@[expose] public section

namespace VariationMoments

/-! ## Semialgebraic data over the real algebraic numbers -/

/-- The field of real algebraic numbers. -/
noncomputable abbrev RealAlg : IntermediateField ℚ ℝ := algebraicClosure ℚ ℝ

/-- The field `ℚ̄` of algebraic numbers, inside `ℂ`. -/
noncomputable abbrev Qbar : IntermediateField ℚ ℂ := algebraicClosure ℚ ℂ

/-- A sign condition on `x`: `P(x) > 0` for `(P, true)`, and `P(x) ≤ 0` for `(P, false)`. -/
def SignCond {n : ℕ} (x : Fin n → ℝ) (t : MvPolynomial (Fin n) RealAlg × Bool) : Prop :=
  if t.2 then 0 < MvPolynomial.aeval x t.1 else MvPolynomial.aeval x t.1 ≤ 0

/-- `A ⊆ ℝⁿ` is semialgebraic: a finite union of finite intersections of sets `{P > 0}` and
`{P ≤ 0}`, where the `P` are polynomials with real algebraic coefficients. -/
def SemialgSet {n : ℕ} (A : Set (Fin n → ℝ)) : Prop :=
  ∃ region : List (List (MvPolynomial (Fin n) RealAlg × Bool)),
    A = ⋃ clause ∈ region, {x | ∀ t ∈ clause, SignCond x t}

/-- `f : ℝⁿ → ℂ` is semialgebraic: its graph `{(x, Re f(x), Im f(x))} ⊆ ℝⁿ⁺²` is. -/
def SemialgFun {n : ℕ} (f : (Fin n → ℝ) → ℂ) : Prop :=
  SemialgSet {y : Fin (n + 2) → ℝ |
    y (Fin.natAdd n 0) = (f fun i => y (Fin.castAdd 2 i)).re ∧
    y (Fin.natAdd n 1) = (f fun i => y (Fin.castAdd 2 i)).im}

/-- A finite family of semialgebraic observables `f_i` and densities `g_i` on `ℝ^{N_i}` such that
every `f_i^m g_i` is integrable. Here `ℝ⁰` is a point of mass `1`. -/
structure SemialgPair where
  /-- the number of terms -/
  r : ℕ
  /-- the dimensions `N_i` -/
  N : Fin r → ℕ
  /-- the observables `f_i` -/
  f : ∀ i, (Fin (N i) → ℝ) → ℂ
  /-- the densities `g_i` -/
  g : ∀ i, (Fin (N i) → ℝ) → ℂ
  semialg_f : ∀ i, SemialgFun (f i)
  semialg_g : ∀ i, SemialgFun (g i)
  integrable : ∀ i (m : ℕ), Integrable (fun x => f i x ^ m * g i x)

/-- The moments `M_m = Σ_i ∫ f_i^m g_i dx`. -/
noncomputable def SemialgPair.moment (P : SemialgPair) (m : ℕ) : ℂ :=
  ∑ i, ∫ x, P.f i x ^ m * P.g i x

/-- **Presentations.** `M` has a presentation of dimension at most `n`: it is the moment sequence
of semialgebraic data in at most `n` real variables. -/
def HasPres (n : ℕ) (M : ℕ → ℂ) : Prop :=
  ∃ P : SemialgPair, (∀ i, P.N i ≤ n) ∧ ∀ m, P.moment m = M m

/-- `mdim(M)`: the least dimension of a presentation of `M`, and `⊤` if there is none. -/
noncomputable def mdim (M : ℕ → ℂ) : ℕ∞ := ⨅ n ∈ {n : ℕ | HasPres n M}, (n : ℕ∞)

/-! ## Integrals in a given number of variables -/

/-- `r` is an absolutely convergent integral of a real semialgebraic function of `n` variables. -/
def IsSAIntegral (n : ℕ) (r : ℝ) : Prop :=
  ∃ f : (Fin n → ℝ) → ℝ, SemialgFun (fun x => (f x : ℂ)) ∧ Integrable f ∧ ∫ x, f x = r

/-- `𝒮_d`: the `ℚ̄`-span of the absolutely convergent integrals of semialgebraic functions in at
most `d` real variables. Its union over `d` is the ring of periods of Kontsevich and Zagier. -/
noncomputable def saSpan (d : ℕ) : Submodule Qbar ℂ :=
  Submodule.span Qbar (Complex.ofReal '' {r : ℝ | ∃ n ≤ d, IsSAIntegral n r})

/-- The level `ℓ(A) = min {q : A ∈ 𝒮_q}`, and `⊤` if there is none. -/
noncomputable def level (A : ℂ) : ℕ∞ := ⨅ q ∈ {q : ℕ | A ∈ saSpan q}, (q : ℕ∞)

/-- The ring `𝒫` of periods of Kontsevich and Zagier, as the union of the spaces `𝒮_d`. -/
noncomputable def periods : Submodule Qbar ℂ := ⨆ d, saSpan d

/-- `P(r) = ∫ K(r, x) dx` for all small `r > 0`, with `K` semialgebraic on `ℝ × ℝ^q` and every
small positive fibre absolutely integrable. -/
def ParamRep (q : ℕ) (K : (Fin (q + 1) → ℝ) → ℂ) (P : ℝ → ℂ) : Prop :=
  SemialgFun K ∧ ∀ᶠ r in 𝓝[>] (0 : ℝ),
    Integrable (fun x : Fin q → ℝ => K (Fin.cons r x)) ∧ P r = ∫ x, K (Fin.cons r x)

/-- `Δ ∈ 2πi ℐ_{n-1}` (as a germ at `0+`), and the zero space when `n = 0`. -/
def InTwoPiI : ℕ → (ℝ → ℂ) → Prop
  | 0, Δ => ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), Δ t = 0
  | q + 1, Δ => ∃ (K : (Fin (q + 1) → ℝ) → ℂ) (P : ℝ → ℂ), ParamRep q K P ∧
      ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), Δ t = 2 * Real.pi * Complex.I * P t

/-! ## Analytic continuation and branches -/

/-- `F` is an analytic continuation along `γ`: each `F t` is holomorphic at `γ t`, and for `s`
close to `t` the germ of `F s` at `γ s` is that of `F t`. -/
structure IsContinuation (γ : unitInterval → ℂ) (F : unitInterval → ℂ → ℂ) : Prop where
  analyticAt : ∀ t, AnalyticAt ℂ (F t) (γ t)
  locally_eq : ∀ t, ∀ᶠ s in 𝓝 t, F s =ᶠ[𝓝 (γ s)] F t

/-- `Δ` is (the germ on `0 < t ≪ 1` of) a difference of two branches of `G(t) = Σ M_m t^m` on the
positive ray: the series converges on a disc `‖t‖ < ρ`; from a point `t₀` of that disc the germ of
`G` is continued along two paths `γ, γ'` to a common point `t₁ > 0`; both end germs continue
analytically down the segment `(0, t₁]` (to `Φ`, `Φ'`), and `Δ = Φ - Φ'` near `0+`. -/
def VarOf (M : ℕ → ℂ) (Δ : ℝ → ℂ) : Prop :=
  ∃ (G : ℂ → ℂ) (ρ : ℝ) (t₀ : ℂ) (t₁ : ℝ) (γ γ' : unitInterval → ℂ)
    (F F' : unitInterval → ℂ → ℂ) (Φ Φ' : ℂ → ℂ),
    (∀ t : ℂ, ‖t‖ < ρ → HasSum (fun m => M m * t ^ m) (G t)) ∧ ‖t₀‖ < ρ ∧ 0 < t₁ ∧
    Continuous γ ∧ Continuous γ' ∧ γ 0 = t₀ ∧ γ' 0 = t₀ ∧ γ 1 = (t₁ : ℂ) ∧ γ' 1 = (t₁ : ℂ) ∧
    IsContinuation γ F ∧ IsContinuation γ' F' ∧
    F 0 =ᶠ[𝓝 t₀] G ∧ F' 0 =ᶠ[𝓝 t₀] G ∧
    (∀ x : ℝ, 0 < x → x ≤ t₁ → AnalyticAt ℂ Φ (x : ℂ) ∧ AnalyticAt ℂ Φ' (x : ℂ)) ∧
    Φ =ᶠ[𝓝 (t₁ : ℂ)] F 1 ∧ Φ' =ᶠ[𝓝 (t₁ : ℂ)] F' 1 ∧
    ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), Δ t = Φ (t : ℂ) - Φ' (t : ℂ)

/-- `Δ ∈ 𝒱_n`: a difference of two branches on the positive ray of the generating function of a
presentation of dimension at most `n`. -/
def InV (n : ℕ) (Δ : ℝ → ℂ) : Prop := ∃ M : ℕ → ℂ, HasPres n M ∧ VarOf M Δ

/-! ## Expansions -/

/-- A convergent expansion `Δ(r) = Σ_{j ≤ J} (log r)^j r^{k₀/e} g_j(r^{1/e})` near `0+`, with each
`g_j` holomorphic at `0`: the coefficient of each `(log r)^j` is a convergent Laurent series in
`r^{1/e}`. -/
structure ConvExp (Δ : ℝ → ℂ) (e : ℕ) (k₀ : ℤ) (J : ℕ) (g : ℕ → ℂ → ℂ) : Prop where
  pos : 0 < e
  an : ∀ j, AnalyticAt ℂ (g j) 0
  eq : ∀ᶠ r in 𝓝[>] (0 : ℝ), Δ r = ∑ j ∈ Finset.range (J + 1),
    ((Real.log r : ℝ) : ℂ) ^ j * ((r ^ ((k₀ : ℝ) / (e : ℝ)) : ℝ) : ℂ) *
      g j ((r ^ ((1 : ℝ) / (e : ℝ)) : ℝ) : ℂ)

/-- The coefficient of `r^{k/e} (log r)^j` in a convergent expansion. -/
noncomputable def convCoeff (g : ℕ → ℂ → ℂ) (k₀ : ℤ) (k : ℤ) (j : ℕ) : ℂ :=
  if k₀ ≤ k then iteratedDeriv (k - k₀).toNat (g j) 0 / ((k - k₀).toNat.factorial : ℂ) else 0

/-- `c ∈ π 𝒮_{n-1-j}`, with the convention that this space is `0` for `j ≥ n`. -/
def PiSA (n j : ℕ) (c : ℂ) : Prop :=
  c = 0 ∨ (j < n ∧ ∃ a ∈ saSpan (n - 1 - j), c = (Real.pi : ℂ) * a)

/-- A finite sum `Σ_{(β, j) ∈ T} c_{β,j} r^β (log r)^j` on `r > 0`. -/
noncomputable def nilssonSum (T : Finset (ℚ × ℕ)) (c : ℚ × ℕ → ℂ) (r : ℝ) : ℂ :=
  ∑ p ∈ T, c p * ((r ^ ((p.1 : ℚ) : ℝ) : ℝ) : ℂ) * ((Real.log r : ℝ) : ℂ) ^ p.2

/-! ## Monodromy -/

/-- The germ `u` at `a` continues along the path `γ` from `a` to `b`, ending with the germ `v`. -/
def ContinuesTo {a b : ℂ} (γ : Path a b) (u : Germ (𝓝 a) ℂ) (v : Germ (𝓝 b) ℂ) : Prop :=
  ∃ F : unitInterval → ℂ → ℂ, IsContinuation γ F ∧
    ((F 0 : ℂ → ℂ) : Germ (𝓝 a) ℂ) = u ∧ ((F 1 : ℂ → ℂ) : Germ (𝓝 b) ℂ) = v

/-- The germ `u` at `a` continues along every path in `ℂ ∖ S` which starts at `a`. -/
def ContinuesOff (S : Set ℂ) {a : ℂ} (u : Germ (𝓝 a) ℂ) : Prop :=
  ∀ (b : ℂ) (γ : Path a b), (∀ s, γ s ∉ S) → ∃ v, ContinuesTo γ u v

/-- `V`: the complex span of the continuations of `u` along the loops at `a` in `ℂ ∖ S`. -/
noncomputable def branchSpan (S : Set ℂ) {a : ℂ} (u : Germ (𝓝 a) ℂ) : Submodule ℂ (Germ (𝓝 a) ℂ) :=
  Submodule.span ℂ {v | ∃ γ : Path a a, (∀ s, γ s ∉ S) ∧ ContinuesTo γ u v}

/-- `W`: the complex span of the differences `γu - u` over the loops `γ` at `a` in `ℂ ∖ S`. -/
noncomputable def diffSpan (S : Set ℂ) {a : ℂ} (u : Germ (𝓝 a) ℂ) : Submodule ℂ (Germ (𝓝 a) ℂ) :=
  Submodule.span ℂ {w | ∃ γ : Path a a, (∀ s, γ s ∉ S) ∧ ∃ v, ContinuesTo γ u v ∧ w = v - u}

/-- `U` is stable under continuation along the loops at `a` in `ℂ ∖ S` (monodromy invariant). -/
def IsMonodromyInvariant (S : Set ℂ) {a : ℂ} (U : Submodule ℂ (Germ (𝓝 a) ℂ)) : Prop :=
  ∀ γ : Path a a, (∀ s, γ s ∉ S) → ∀ u ∈ U, ∀ v, ContinuesTo γ u v → v ∈ U

/-- The germ at `τ` of the generating function `G(t) = Σ M_m t^m`. -/
noncomputable def genGerm (M : ℕ → ℂ) (τ : ℂ) : Germ (𝓝 τ) ℂ :=
  ((fun z : ℂ => ∑' m, M m * z ^ m : ℂ → ℂ) : Germ (𝓝 τ) ℂ)

/-! ## Moment series of polynomials and diagonals -/

/-- The moments `∫_{[0,1]^n} f^m h dx` of complex polynomials. -/
noncomputable def cubeMoment (n : ℕ) (f h : MvPolynomial (Fin n) ℂ) (m : ℕ) : ℂ :=
  ∫ x in Set.Icc (0 : Fin n → ℝ) 1,
    (MvPolynomial.eval (fun i => (x i : ℂ)) f) ^ m * MvPolynomial.eval (fun i => (x i : ℂ)) h

/-- The moment series `G_{f,h}(t) = Σ_m t^m ∫_{[0,1]^n} f^m h dx`. -/
noncomputable def momentSeries (n : ℕ) (f h : MvPolynomial (Fin n) ℂ) : ℂ⟦X⟧ :=
  PowerSeries.mk (cubeMoment n f h)

/-- The diagonal `D_{P/Q}(t) = Σ_m a_{(m,…,m)} t^m` of the Taylor expansion of `P/Q`. -/
noncomputable def diagSeries (n : ℕ) (P Q : MvPolynomial (Fin n) ℂ) : ℂ⟦X⟧ :=
  PowerSeries.mk fun m => MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm fun _ : Fin n => m)
    ((P : MvPowerSeries (Fin n) ℂ) * (Q : MvPowerSeries (Fin n) ℂ)⁻¹)

/-- The `e`-th derivative `d^e/dt^e` of a power series. -/
noncomputable def derivIter (e : ℕ) : ℂ⟦X⟧ → ℂ⟦X⟧ := (⇑(PowerSeries.derivative (R := ℂ)))^[e]

section Fields

variable {Ω : Type} [Field Ω] [CharZero Ω] [Algebra ℂ Ω] (emb : ℂ⟦X⟧ →ₐ[ℂ] Ω)

/-- `K = ℂ(t)` inside `Ω`. -/
noncomputable def Kt : IntermediateField ℂ Ω := IntermediateField.adjoin ℂ {emb PowerSeries.X}

/-- The moment series `G_{f,h}` and their derivatives. -/
def momGen : Set Ω :=
  {x | ∃ (n : ℕ) (f h : MvPolynomial (Fin n) ℂ) (e : ℕ), x = emb (derivIter e (momentSeries n f h))}

/-- The diagonals `D_R` and their derivatives. Every rational function regular at the origin is
`P/Q` with `Q(0) = 1`. -/
def diagGen : Set Ω :=
  {x | ∃ (n : ℕ) (P Q : MvPolynomial (Fin n) ℂ) (e : ℕ),
    MvPolynomial.constantCoeff Q = 1 ∧ x = emb (derivIter e (diagSeries n P Q))}

/-- The field `𝓜` generated over `K` by the moment series and their derivatives. -/
noncomputable def momentField : IntermediateField (Kt emb) Ω := IntermediateField.adjoin (Kt emb) (momGen emb)

/-- The field `𝓡` generated over `K` by the diagonals and their derivatives. -/
noncomputable def diagField : IntermediateField (Kt emb) Ω := IntermediateField.adjoin (Kt emb) (diagGen emb)

/-- The algebraic closure of `𝓡` in `Ω`, as an intermediate field over `K`. -/
noncomputable def diagFieldClosure : IntermediateField (Kt emb) Ω :=
  (algebraicClosure (diagField emb) Ω).restrictScalars (Kt emb)

end Fields

/-! ## The theorems -/

/-- **Theorem A** (variation as a parameter integral): `𝒱_n = 2πi ℐ_{n-1}` for `n ≥ 1`, and
`𝒱_0 = {0}`. A difference of two branches on the positive ray of the generating function of a
presentation in `n` variables is `2πi` times a parameter integral in `n - 1` variables, and every
such parameter integral arises. -/
theorem variation_eq (n : ℕ) (Δ : ℝ → ℂ) : InV n Δ ↔ InTwoPiI n Δ := by
  sorry

/-- **Theorem B** (coefficients): every `Δ ∈ 𝒱_n` has a convergent expansion
`Σ c_{β,j} t^β (log t)^j` with `c_{β,j} ∈ π 𝒮_{n-1-j}`. In particular `c_{β,j} = 0` for `j ≥ n`. -/
theorem variation_coefficients {n : ℕ} {Δ : ℝ → ℂ} (hΔ : InV n Δ) :
    ∃ (e : ℕ) (k₀ : ℤ) (J : ℕ) (g : ℕ → ℂ → ℂ), ConvExp Δ e k₀ J g ∧
      ∀ (k : ℤ) (j : ℕ), j ≤ J → PiSA n j (convCoeff g k₀ k j) := by
  sorry

/-- **Theorem B, converse and minimal dimension**: a nonzero finite sum `Σ c_{β,j} t^β (log t)^j`
is a difference of two branches for a presentation in `n` variables exactly when
`n ≥ 1 + j + ℓ(c_{β,j}/π)` for every nonzero coefficient. -/
theorem variation_finite_iff {n : ℕ} (T : Finset (ℚ × ℕ)) (c : ℚ × ℕ → ℂ)
    (hc : ∀ p ∈ T, c p ≠ 0) :
    InV n (nilssonSum T c) ↔ ∀ p ∈ T, (p.2 : ℕ∞) + 1 + level (c p / Real.pi) ≤ n := by
  sorry

/-- **Theorem C** (principal parts of the Mellin transform): let `ν = (f₀)_*(g μ)` be a finite
complex measure on `[0, B₀]` (an atom at `0` is allowed) whose moments have a presentation in at
most `n` variables. Then `∫_{(0, B₀]} u^w dν` continues to a meromorphic function on `ℂ`, holomorphic off a set of negative rationals
`-m/e`, and the coefficient of `(w - w₀)^{-h}` in its Laurent expansion at any `w₀` lies in
`𝒮_{n-h}`; in particular the poles have order at most `n`. -/
theorem mellin_principal_parts {n : ℕ} (P : SemialgPair) (hN : ∀ i, P.N i ≤ n) {α : Type}
    [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ] {f₀ : α → ℝ} (hf₀ : Measurable f₀)
    (hnn : ∀ᵐ x ∂μ, 0 ≤ f₀ x) {B₀ : ℝ} (hb : ∀ x, |f₀ x| ≤ B₀) {g : α → ℂ}
    (hg : Measurable g) {Bg : ℝ} (hgB : ∀ z, ‖g z‖ ≤ Bg)
    (hmom : ∀ m, P.moment m = ∫ x, g x * (f₀ x : ℂ) ^ m ∂μ) :
    ∃ (e : ℕ) (F : ℂ → ℂ), 0 < e ∧
      (∀ w : ℂ, 0 ≤ w.re → F w = ∫ x in {x | 0 < f₀ x}, g x * (f₀ x : ℂ) ^ w ∂μ) ∧
      (∀ w : ℂ, (∀ m : ℕ, 0 < m → w ≠ -((m : ℂ) / (e : ℂ))) → AnalyticAt ℂ F w) ∧
      MeromorphicOn F Set.univ ∧
      ∀ w₀ : ℂ, ∃ (Jo : ℕ) (A : ℕ → ℂ) (G : ℂ → ℂ), AnalyticAt ℂ G w₀ ∧
        (∀ h, A h ∈ saSpan (n - h)) ∧ (∀ h, n < h → A h = 0) ∧
        ∀ᶠ w in 𝓝 w₀, F w = (∑ j ∈ Finset.range Jo, A (j + 1) / (w - w₀) ^ (j + 1)) + G w := by
  sorry

/-- **Corollary recip** (shifted reciprocal powers): for distinct pairs `(a, d)` with `a ∈ ℚ_{>0}`,
`d ≥ 1`, and arbitrary nonzero complex `A_{a,d}`,
`mdim(Σ A_{a,d}/(m+a)^d) = max (d + ℓ(A_{a,d}))`. -/
theorem mdim_reciprocal (E : Finset (ℚ × ℕ)) (A : ℚ × ℕ → ℂ) (hE : ∀ p ∈ E, 0 < p.1 ∧ 1 ≤ p.2)
    (hA : ∀ p ∈ E, A p ≠ 0) :
    mdim (fun m : ℕ => ∑ p ∈ E, A p / ((m : ℂ) + ((p.1 : ℚ) : ℂ)) ^ p.2) =
      E.sup (fun p => (p.2 : ℕ∞) + level (A p)) := by
  sorry

/-- **Exact dimensions for powers of `π`**: `π^j/(m+a)^d` needs exactly `d + j` variables. -/
theorem mdim_pi_pow_reciprocal (j d : ℕ) (hd : 1 ≤ d) (a : ℚ) (ha : 0 < a) :
    mdim (fun m : ℕ => (Real.pi : ℂ) ^ j / ((m : ℂ) + (a : ℂ)) ^ d) = (d + j : ℕ) := by
  sorry

/-- **Level of `π^j ζ(3)^k`** (Corollary on levels): `ℓ(π^j ζ(3)^k) = j + 3k`; in particular
`ℓ(ζ(3)) = 3`. -/
theorem level_pi_pow_zeta_three_pow (j k : ℕ) :
    level ((Real.pi : ℂ) ^ j * riemannZeta 3 ^ k) = (j + 3 * k : ℕ) := by
  sorry

/-- **Exact dimensions with `ζ(3)`**: `π^j ζ(3)^k/(m+a)^d` needs exactly `d + j + 3k` variables;
for example `ζ(3)/(m+1)^2` needs five. -/
theorem mdim_pi_pow_zeta_three_pow_reciprocal (j k d : ℕ) (hd : 1 ≤ d) (a : ℚ) (ha : 0 < a) :
    mdim (fun m : ℕ => (Real.pi : ℂ) ^ j * riemannZeta 3 ^ k / ((m : ℂ) + (a : ℂ)) ^ d) =
      (d + j + 3 * k : ℕ) := by
  sorry

/-- **Corollary binom** (powers of central binomial coefficients and Catalan numbers): for
`k ≥ 1`, the sequence `π^r X_m^k`, with `X_m` the central binomial coefficient or the Catalan
number, has no presentation if `r < k`, and needs exactly `r` variables if `r ≥ k`. -/
theorem mdim_binomial (r k : ℕ) (hk : 1 ≤ k) :
    mdim (fun m => (Real.pi : ℂ) ^ r * (((2 * m).choose m : ℕ) : ℂ) ^ k) =
        (if r < k then ⊤ else (r : ℕ∞)) ∧
      mdim (fun m => (Real.pi : ℂ) ^ r * ((catalan m : ℕ) : ℂ) ^ k) =
        (if r < k then ⊤ else (r : ℕ∞)) := by
  sorry

/-- **Proposition continuation** (the hypotheses of Theorem D can be met): for every presentation,
the generating function converges on a disc `‖t‖ < ρ`, and there are a finite set `S` of algebraic
numbers containing `0` and `0 < τ < ρ` with `(0, τ] ∩ S = ∅` such that the germ of `G` at `τ`
continues along every path in `ℂ ∖ S`. -/
theorem exists_continuation_set {n : ℕ} {M : ℕ → ℂ} (hM : HasPres n M) :
    ∃ ρ > 0, (∀ t : ℂ, ‖t‖ < ρ → Summable (fun m => M m * t ^ m)) ∧
      ∃ S : Set ℂ, S.Finite ∧ (0 : ℂ) ∈ S ∧ (∀ s ∈ S, IsAlgebraic ℚ s) ∧
        ∃ τ : ℝ, 0 < τ ∧ τ < ρ ∧ (∀ r : ℝ, 0 < r → r ≤ τ → (r : ℂ) ∉ S) ∧
          ContinuesOff S (genGerm M τ) := by
  sorry

/-- **Theorem D** (branch representation): let a sequence of algebraic numbers, not all zero, have
a presentation, with generating function `G` converging on `‖t‖ < ρ`. Let `S` be a finite set
containing `0`, and `0 < τ < ρ` with `(0, τ] ∩ S = ∅`, such that the germ of `G` at `τ` continues
along every path in `ℂ ∖ S`. Let `V` be the span of the continuations of `G` along the loops at `τ`,
and `W` the span of the differences `γG - G`. Then `W ≠ V`, and every monodromy invariant proper
subspace of `V` is contained in `W`. -/
theorem branch_representation {n : ℕ} {M : ℕ → ℂ} (hM : HasPres n M)
    (halg : ∀ m, IsAlgebraic ℚ (M m)) (hM0 : ∃ m, M m ≠ 0) {ρ : ℝ}
    (hG : ∀ t : ℂ, ‖t‖ < ρ → Summable (fun m => M m * t ^ m)) {S : Set ℂ} (hS : S.Finite)
    (h0S : (0 : ℂ) ∈ S) {τ : ℝ} (hτ : 0 < τ) (hτρ : τ < ρ)
    (hray : ∀ r : ℝ, 0 < r → r ≤ τ → (r : ℂ) ∉ S) (hcont : ContinuesOff S (genGerm M τ)) :
    diffSpan S (genGerm M τ) ≠ branchSpan S (genGerm M τ) ∧
      ∀ U : Submodule ℂ (Germ (𝓝 (τ : ℂ)) ℂ), U ≤ branchSpan S (genGerm M τ) →
        IsMonodromyInvariant S U → U ≠ branchSpan S (genGerm M τ) →
          U ≤ diffSpan S (genGerm M τ) := by
  sorry

/-- **Corollary reducible**: in the situation of Theorem D, if the monodromy representation on `V`
is completely reducible, or if `G` is an algebraic function, then `G` is a rational function. -/
theorem rational_of_reducible {n : ℕ} {M : ℕ → ℂ} (hM : HasPres n M)
    (halg : ∀ m, IsAlgebraic ℚ (M m)) {ρ : ℝ}
    (hG : ∀ t : ℂ, ‖t‖ < ρ → Summable (fun m => M m * t ^ m)) {S : Set ℂ} (hS : S.Finite)
    (h0S : (0 : ℂ) ∈ S) {τ : ℝ} (hτ : 0 < τ) (hτρ : τ < ρ)
    (hray : ∀ r : ℝ, 0 < r → r ≤ τ → (r : ℂ) ∉ S) (hcont : ContinuesOff S (genGerm M τ))
    (hred : (∀ U : Submodule ℂ (Germ (𝓝 (τ : ℂ)) ℂ), U ≤ branchSpan S (genGerm M τ) →
        IsMonodromyInvariant S U → ∃ C : Submodule ℂ (Germ (𝓝 (τ : ℂ)) ℂ),
          C ≤ branchSpan S (genGerm M τ) ∧ IsMonodromyInvariant S C ∧ U ⊓ C = ⊥ ∧
            U ⊔ C = branchSpan S (genGerm M τ)) ∨
      ∃ p : Polynomial (Polynomial ℂ), p ≠ 0 ∧ ∀ᶠ z in 𝓝 (τ : ℂ),
        (p.map (Polynomial.evalRingHom z)).eval (∑' m, M m * z ^ m) = 0) :
    ∃ A B : Polynomial ℂ, B ≠ 0 ∧ ∀ᶠ z in 𝓝 (τ : ℂ), B.eval z * (∑' m, M m * z ^ m) = A.eval z := by
  sorry

/-- **Theorem D′** (Theorem D beyond algebraic moments): the conclusion of Theorem D holds for
every sequence, not all zero, which has a presentation and generates a field `ℚ(M_0, M_1, …)`
containing no nonzero element of `π 𝒫`, where `𝒫` is the ring of periods. Sequences of algebraic
numbers satisfy this hypothesis, since `1/π` is not a period. -/
theorem branch_representation_gen {n : ℕ} {M : ℕ → ℂ} (hM : HasPres n M)
    (hpi : ∀ c ∈ IntermediateField.adjoin ℚ (Set.range M), ∀ p ∈ periods,
      c = (Real.pi : ℂ) * p → c = 0) (hM0 : ∃ m, M m ≠ 0) {ρ : ℝ}
    (hG : ∀ t : ℂ, ‖t‖ < ρ → Summable (fun m => M m * t ^ m)) {S : Set ℂ} (hS : S.Finite)
    (h0S : (0 : ℂ) ∈ S) {τ : ℝ} (hτ : 0 < τ) (hτρ : τ < ρ)
    (hray : ∀ r : ℝ, 0 < r → r ≤ τ → (r : ℂ) ∉ S) (hcont : ContinuesOff S (genGerm M τ)) :
    diffSpan S (genGerm M τ) ≠ branchSpan S (genGerm M τ) ∧
      ∀ U : Submodule ℂ (Germ (𝓝 (τ : ℂ)) ℂ), U ≤ branchSpan S (genGerm M τ) →
        IsMonodromyInvariant S U → U ≠ branchSpan S (genGerm M τ) →
          U ≤ diffSpan S (genGerm M τ) := by
  sorry

/-- **Corollary reducible beyond algebraic moments** (Theorem D′): in the situation of
Theorem D′, if the monodromy representation on `V` is completely reducible, or if `G` is an
algebraic function, then `G` is a rational function. -/
theorem rational_of_reducible_gen {n : ℕ} {M : ℕ → ℂ} (hM : HasPres n M)
    (hpi : ∀ c ∈ IntermediateField.adjoin ℚ (Set.range M), ∀ p ∈ periods,
      c = (Real.pi : ℂ) * p → c = 0) {ρ : ℝ}
    (hG : ∀ t : ℂ, ‖t‖ < ρ → Summable (fun m => M m * t ^ m)) {S : Set ℂ} (hS : S.Finite)
    (h0S : (0 : ℂ) ∈ S) {τ : ℝ} (hτ : 0 < τ) (hτρ : τ < ρ)
    (hray : ∀ r : ℝ, 0 < r → r ≤ τ → (r : ℂ) ∉ S) (hcont : ContinuesOff S (genGerm M τ))
    (hred : (∀ U : Submodule ℂ (Germ (𝓝 (τ : ℂ)) ℂ), U ≤ branchSpan S (genGerm M τ) →
        IsMonodromyInvariant S U → ∃ C : Submodule ℂ (Germ (𝓝 (τ : ℂ)) ℂ),
          C ≤ branchSpan S (genGerm M τ) ∧ IsMonodromyInvariant S C ∧ U ⊓ C = ⊥ ∧
            U ⊔ C = branchSpan S (genGerm M τ)) ∨
      ∃ p : Polynomial (Polynomial ℂ), p ≠ 0 ∧ ∀ᶠ z in 𝓝 (τ : ℂ),
        (p.map (Polynomial.evalRingHom z)).eval (∑' m, M m * z ^ m) = 0) :
    ∃ A B : Polynomial ℂ, B ≠ 0 ∧ ∀ᶠ z in 𝓝 (τ : ℂ), B.eval z * (∑' m, M m * z ^ m) = A.eval z := by
  sorry

/-- **Theorem E** (separation from diagonals): the field `𝓜` generated over `K = ℂ(t)` by the
moment series of complex polynomials on cubes and their derivatives is linearly disjoint over `K`
from the algebraic closure of the field `𝓡` generated by the diagonals of rational functions and
their derivatives; and `K` is algebraically closed in `𝓜`. Here `ℂ⟦t⟧` is embedded in any field
`Ω` of characteristic `0`, for example an algebraic closure of `ℂ((t))`. -/
theorem separation_from_diagonals {Ω : Type} [Field Ω] [CharZero Ω] [Algebra ℂ Ω]
    (emb : ℂ⟦X⟧ →ₐ[ℂ] Ω) (hemb : Function.Injective emb) :
    (momentField emb).LinearDisjoint (diagFieldClosure emb) ∧
      ∀ u ∈ momentField emb, IsAlgebraic (Kt emb) u → u ∈ (⊥ : IntermediateField (Kt emb) Ω) := by
  sorry

/-- **Corollary transc**: (1) every element of `𝓜` is either in `K` or transcendental over `𝓡`;
(2) elements of `𝓜` algebraically independent over `K` stay algebraically independent over the
algebraic closure of `𝓡`; (3) a diagonal (or a derivative of one) which lies in `𝓜` is a
rational function. -/
theorem transcendence_over_diagonals {Ω : Type} [Field Ω] [CharZero Ω] [Algebra ℂ Ω]
    (emb : ℂ⟦X⟧ →ₐ[ℂ] Ω) (hemb : Function.Injective emb) :
    (∀ u ∈ momentField emb, IsAlgebraic (diagField emb) u →
        u ∈ (⊥ : IntermediateField (Kt emb) Ω)) ∧
      (∀ {ι : Type} {x : ι → Ω}, (∀ i, x i ∈ momentField emb) →
        AlgebraicIndependent (Kt emb) x → AlgebraicIndependent (diagFieldClosure emb) x) ∧
      ∀ x ∈ diagGen emb, x ∈ momentField emb → x ∈ (⊥ : IntermediateField (Kt emb) Ω) := by
  sorry

end VariationMoments
