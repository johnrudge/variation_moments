module

public import Mathlib.Analysis.Meromorphic.Basic
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import Mathlib.FieldTheory.LinearDisjoint
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.Analysis.CStarAlgebra.Classes
public import SemialgMoments.Families.ThmAUncond
public import SemialgMoments.Families.CoreMProof
public import SemialgMoments.Families.ThmBCirc
public import SemialgMoments.Families.ThmCW
public import SemialgMoments.Families.Unconditional
public import SemialgMoments.Families.RaysN3
public import SemialgMoments.New.BinomDim
public import SemialgMoments.Families.PiLevel
public import SemialgMoments.Families.AtomHypR
public import SemialgMoments.Families.BranchGerm
public import SemialgMoments.Bridge
public import SemialgMoments.New.LevelProducts
public import SemialgMoments.Families.ContinuationPath
public import SemialgMoments.Families.ThmCAtom

/-!
# Monodromy, integration variables and diagonals of moment series: proved solution

The definitions and statements are those of `Challenge.lean`, word for word. Comparator checks that
they agree and that only the permitted axioms are used. The section *Comparison* identifies the
definitions with those of `SemialgMoments/`, for which the theorems are proved.

The headline theorems of the paper in `paper/`, with the definitions needed to state them.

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

/-! ## Comparison with the definitions of `SemialgMoments/` -/

section Comparison

/-! The definitions of the section *Fields* (`cubeMoment`, `momentSeries`, `diagSeries`, `derivIter`,
`Kt`, `momGen`, `diagGen`, `momentField`, `diagField`, `diagFieldClosure`) unfold to those of
`SemialgMoments/ThmE/Concrete.lean` (they are definitionally equal), so they need no comparison
lemma: the proofs below apply the theorems about the definitions of that file directly. -/

theorem signCond_iff {n : ℕ} (x : Fin n → ℝ) (t : MvPolynomial (Fin n) RealAlg × Bool) :
    SignCond x t ↔ Problem26.KZ.SignCond x t := by
  have h : MvPolynomial.aeval x t.1 = Problem26.KZ.ev t.1 x := by
    simp [Problem26.KZ.ev, MvPolynomial.aeval_def, MvPolynomial.eval_map]
  unfold SignCond Problem26.KZ.SignCond
  rw [h]

theorem semialgSet_iff' {n : ℕ} {A : Set (Fin n → ℝ)} :
    SemialgSet A ↔ SemialgMoments.SemialgSet A := by
  have hD : ∀ region : List (List (MvPolynomial (Fin n) RealAlg × Bool)),
      (⋃ clause ∈ region, {x | ∀ t ∈ clause, SignCond x t}) = Problem26.KZ.Domain region := by
    intro region
    unfold Problem26.KZ.Domain
    simp only [signCond_iff]
  unfold SemialgSet SemialgMoments.SemialgSet
  simp only [hD]

theorem semialgFun_iff' {n : ℕ} {f : (Fin n → ℝ) → ℂ} :
    SemialgFun f ↔ SemialgMoments.SemialgFun f := semialgSet_iff'

theorem semialgFun_iff_SA {n : ℕ} {f : (Fin n → ℝ) → ℂ} :
    SemialgFun f ↔ OAI.NumberTheory.Transcendence.Geo.SA ∅ f :=
  semialgFun_iff'.trans SemialgMoments.semialgFun_iff

/-- The same data, as a pair of `SemialgMoments/Defs.lean`. -/
def SemialgPair.toP (P : SemialgPair) : SemialgMoments.SemialgPair :=
  ⟨P.r, P.N, P.f, P.g, fun i => semialgFun_iff'.1 (P.semialg_f i),
    fun i => semialgFun_iff'.1 (P.semialg_g i), P.integrable⟩

/-- The inverse of `SemialgPair.toP`. -/
def SemialgPair.ofP (P : SemialgMoments.SemialgPair) : SemialgPair :=
  ⟨P.r, P.N, P.f, P.g, fun i => semialgFun_iff'.2 (P.semialg_f i),
    fun i => semialgFun_iff'.2 (P.semialg_g i), P.integrable⟩

theorem hasPres_iff {n : ℕ} {M : ℕ → ℂ} : HasPres n M ↔ SemialgMoments.ArithVar.HasPres n M :=
  ⟨fun ⟨P, hN, hM⟩ => ⟨P.toP, hN, hM⟩, fun ⟨P, hN, hM⟩ => ⟨SemialgPair.ofP P, hN, hM⟩⟩

theorem mdim_eq (M : ℕ → ℂ) : mdim M = SemialgMoments.ArithVar.mdim M := by
  unfold mdim SemialgMoments.ArithVar.mdim
  simp only [Set.mem_ofPred_eq, hasPres_iff]

theorem isSAIntegral_iff {n : ℕ} {r : ℝ} : IsSAIntegral n r ↔ SemialgMoments.IsSARealIn n r := by
  unfold IsSAIntegral SemialgMoments.IsSARealIn
  refine exists_congr fun f => and_congr_left' ?_
  rw [semialgFun_iff_SA]
  exact ⟨fun h => by simpa using OAI.NumberTheory.Transcendence.Geo.SA.re h,
    fun h => OAI.NumberTheory.Transcendence.Geo.SA.ofReal h⟩

theorem saSpan_eq (d : ℕ) : saSpan d = SemialgMoments.saSpan d := by
  unfold saSpan SemialgMoments.saSpan
  simp only [isSAIntegral_iff]

theorem level_eq (A : ℂ) : level A = SemialgMoments.ArithVar.ell A := by
  unfold level SemialgMoments.ArithVar.ell
  simp only [saSpan_eq]

theorem paramRep_iff {q : ℕ} {K : (Fin (q + 1) → ℝ) → ℂ} {P : ℝ → ℂ} :
    ParamRep q K P ↔ SemialgMoments.ArithVar.ParamRep q K P :=
  ⟨fun h => ⟨semialgFun_iff_SA.1 h.1, h.2⟩, fun h => ⟨semialgFun_iff_SA.2 h.sa, h.ev⟩⟩

theorem inTwoPiI_iff {n : ℕ} {Δ : ℝ → ℂ} : InTwoPiI n Δ ↔ SemialgMoments.ArithVar.InTwoPiI n Δ := by
  rcases n with _ | q
  · exact Iff.rfl
  · exact ⟨fun ⟨K, P, hK, h⟩ => ⟨P, ⟨K, paramRep_iff.1 hK⟩, h⟩,
      fun ⟨P, ⟨K, hK⟩, h⟩ => ⟨K, P, paramRep_iff.2 hK, h⟩⟩

theorem isContinuation_iff {γ : unitInterval → ℂ} {F : unitInterval → ℂ → ℂ} :
    IsContinuation γ F ↔ SemialgMoments.Monodromy.IsContinuation γ F :=
  ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩

theorem varOf_iff {M : ℕ → ℂ} {Δ : ℝ → ℂ} : VarOf M Δ ↔ SemialgMoments.ArithVar.VarOf M Δ := by
  unfold VarOf SemialgMoments.ArithVar.VarOf
  simp only [isContinuation_iff]

theorem inV_iff {n : ℕ} {Δ : ℝ → ℂ} : InV n Δ ↔ SemialgMoments.ArithVar.InV n Δ := by
  unfold InV SemialgMoments.ArithVar.InV
  simp only [hasPres_iff, varOf_iff]

theorem convExp_iff {Δ : ℝ → ℂ} {e : ℕ} {k₀ : ℤ} {J : ℕ} {g : ℕ → ℂ → ℂ} :
    ConvExp Δ e k₀ J g ↔ SemialgMoments.ArithVar.ConvExp Δ e k₀ J g :=
  ⟨fun h => ⟨h.1, h.2, h.3⟩, fun h => ⟨h.1, h.2, h.3⟩⟩

theorem piSA_iff {n j : ℕ} {c : ℂ} : PiSA n j c ↔ SemialgMoments.FiltVar.piSA n j c := by
  unfold PiSA SemialgMoments.FiltVar.piSA
  simp only [saSpan_eq]


theorem continuesTo_iff {a b : ℂ} (γ : Path a b) (u : Germ (𝓝 a) ℂ) (v : Germ (𝓝 b) ℂ) :
    ContinuesTo γ u v ↔ SemialgMoments.ThmE.Analytic.GContTo γ u v := by
  unfold ContinuesTo SemialgMoments.ThmE.Analytic.GContTo
  simp only [isContinuation_iff]

theorem continuesOff_iff (S : Set ℂ) {a : ℂ} (u : Germ (𝓝 a) ℂ) :
    ContinuesOff S u ↔ SemialgMoments.ThmE.Analytic.GContOff S u := by
  unfold ContinuesOff SemialgMoments.ThmE.Analytic.GContOff
  simp only [continuesTo_iff]

theorem branchSpan_eq (S : Set ℂ) {a : ℂ} (u : Germ (𝓝 a) ℂ) :
    branchSpan S u = SemialgMoments.ThmE.Analytic.GBranch S u := by
  unfold branchSpan SemialgMoments.ThmE.Analytic.GBranch
  simp only [continuesTo_iff]

theorem diffSpan_eq (S : Set ℂ) {a : ℂ} (u : Germ (𝓝 a) ℂ) :
    diffSpan S u = SemialgMoments.ThmE.Analytic.GDiff S u := by
  unfold diffSpan SemialgMoments.ThmE.Analytic.GDiff
  simp only [continuesTo_iff]

theorem isMonodromyInvariant_iff (S : Set ℂ) {a : ℂ} (U : Submodule ℂ (Germ (𝓝 a) ℂ)) :
    IsMonodromyInvariant S U ↔ SemialgMoments.ThmE.Analytic.GInv S U := by
  unfold IsMonodromyInvariant SemialgMoments.ThmE.Analytic.GInv
  simp only [continuesTo_iff]

/-- `periods` is the ring of Kontsevich–Zagier periods `Problem26.KZ.periodRing`. -/
theorem mem_periods_iff {p : ℂ} : p ∈ periods ↔ p ∈ Problem26.KZ.periodRing := by
  have h : periods = ⨆ d, SemialgMoments.saSpan d := by
    unfold periods
    simp only [saSpan_eq]
  rw [h]
  exact SemialgMoments.mem_iSup_saSpan_iff

/-- The hypothesis of Theorem D′ is `SemialgMoments.PiFree`. -/
theorem piFree_iff {M : ℕ → ℂ} :
    (∀ c ∈ IntermediateField.adjoin ℚ (Set.range M), ∀ p ∈ periods,
      c = (Real.pi : ℂ) * p → c = 0) ↔ SemialgMoments.PiFree M := by
  constructor
  · rintro h c hc ⟨p, hp, hcp⟩
    exact h c hc p (mem_periods_iff.2 hp) hcp
  · intro h c hc p hp hcp
    exact h c hc ⟨p, mem_periods_iff.1 hp, hcp⟩

theorem piFree_of_hpi {M : ℕ → ℂ}
    (h : ∀ c ∈ IntermediateField.adjoin ℚ (Set.range M), ∀ p ∈ periods,
      c = (Real.pi : ℂ) * p → c = 0) : SemialgMoments.PiFree M :=
  piFree_iff.1 h

end Comparison


/-! ## The theorems -/

/-- **Theorem A** (variation as a parameter integral): `𝒱_n = 2πi ℐ_{n-1}` for `n ≥ 1`, and
`𝒱_0 = {0}`. A difference of two branches on the positive ray of the generating function of a
presentation in `n` variables is `2πi` times a parameter integral in `n - 1` variables, and every
such parameter integral arises. -/
theorem variation_eq (n : ℕ) (Δ : ℝ → ℂ) : InV n Δ ↔ InTwoPiI n Δ := by
  rw [inV_iff, inTwoPiI_iff]
  rcases n with _ | q
  · refine ⟨SemialgMoments.ArithVar.thmA_zero Δ, fun h => ?_⟩
    -- the empty presentation, and twice the same branch
    refine ⟨fun _ => 0, ⟨⟨0, Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i,
      fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩, fun i => Fin.elim0 i,
      fun m => by simp [SemialgMoments.SemialgPair.moment]⟩, ?_⟩
    refine ⟨fun _ => 0, 1, ((1 / 2 : ℝ) : ℂ), 1 / 2, fun _ => ((1 / 2 : ℝ) : ℂ),
      fun _ => ((1 / 2 : ℝ) : ℂ), fun _ _ => 0, fun _ _ => 0, fun _ => 0, fun _ => 0,
      fun t _ => by simpa using hasSum_zero, by norm_num, by norm_num, continuous_const,
      continuous_const, rfl, rfl, rfl, rfl, ⟨fun _ => analyticAt_const,
        fun _ => Eventually.of_forall fun _ => EventuallyEq.rfl⟩,
      ⟨fun _ => analyticAt_const, fun _ => Eventually.of_forall fun _ => EventuallyEq.rfl⟩,
      EventuallyEq.rfl, EventuallyEq.rfl, fun _ _ _ => ⟨analyticAt_const, analyticAt_const⟩,
      EventuallyEq.rfl, EventuallyEq.rfl, ?_⟩
    filter_upwards [h] with t ht
    simp [ht]
  · exact SemialgMoments.ArithVar.thmA q Δ

/-- **Theorem B** (coefficients): every `Δ ∈ 𝒱_n` has a convergent expansion
`Σ c_{β,j} t^β (log t)^j` with `c_{β,j} ∈ π 𝒮_{n-1-j}`. In particular `c_{β,j} = 0` for `j ≥ n`. -/
theorem variation_coefficients {n : ℕ} {Δ : ℝ → ℂ} (hΔ : InV n Δ) :
    ∃ (e : ℕ) (k₀ : ℤ) (J : ℕ) (g : ℕ → ℂ → ℂ), ConvExp Δ e k₀ J g ∧
      ∀ (k : ℤ) (j : ℕ), j ≤ J → PiSA n j (convCoeff g k₀ k j) := by
  rw [inV_iff] at hΔ
  rcases n with _ | q
  · have h0 := SemialgMoments.ArithVar.thmA_zero Δ hΔ
    refine ⟨1, 0, 0, fun _ _ => 0, ⟨one_pos, fun _ => analyticAt_const, ?_⟩,
      fun k j _ => Or.inl ?_⟩
    · filter_upwards [h0] with r hr
      simp [hr]
    · unfold convCoeff
      split_ifs
      · simp [iteratedDeriv_const]
      · rfl
  · obtain ⟨e, k₀, J, g, hc, hpi⟩ := SemialgMoments.ArithVar.thmB_uncond hΔ
    exact ⟨e, k₀, J, g, convExp_iff.2 hc, fun k j hj => piSA_iff.2 (hpi k j hj)⟩

/-- **Theorem B, converse and minimal dimension**: a nonzero finite sum `Σ c_{β,j} t^β (log t)^j`
is a difference of two branches for a presentation in `n` variables exactly when
`n ≥ 1 + j + ℓ(c_{β,j}/π)` for every nonzero coefficient. -/
theorem variation_finite_iff {n : ℕ} (T : Finset (ℚ × ℕ)) (c : ℚ × ℕ → ℂ)
    (hc : ∀ p ∈ T, c p ≠ 0) :
    InV n (nilssonSum T c) ↔ ∀ p ∈ T, (p.2 : ℕ∞) + 1 + level (c p / Real.pi) ≤ n := by
  rw [inV_iff]
  simp only [level_eq]
  exact SemialgMoments.ArithVar.thmB_minjump T c hc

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
  simp only [saSpan_eq]
  exact SemialgMoments.ThmCMero.thmC_atom P.toP hN μ hf₀ hnn hb hg hgB hmom

/-- **Corollary recip** (shifted reciprocal powers): for distinct pairs `(a, d)` with `a ∈ ℚ_{>0}`,
`d ≥ 1`, and arbitrary nonzero complex `A_{a,d}`,
`mdim(Σ A_{a,d}/(m+a)^d) = max (d + ℓ(A_{a,d}))`. -/
theorem mdim_reciprocal (E : Finset (ℚ × ℕ)) (A : ℚ × ℕ → ℂ) (hE : ∀ p ∈ E, 0 < p.1 ∧ 1 ≤ p.2)
    (hA : ∀ p ∈ E, A p ≠ 0) :
    mdim (fun m : ℕ => ∑ p ∈ E, A p / ((m : ℂ) + ((p.1 : ℚ) : ℂ)) ^ p.2) =
      E.sup (fun p => (p.2 : ℕ∞) + level (A p)) := by
  simp only [mdim_eq, level_eq]
  exact SemialgMoments.ArithVar.thmC_uncond E A hE hA

/-- **Exact dimensions for powers of `π`**: `π^j/(m+a)^d` needs exactly `d + j` variables. -/
theorem mdim_pi_pow_reciprocal (j d : ℕ) (hd : 1 ≤ d) (a : ℚ) (ha : 0 < a) :
    mdim (fun m : ℕ => (Real.pi : ℂ) ^ j / ((m : ℂ) + (a : ℂ)) ^ d) = (d + j : ℕ) := by
  have hpi : (Real.pi : ℂ) ^ j ≠ 0 := pow_ne_zero _ (by exact_mod_cast Real.pi_pos.ne')
  have h := mdim_reciprocal {(a, d)} (fun _ => (Real.pi : ℂ) ^ j) (by simp [ha, hd])
    (by simp [hpi])
  simp only [Finset.sum_singleton, Finset.sup_singleton] at h
  rw [h, level_eq, SemialgMoments.ArithVar.ell_pi_pow_all]
  push_cast
  rfl

/-- **Level of `π^j ζ(3)^k`** (Corollary on levels): `ℓ(π^j ζ(3)^k) = j + 3k`; in particular
`ℓ(ζ(3)) = 3`. -/
theorem level_pi_pow_zeta_three_pow (j k : ℕ) :
    level ((Real.pi : ℂ) ^ j * riemannZeta 3 ^ k) = (j + 3 * k : ℕ) := by
  rw [level_eq]
  rcases Nat.eq_zero_or_pos (j + k) with h | h
  · obtain ⟨rfl, rfl⟩ : j = 0 ∧ k = 0 := by omega
    simpa using SemialgMoments.ArithVar.ell_pi_pow_all 0
  · have hz : riemannZeta 3 = (OAI.NumberTheory.Transcendence.MixedTate.Hoffman.mzv [3] : ℂ) := by
      simpa using SemialgMoments.MZV.zeta_eq_mzv (k := 3) (by norm_num)
    have := SemialgMoments.LevelProducts.ell_pi_pow_mul_logs_mul_mzvs (j := j) (A := [])
      (S := List.replicate k [3]) (by simp)
      (by
        intro s hs
        rw [List.eq_of_mem_replicate hs]
        exact ⟨⟨by simp, by simp⟩, by simp⟩)
      (by simp; omega)
    simp only [List.map_nil, List.prod_nil, mul_one, List.map_replicate, List.prod_replicate,
      List.sum_replicate, List.length_nil, add_zero, List.sum_cons, List.sum_nil,
      smul_eq_mul] at this
    rw [hz, this]
    congr 1
    ring

/-- **Exact dimensions with `ζ(3)`**: `π^j ζ(3)^k/(m+a)^d` needs exactly `d + j + 3k` variables;
for example `ζ(3)/(m+1)^2` needs five. -/
theorem mdim_pi_pow_zeta_three_pow_reciprocal (j k d : ℕ) (hd : 1 ≤ d) (a : ℚ) (ha : 0 < a) :
    mdim (fun m : ℕ => (Real.pi : ℂ) ^ j * riemannZeta 3 ^ k / ((m : ℂ) + (a : ℂ)) ^ d) =
      (d + j + 3 * k : ℕ) := by
  have hz : riemannZeta 3 ≠ 0 := riemannZeta_ne_zero_of_one_lt_re (by norm_num)
  have hpi : (Real.pi : ℂ) ^ j * riemannZeta 3 ^ k ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (by exact_mod_cast Real.pi_pos.ne')) (pow_ne_zero _ hz)
  have h := mdim_reciprocal {(a, d)} (fun _ => (Real.pi : ℂ) ^ j * riemannZeta 3 ^ k)
    (by simp [ha, hd]) (by simp [hpi])
  simp only [Finset.sum_singleton, Finset.sup_singleton] at h
  rw [h, level_pi_pow_zeta_three_pow]
  push_cast
  ring

/-- **Corollary binom** (powers of central binomial coefficients and Catalan numbers): for
`k ≥ 1`, the sequence `π^r X_m^k`, with `X_m` the central binomial coefficient or the Catalan
number, has no presentation if `r < k`, and needs exactly `r` variables if `r ≥ k`. -/
theorem mdim_binomial (r k : ℕ) (hk : 1 ≤ k) :
    mdim (fun m => (Real.pi : ℂ) ^ r * (((2 * m).choose m : ℕ) : ℂ) ^ k) =
        (if r < k then ⊤ else (r : ℕ∞)) ∧
      mdim (fun m => (Real.pi : ℂ) ^ r * ((catalan m : ℕ) : ℂ) ^ k) =
        (if r < k then ⊤ else (r : ℕ∞)) := by
  simp only [mdim_eq]
  split_ifs with hrk
  · exact ⟨SemialgMoments.binom_mdim_top hk hrk, SemialgMoments.catalan_mdim_top hk hrk⟩
  · exact ⟨SemialgMoments.binom_mdim_eq_uncond hk (not_lt.1 hrk),
      SemialgMoments.catalan_mdim_eq_uncond hk (not_lt.1 hrk)⟩

/-- **Proposition continuation** (the hypotheses of Theorem D can be met): for every presentation,
the generating function converges on a disc `‖t‖ < ρ`, and there are a finite set `S` of algebraic
numbers containing `0` and `0 < τ < ρ` with `(0, τ] ∩ S = ∅` such that the germ of `G` at `τ`
continues along every path in `ℂ ∖ S`. -/
theorem exists_continuation_set {n : ℕ} {M : ℕ → ℂ} (hM : HasPres n M) :
    ∃ ρ > 0, (∀ t : ℂ, ‖t‖ < ρ → Summable (fun m => M m * t ^ m)) ∧
      ∃ S : Set ℂ, S.Finite ∧ (0 : ℂ) ∈ S ∧ (∀ s ∈ S, IsAlgebraic ℚ s) ∧
        ∃ τ : ℝ, 0 < τ ∧ τ < ρ ∧ (∀ r : ℝ, 0 < r → r ≤ τ → (r : ℂ) ∉ S) ∧
          ContinuesOff S (genGerm M τ) := by
  obtain ⟨J, 𝔇, K, c, u, E, -, -, -, -, hEf, hEa, h0E, -, ⟨ρ, hρ, hconv⟩, -, -, hcont⟩ :=
    SemialgMoments.ArithVar.VarN.RayTop.Sing.continuation_path (hasPres_iff.1 hM)
  set S : Set ℂ := (fun a => a⁻¹) '' E with hSdef
  have hSf : S.Finite := hEf.image _
  have h0S : (0 : ℂ) ∈ S := ⟨0, h0E, inv_zero⟩
  -- a punctured neighbourhood of `0` in `ℝ` avoiding `S`
  set T : Set ℝ := ((fun r : ℝ => (r : ℂ)) ⁻¹' S) \ {0}
  have hTf : T.Finite :=
    (hSf.preimage (Complex.ofReal_injective.injOn)).sdiff
  have hT0 : (0 : ℝ) ∉ T := fun h => h.2 rfl
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (hTf.isClosed.isOpen_compl.mem_nhds hT0)
  refine ⟨ρ, hρ, fun t ht => (hconv t ht).summable, S, hSf, h0S, ?_, min (ρ / 2) (ε / 2),
    by positivity, by linarith [min_le_left (ρ / 2) (ε / 2)], ?_, ?_⟩
  · rintro _ ⟨a, ha, rfl⟩
    exact (hEa a ha).inv
  · intro r hr hrτ hrS
    have hrε : r ∈ Metric.ball (0 : ℝ) ε := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hr]
      linarith [min_le_right (ρ / 2) (ε / 2)]
    exact hball hrε ⟨hrS, hr.ne'⟩
  · intro b γ hγ
    have havoid : ∀ s, γ s ≠ 0 ∧ ∀ a ∈ E, a ≠ 0 → γ s ≠ a⁻¹ := fun s =>
      ⟨fun h => hγ s (h ▸ h0S), fun a ha _ h => hγ s (h ▸ ⟨a, ha, rfl⟩)⟩
    have hτ : ‖γ 0‖ < ρ := by
      rw [γ.source, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by positivity : (0 : ℝ) < min (ρ / 2) (ε / 2))]
      linarith [min_le_left (ρ / 2) (ε / 2)]
    obtain ⟨F, hF, hF0⟩ := hcont ρ hconv γ γ.continuous havoid hτ
    refine ⟨_, F, isContinuation_iff.2 hF, ?_, rfl⟩
    rw [γ.source] at hF0
    exact Germ.coe_eq.2 hF0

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
  have hG' : ∀ t : ℂ, ‖t‖ < ρ → HasSum (fun m => M m * t ^ m) (∑' m, M m * t ^ m) :=
    fun t ht => (hG t ht).hasSum
  have halg' : ∀ m, M m ∈ Problem26.KZ.Qbar := fun m => mem_algebraicClosure_iff.2 (halg m)
  rw [continuesOff_iff] at hcont
  obtain ⟨h1, h2⟩ := SemialgMoments.ThmE.Analytic.thmD_germ hS (hasPres_iff.1 hM) halg' hM0 h0S
    hG' hτ hτρ hray hcont
  refine ⟨?_, fun U hUV hUinv hUne => ?_⟩
  · rw [diffSpan_eq, branchSpan_eq]; exact h1
  · rw [diffSpan_eq]
    rw [branchSpan_eq] at hUV hUne
    exact h2 U hUV ((isMonodromyInvariant_iff S U).1 hUinv) hUne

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
  have hG' : ∀ t : ℂ, ‖t‖ < ρ → HasSum (fun m => M m * t ^ m) (∑' m, M m * t ^ m) :=
    fun t ht => (hG t ht).hasSum
  have halg' : ∀ m, M m ∈ Problem26.KZ.Qbar := fun m => mem_algebraicClosure_iff.2 (halg m)
  rw [continuesOff_iff] at hcont
  refine SemialgMoments.ThmE.Analytic.cor_reducible_germ hS (hasPres_iff.1 hM) halg' h0S hG' hτ hτρ
    hray hcont ?_
  rcases hred with hcr | hp
  · refine Or.inl fun U hUV hUinv => ?_
    rw [← branchSpan_eq] at hUV ⊢
    obtain ⟨C, hCV, hCinv, hinf, hsup⟩ := hcr U hUV ((isMonodromyInvariant_iff S U).2 hUinv)
    exact ⟨C, hCV, (isMonodromyInvariant_iff S C).1 hCinv, hinf, hsup⟩
  · exact Or.inr hp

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
  have hG' : ∀ t : ℂ, ‖t‖ < ρ → HasSum (fun m => M m * t ^ m) (∑' m, M m * t ^ m) :=
    fun t ht => (hG t ht).hasSum
  rw [continuesOff_iff] at hcont
  obtain ⟨h1, h2⟩ := SemialgMoments.ThmE.Analytic.thmD_germ_gen hS (hasPres_iff.1 hM)
    (piFree_of_hpi hpi) hM0 h0S hG' hτ hτρ hray hcont
  refine ⟨?_, fun U hUV hUinv hUne => ?_⟩
  · rw [diffSpan_eq, branchSpan_eq]; exact h1
  · rw [diffSpan_eq]
    rw [branchSpan_eq] at hUV hUne
    exact h2 U hUV ((isMonodromyInvariant_iff S U).1 hUinv) hUne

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
  have hG' : ∀ t : ℂ, ‖t‖ < ρ → HasSum (fun m => M m * t ^ m) (∑' m, M m * t ^ m) :=
    fun t ht => (hG t ht).hasSum
  rw [continuesOff_iff] at hcont
  refine SemialgMoments.ThmE.Analytic.cor_reducible_germ_gen hS (hasPres_iff.1 hM)
    (piFree_of_hpi hpi) h0S hG' hτ hτρ hray hcont ?_
  rcases hred with hcr | hp
  · refine Or.inl fun U hUV hUinv => ?_
    rw [← branchSpan_eq] at hUV ⊢
    obtain ⟨C, hCV, hCinv, hinf, hsup⟩ := hcr U hUV ((isMonodromyInvariant_iff S U).2 hUinv)
    exact ⟨C, hCV, (isMonodromyInvariant_iff S C).1 hCinv, hinf, hsup⟩
  · exact Or.inr hp

/-- **Theorem E** (separation from diagonals): the field `𝓜` generated over `K = ℂ(t)` by the
moment series of complex polynomials on cubes and their derivatives is linearly disjoint over `K`
from the algebraic closure of the field `𝓡` generated by the diagonals of rational functions and
their derivatives; and `K` is algebraically closed in `𝓜`. Here `ℂ⟦t⟧` is embedded in any field
`Ω` of characteristic `0`, for example an algebraic closure of `ℂ((t))`. -/
theorem separation_from_diagonals {Ω : Type} [Field Ω] [CharZero Ω] [Algebra ℂ Ω]
    (emb : ℂ⟦X⟧ →ₐ[ℂ] Ω) (hemb : Function.Injective emb) :
    (momentField emb).LinearDisjoint (diagFieldClosure emb) ∧
      ∀ u ∈ momentField emb, IsAlgebraic (Kt emb) u → u ∈ (⊥ : IntermediateField (Kt emb) Ω) := by
  exact SemialgMoments.ThmE.Analytic.theoremE_uncond emb hemb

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
  refine ⟨fun u hu ha => SemialgMoments.ThmE.Transc.transc_one_uncond emb hemb hu ha,
    fun hx hind => SemialgMoments.ThmE.Transc.transc_two_uncond emb hemb hx hind,
    fun x hd hx => SemialgMoments.ThmE.Transc.transc_three_uncond emb hemb hd hx⟩

end VariationMoments
