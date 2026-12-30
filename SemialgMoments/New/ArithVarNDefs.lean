module

public import SemialgMoments.New.ArithVarNBranch
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# `VarInclusion n`: the geometric objects of the paper (Section 8), concretely

This file sets up, with Mathlib only, the objects of the paper's proof of `𝒱_n ⊆ 2πi ℐ_{n-1}`
(paper, Sections 8.1–8.4), so that the classical inputs can be stated as narrow hypotheses about
them (`New/ArithVarNHyp.lean`).

* `CubeDatum`: the output of Lemma lift.  A smooth affine variety
  `Y = {y ∈ ℂ^{p+k} : P₁(y) = ⋯ = P_k(y) = 0, h(y) ≠ 0}` cut out by complex polynomials (over `ℚ̄`
  when `CubeDatum.Alg` holds), with the
  first `p` coordinates `z` étale on `Y` (the Jacobian minor of the `P_i` in the last `k`
  coordinates is invertible on `Y`), polynomials `U, b`, and a smooth section
  `σ : [0,1]^p → Y` of `z`.  Here `p = q + 1`.
* `D = Y ∩ {z_i ∈ {0,1} for some i}` (the faces), `F_s = Y ∩ {U = s}`.
* Smooth singular cubical chains (`Chain q N`, finitely supported `ℤ`-valued functions on maps
  `ℝ^q → ℂ^N`), their boundary `bdry`, and the period
  `per Z s = ∫_Z b dz₁ ∧ ⋯ ∧ dz_p / (s - U)` (`perDens`: the pull-back of the form along a cube is
  `b/(s-U)` times the complex Jacobian determinant of `z ∘ c`).
* `Bper 𝔇 s f`: `f` is, near `s`, the period of a chain in `Y` avoiding the fibres `F_{s'}`
  (`s'` near `s`) and homologous to the standard cube `σ` relative to `D` in `Y`
  (paper: `Γ ∈ H_p(Y∖F_s, D∖F_s)` mapping to `[σ] ∈ H_p(Y, D)`).
* `Afib 𝔇 s g`: `g` is, near `s`, `2πi` times a fibre period: the integral of the residue form
  `b dz/dU` over a relative `q`-cycle of `(F_s, F_s ∩ D)` depending smoothly on `s`
  (`FibFam`, `fibPer`; the residue form is `ι_{∂_s Ψ} ω`, computed by `fibDens`).
-/

@[expose] public section
noncomputable section

open Filter Topology Metric Set MeasureTheory Problem26

namespace SemialgMoments.ArithVar.VarN

/-! ## Chains -/

/-- The closed unit cube `[0,1]^q`. -/
def cube (q : ℕ) : Set (Fin q → ℝ) := Icc 0 1

/-- A singular cube: a map `ℝ^q → ℂ^N` (only its values on `[0,1]^q` matter). -/
abbrev Cub (q N : ℕ) := (Fin q → ℝ) → (Fin N → ℂ)

/-- Singular cubical chains with integer coefficients. -/
abbrev Chain (q N : ℕ) := Cub q N →₀ ℤ

/-- The face `x_i = ε` of a cube. -/
def face {q N : ℕ} (i : Fin (q + 1)) (ε : ℝ) (c : Cub (q + 1) N) : Cub q N :=
  fun x => c (Fin.insertNth i ε x)

/-- The cubical boundary of one cube: `Σ_i (-1)^i (c|_{x_i=0} - c|_{x_i=1})`. -/
def bdryCube {q N : ℕ} (c : Cub (q + 1) N) : Chain q N :=
  ∑ i : Fin (q + 1), ((-1 : ℤ) ^ (i : ℕ)) •
    (Finsupp.single (face i 0 c) 1 - Finsupp.single (face i 1 c) 1)

/-- The cubical boundary, extended linearly. -/
def bdry {q N : ℕ} : Chain (q + 1) N →+ Chain q N :=
  Finsupp.liftAddHom fun c => zmultiplesHom (Chain q N) (bdryCube c)

/-- All cubes of `Z` are smooth and map `[0,1]^q` into `S`. -/
def SuppIn {q N : ℕ} (Z : Chain q N) (S : Set (Fin N → ℂ)) : Prop :=
  ∀ c ∈ Z.support, ContDiff ℝ (⊤ : ℕ∞) c ∧ ∀ x ∈ cube q, c x ∈ S

/-- `Z` is a relative cycle of `(·, S)`: its boundary lies in `S` (no condition in degree `0`). -/
def RelCycle : (q : ℕ) → {N : ℕ} → Chain q N → Set (Fin N → ℂ) → Prop
  | 0, _, _, _ => True
  | _ + 1, _, Z, S => SuppIn (bdry Z) S

/-! ## The data of Lemma lift -/

/-- A cube datum (the output of the paper's Lemma lift), of dimension `p = q + 1`, in
`ℂ^{p+k}`. -/
structure CubeDatum where
  q : ℕ
  k : ℕ
  eqs : Fin k → MvPolynomial (Fin (q + 1 + k)) ℂ
  h : MvPolynomial (Fin (q + 1 + k)) ℂ
  U : MvPolynomial (Fin (q + 1 + k)) ℂ
  b : MvPolynomial (Fin (q + 1 + k)) ℂ
  /-- `z` is étale on `Y` (and `Y` is smooth of dimension `p`). -/
  etale : ∀ y : Fin (q + 1 + k) → ℂ, (∀ i, MvPolynomial.eval y (eqs i) = 0) →
    MvPolynomial.eval y h ≠ 0 →
    (Matrix.of fun i j : Fin k =>
      MvPolynomial.eval y (MvPolynomial.pderiv (Fin.natAdd (q + 1) j) (eqs i))).det ≠ 0
  σ : Cub (q + 1) (q + 1 + k)
  σ_smooth : ContDiff ℝ (⊤ : ℕ∞) σ
  σ_mem : ∀ x ∈ cube (q + 1), (∀ i, MvPolynomial.eval (σ x) (eqs i) = 0) ∧
    MvPolynomial.eval (σ x) h ≠ 0
  σ_z : ∀ x ∈ cube (q + 1), ∀ i, σ x (Fin.castAdd k i) = (x i : ℂ)

namespace CubeDatum

/-- The polynomials of a cube datum have algebraic coefficients (the data of Lemma lift over
`ℚ̄`). Without this condition, a cube datum has arbitrary complex coefficients. -/
structure Alg (𝔇 : CubeDatum) : Prop where
  qbar_eqs : ∀ i d, (𝔇.eqs i).coeff d ∈ KZ.Qbar
  qbar_h : ∀ d, 𝔇.h.coeff d ∈ KZ.Qbar
  qbar_U : ∀ d, 𝔇.U.coeff d ∈ KZ.Qbar
  qbar_b : ∀ d, 𝔇.b.coeff d ∈ KZ.Qbar

variable (𝔇 : CubeDatum)

/-- The ambient dimension. -/
abbrev N : ℕ := 𝔇.q + 1 + 𝔇.k

/-- The variety `Y`. -/
def Y : Set (Fin 𝔇.N → ℂ) :=
  {y | (∀ i, MvPolynomial.eval y (𝔇.eqs i) = 0) ∧ MvPolynomial.eval y 𝔇.h ≠ 0}

/-- The étale coordinates `z`. -/
def z (y : Fin 𝔇.N → ℂ) (i : Fin (𝔇.q + 1)) : ℂ := y (Fin.castAdd 𝔇.k i)

/-- The faces `D = Y ∩ {z_i ∈ {0, 1}}`. -/
def D : Set (Fin 𝔇.N → ℂ) := 𝔇.Y ∩ {y | ∃ i, 𝔇.z y i = 0 ∨ 𝔇.z y i = 1}

/-- The fibre `F_s = Y ∩ {U = s}`. -/
def F (s : ℂ) : Set (Fin 𝔇.N → ℂ) := 𝔇.Y ∩ {y | MvPolynomial.eval y 𝔇.U = s}

/-- The standard cube as a chain. -/
def σc : Chain (𝔇.q + 1) 𝔇.N := Finsupp.single 𝔇.σ 1

/-- The pull-back of `ω_s = b dz₁ ∧ ⋯ ∧ dz_p / (s - U)` along a cube `c`, at `x`. -/
def perDens (c : Cub (𝔇.q + 1) 𝔇.N) (s : ℂ) (x : Fin (𝔇.q + 1) → ℝ) : ℂ :=
  MvPolynomial.eval (c x) 𝔇.b / (s - MvPolynomial.eval (c x) 𝔇.U) *
    (Matrix.of fun i j : Fin (𝔇.q + 1) =>
      fderiv ℝ (fun x' => 𝔇.z (c x') i) x (Pi.single j 1)).det

/-- The period `∫_Z ω_s`. -/
def per (Z : Chain (𝔇.q + 1) 𝔇.N) (s : ℂ) : ℂ :=
  Z.sum fun c n => (n : ℂ) * ∫ x in cube (𝔇.q + 1), 𝔇.perDens c s x

/-- `Z` avoids the fibres `F_{s'}` for all `s'` near `s`. -/
def Avoids (Z : Chain (𝔇.q + 1) 𝔇.N) (s : ℂ) : Prop :=
  ∀ᶠ s' in 𝓝 s, ∀ c ∈ Z.support, ∀ x ∈ cube (𝔇.q + 1), MvPolynomial.eval (c x) 𝔇.U ≠ s'

/-- `Z` is homologous to `Z'` relative to `D` in `Y`: `Z - Z' = ∂e + d` with `e` a chain in `Y` and
`d` a chain in `D`. -/
def HomRel (Z Z' : Chain (𝔇.q + 1) 𝔇.N) : Prop :=
  ∃ (e : Chain (𝔇.q + 2) 𝔇.N) (d : Chain (𝔇.q + 1) 𝔇.N),
    SuppIn e 𝔇.Y ∧ SuppIn d 𝔇.D ∧ Z - Z' = bdry e + d

/-- **The branch system** `B`: germs at `s` of periods of chains in `Y` avoiding `F_{s'}`
(`s'` near `s`), homologous to the standard cube relative to `D`. -/
def Bper (s : ℂ) (f : ℂ → ℂ) : Prop :=
  ∃ Z : Chain (𝔇.q + 1) 𝔇.N, SuppIn Z 𝔇.Y ∧ 𝔇.HomRel Z 𝔇.σc ∧ 𝔇.Avoids Z s ∧
    f =ᶠ[𝓝 s] 𝔇.per Z

/-- A smooth family of relative `q`-cycles of `(F_s, F_s ∩ D)` near `s₀`: finitely many
cubes `Ψ_j(s, ·) : [0,1]^q → F_s`, jointly smooth in `(s, x)` (over `ℝ`), with integer
coefficients, whose boundary lies in `D`. -/
structure FibFam (s₀ : ℂ) where
  m : ℕ
  coef : Fin m → ℤ
  Ψ : Fin m → ℂ → Cub 𝔇.q 𝔇.N
  smooth : ∀ j, ContDiff ℝ (⊤ : ℕ∞) fun w : ℂ × (Fin 𝔇.q → ℝ) => Ψ j w.1 w.2
  mem : ∀ᶠ s in 𝓝 s₀, ∀ j, ∀ x ∈ cube 𝔇.q, Ψ j s x ∈ 𝔇.F s
  cycle : ∀ᶠ s in 𝓝 s₀,
    RelCycle 𝔇.q (∑ j, coef j • Finsupp.single (Ψ j s) (1 : ℤ)) (𝔇.D ∩ 𝔇.F s)

/-- The pull-back of the residue form along `Ψ(s, ·)` at `x`.  The residue form of `ω` on `F_s` is
`ι_v ω` for any vector `v` with `dU(v) = 1` (independent of the choice on `T F_s`); here
`v = ∂Ψ/∂(Re s)`, which satisfies `dU(v) = 1` since `U(Ψ(s, x)) = s`.  So the density is
`b · det(dz(∂_{Re s} Ψ), dz(∂_{x_1} Ψ), …, dz(∂_{x_q} Ψ))`. -/
def fibDens (Ψ : ℂ → Cub 𝔇.q 𝔇.N) (s : ℂ) (x : Fin 𝔇.q → ℝ) : ℂ :=
  MvPolynomial.eval (Ψ s x) 𝔇.b *
    (Matrix.of fun i : Fin (𝔇.q + 1) => Fin.cases
      (fderiv ℝ (fun s' : ℂ => 𝔇.z (Ψ s' x) i) s 1)
      (fun j : Fin 𝔇.q => fderiv ℝ (fun x' => 𝔇.z (Ψ s x') i) x (Pi.single j 1))).det

/-- The fibre period `s ↦ Σ_j n_j ∫_{[0,1]^q} Ψ_j(s, ·)^* Res ω`. -/
def fibPer {s₀ : ℂ} (Φ : 𝔇.FibFam s₀) (s : ℂ) : ℂ :=
  ∑ j, (Φ.coef j : ℂ) * ∫ x in cube 𝔇.q, 𝔇.fibDens (Φ.Ψ j) s x

/-- **The difference system** `A`: germs of `2πi` times fibre periods. -/
def Afib (s : ℂ) (g : ℂ → ℂ) : Prop :=
  ∃ Φ : 𝔇.FibFam s, g =ᶠ[𝓝 s] fun s' => 2 * Real.pi * Complex.I * 𝔇.fibPer Φ s'

end CubeDatum

end SemialgMoments.ArithVar.VarN
