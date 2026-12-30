module

public import SemialgMoments.New.ArithVarDefs
public import SemialgMoments.New.ArithVarInclSA
public import SemialgMoments.Monodromy.General

/-!
# `VarInclusion 2`: periods of algebraic families of plane curves

Definitions for the dimension-two case of Theorem A (`𝒱_2 ⊆ 2πi ℐ_1`).

In dimension two the difference of two branches is `2πi` times a period of the residue form over
a relative `1`-cycle of the fibre curve `F_s = {U = s}` (paper, eq. (difference)).  We work with
a plane model of these curves over `ℚ̄`, with the parameter `r` of the ray `s = 1/r`:

* `spec3 P r ∈ ℂ[x][w]`: the specialisation at `r` of `P ∈ ℚ̄[r][x][w]` (the curve
  `P(r, x, w) = 0`, a branched cover of the `x`-line); `ev3 P r x w` its value;
* `Rfun N D r x w = N(r,x,w)/D(r,x,w)`: the form `R dx` on the curve;
* `brAt p q`: the holomorphic root germ of `p` through the point `q = (x, w)` of the curve;
* `IsPrimAlong p R γ Φ`: `Φ` is an analytic continuation, along the projection of the path `γ`
  on the curve, of primitives of `x ↦ R(x, branch(x))`; `per p R γ`: the period
  `Φ 1 (x(γ 1)) - Φ 0 (x(γ 0))` (defined through continuation of primitives, so for merely
  continuous paths);
* `FamOK P D B r₂`: for `0 < r ≤ r₂`, away from the zeros of `B(r, ·)` the curve is unramified
  over `x`, with nonzero leading coefficient, and `D ≠ 0` on it;
* `ChainOK P B E₀ E₁ r₂ c`: `c r τ` is a family of paths on the curves, jointly continuous in
  `(r, τ) ∈ (0, r₂] × [0, 1]`, avoiding the zeros of `B(r, ·)`, with end points on the algebraic
  functions `E₀(r, x) = 0`, `E₁(r, x) = 0`;
* `Leray2`: **hypothesis** (paper Section 8 at `p ≤ 2`, with Lemma lift and rectilinearisation):
  every `Δ ∈ 𝒱_2` is, on an initial segment of the ray, `2πi` times an integral combination of such
  periods.
-/

@[expose] public section
noncomputable section

open Filter Topology Set Polynomial unitInterval Problem26
open OAI.NumberTheory.Transcendence

namespace SemialgMoments.ArithVar.Two

open SemialgMoments.OneVar SemialgMoments.Monodromy SemialgMoments.ArithVar.Incl

/-- The specialisation at the real parameter `r` of `P ∈ ℚ̄[r][x][w]` (outer variable `w`, middle
`x`, inner `r`). -/
def spec3 (P : KZ.Qbar[X][X][X]) (r : ℝ) : ℂ[X][X] :=
  P.map (Polynomial.mapRingHom (eval₂RingHom (algebraMap KZ.Qbar ℂ) (r : ℂ)))

/-- `P(r, x, w)`. -/
def ev3 (P : KZ.Qbar[X][X][X]) (r : ℝ) (x w : ℂ) : ℂ := (spec (spec3 P r) x).eval w

/-- The coefficient `R = N/D` of the form `R dx` on the curve. -/
def Rfun (N D : KZ.Qbar[X][X][X]) (r : ℝ) (x w : ℂ) : ℂ := ev3 N r x w / ev3 D r x w

open Classical in
/-- The holomorphic root germ of `p` through the point `q` of the curve (`0` if `q` is not a
regular point of the curve). -/
def brAt (p : ℂ[X][X]) (q : ℂ × ℂ) : ℂ → ℂ :=
  if h : q.1 ∈ Regular p ∧ (spec p q.1).eval q.2 = 0 then Curve.branch (p := p) ⟨q, h⟩
  else fun _ => 0

/-- `Φ` continues primitives of `x ↦ R(x, branch(x))` along the path `γ` on the curve. -/
def IsPrimAlong (p : ℂ[X][X]) (R : ℂ → ℂ → ℂ) (γ : I → ℂ × ℂ) (Φ : I → ℂ → ℂ) : Prop :=
  IsContinuation (fun t => (γ t).1) Φ ∧
    ∀ t, ∀ᶠ x in 𝓝 (γ t).1, HasDerivAt (Φ t) (R x (brAt p (γ t) x)) x

open Classical in
/-- The period of `R dx` along the path `γ` on the curve `p = 0`. -/
def per (p : ℂ[X][X]) (R : ℂ → ℂ → ℂ) (γ : I → ℂ × ℂ) : ℂ :=
  if h : ∃ Φ, IsPrimAlong p R γ Φ then h.choose 1 (γ 1).1 - h.choose 0 (γ 0).1 else 0

/-- Well-formedness of the curve family on `(0, r₂]`: `B(r, ·) ≢ 0`, and off its zeros the curve
`P(r, x, ·) = 0` has nonzero leading coefficient and simple roots, at which `D ≠ 0`. -/
def FamOK (P D : KZ.Qbar[X][X][X]) (B : KZ.Qbar[X][X]) (r₂ : ℝ) : Prop :=
  ∀ r ∈ Ioc (0 : ℝ) r₂, specR B r ≠ 0 ∧ ∀ x : ℂ, bev B (r : ℂ) x ≠ 0 →
    x ∈ Regular (spec3 P r) ∧ ∀ w : ℂ, ev3 P r x w = 0 → ev3 D r x w ≠ 0

/-- A family of paths on the curves over `(0, r₂]`: jointly continuous, on the curve, avoiding the
zeros of `B(r, ·)`, with end points on the algebraic functions `E₀ = 0`, `E₁ = 0`. -/
def ChainOK (P : KZ.Qbar[X][X][X]) (B E₀ E₁ : KZ.Qbar[X][X]) (r₂ : ℝ)
    (c : ℝ → I → ℂ × ℂ) : Prop :=
  ContinuousOn (fun q : ℝ × I => c q.1 q.2) (Ioc (0 : ℝ) r₂ ×ˢ univ) ∧
    (∀ r ∈ Ioc (0 : ℝ) r₂, ∀ τ : I, ev3 P r (c r τ).1 (c r τ).2 = 0 ∧ bev B (r : ℂ) (c r τ).1 ≠ 0) ∧
    E₀ ≠ 0 ∧ E₁ ≠ 0 ∧
    ∀ r ∈ Ioc (0 : ℝ) r₂, bev E₀ (r : ℂ) (c r 0).1 = 0 ∧ bev E₁ (r : ℂ) (c r 1).1 = 0

/-- The integral combination of periods `Σ_j n_j ∫_{c_j(r)} R_r dx`. -/
def perSum (P N D : KZ.Qbar[X][X][X]) {m : ℕ} (n : Fin m → ℤ) (c : Fin m → ℝ → I → ℂ × ℂ)
    (r : ℝ) : ℂ :=
  ∑ j, (n j : ℂ) * per (spec3 P r) (Rfun N D r) (c j r)

/-- **Hypothesis (paper Section 8 for `p ≤ 2`, with Lemma lift and rectilinearisation).**  Every
`Δ ∈ 𝒱_2` is, on an initial segment `(0, r₂]` of the ray, `2πi` times an integral combination
of periods of a form `R dx` (`R` rational over `ℚ̄`) over continuous families of paths on an
algebraic family of plane curves over `ℚ̄`, with end points on algebraic functions.

This is eq. (difference) of the paper (Leray's residue formula for the two transports of the
class of the cube), for fibres of dimension `p - 1 ≤ 1`, written in a plane model of the fibre
curves (a generic projection to the `x`-line), together with the transport of the vanishing class
along the ray (end of Section 8). -/
def Leray2 : Prop :=
  ∀ Δ : ℝ → ℂ, InV 2 Δ →
    ∃ (P N D : KZ.Qbar[X][X][X]) (B : KZ.Qbar[X][X]) (m : ℕ) (n : Fin m → ℤ)
      (c : Fin m → ℝ → I → ℂ × ℂ) (E₀ E₁ : Fin m → KZ.Qbar[X][X]) (r₂ : ℝ),
      0 < r₂ ∧ FamOK P D B r₂ ∧ (∀ j, ChainOK P B (E₀ j) (E₁ j) r₂ (c j)) ∧
      ∀ r ∈ Ioc (0 : ℝ) r₂, Δ r = 2 * Real.pi * Complex.I * perSum P N D n c r

/-! ## Polygonal paths -/

/-- `max 0 (min u 1)`. -/
def clampI (u : ℝ) : ℝ := max 0 (min u 1)

/-- The polygonal path through `v 0, …, v N`, parametrised by `[0, 1]` with the `i`-th segment on
`[i/N, (i+1)/N]`. -/
def polyPath (N : ℕ) (v : ℕ → ℂ) (t : ℝ) : ℂ :=
  v 0 + ∑ i ∈ Finset.range N, (v (i + 1) - v i) * (clampI (N * t - i) : ℂ)

end SemialgMoments.ArithVar.Two
