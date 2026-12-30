module

public import SemialgMoments.New.Witness
public import SemialgMoments.R.Pair

/-!
# The transform `H` and the degree invariants (survey, §7)

`H_{Ω,f}(s) = ∫_Ω dA/(s - f)`.  The survey minimises `deg f` subject to each of five
requirements on `H`, giving `δ ≥ δ_simp ≥ δ_rat ≥ δ_alg` and `δ ≥ δ_ev ≥ δ_rat`.
Each requirement is read as a condition on the germ of `H` at infinity.
-/

@[expose] public section
noncomputable section

namespace SemialgMoments

open MeasureTheory Metric Complex MvPolynomial

/-- The transform `H_{Ω,f}(s) = ∫_Ω dA/(s - f)`. -/
def cauchy (Ω : Set ℂ) (f : MvPolynomial (Fin 2) ℂ) (s : ℂ) : ℂ :=
  ∫ z in Ω, (s - evC f z)⁻¹

/-- `H` agrees with a rational function for large `s`, written without division. -/
def RationalAtInfty (H : ℂ → ℂ) : Prop :=
  ∃ p q : Polynomial ℂ, q ≠ 0 ∧ ∃ R : ℝ, ∀ s : ℂ, R < ‖s‖ → q.eval s * H s = p.eval s

/-- `H` is algebraic over `ℂ(s)` as a germ at infinity. -/
def AlgebraicAtInfty (H : ℂ → ℂ) : Prop :=
  ∃ P : Polynomial (Polynomial ℂ), P ≠ 0 ∧ ∃ R : ℝ, ∀ s : ℂ, R < ‖s‖ →
    (P.map (Polynomial.evalRingHom s)).eval (H s) = 0

/-- A rational germ is algebraic. -/
theorem AlgebraicAtInfty.of_rational {H : ℂ → ℂ} (h : RationalAtInfty H) :
    AlgebraicAtInfty H := by
  obtain ⟨p, q, hq, R, hR⟩ := h
  refine ⟨Polynomial.C q * Polynomial.X - Polynomial.C p, ?_, R, fun s hs => ?_⟩
  · intro hzero
    have := congrArg (fun P => Polynomial.coeff P 1) hzero
    simp [Polynomial.coeff_C] at this
    exact hq this
  · simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
      Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.coe_evalRingHom]
    rw [hR s hs, sub_self]

/-- `δ_rat Ω`: least degree of a nonconstant `f` whose transform is rational. -/
def deltaRat (Ω : Set ℂ) : ℕ∞ :=
  sInf ((fun f : MvPolynomial (Fin 2) ℂ => (f.totalDegree : ℕ∞)) ''
    {f | 0 < f.totalDegree ∧ RationalAtInfty (cauchy Ω f)})

/-- `δ_alg Ω`: least degree of a nonconstant `f` whose transform is algebraic over `ℂ(s)`. -/
def deltaAlg (Ω : Set ℂ) : ℕ∞ :=
  sInf ((fun f : MvPolynomial (Fin 2) ℂ => (f.totalDegree : ℕ∞)) ''
    {f | 0 < f.totalDegree ∧ AlgebraicAtInfty (cauchy Ω f)})

/-- `H` is a polynomial in `1/s` for large `s`. -/
def PolyInInvAtInfty (H : ℂ → ℂ) : Prop :=
  ∃ p : Polynomial ℂ, ∃ R : ℝ, ∀ s : ℂ, R < ‖s‖ → H s = p.eval s⁻¹

/-- `H` is rational with only simple poles. -/
def SimplePolesAtInfty (H : ℂ → ℂ) : Prop :=
  ∃ (k : ℕ) (c a : Fin k → ℂ), ∃ R : ℝ, ∀ s : ℂ, R < ‖s‖ →
    H s = ∑ i, c i * (s - a i)⁻¹

/-- `δ_ev Ω`: least degree of a nonconstant `f` whose transform is a polynomial in `1/s`. -/
def deltaEv (Ω : Set ℂ) : ℕ∞ :=
  sInf ((fun f : MvPolynomial (Fin 2) ℂ => (f.totalDegree : ℕ∞)) ''
    {f | 0 < f.totalDegree ∧ PolyInInvAtInfty (cauchy Ω f)})

/-- `δ_simp Ω`: least degree of a nonconstant `f` whose transform has only simple poles. -/
def deltaSimp (Ω : Set ℂ) : ℕ∞ :=
  sInf ((fun f : MvPolynomial (Fin 2) ℂ => (f.totalDegree : ℕ∞)) ''
    {f | 0 < f.totalDegree ∧ SimplePolesAtInfty (cauchy Ω f)})

/-- **`δ_alg ≤ δ_rat`**, the first link of the survey's chain. -/
theorem deltaAlg_le_deltaRat (Ω : Set ℂ) : deltaAlg Ω ≤ deltaRat Ω := by
  refine le_sInf ?_
  rintro b ⟨f, ⟨hpos, hrat⟩, rfl⟩
  exact sInf_le ⟨f, ⟨hpos, AlgebraicAtInfty.of_rational hrat⟩, rfl⟩

/-- A polynomial automorphism of the plane, in the complex coordinate: a polynomial map with a
polynomial inverse. -/
structure PolyAuto where
  /-- the map -/
  toFun : ℂ → ℂ
  /-- its inverse -/
  invFun : ℂ → ℂ
  /-- its degree -/
  deg : ℕ
  /-- `toFun` is given by a plane polynomial pair of that degree -/
  poly : ∃ T : MvPolynomial (Fin 2) ℂ, (∀ z, toFun z = evC T z) ∧ T.totalDegree = deg
  /-- `invFun` is given by a plane polynomial pair -/
  poly_inv : ∃ T : MvPolynomial (Fin 2) ℂ, ∀ z, invFun z = evC T z
  left_inv : ∀ z, invFun (toFun z) = z
  right_inv : ∀ z, toFun (invFun z) = z

/-! ### Statements of the survey's §7–§8 claims

The following are *statements*, written as `Prop`-valued definitions, not theorems.  The survey
attributes each to an external note and gives no proof that is complete within it; several it
calls "proposed".  Recording them in Lean fixes their meaning precisely and lets any future
proof be checked against the intended claim.  Nothing below is asserted. -/

/-- **Survey Claim 7.1 (polynomial images of the disc).**  Not proved here: the survey's argument
rests on the Deligne invariant cycle theorem. -/
def OrbitClaim : Prop :=
  ∀ T : PolyAuto, ∀ Ω : Set ℂ, Ω = T.toFun '' (ball 0 1) →
    deltaAlg Ω = 1 ∧ deltaRat Ω = (T.deg : ℕ∞) ∧ deltaEv Ω = (T.deg : ℕ∞) ∧
      deltaSimp Ω = (T.deg : ℕ∞) ∧ delta Ω = (T.deg : ℕ∞)

/-- A planar set `Ω ⊆ ℂ` read as a subset of `ℝ²`, `x = re`, `y = im`. -/
def planeSet (Ω : Set ℂ) : Set (Fin 2 → ℝ) :=
  {p | (⟨p 0, p 1⟩ : ℂ) ∈ Ω}

/-- The conclusion of survey Claim 8.3 for a polynomial `f` of degree `d`: the top homogeneous
part `f_d` has a linear factor `ℓ` of multiplicity `k > d/2`, and for `d ≥ 3` the same `ℓ`
divides `f_{d-1}`. -/
def HasMajorityFactor (f : MvPolynomial (Fin 2) ℂ) (d : ℕ) : Prop :=
  ∃ (ℓ : MvPolynomial (Fin 2) ℂ) (k : ℕ), ℓ.totalDegree = 1 ∧ d < 2 * k ∧
    ℓ ^ k ∣ f.homogeneousComponent d ∧ (3 ≤ d → ℓ ∣ f.homogeneousComponent (d - 1))

/-- **Survey Claim 8.3 (leading form).**  For a bounded *semialgebraic* planar domain of positive
area (arbitrary real parameters), if the transform of `P(f)` is rational for some nonconstant
`P`, the top homogeneous part `f_d` (`d ≥ 2`) has a linear factor of multiplicity `> d/2`, and for
`d ≥ 3` the same factor divides `f_{d-1}`.

Proved **conditionally** in `New/LeadingForm.lean`:
`leadingFormClaim_of_moveLemma : MoveLemma → LeadingFormClaim`.  The algebraic half of the proof
proposed in `notes/shape/structure.tex` (Theorem `infty`) is formalised there
(`LeadingForm.widthIneq_of_not_hasMajorityFactor`: failing the leading-form condition implies the
width inequality at every level).  The transcendental half, Lemma `move`, is the explicit
hypothesis `MoveLemma`; it transports the area chain in `ℂ²` using Hardt triviality, the
semialgebraic first isotopy lemma and Stokes for semialgebraic chains, none of which is available
in Mathlib or in the vendored OAI library.

The semialgebraicity hypothesis cannot be dropped: for `f = x² + y²` and
`P(X) = ((X-2)² - 1)(1 + i(X-2))`, the curve `P([1,3])` is a Jordan loop `Γ`, and on the domain
`{1 < |z|² < 3, 0 < arg z < φ(|z|²)}`, with `φ` a small multiple of the density of harmonic
measure of the interior of `Γ` pulled back to `[1,3]`, the transform of `P(f)` is `c/(s - ζ₀)`;
yet `x² + y²` is not a square. -/
def LeadingFormClaim : Prop :=
  ∀ (Ω : Set ℂ), Bornology.IsBounded Ω → IsOpen Ω → IsConnected Ω → 0 < volume Ω →
    SemialgSetR (planeSet Ω) →
    ∀ (f : MvPolynomial (Fin 2) ℂ) (d : ℕ), 2 ≤ d → f.totalDegree = d →
    ∀ P : Polynomial ℂ, 0 < P.natDegree →
      RationalAtInfty (cauchy Ω (Polynomial.aeval f P)) → HasMajorityFactor f d

theorem dvd_X_of_sq_dvd_sumsq_aux (ℓ c : MvPolynomial (Fin 2) ℂ) (i : Fin 2)
    (h : (X 0 ^ 2 + X 1 ^ 2 : MvPolynomial (Fin 2) ℂ) = ℓ ^ 2 * c) :
    ℓ ∣ C 2 * X i := by
  have h2 : pderiv i (X 0 ^ 2 + X 1 ^ 2 : MvPolynomial (Fin 2) ℂ) = C 2 * X i := by
    have hC : (C 2 : MvPolynomial (Fin 2) ℂ) = 2 := map_ofNat C 2
    rw [hC]
    fin_cases i <;> simp [Derivation.leibniz_pow, pderiv_X]
  have := congrArg (pderiv i) h
  rw [h2, Derivation.leibniz, Derivation.leibniz_pow] at this
  rw [this]
  refine ⟨ℓ * pderiv i c + c * (2 * pderiv i ℓ), ?_⟩
  simp only [smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, show 2 - 1 = 1 from rfl, pow_one]
  ring

/-- `x² + y² = (x+iy)(x-iy)` has no repeated linear factor. -/
theorem not_pow_dvd_sumsq (ℓ : MvPolynomial (Fin 2) ℂ) (k : ℕ) (hℓ : ℓ.totalDegree = 1)
    (hk : 2 ≤ k) : ¬ ℓ ^ k ∣ (X 0 ^ 2 + X 1 ^ 2 : MvPolynomial (Fin 2) ℂ) := by
  intro hdvd
  obtain ⟨c, hc⟩ := (pow_dvd_pow ℓ hk).trans hdvd
  have hℓ0 : ℓ ≠ 0 := by rintro rfl; simp at hℓ
  have key : ∀ i : Fin 2, ∃ a : ℂ, (C 2 * X i : MvPolynomial (Fin 2) ℂ) = ℓ * C a := by
    intro i
    obtain ⟨u, hu⟩ := dvd_X_of_sq_dvd_sumsq_aux ℓ c i hc
    have hne : (C 2 * X i : MvPolynomial (Fin 2) ℂ) ≠ 0 :=
      mul_ne_zero (by simp) (X_ne_zero i)
    have hu0 : u ≠ 0 := by rintro rfl; exact hne (by simp at hu)
    have hdeg := congrArg totalDegree hu
    rw [totalDegree_mul_of_isDomain hℓ0 hu0, totalDegree_mul_of_isDomain (by simp) (X_ne_zero i),
      hℓ] at hdeg
    simp at hdeg
    have hu' : u.totalDegree = 0 := by omega
    obtain hC := totalDegree_eq_zero_iff_eq_C.mp hu'
    exact ⟨_, by rw [hu]; congr 1⟩
  obtain ⟨a, ha⟩ := key 0
  obtain ⟨b, hb⟩ := key 1
  have hrel : (C b * (C 2 * X 0) : MvPolynomial (Fin 2) ℂ) = C a * (C 2 * X 1) := by
    rw [ha, hb]; ring
  have h1 := congrArg (eval (fun i : Fin 2 => if i = 0 then (1 : ℂ) else 0)) hrel
  have hb0 : b = 0 := by simpa using h1
  rw [hb0] at hb
  have : (C 2 * X 1 : MvPolynomial (Fin 2) ℂ) = 0 := by simp at hb
  exact mul_ne_zero (by simp) (X_ne_zero 1) this

/-- The survey's remark after Claim 8.3: `x² + y²` fails the leading-form test, so (granting
`LeadingFormClaim`) no polynomial with this top part has a rational transform on a bounded
semialgebraic domain. -/
theorem not_hasMajorityFactor_sumsq :
    ¬ HasMajorityFactor (X 0 ^ 2 + X 1 ^ 2 : MvPolynomial (Fin 2) ℂ) 2 := by
  rintro ⟨ℓ, k, hℓ, hk, hdvd, -⟩
  have hhom : (X 0 ^ 2 + X 1 ^ 2 : MvPolynomial (Fin 2) ℂ).IsHomogeneous 2 :=
    ((isHomogeneous_X ℂ 0).pow 2).add ((isHomogeneous_X ℂ 1).pow 2)
  rw [homogeneousComponent_of_mem hhom] at hdvd
  simp at hdvd
  exact not_pow_dvd_sumsq ℓ k hℓ (by omega) hdvd
/-- **The disc-to-square family** of the survey (§7, "From the disc to a square"): for
`0 ≤ u < 1` the component containing the origin of `x² + y² - u x² y² < 1`, that is
`|x| < 1`, `|y| < √((1 - x²)/(1 - u x²))`, written without division.

Sanity checks below: `pathDomain 0` is the unit disc, `pathDomain 1` is the open square
`(-1,1)²`, inside the strip `|x| < 1` membership is the survey's inequality
(`mem_pathDomain_iff`), and for `u < 1` the sublevel set `x² + y² - u x² y² < 1` does not meet
the lines `x = ±1` (`not_sublevel_of_abs_re_eq_one`), so the component of the origin stays in the
strip. -/
def pathDomain (u : ℝ) : Set ℂ :=
  {z : ℂ | |z.re| < 1 ∧ z.im ^ 2 * (1 - u * z.re ^ 2) < 1 - z.re ^ 2}

theorem mem_pathDomain_iff (u : ℝ) (z : ℂ) :
    z ∈ pathDomain u ↔ |z.re| < 1 ∧ z.re ^ 2 + z.im ^ 2 - u * z.re ^ 2 * z.im ^ 2 < 1 := by
  simp only [pathDomain, Set.mem_ofPred_eq]
  refine and_congr_right fun _ => ?_
  constructor <;> intro h <;> nlinarith

theorem not_sublevel_of_abs_re_eq_one {u : ℝ} (hu : u < 1) {z : ℂ} (hz : |z.re| = 1) :
    ¬ z.re ^ 2 + z.im ^ 2 - u * z.re ^ 2 * z.im ^ 2 < 1 := by
  have h1 : z.re ^ 2 = 1 := by rw [← sq_abs, hz, one_pow]
  rw [h1]
  nlinarith [sq_nonneg z.im]

theorem pathDomain_zero : pathDomain 0 = Metric.ball (0 : ℂ) 1 := by
  ext z
  rw [mem_pathDomain_iff, Metric.mem_ball, dist_zero_right, ← sq_lt_one_iff₀ (norm_nonneg z),
    Complex.sq_norm, Complex.normSq_apply]
  constructor
  · rintro ⟨-, h⟩; nlinarith
  · intro h
    refine ⟨?_, by nlinarith⟩
    rw [← sq_lt_one_iff₀ (abs_nonneg _), sq_abs]
    nlinarith [sq_nonneg z.im]

theorem pathDomain_one : pathDomain 1 = {z : ℂ | |z.re| < 1 ∧ |z.im| < 1} := by
  ext z
  simp only [pathDomain, Set.mem_ofPred_eq]
  refine and_congr_right fun hx => ?_
  have hx2 : z.re ^ 2 < 1 := by rw [← sq_abs]; exact (sq_lt_one_iff₀ (abs_nonneg _)).2 hx
  rw [← sq_lt_one_iff₀ (abs_nonneg z.im), sq_abs]
  constructor <;> intro h <;> nlinarith

open scoped Pointwise in
/-- **Survey Proposition 7.6 (analytic path argument).**  In the disc-to-square family
`pathDomain u`, `0 ≤ u < 1`, outside a countable set of parameters every nonconstant complex
polynomial has a transcendental moment series; and the same holds after rescaling each domain
(in particular after scaling it to area `π`).

"Transcendental moment series" is expressed through the transform `H(s) = s⁻¹ G(s⁻¹)`.

An earlier version of this definition took the family as a *parameter* `Ωfam : ℝ → Set ℂ` and so
never said which family the survey means.

Proved in `New/PathAnalytic.lean` (`SemialgMoments.Path.analyticPathStatement`). -/
def AnalyticPathStatement : Prop :=
  ∃ E : Set ℝ, E.Countable ∧ ∀ u ∈ Set.Ico (0 : ℝ) 1, u ∉ E → ∀ c : ℝ, c ≠ 0 →
    ∀ f : MvPolynomial (Fin 2) ℂ, 0 < f.totalDegree →
      ¬ AlgebraicAtInfty (cauchy (c • pathDomain u) f)

/-- The half-length of the stadium's core segment, `c = (1 - r²)/(4r)`. -/
def stadiumC (r : ℝ) : ℝ := (1 - r ^ 2) / (4 * r)

/-- **The stadium `S_r`** of the survey, §8: for `0 < r < 1` the points within distance `r` of
the horizontal segment from `-cπ` to `cπ`, where `c = (1-r²)/(4r)`.

The factor `π` in the half-length is essential and is not decoration: it makes the total area
`4cπr + πr² = π` exactly.  An earlier version of this definition used the segment from `-c` to
`c` and quantified over all `c, r > 0`; that made the `i = j = 0` case of `StadiumStatement`
false, since at `c = r = 1` the area is `4 + π`, and `4 + π = π·p(π²)` would force `4 = 0` by
transcendence of `π`. -/
def stadium (r : ℝ) : Set ℂ :=
  {z : ℂ | ∃ t : ℝ, |t| ≤ stadiumC r * Real.pi ∧ ‖z - (t : ℂ)‖ < r}

/-- Sanity check on `stadium`: for `0 < r < 1` the half-length is positive and the origin is
inside.  A definition that typechecks is not thereby faithful; this is the cheapest guard. -/
theorem zero_mem_stadium {r : ℝ} (hr : 0 < r) (hr1 : r < 1) : (0 : ℂ) ∈ stadium r := by
  refine ⟨0, ?_, by simpa using hr⟩
  have hc : 0 ≤ stadiumC r := by
    rw [stadiumC]
    have h1 : 0 ≤ 1 - r ^ 2 := by nlinarith
    positivity
  simpa using mul_nonneg hc Real.pi_pos.le

/-- **Survey Proposition 8.1 (stadium).**  Every nonconstant complex polynomial on `S_r` has
transcendental moment series, and every mixed moment lies in `π ℚ[π²]`.

Not proved.  The transcendence half depends on the method of survey Proposition 7.6 (proved for
the disc-to-square family in `New/PathAnalytic.lean`); the moment half is proved
for the disc in `New/DiscMoments.lean` (`mixed_moment_disc`), which is the cap contribution. -/
def StadiumStatement : Prop :=
  ∀ r : ℚ, 0 < r → r < 1 →
    (∀ f : MvPolynomial (Fin 2) ℂ, 0 < f.totalDegree →
      ¬ AlgebraicAtInfty (cauchy (stadium (r : ℝ)) f)) ∧
    (∀ i j : ℕ, ∃ p : Polynomial ℚ,
      (∫ z in stadium (r : ℝ), z.re ^ i * z.im ^ j)
        = Real.pi * ((p.map (algebraMap ℚ ℝ)).eval (Real.pi ^ 2)))

/-- **Survey Claim 7.7 (matching finitely many measurements).**  For every `N` there are two
domains of area `π` agreeing on all moments of total order `≤ N`, one with no algebraic witness
at any degree and the other carrying a witness `z^k` for some `k > N`. -/
def MatchingStatement : Prop :=
  ∀ N : ℕ, ∃ Ω₁ Ω₂ : Set ℂ,
    volume Ω₁ = ENNReal.ofReal Real.pi ∧ volume Ω₂ = ENNReal.ofReal Real.pi ∧
    (∀ i j : ℕ, i + j ≤ N →
      (∫ z in Ω₁, z.re ^ i * z.im ^ j) = ∫ z in Ω₂, z.re ^ i * z.im ^ j) ∧
    deltaAlg Ω₁ = ⊤ ∧ ∃ k : ℕ, N < k ∧ IsWitness Ω₂ (Zpoly ^ k)

/-- The survey's "lens" `L = {|y| < √3/2, |x| < √(1-y²) - 1/4}` (§8): two circular arcs, from
the unit circles centred at `±1/4`, joined by two horizontal segments. -/
def lens : Set ℂ :=
  {z : ℂ | |z.im| < Real.sqrt 3 / 2 ∧ |z.re| < Real.sqrt (1 - z.im ^ 2) - 1 / 4}

/-- The survey's sixfold oval `O_d = {r² < 1 + d cos 6θ}` (§8), origin included, written
polynomially: `r⁸ < r⁶ + d · Re z⁶` away from the origin. -/
def oval (d : ℝ) : Set ℂ :=
  {z : ℂ | z = 0 ∨ ‖z‖ ^ 8 < ‖z‖ ^ 6 + d * (z ^ 6).re}

theorem zero_mem_lens : (0 : ℂ) ∈ lens := by
  simp only [lens, Set.mem_ofPred_eq, Complex.zero_im, Complex.zero_re, abs_zero]
  refine ⟨by positivity, ?_⟩
  norm_num

theorem zero_mem_oval (d : ℝ) : (0 : ℂ) ∈ oval d := Or.inl rfl

/-- The lower-bound form `b ≤ δ_rat Ω` used in survey Claim 8.2. -/
def BoundaryRestrictionStatement (Ω : Set ℂ) (b : ℕ) : Prop :=
  (b : ℕ∞) ≤ deltaRat Ω

/-- **Survey Claim 8.2 (restrictions from the boundary)**, in full: `δ_rat(L) ≥ 4`,
`δ_rat(O_d) ≥ 5` for rational `0 < d < 1`, and on `L` rationality in any degree forces `x + iy`
or `x - iy` to divide the top homogeneous part.  The quantification is over all complex
coefficients.

Not proved here; the survey calls the bounds *proposed*.  The arguments in
`notes/quadrature/cubic_traces_dec18.md` and `three_levels_dec18.md` rest on `LeadingFormClaim`,
on traces over the monodromy of the normalised complex boundary curve, and (for the divisibility
clause) on the invariant cycle argument behind `OrbitClaim` together with either `1/π ∉ 𝒫` or a
further proposed planar residue theorem. -/
def BoundaryRestrictionClaim : Prop :=
  BoundaryRestrictionStatement lens 4 ∧
  (∀ d : ℚ, 0 < d → d < 1 → BoundaryRestrictionStatement (oval (d : ℝ)) 5) ∧
  (∀ f : MvPolynomial (Fin 2) ℂ, 0 < f.totalDegree → RationalAtInfty (cauchy lens f) →
    Zpoly ∣ f.homogeneousComponent f.totalDegree ∨
    (MvPolynomial.X 0 - MvPolynomial.C Complex.I * MvPolynomial.X 1) ∣
      f.homogeneousComponent f.totalDegree)

end SemialgMoments

end
end
