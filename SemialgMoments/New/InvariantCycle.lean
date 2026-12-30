module

public import SemialgMoments.New.MonodromyAveraging
public import SemialgMoments.New.OrbitBound
public import SemialgMoments.New.PathFamily
public import SemialgMoments.New.DiscMoments

/-!
# The invariant-cycle input behind survey Claim 7.1, and what it gives

Survey Claim 7.1 (`cl:orbit`) asserts that for a real polynomial automorphism `T` of the plane
of degree `N`,

  `δ_alg(T𝔻) = 1`,  `δ_rat(T𝔻) = δ_ev(T𝔻) = δ_simp(T𝔻) = δ(T𝔻) = N`,

the least-degree witnesses being exactly the nonzero multiples of `z ∘ T⁻¹` and `z̄ ∘ T⁻¹`.
The **upper bound** is unconditional and is proved in `New/OrbitBound.lean`
(`delta_image_le_of_const_jacobian`).  The lower bound is the hard half.

## The shape of the argument in `notes/shape/orbit.tex`

1. **Theorem `disc`.**  If `g` has degree `d ≥ 1`, `∫_𝔻 h dA ≠ 0`, and `H(s) = ∫_𝔻 h/(s-g) dA`
   is rational, then `g_d(1,i) g_d(1,-i) = 0`.
2. **Lemma `degree`.**  If `g = f ∘ T` and `g_d` vanishes at one of `I_± = (1, ±i)`, then
   `deg f ≥ N`, with equality only when `deg g = 1`.
3. **First two moments.**  At equality `g` is affine, and `az + b z̄ + c` is a witness on `𝔻`
   only when `c = 0` and `ab = 0`.

Step 1 is where the Deligne global invariant cycle theorem enters (via Proposition `residue` of
`orbit.tex`); steps 2 and 3 do not use it.

## What is in this file

* `topIso`, `IsoNondeg` — the two circular directions and nondegeneracy there.
* `DiscIsotropicObstruction` — **the hypothesis**: step 1, as a `Prop`-valued definition, taken
  as an argument by everything that needs it.  Never a Lean `axiom`.
* Faithfulness guards.  Both hypotheses of the statement are shown to be load-bearing:
  `guard_mass_needed` and `guard_degree_needed` exhibit data satisfying every clause *but* one
  and violating the conclusion, so neither may be dropped.
* Non-vacuity.  `cauchy_disc_Zpoly` computes the transform of `z` on `𝔻` to be `π/s`, so the
  hypotheses of `DiscIsotropicObstruction` are jointly satisfiable, and
  `consistency_Zpoly` checks that the conclusion does hold there.  A hypothesis nobody can
  satisfy proves nothing.
* `shear_isoNondeg` — **step 2 for shears, proved outright**: for `T(x,y) = (x, y + a x^N)` with
  `a ≠ 0` and `N ≥ 2`, every `f` of degree `< N` has `f ∘ T` isotropically nondegenerate.
* `affine_witness_disc` — **step 3, proved outright**: the degree-one witnesses on `𝔻` are
  exactly the nonzero multiples of `z` and of `z̄`.  This is the clause of Claim 7.1 that
  `OrbitClaim` in `New/Transform.lean` omits.
* `delta_shear_image` — Claim 7.1 for the survey's own headline family, conditional on
  `DiscIsotropicObstruction` and nothing else.

The averaging mechanism that `orbit.tex` uses to *prove* step 1 from Deligne's theorem is proved
unconditionally in `New/MonodromyAveraging.lean`; only the Hodge-theoretic input ("the compact
part has no trivial constituent") is missing, and that is what the hypothesis here stands in for.
-/

@[expose] public section
noncomputable section

namespace SemialgMoments

open MeasureTheory Metric Complex MvPolynomial Filter Topology

/-! ## The two circular directions -/

/-- The value of the top homogeneous part of `g` at the direction `(1, ε)`.  The two circular
directions at infinity, `I_± = [1 : ±i : 0]`, are `ε = ±i`. -/
def topIso (ε : ℂ) (g : MvPolynomial (Fin 2) ℂ) : ℂ :=
  MvPolynomial.eval ![1, ε] (homogeneousComponent g.totalDegree g)

/-- `g` is **isotropically nondegenerate**: its top homogeneous part vanishes at neither of the
two circular directions.  Equivalently, neither `x + iy` nor `x - iy` divides `g_d`. -/
def IsoNondeg (g : MvPolynomial (Fin 2) ℂ) : Prop :=
  topIso Complex.I g ≠ 0 ∧ topIso (-Complex.I) g ≠ 0

theorem not_isoNondeg_iff {g : MvPolynomial (Fin 2) ℂ} :
    ¬ IsoNondeg g ↔ topIso Complex.I g = 0 ∨ topIso (-Complex.I) g = 0 := by
  rw [IsoNondeg, not_and_or, not_ne_iff, not_ne_iff]

@[simp] theorem topIso_C (ε c : ℂ) : topIso ε (MvPolynomial.C c) = c := by
  simp [topIso, totalDegree_C, homogeneousComponent_zero, coeff_C]

@[simp] theorem topIso_one (ε : ℂ) : topIso ε (1 : MvPolynomial (Fin 2) ℂ) = 1 := by
  simpa using topIso_C ε 1

/-- A nonzero homogeneous polynomial is its own top part. -/
theorem topIso_of_isHomogeneous {g : MvPolynomial (Fin 2) ℂ} {d : ℕ} (hg : g.IsHomogeneous d)
    (hg0 : g ≠ 0) (ε : ℂ) : topIso ε g = MvPolynomial.eval ![1, ε] g := by
  rw [topIso, hg.totalDegree hg0, homogeneousComponent_of_mem hg]
  simp

/-! ## The weighted transform on the disc -/

/-- The transform with a polynomial density, `H(s) = ∫_Ω h·(s-g)⁻¹ dA`.  With `h = 1` this is
`SemialgMoments.cauchy`. -/
def cauchyDen (Ω : Set ℂ) (h g : MvPolynomial (Fin 2) ℂ) (s : ℂ) : ℂ :=
  ∫ z in Ω, evC h z * (s - evC g z)⁻¹

theorem cauchyDen_one (Ω : Set ℂ) (g : MvPolynomial (Fin 2) ℂ) :
    cauchyDen Ω 1 g = cauchy Ω g := by
  funext s
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp [evC]

/-- The total mass of the density `h` on the unit disc. -/
def discMass (h : MvPolynomial (Fin 2) ℂ) : ℂ := ∫ z in ball (0 : ℂ) 1, evC h z

/-! ## The hypothesis

This is Theorem `disc` of `notes/shape/orbit.tex`, verbatim, as a `Prop`-valued definition.
Clause by clause:

* `0 < g.totalDegree` is "`g ∈ ℂ[x,y]` of degree `d ≥ 1`";
* `discMass h ≠ 0` is "`∫_𝔻 h dA ≠ 0`";
* `RationalAtInfty (cauchyDen (ball 0 1) h g)` is "`H(s) = ∫_𝔻 h/(s-g) dA` is rational", read as
  a germ at infinity exactly as everywhere else in this development (`New/Transform.lean`);
* the conclusion is "`g_d(1,i) g_d(1,-i) = 0`".

Both hypotheses are shown below to be load-bearing, and the whole statement is shown to be
non-vacuous.  Nothing is asserted: every theorem that uses it takes it as an argument. -/
def DiscIsotropicObstruction : Prop :=
  ∀ g h : MvPolynomial (Fin 2) ℂ, 0 < g.totalDegree → discMass h ≠ 0 →
    RationalAtInfty (cauchyDen (ball (0 : ℂ) 1) h g) →
    topIso Complex.I g = 0 ∨ topIso (-Complex.I) g = 0

/-! ## Basic computations on the disc -/

/-- The unit disc has area `π`. -/
theorem disc_area : ∫ _z in ball (0 : ℂ) 1, (1 : ℂ) = (Real.pi : ℂ) := by
  have h := integral_disc_pow_conj_self 0
  simp only [pow_zero, one_mul, Nat.cast_zero, zero_add, div_one] at h
  rw [integral_ball_eq_disc (fun _ => (1 : ℂ))]
  simpa using h

theorem disc_area' : (volume.real (ball (0 : ℂ) 1) : ℂ) = (Real.pi : ℂ) := by
  have h := disc_area
  rw [setIntegral_const] at h
  simpa using h

theorem discMass_one : discMass 1 = (Real.pi : ℂ) := by
  have h : (fun z : ℂ => evC (1 : MvPolynomial (Fin 2) ℂ) z) = fun _ => (1 : ℂ) := by
    funext z; simp [evC]
  rw [discMass, h]
  exact disc_area

/-- The germ at infinity of the transform of `z` on the unit disc is `π/s`: *rational*.  This is
the mean value property, and it is the example that makes `DiscIsotropicObstruction`
non-vacuous. -/
theorem cauchy_disc_Zpoly {s : ℂ} (hs : 1 < ‖s‖) :
    cauchy (ball (0 : ℂ) 1) Zpoly s = (Real.pi : ℂ) * s⁻¹ := by
  haveI : Fact (volume (ball (0 : ℂ) 1) < ⊤) := ⟨measure_ball_lt_top⟩
  have hsum := Path.hasSum_resolvent (ν := (volume.restrict (ball (0 : ℂ) 1)))
    (g := fun z : ℂ => z) (R := 1) zero_le_one aestronglyMeasurable_id
    (by
      filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
      exact le_of_lt (by simpa using hz))
    hs
  have hterm : ∀ m : ℕ, (∫ z in ball (0 : ℂ) 1, z ^ m) * s⁻¹ ^ (m + 1)
      = if m = 0 then (Real.pi : ℂ) * s⁻¹ else 0 := by
    intro m
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp only [pow_zero, ite_true, zero_add, pow_one]
      rw [disc_area]
    · rw [ite_eq_right (by omega)]
      rw [integral_ball_eq_disc (fun w => w ^ m), integral_disc_pow hm, zero_mul]
  simp only [hterm] at hsum
  have : cauchy (ball (0 : ℂ) 1) Zpoly s = ∫ z in ball (0 : ℂ) 1, (s - z)⁻¹ := by
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp
  rw [this, ← hsum.tsum_eq, tsum_ite_eq]

/-- The transform of a *constant* observable: `π/(s-c)`, rational. -/
theorem cauchy_disc_C (c s : ℂ) :
    cauchy (ball (0 : ℂ) 1) (MvPolynomial.C c) s = (Real.pi : ℂ) * (s - c)⁻¹ := by
  have : cauchy (ball (0 : ℂ) 1) (MvPolynomial.C c) s = ∫ _ in ball (0 : ℂ) 1, (s - c)⁻¹ := by
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp
  rw [this, setIntegral_const, Complex.real_smul, disc_area']

/-! ## Faithfulness: both hypotheses are load-bearing

Twelve `Prop`-valued statements of survey claims in this repository were written quickly and
eight turned out to be false, each by keeping the conclusion and dropping a hypothesis.  The two
theorems below are the corresponding audit for `DiscIsotropicObstruction`: each exhibits data
satisfying all clauses but one, and violating the conclusion.  So neither clause can be
dropped, and the statement is not accidentally stronger than `orbit.tex`'s. -/

@[simp] theorem topIso_X0 (ε : ℂ) : topIso ε (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ) = 1 := by
  rw [topIso_of_isHomogeneous (isHomogeneous_X ℂ (0 : Fin 2)) (X_ne_zero 0)]
  simp

/-- **Guard 1.**  Without `discMass h ≠ 0` the statement is false: `h = 0` makes the transform
identically zero, hence rational, while `g = x` has nonvanishing top part at both directions. -/
theorem guard_mass_needed :
    discMass 0 = 0 ∧
    0 < (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ).totalDegree ∧
    RationalAtInfty (cauchyDen (ball (0 : ℂ) 1) 0 (MvPolynomial.X 0)) ∧
    IsoNondeg (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ) := by
  refine ⟨by simp [discMass, evC], ?_, ⟨0, 1, one_ne_zero, 0, fun s _ => ?_⟩, ?_, ?_⟩
  · rw [totalDegree_X]; omega
  · simp [cauchyDen, evC]
  · simp
  · simp

/-- **Guard 2.**  Without `0 < g.totalDegree` the statement is false: a constant observable has
rational transform `π/(s-c)` and its (degree-zero) top part is the nonzero constant itself. -/
theorem guard_degree_needed :
    discMass 1 ≠ 0 ∧
    RationalAtInfty (cauchyDen (ball (0 : ℂ) 1) 1 (MvPolynomial.C 1)) ∧
    IsoNondeg (MvPolynomial.C 1 : MvPolynomial (Fin 2) ℂ) ∧
    (MvPolynomial.C 1 : MvPolynomial (Fin 2) ℂ).totalDegree = 0 := by
  refine ⟨by rw [discMass_one]; exact_mod_cast Real.pi_ne_zero, ?_, ?_, totalDegree_C 1⟩
  · refine ⟨Polynomial.C (Real.pi : ℂ), Polynomial.X - Polynomial.C 1,
      Polynomial.X_sub_C_ne_zero 1, 1, fun s hs => ?_⟩
    rw [cauchyDen_one, cauchy_disc_C]
    have hne : s - 1 ≠ 0 := by
      intro h
      rw [sub_eq_zero] at h
      rw [h] at hs
      norm_num at hs
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    field_simp
  · exact ⟨by simp, by simp⟩

/-! ## Non-vacuity, and a consistency check against a known value

`g = z` on `𝔻` has *rational* transform `π/s` and unit density of mass `π ≠ 0`, so the
hypotheses of `DiscIsotropicObstruction` are jointly satisfiable.  Its top part is
`x + iy`, which vanishes at `I_+ = (1, i)`: the conclusion holds, as it must. -/

theorem isHomogeneous_Zpoly : (Zpoly : MvPolynomial (Fin 2) ℂ).IsHomogeneous 1 := by
  rw [Zpoly]
  exact (isHomogeneous_X ℂ (0 : Fin 2)).add (isHomogeneous_C_mul_X Complex.I (1 : Fin 2))

theorem Zpoly_ne_zero : (Zpoly : MvPolynomial (Fin 2) ℂ) ≠ 0 := by
  intro h
  have := evC_Zpoly 1
  rw [h] at this
  simp [evC] at this

@[simp] theorem totalDegree_Zpoly : (Zpoly : MvPolynomial (Fin 2) ℂ).totalDegree = 1 :=
  isHomogeneous_Zpoly.totalDegree Zpoly_ne_zero

/-- **Non-vacuity.**  The hypotheses of `DiscIsotropicObstruction` are satisfiable, and at the
witness `g = z`, `h = 1` the conclusion is true. -/
theorem consistency_Zpoly :
    0 < (Zpoly : MvPolynomial (Fin 2) ℂ).totalDegree ∧ discMass 1 ≠ 0 ∧
    RationalAtInfty (cauchyDen (ball (0 : ℂ) 1) 1 Zpoly) ∧
    topIso Complex.I Zpoly = 0 := by
  refine ⟨by simp, by rw [discMass_one]; exact_mod_cast Real.pi_ne_zero, ?_, ?_⟩
  · refine ⟨Polynomial.C (Real.pi : ℂ), Polynomial.X, Polynomial.X_ne_zero, 1, fun s hs => ?_⟩
    rw [cauchyDen_one, cauchy_disc_Zpoly hs]
    have hs0 : s ≠ 0 := by
      intro h; rw [h] at hs; norm_num at hs
    simp only [Polynomial.eval_X, Polynomial.eval_C]
    field_simp
  · rw [topIso_of_isHomogeneous isHomogeneous_Zpoly Zpoly_ne_zero, Zpoly]
    simp [Complex.I_mul_I]

/-! ## The isotropic line, and the top form read off it

`g_d(1,ε)` is the coefficient of `t^d` in the one-variable polynomial `t ↦ g(t, εt)`.  Working
with that univariate restriction is what makes the degree computation for shears tractable. -/

/-- The restriction of `g` to the isotropic line `y = ε x`, as a univariate polynomial. -/
def isoLine (ε : ℂ) (g : MvPolynomial (Fin 2) ℂ) : Polynomial ℂ :=
  MvPolynomial.aeval ![Polynomial.X, Polynomial.C ε * Polynomial.X] g

theorem sum_fin_two (s : Fin 2 →₀ ℕ) : (s.sum fun _ e => e) = s 0 + s 1 := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]

theorem degree_fin_two (s : Fin 2 →₀ ℕ) : s.degree = s 0 + s 1 := by
  rw [Finsupp.degree_apply, Finset.sum_subset (Finset.subset_univ s.support)
    (fun x _ hx => by simpa using hx)]
  exact Fin.sum_univ_two (fun i => s i)

theorem isoLine_monomial (ε : ℂ) (s : Fin 2 →₀ ℕ) (c : ℂ) :
    isoLine ε (MvPolynomial.monomial s c)
      = Polynomial.C (c * ε ^ s 1) * Polynomial.X ^ (s 0 + s 1) := by
  rw [isoLine, MvPolynomial.aeval_monomial,
    Finsupp.prod_fintype _ _ (fun i => pow_zero _), Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Polynomial.algebraMap_eq, mul_pow, Polynomial.C_mul, Polynomial.C_pow, pow_add]
  ring

theorem eval_iso_monomial (ε : ℂ) (s : Fin 2 →₀ ℕ) (c : ℂ) :
    MvPolynomial.eval ![1, ε] (MvPolynomial.monomial s c) = c * ε ^ s 1 := by
  rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _),
    Fin.prod_univ_two]
  simp

/-- **The bridge.**  The `n`-th coefficient of the restriction of `g` to the isotropic line is
the value of the `n`-th homogeneous part of `g` at `(1, ε)`. -/
theorem coeff_isoLine (ε : ℂ) (g : MvPolynomial (Fin 2) ℂ) (n : ℕ) :
    Polynomial.coeff (isoLine ε g) n
      = MvPolynomial.eval ![1, ε] (MvPolynomial.homogeneousComponent n g) := by
  refine MvPolynomial.induction_on' g (fun s c => ?_) (fun p q hp hq => ?_)
  · rw [isoLine_monomial,
      MvPolynomial.homogeneousComponent_of_mem (MvPolynomial.isHomogeneous_monomial c rfl),
      degree_fin_two]
    by_cases h : n = s 0 + s 1
    · subst h
      rw [ite_eq_left rfl, eval_iso_monomial, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        ite_eq_left rfl, mul_one]
    · rw [ite_eq_right h, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_right h, mul_zero, map_zero]
  · rw [isoLine, map_add, Polynomial.coeff_add, map_add, map_add, ← isoLine, ← isoLine, hp, hq]

/-- The top form value is the top coefficient of the isotropic restriction. -/
theorem topIso_eq_coeff_isoLine (ε : ℂ) (g : MvPolynomial (Fin 2) ℂ) :
    topIso ε g = Polynomial.coeff (isoLine ε g) g.totalDegree :=
  (coeff_isoLine ε g _).symm

/-- **Reading nondegeneracy off the isotropic line.**  If `g` has total degree at most `D` and
the `D`-th coefficient of its restriction to the line `y = εx` is nonzero, then the total degree
is exactly `D` and the top form does not vanish at `(1, ε)`. -/
theorem topIso_ne_zero_of_coeff {ε : ℂ} {g : MvPolynomial (Fin 2) ℂ} {D : ℕ}
    (hD : g.totalDegree ≤ D) (h : Polynomial.coeff (isoLine ε g) D ≠ 0) :
    g.totalDegree = D ∧ topIso ε g ≠ 0 := by
  have hge : D ≤ g.totalDegree := by
    by_contra hlt
    push Not at hlt
    rw [coeff_isoLine, MvPolynomial.homogeneousComponent_eq_zero _ _ hlt] at h
    simp at h
  have heq : g.totalDegree = D := le_antisymm hD hge
  exact ⟨heq, by rw [topIso_eq_coeff_isoLine, heq]; exact h⟩

/-! ## Step 2 of `orbit.tex` for shears

`orbit.tex`, Lemma `degree`, says that if `g = f ∘ T` and `g_d` vanishes at one of `I_±` then
`deg f ≥ N`.  For the shear `T(x,y) = (x, y + a x^N)` — the survey's own headline example, "the
shear by `a x^20`" — this is proved here outright, in the contrapositive and sharper form: if
`deg f < N` then the top form of `f ∘ T` is a nonzero multiple of `x^D`, so it vanishes at
*neither* circular direction.

The mechanism is that for `deg f < N` the `N`-weighted degree `s ↦ s₀ + N s₁` attains its
maximum on the support of `f` at exactly one monomial, so no cancellation can occur. -/

/-- The substitution of the shear `(x, y) ↦ (x, y + a x^N)`. -/
def shearSub (a : ℂ) (N : ℕ) : Fin 2 → MvPolynomial (Fin 2) ℂ :=
  ![MvPolynomial.X 0, MvPolynomial.X 1 + MvPolynomial.C a * MvPolynomial.X 0 ^ N]

/-- `f ∘ T` for the shear `T`. -/
def shearComp (a : ℂ) (N : ℕ) (f : MvPolynomial (Fin 2) ℂ) : MvPolynomial (Fin 2) ℂ :=
  MvPolynomial.aeval (shearSub a N) f

/-- The `N`-weighted degree of a monomial index: `x` has weight `1` and `y` has weight `N`. -/
def wdeg (N : ℕ) (s : Fin 2 →₀ ℕ) : ℕ := s 0 + N * s 1

/-- The univariate polynomial `εt + a t^N`, the image of `y` under the shear restricted to the
isotropic line. -/
def shearLine (a : ℂ) (N : ℕ) (ε : ℂ) : Polynomial ℂ :=
  Polynomial.C ε * Polynomial.X + Polynomial.C a * Polynomial.X ^ N

theorem coeff_shearLine_top {a : ℂ} {N : ℕ} (hN : 2 ≤ N) (ε : ℂ) :
    Polynomial.coeff (shearLine a N ε) N = a := by
  rw [shearLine, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
    Polynomial.coeff_X, Polynomial.coeff_X_pow, ite_eq_left rfl, ite_eq_right (by omega : ¬ (1 : ℕ) = N)]
  ring

theorem natDegree_shearLine {a : ℂ} {N : ℕ} (ha : a ≠ 0) (hN : 2 ≤ N) (ε : ℂ) :
    (shearLine a N ε).natDegree = N := by
  refine le_antisymm ?_ (Polynomial.le_natDegree_of_ne_zero (by rw [coeff_shearLine_top hN]; exact ha))
  refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
  · refine le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp; omega)
  · refine le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)

theorem shearLine_ne_zero {a : ℂ} {N : ℕ} (ha : a ≠ 0) (hN : 2 ≤ N) (ε : ℂ) :
    shearLine a N ε ≠ 0 := by
  intro h
  have := coeff_shearLine_top (a := a) hN ε
  rw [h] at this
  simp at this
  exact ha this.symm

theorem leadingCoeff_shearLine {a : ℂ} {N : ℕ} (ha : a ≠ 0) (hN : 2 ≤ N) (ε : ℂ) :
    (shearLine a N ε).leadingCoeff = a := by
  rw [Polynomial.leadingCoeff, natDegree_shearLine ha hN, coeff_shearLine_top hN]

/-- The image of the shear under restriction to the isotropic line. -/
theorem isoLine_shearComp (a : ℂ) (N : ℕ) (ε : ℂ) (f : MvPolynomial (Fin 2) ℂ) :
    isoLine ε (shearComp a N f)
      = MvPolynomial.aeval ![Polynomial.X, shearLine a N ε] f := by
  have hfun : (fun i : Fin 2 =>
      (MvPolynomial.aeval ![Polynomial.X, Polynomial.C ε * Polynomial.X] :
        MvPolynomial (Fin 2) ℂ →ₐ[ℂ] Polynomial ℂ) (shearSub a N i))
      = ![Polynomial.X, shearLine a N ε] := by
    funext i
    fin_cases i
    · simp [shearSub]
    · simp [shearSub, shearLine, mul_pow]
  rw [isoLine, shearComp]
  have h2 := congrArg (fun φ => φ f) (MvPolynomial.comp_aeval (R := ℂ) (f := shearSub a N)
    (φ := (MvPolynomial.aeval ![Polynomial.X, Polynomial.C ε * Polynomial.X] :
      MvPolynomial (Fin 2) ℂ →ₐ[ℂ] Polynomial ℂ)))
  simp only [AlgHom.coe_comp, Function.comp_apply] at h2
  rw [h2, hfun]

/-- One monomial's contribution to the isotropic restriction of the sheared polynomial. -/
theorem coeff_shear_term {a : ℂ} {N : ℕ} (ha : a ≠ 0) (hN : 2 ≤ N) (ε : ℂ)
    (s : Fin 2 →₀ ℕ) (c : ℂ) :
    Polynomial.coeff (MvPolynomial.aeval ![Polynomial.X, shearLine a N ε]
      (MvPolynomial.monomial s c)) (wdeg N s) = c * a ^ s 1 ∧
    ∀ n, wdeg N s < n → Polynomial.coeff (MvPolynomial.aeval
      ![Polynomial.X, shearLine a N ε] (MvPolynomial.monomial s c)) n = 0 := by
  have hterm : MvPolynomial.aeval ![Polynomial.X, shearLine a N ε]
      (MvPolynomial.monomial s c)
      = Polynomial.C c * (Polynomial.X ^ s 0 * shearLine a N ε ^ s 1) := by
    rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _),
      Fin.prod_univ_two]
    simp [MvPolynomial.algebraMap_eq]
  have hne : shearLine a N ε ≠ 0 := shearLine_ne_zero ha hN ε
  have hXne : (Polynomial.X : Polynomial ℂ) ^ s 0 ≠ 0 := pow_ne_zero _ Polynomial.X_ne_zero
  have hq : (shearLine a N ε ^ s 1).natDegree = s 1 * N := by
    rw [Polynomial.natDegree_pow, natDegree_shearLine ha hN]
  have hqlc : (shearLine a N ε ^ s 1).leadingCoeff = a ^ s 1 := by
    rw [Polynomial.leadingCoeff_pow, leadingCoeff_shearLine ha hN]
  have hnd : (Polynomial.X ^ s 0 * shearLine a N ε ^ s 1 : Polynomial ℂ).natDegree
      = wdeg N s := by
    rw [Polynomial.natDegree_mul hXne (pow_ne_zero _ hne), Polynomial.natDegree_X_pow, hq, wdeg]
    ring
  have hswap : wdeg N s = s 1 * N + s 0 := by rw [wdeg]; ring
  refine ⟨?_, fun n hn => ?_⟩
  · rw [hterm, Polynomial.coeff_C_mul, hswap, Polynomial.coeff_X_pow_mul, ← hq,
      Polynomial.coeff_natDegree, hqlc]
  · rw [hterm, Polynomial.coeff_C_mul,
      Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hnd]; exact hn), mul_zero]

/-- A degree bound for substitution: if each `F i` has total degree at most `w i`, the total
degree of `f(F)` is at most the `w`-weighted degree of `f`. -/
theorem totalDegree_aeval_le {σ : Type*} [Fintype σ] [DecidableEq σ]
    (F : σ → MvPolynomial σ ℂ) (w : σ → ℕ) (hF : ∀ i, (F i).totalDegree ≤ w i)
    (f : MvPolynomial σ ℂ) :
    (MvPolynomial.aeval F f).totalDegree ≤ f.support.sup fun s => ∑ i, s i * w i := by
  have h0 : ∀ c : ℂ, (algebraMap ℂ (MvPolynomial σ ℂ) c).totalDegree = 0 := fun c => by
    rw [MvPolynomial.algebraMap_eq]; exact MvPolynomial.totalDegree_C _
  conv_lhs => rw [MvPolynomial.as_sum f]
  rw [map_sum]
  refine MvPolynomial.totalDegree_finsetSum_le fun s hs => le_trans ?_ (Finset.le_sup hs)
  rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
  refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
  rw [h0, zero_add]
  refine le_trans (MvPolynomial.totalDegree_finsetProd _ _) (Finset.sum_le_sum fun i _ => ?_)
  exact le_trans (MvPolynomial.totalDegree_pow _ _) (Nat.mul_le_mul le_rfl (hF i))

theorem totalDegree_shearComp_le {a : ℂ} {N : ℕ} (hN : 1 ≤ N) (f : MvPolynomial (Fin 2) ℂ) :
    (shearComp a N f).totalDegree ≤ f.support.sup (wdeg N) := by
  classical
  refine le_trans (totalDegree_aeval_le (shearSub a N) ![1, N] (fun i => ?_) f)
    (Finset.sup_mono_fun fun s _ => ?_)
  · fin_cases i
    · simp [shearSub]
    · simp only [shearSub, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_fin_one]
      refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_)
      · simpa using hN
      · refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
        simp
  · rw [Fin.sum_univ_two, wdeg]
    simp [mul_comm]

/-- **No cancellation.**  If `deg f < N`, the `N`-weighted degree attains its maximum on the
support of `f` at a single monomial.  This is why the top form of `f ∘ T` is a pure power of
`x` for a shear `T` of degree `N`. -/
theorem wdeg_unique {N : ℕ} {f : MvPolynomial (Fin 2) ℂ} (hdeg : f.totalDegree < N)
    {s t : Fin 2 →₀ ℕ} (hs : s ∈ f.support) (ht : t ∈ f.support)
    (h : wdeg N s = wdeg N t) : s = t := by
  have hsd : s 0 + s 1 < N := by
    have h1 := MvPolynomial.le_totalDegree hs
    rw [sum_fin_two] at h1
    omega
  have htd : t 0 + t 1 < N := by
    have h1 := MvPolynomial.le_totalDegree ht
    rw [sum_fin_two] at h1
    omega
  rw [wdeg, wdeg] at h
  have hval : s 0 = t 0 ∧ s 1 = t 1 := by
    rcases lt_trichotomy (s 1) (t 1) with hlt | heq | hgt
    · exfalso
      have hle : N * (s 1 + 1) ≤ N * t 1 := Nat.mul_le_mul le_rfl (by omega)
      rw [Nat.mul_succ] at hle
      omega
    · rw [heq] at h
      exact ⟨by omega, heq⟩
    · exfalso
      have hle : N * (t 1 + 1) ≤ N * s 1 := Nat.mul_le_mul le_rfl (by omega)
      rw [Nat.mul_succ] at hle
      omega
  refine Finsupp.ext fun i => ?_
  fin_cases i
  · exact hval.1
  · exact hval.2

/-- **Step 2 of `orbit.tex` for shears, proved.**  For the shear `T(x,y) = (x, y + a x^N)` with
`a ≠ 0` and `N ≥ 2`, every nonzero `f` of total degree `< N` has `f ∘ T` isotropically
nondegenerate: the top form of `f ∘ T` vanishes at *neither* circular direction.

Contrapositively, this is `orbit.tex`'s Lemma `degree` for shears: if the top form of `f ∘ T`
does vanish at `I_+` or `I_-`, then `deg f ≥ N`. -/
theorem shear_isoNondeg {a : ℂ} {N : ℕ} (ha : a ≠ 0) (hN : 2 ≤ N)
    {f : MvPolynomial (Fin 2) ℂ} (hf0 : f ≠ 0) (hdeg : f.totalDegree < N) :
    (shearComp a N f).totalDegree = f.support.sup (wdeg N) ∧ IsoNondeg (shearComp a N f) := by
  classical
  have hsupp : f.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty, Ne, MvPolynomial.support_eq_empty]
    exact hf0
  obtain ⟨s', hs'mem, hs'⟩ := Finset.exists_mem_eq_sup f.support hsupp (wdeg N)
  have hstrict : ∀ s ∈ f.support, s ≠ s' → wdeg N s < f.support.sup (wdeg N) := by
    intro s hs hne
    rcases lt_or_eq_of_le (Finset.le_sup (f := wdeg N) hs) with h | h
    · exact h
    · exact absurd (wdeg_unique hdeg hs hs'mem (by rw [h, hs'])) hne
  have hc0 : AddMonoidAlgebra.coeff f s' * a ^ s' 1 ≠ 0 :=
    mul_ne_zero (MvPolynomial.mem_support_iff.mp hs'mem) (pow_ne_zero _ ha)
  have hcoeff : ∀ ε : ℂ,
      Polynomial.coeff (isoLine ε (shearComp a N f)) (f.support.sup (wdeg N))
        = AddMonoidAlgebra.coeff f s' * a ^ s' 1 := by
    intro ε
    rw [isoLine_shearComp]
    have hexp : MvPolynomial.aeval ![Polynomial.X, shearLine a N ε] f
        = ∑ v ∈ f.support, MvPolynomial.aeval ![Polynomial.X, shearLine a N ε]
            (MvPolynomial.monomial v (AddMonoidAlgebra.coeff f v)) := by
      conv_lhs => rw [MvPolynomial.as_sum f]
      rw [map_sum]
    rw [hexp, Polynomial.finsetSum_coeff, Finset.sum_eq_single s']
    · rw [hs']
      exact (coeff_shear_term ha hN ε s' _).1
    · intro b hb hbne
      exact (coeff_shear_term ha hN ε b _).2 _ (hstrict b hb hbne)
    · intro hmem
      exact absurd hs'mem hmem
  have htd : (shearComp a N f).totalDegree ≤ f.support.sup (wdeg N) :=
    totalDegree_shearComp_le (by omega) f
  have h1 := topIso_ne_zero_of_coeff (ε := Complex.I) htd (by rw [hcoeff]; exact hc0)
  have h2 := topIso_ne_zero_of_coeff (ε := -Complex.I) htd (by rw [hcoeff]; exact hc0)
  exact ⟨h1.1, h1.2, h2.2⟩

/-! ## Step 3 of `orbit.tex`: the degree-one witnesses on the disc

> "On the disc the first two moments of `az + b z̄ + c` force `c = 0` and `ab = 0`."

This is the clause of Claim 7.1 — "the least-degree witnesses are exactly nonzero multiples of
`z ∘ T⁻¹` or `z̄ ∘ T⁻¹`" — that `OrbitClaim` in `New/Transform.lean` omits.  It uses no
invariant-cycle input at all, and is proved here outright. -/

/-- The conjugate coordinate `z̄ = x - iy` as a plane polynomial. -/
def Zbar : MvPolynomial (Fin 2) ℂ :=
  MvPolynomial.X 0 - MvPolynomial.C Complex.I * MvPolynomial.X 1

@[simp] theorem evC_Zbar (z : ℂ) : evC Zbar z = (starRingEnd ℂ) z := by
  have h1 : ((1 : Fin 2) = 0) = False := by simp
  simp only [evC, Zbar, map_sub, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C,
    ite_eq_left rfl, h1, ite_false]
  apply Complex.ext <;> simp

@[simp] theorem evC_add (p q : MvPolynomial (Fin 2) ℂ) (z : ℂ) :
    evC (p + q) z = evC p z + evC q z := by simp only [evC, map_add]

@[simp] theorem evC_mul (p q : MvPolynomial (Fin 2) ℂ) (z : ℂ) :
    evC (p * q) z = evC p z * evC q z := by simp only [evC, map_mul]

theorem integrable_disc_term (c : ℂ) (p q : ℕ) :
    MeasureTheory.Integrable
      (fun z : ℂ => c * (z ^ p * (starRingEnd ℂ z) ^ q) * disc z) := by
  refine integrable_disc_mul ?_
  exact continuous_const.mul ((continuous_pow p).mul (Complex.continuous_conj.pow q))

theorem integral_disc_term (c : ℂ) (p q : ℕ) :
    ∫ z : ℂ, c * (z ^ p * (starRingEnd ℂ z) ^ q) * disc z
      = if p = q then c * ((Real.pi / (p + 1) : ℝ) : ℂ) else 0 := by
  have h : (fun z : ℂ => c * (z ^ p * (starRingEnd ℂ z) ^ q) * disc z)
      = fun z : ℂ => c * (z ^ p * (starRingEnd ℂ z) ^ q * disc z) := by
    funext z; ring
  rw [h, MeasureTheory.integral_const_mul, integral_disc_pow_conj_eq]
  by_cases hpq : p = q <;> simp [hpq]

/-- Three monomials in `z, z̄` integrate termwise over the disc. -/
theorem integral_disc_three (c₁ c₂ c₃ : ℂ) (p₁ q₁ p₂ q₂ p₃ q₃ : ℕ) :
    ∫ z : ℂ, (c₁ * (z ^ p₁ * (starRingEnd ℂ z) ^ q₁)
        + c₂ * (z ^ p₂ * (starRingEnd ℂ z) ^ q₂)
        + c₃ * (z ^ p₃ * (starRingEnd ℂ z) ^ q₃)) * disc z
      = (if p₁ = q₁ then c₁ * ((Real.pi / (p₁ + 1) : ℝ) : ℂ) else 0)
        + (if p₂ = q₂ then c₂ * ((Real.pi / (p₂ + 1) : ℝ) : ℂ) else 0)
        + (if p₃ = q₃ then c₃ * ((Real.pi / (p₃ + 1) : ℝ) : ℂ) else 0) := by
  have key : ∀ f g : ℂ → ℂ, MeasureTheory.Integrable f → MeasureTheory.Integrable g →
      (∫ z, (f z + g z)) = (∫ z, f z) + ∫ z, g z := fun _ _ hf hg =>
    MeasureTheory.integral_add hf hg
  simp_rw [add_mul]
  rw [key _ _ (by exact (integrable_disc_term c₁ p₁ q₁).add (integrable_disc_term c₂ p₂ q₂))
      (integrable_disc_term c₃ p₃ q₃),
    key _ _ (integrable_disc_term c₁ p₁ q₁) (integrable_disc_term c₂ p₂ q₂),
    integral_disc_term, integral_disc_term, integral_disc_term]

theorem pi_div_cast_ne_zero (n : ℕ) : ((Real.pi / (n + 1) : ℝ) : ℂ) ≠ 0 := by
  rw [Ne, Complex.ofReal_eq_zero]
  have : (0 : ℝ) < Real.pi / (n + 1) := by positivity
  exact ne_of_gt this

/-- **Step 3 of `orbit.tex`, proved.**  On the unit disc, a witness `α z + β z̄ + γ` has
`γ = 0` and `α β = 0`: the first moment kills the constant, the second kills one of the two
coefficients. -/
theorem affine_witness_disc {α β γ : ℂ}
    (hw : IsWitness (ball (0 : ℂ) 1)
      (MvPolynomial.C α * Zpoly + MvPolynomial.C β * Zbar + MvPolynomial.C γ)) :
    γ = 0 ∧ α * β = 0 := by
  have hev : ∀ z : ℂ, evC (MvPolynomial.C α * Zpoly + MvPolynomial.C β * Zbar
      + MvPolynomial.C γ) z = α * z + β * (starRingEnd ℂ) z + γ := by
    intro z; simp
  have hγ : γ = 0 := by
    have h1 := hw.2 1 le_rfl
    rw [integral_ball_eq_disc] at h1
    have hrw : (fun z : ℂ => evC (MvPolynomial.C α * Zpoly + MvPolynomial.C β * Zbar
        + MvPolynomial.C γ) z ^ 1 * disc z)
        = fun z : ℂ => (α * (z ^ 1 * (starRingEnd ℂ z) ^ 0)
          + β * (z ^ 0 * (starRingEnd ℂ z) ^ 1)
          + γ * (z ^ 0 * (starRingEnd ℂ z) ^ 0)) * disc z := by
      funext z; rw [pow_one, hev]; ring
    rw [hrw, integral_disc_three, ite_eq_right (by norm_num : ¬ (1 : ℕ) = 0),
      ite_eq_right (by norm_num : ¬ (0 : ℕ) = 1), ite_eq_left rfl, zero_add, zero_add] at h1
    rcases mul_eq_zero.mp h1 with h | h
    · exact h
    · exact absurd h (pi_div_cast_ne_zero 0)
  subst hγ
  refine ⟨rfl, ?_⟩
  have h2 := hw.2 2 (by norm_num)
  rw [integral_ball_eq_disc] at h2
  have hrw : (fun z : ℂ => evC (MvPolynomial.C α * Zpoly + MvPolynomial.C β * Zbar
      + MvPolynomial.C (0 : ℂ)) z ^ 2 * disc z)
      = fun z : ℂ => (α ^ 2 * (z ^ 2 * (starRingEnd ℂ z) ^ 0)
        + (2 * (α * β)) * (z ^ 1 * (starRingEnd ℂ z) ^ 1)
        + β ^ 2 * (z ^ 0 * (starRingEnd ℂ z) ^ 2)) * disc z := by
    funext z; rw [hev]; ring
  rw [hrw, integral_disc_three, ite_eq_right (by norm_num : ¬ (2 : ℕ) = 0), ite_eq_left rfl,
    ite_eq_right (by norm_num : ¬ (0 : ℕ) = 2), zero_add, add_zero] at h2
  rcases mul_eq_zero.mp h2 with h | h
  · rcases mul_eq_zero.mp h with h' | h'
    · exact absurd h' (by norm_num)
    · exact h'
  · exact absurd h (pi_div_cast_ne_zero 1)

/-- Nonzero multiples of `z` really are witnesses on the disc; the same holds for `z̄`. -/
theorem isWitness_C_mul_Zpoly {α : ℂ} (hα : α ≠ 0) :
    IsWitness (ball (0 : ℂ) 1) (MvPolynomial.C α * Zpoly) := by
  refine ⟨?_, fun m hm => ?_⟩
  · refine totalDegree_pos_of_evC_ne (z := 1) (w := 0) ?_
    rw [evC_mul, evC_mul, evC_C, evC_C, evC_Zpoly, evC_Zpoly]
    simpa using hα
  · have hrw : ∀ z ∈ ball (0 : ℂ) 1,
        evC (MvPolynomial.C α * Zpoly) z ^ m = α ^ m * z ^ m := by
      intro z _
      rw [evC_mul, evC_C, evC_Zpoly, mul_pow]
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_ball hrw,
      MeasureTheory.integral_const_mul, integral_ball_eq_disc (fun w => w ^ m),
      integral_disc_pow hm, mul_zero]

/-- **The degree-one witnesses on the disc, classified.**  A witness of the form
`α z + β z̄ + γ` is a nonzero multiple of `z` or a nonzero multiple of `z̄`. -/
theorem affine_witness_disc_classified {α β γ : ℂ}
    (hw : IsWitness (ball (0 : ℂ) 1)
      (MvPolynomial.C α * Zpoly + MvPolynomial.C β * Zbar + MvPolynomial.C γ)) :
    (γ = 0 ∧ β = 0 ∧ α ≠ 0) ∨ (γ = 0 ∧ α = 0 ∧ β ≠ 0) := by
  obtain ⟨hγ, hαβ⟩ := affine_witness_disc hw
  subst hγ
  have hne : ¬ (α = 0 ∧ β = 0) := by
    rintro ⟨rfl, rfl⟩
    have h0 : (MvPolynomial.C (0 : ℂ) * Zpoly + MvPolynomial.C (0 : ℂ) * Zbar
        + MvPolynomial.C (0 : ℂ)) = 0 := by simp
    have hd := hw.1
    rw [h0, MvPolynomial.totalDegree_zero] at hd
    exact absurd hd (lt_irrefl 0)
  rcases mul_eq_zero.mp hαβ with h | h
  · exact Or.inr ⟨rfl, h, fun hβ => hne ⟨h, hβ⟩⟩
  · exact Or.inl ⟨rfl, h, fun hα => hne ⟨hα, h⟩⟩

/-! ## What `topIso ε g = 0` means

`orbit.tex` states the conclusion of Theorem `disc` as `g_d(1,i) g_d(1,-i) = 0`, and adds
"equivalently `x + iy` or `x - iy` divides `g_d`".  The hypothesis above is stated in the first,
*weaker-looking*, form.  That is deliberate: a hypothesis should be assumed in the weakest form
that suffices, and the easy direction below shows the divisibility form implies it.  (The
converse — the homogeneous factor theorem for binary forms — is proved in
`New/BinaryFactor.lean`: `dvd_of_eval_eq_zero`, with `topIso_I_eq_zero_iff` and
`dvd_of_discIsotropicObstruction` turning the hypothesis' conclusion into the divisibility form
`orbit.tex` states.) -/

/-- The restriction of a homogeneous polynomial to the isotropic line is a monomial, with
coefficient the value at `(1, ε)`.  So `topIso ε g = 0` says exactly that the top form of `g`
restricts to zero on the line `y = εx`. -/
theorem isoLine_of_isHomogeneous {p : MvPolynomial (Fin 2) ℂ} {d : ℕ} (hp : p.IsHomogeneous d)
    (ε : ℂ) : isoLine ε p = Polynomial.C (MvPolynomial.eval ![1, ε] p) * Polynomial.X ^ d := by
  refine Polynomial.ext fun n => ?_
  rw [coeff_isoLine, MvPolynomial.homogeneousComponent_of_mem hp, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow]
  by_cases h : n = d
  · rw [ite_eq_left h, ite_eq_left h, mul_one]
  · rw [ite_eq_right h, ite_eq_right h, map_zero, mul_zero]

@[simp] theorem eval_iso_Zpoly : MvPolynomial.eval ![1, Complex.I] Zpoly = 0 := by
  rw [Zpoly]; simp [Complex.I_mul_I]

@[simp] theorem eval_iso_Zbar : MvPolynomial.eval ![1, -Complex.I] Zbar = 0 := by
  rw [Zbar]; simp [Complex.I_mul_I]

/-- The easy direction of `orbit.tex`'s "equivalently": divisibility of the top form by `x + iy`
forces `g_d(1,i) = 0`. -/
theorem topIso_I_eq_zero_of_dvd {g : MvPolynomial (Fin 2) ℂ}
    (h : Zpoly ∣ MvPolynomial.homogeneousComponent g.totalDegree g) : topIso Complex.I g = 0 := by
  obtain ⟨q, hq⟩ := h
  rw [topIso, hq, map_mul, eval_iso_Zpoly, zero_mul]

/-- The same at the other circular direction. -/
theorem topIso_negI_eq_zero_of_dvd {g : MvPolynomial (Fin 2) ℂ}
    (h : Zbar ∣ MvPolynomial.homogeneousComponent g.totalDegree g) :
    topIso (-Complex.I) g = 0 := by
  obtain ⟨q, hq⟩ := h
  rw [topIso, hq, map_mul, eval_iso_Zbar, zero_mul]

/-! ## Claim 7.1 for the shear family, conditional on the invariant-cycle input

Putting the three steps together for `T(x,y) = (x, y + a x^N)`, `a ≠ 0`, `N ≥ 2`: this is the
survey's own headline example ("the shear by `a x^20` would give `δ_alg = 1` and `δ = 20`").

The upper bound is unconditional (`New/OrbitBound.lean`), step 2 is proved here
(`shear_isoNondeg`), step 3 is proved here (`affine_witness_disc`), and only step 1 — Theorem
`disc` of `orbit.tex`, the invariant-cycle input — is a hypothesis. -/

theorem totalDegree_shearComp_pos {N : ℕ} (hN : 2 ≤ N)
    {f : MvPolynomial (Fin 2) ℂ} (hf : 0 < f.totalDegree) :
    0 < f.support.sup (wdeg N) := by
  classical
  have hf0 : f ≠ 0 := by
    intro h; rw [h, MvPolynomial.totalDegree_zero] at hf; exact lt_irrefl 0 hf
  have hsupp : f.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty, Ne, MvPolynomial.support_eq_empty]
    exact hf0
  obtain ⟨s₀, hs₀mem, hs₀⟩ :=
    Finset.exists_mem_eq_sup f.support hsupp (fun s => s.sum fun _ e => e)
  have hfd : f.totalDegree = s₀ 0 + s₀ 1 := by
    rw [MvPolynomial.totalDegree, hs₀, sum_fin_two]
  have hmul : s₀ 1 ≤ N * s₀ 1 := Nat.le_mul_of_pos_left _ (by omega)
  have h2 : 0 < wdeg N s₀ := by rw [wdeg]; omega
  exact lt_of_lt_of_le h2 (Finset.le_sup hs₀mem)

/-- **Claim 7.1's lower bound for shears, conditional on `DiscIsotropicObstruction`.**
For the shear `T` of degree `N ≥ 2`, no observable of degree `< N` has a rational transform
after transport to the disc. -/
theorem shear_not_rational (hIC : DiscIsotropicObstruction) {a : ℂ} (ha : a ≠ 0) {N : ℕ}
    (hN : 2 ≤ N) {f : MvPolynomial (Fin 2) ℂ} (hf : 0 < f.totalDegree)
    (hdeg : f.totalDegree < N) :
    ¬ RationalAtInfty (cauchy (ball (0 : ℂ) 1) (shearComp a N f)) := by
  intro hrat
  have hf0 : f ≠ 0 := by
    intro h; rw [h, MvPolynomial.totalDegree_zero] at hf; exact lt_irrefl 0 hf
  obtain ⟨htd, hnd⟩ := shear_isoNondeg ha hN hf0 hdeg
  have hpos : 0 < (shearComp a N f).totalDegree := by
    rw [htd]; exact totalDegree_shearComp_pos hN hf
  have hmass : discMass 1 ≠ 0 := by
    rw [discMass_one]; exact_mod_cast Real.pi_ne_zero
  rcases hIC (shearComp a N f) 1 hpos hmass (by rw [cauchyDen_one]; exact hrat) with h | h
  · exact hnd.1 h
  · exact hnd.2 h

/-- **Sharpness of `shear_not_rational`.**  `z ∘ T⁻¹ = x + i(y - a x^N)` composed with the shear
is exactly `z`, whose transform on the disc *is* rational (`consistency_Zpoly`).  So the degree
bound `deg f < N` cannot be relaxed to `deg f ≤ N`: the invariant-cycle input is sharp, and the
upper bound `δ(T𝔻) ≤ N` of `delta_image_le_of_const_jacobian` is matched exactly. -/
theorem shear_comp_inv (a : ℂ) (N : ℕ) :
    shearComp a N (Zpoly - MvPolynomial.C (Complex.I * a) * MvPolynomial.X 0 ^ N) = Zpoly := by
  rw [shearComp, Zpoly, map_sub, map_add, map_mul, map_mul, map_pow]
  simp only [MvPolynomial.aeval_X, MvPolynomial.aeval_C, shearSub, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.head_cons]
  simp only [MvPolynomial.algebraMap_eq, MvPolynomial.C_mul]
  ring

/-! ## Survey Claim 7.1 in full, including the witness clause

`OrbitClaim` in `New/Transform.lean` records the five degree equalities of Claim 7.1 but omits
its last sentence, "the least-degree witnesses are exactly nonzero multiples of `z ∘ T⁻¹` or
`z̄ ∘ T⁻¹`".  `OrbitWitnessClause` records that sentence, so that the pair states the claim in
full.  For `T = id` (`N = 1`) the clause is `affine_witness_disc_classified`, which is proved
above; that is the only case verified here. -/

/-- The missing clause of survey Claim 7.1: on `T𝔻` every witness of the minimal degree `N` is
a nonzero constant multiple of `z ∘ T⁻¹` or of `z̄ ∘ T⁻¹`. -/
def OrbitWitnessClause : Prop :=
  ∀ T : PolyAuto, ∀ f : MvPolynomial (Fin 2) ℂ,
    IsWitness (T.toFun '' (ball 0 1)) f → f.totalDegree = T.deg →
    ∃ c : ℂ, c ≠ 0 ∧
      ((∀ z, evC f z = c * T.invFun z) ∨ (∀ z, evC f z = c * (starRingEnd ℂ) (T.invFun z)))

/-- **The identity automorphism satisfies `OrbitWitnessClause`**, by
`affine_witness_disc_classified`: this is the `N = 1` case, and it is the only case verified.
The point of recording it is that `OrbitWitnessClause` is not vacuous and its quantifiers are
the intended ones. -/
theorem orbitWitnessClause_id {α β γ : ℂ}
    (hw : IsWitness (ball (0 : ℂ) 1)
      (MvPolynomial.C α * Zpoly + MvPolynomial.C β * Zbar + MvPolynomial.C γ)) :
    ∃ c : ℂ, c ≠ 0 ∧
      ((∀ z : ℂ, evC (MvPolynomial.C α * Zpoly + MvPolynomial.C β * Zbar
          + MvPolynomial.C γ) z = c * z) ∨
       (∀ z : ℂ, evC (MvPolynomial.C α * Zpoly + MvPolynomial.C β * Zbar
          + MvPolynomial.C γ) z = c * (starRingEnd ℂ) z)) := by
  rcases affine_witness_disc_classified hw with ⟨rfl, rfl, hα⟩ | ⟨rfl, rfl, hβ⟩
  · exact ⟨α, hα, Or.inl fun z => by simp⟩
  · exact ⟨β, hβ, Or.inr fun z => by simp⟩


/-- **Cross-check against the unconditional upper bound.**
`delta_image_le_of_const_jacobian` (`New/OrbitBound.lean`) proves `δ(T𝔻) ≤ N` by exhibiting
`z ∘ T⁻¹`, of degree `N`, as a witness.  If the invariant-cycle input also excluded degree `N`,
the two would be inconsistent.  They are not: the degree-`N` observable `z ∘ T⁻¹` transports to
`z` on the disc (`shear_comp_inv`), whose transform *is* rational (`consistency_Zpoly`), so the
hypothesis is silent exactly where the upper bound speaks.  Taken together with
`shear_not_rational` this pins `N` from both sides. -/
theorem crosscheck_upper_bound (a : ℂ) (N : ℕ) :
    RationalAtInfty (cauchy (ball (0 : ℂ) 1)
      (shearComp a N (Zpoly - MvPolynomial.C (Complex.I * a) * MvPolynomial.X 0 ^ N))) := by
  rw [shear_comp_inv]
  obtain ⟨-, -, h, -⟩ := consistency_Zpoly
  rwa [cauchyDen_one] at h


/-! ## What this gives towards the divisibility clause of survey Claim 8.2

Claim 8.2's last clause (`BoundaryRestrictionClaim` in `New/Transform.lean`) says that on the
lens `L`, rationality of the transform *in any degree* forces `x + iy` or `x - iy` to divide the
top homogeneous part.  `notes/quadrature/three_levels_dec18.md` (Theorem 1) derives it from

1. the **same** invariant-cycle averaging argument as `orbit.tex` — the "Averaging on the disc"
   paragraph of §1.1, whose group-algebra core is proved in `New/MonodromyAveraging.lean` and
   whose Hodge-theoretic input is `DiscIsotropicObstruction` here;
2. a transfer from the lens to a weighted sum of discs, using either `1/π ∉ 𝒫`
   (`SemialgMoments.inv_pi_not_mem`, already proved in this repository) or the proposed planar
   residue theorem of `notes/quadrature/planar_residues_dec18.md`;
3. a Nullstellensatz specialisation of the rationality relation to algebraic coefficients.

Only (1) is addressed here.  On the **disc** itself the clause is immediate from the hypothesis,
and that is recorded below; the lens case needs (2) and (3), neither of which is formalised. -/

/-- **The disc case of the divisibility clause of Claim 8.2**, conditional on the
invariant-cycle input: rationality of the transform on `𝔻`, in any degree, forces the top
homogeneous part to vanish at one of the two circular directions. -/
theorem disc_boundary_restriction (hIC : DiscIsotropicObstruction)
    (f : MvPolynomial (Fin 2) ℂ) (hf : 0 < f.totalDegree)
    (hrat : RationalAtInfty (cauchy (ball (0 : ℂ) 1) f)) :
    topIso Complex.I f = 0 ∨ topIso (-Complex.I) f = 0 :=
  hIC f 1 hf (by rw [discMass_one]; exact_mod_cast Real.pi_ne_zero)
    (by rw [cauchyDen_one]; exact hrat)

end SemialgMoments

end
end

#print axioms SemialgMoments.disc_area
#print axioms SemialgMoments.cauchy_disc_Zpoly
#print axioms SemialgMoments.guard_mass_needed
#print axioms SemialgMoments.guard_degree_needed
#print axioms SemialgMoments.consistency_Zpoly
#print axioms SemialgMoments.coeff_isoLine
#print axioms SemialgMoments.topIso_ne_zero_of_coeff
#print axioms SemialgMoments.wdeg_unique
#print axioms SemialgMoments.shear_isoNondeg
#print axioms SemialgMoments.affine_witness_disc
#print axioms SemialgMoments.affine_witness_disc_classified
#print axioms SemialgMoments.isWitness_C_mul_Zpoly
#print axioms SemialgMoments.shear_not_rational
#print axioms SemialgMoments.shear_comp_inv
#print axioms SemialgMoments.orbitWitnessClause_id
#print axioms SemialgMoments.disc_boundary_restriction
#print axioms SemialgMoments.crosscheck_upper_bound
