module

public import SemialgMoments.New.BridgeTwo
public import SemialgMoments.AlgPoly
public import SemialgMoments.Monodromy.Continuation
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Gauss–Manin regularity as an explicit hypothesis

Gauss–Manin regularity is the following statement:

> Let `(μ,f)` be a pair over `k`.  There is a finite set `E' ⊂ K` such that the germ `H` at `∞`
> of `H(s) = Σ_m M_m s^{-m-1}` continues analytically along every path in `ℂ ∖ E'` that starts
> sufficiently far out.  At each point of `E'` the continuations have moderate growth: on every
> sector of finite opening at `e ∈ E'`, each branch is `O(|s-e|^{-M})` as `s → e`, for some `M`.

Its proof is the comparison theorem and the regularity theorem for the Gauss–Manin connection of
the relative de Rham cohomology of the family `(𝒳_s, 𝒟_s)` (Deligne 1970).  **None of that is
available in Mathlib** — there is no Gauss–Manin connection, no regular-singular ODE theory, no
monodromy of local systems, no variation of Hodge structure — so the proposition cannot be proved
here.  It is therefore recorded as a `Prop`-valued *definition*, `GaussManinRegularity`, and
taken as an explicit argument by the theorems that use it, exactly as `ThimbleThm` is in
`SemialgMoments.Growth`.  It is **not** an `axiom`.

Here `k` is the real algebraic numbers and `K = k(i) = ℚ̄ = KZ.Qbar`, which is the case the
arithmetic results need.

## The statement

* `sector e α β r`: the open sector of radius `r` and opening `(α, β)` at `e`.
* `IsBranchOn E' ρ H S F`: `F` is a branch of `H` on `S` — holomorphic on `S`, and its germ at
  some point of `S` is the terminal germ of an analytic continuation of `H` along a path in
  `ℂ ∖ E'` starting in `‖s‖ > ρ`.  Not vacuous: `isBranchOn_of_singleValued`.
* `GaussManinData P E' ρ H`: the conclusion of Gauss–Manin regularity for the pair `P` with data
  `(E', ρ, H)`. Satisfiable: `gaussManinData_emptyPair`.
* `GaussManinRegularity`: the regularity statement itself.
* `GermSingleValuedOff ρ H`: `H` extends to one function holomorphic off *some* finite set.
  Satisfiable: `germSingleValuedOff_of_germIs`.

## What is derived from it

* `meromorphicAt_of_singleValued`: a single-valued continuation of `H` is **meromorphic** at each
  point of `E'`.  This is where moderate growth is used, and all it is used for: it excludes an
  essential singularity.
* `exists_analyticAt_eventuallyEq`: **the paper's `cor:poles`** — a single-valued continuation of
  `H` holomorphic off a finite set `W` has at worst a *removable* singularity at every point of
  `W ∖ E'`.  So the singularities of a single-valued germ really do lie in the Gauss–Manin
  exceptional set.  This is the only use of the continuation clause of Gauss–Manin regularity.
* `bridgeTwo_of_singleValued`, `bridgeTwo_of_gaussManin`: **the algebraic-transform claim for a
  pair whose germ at `∞` is single-valued**: `M*_m ∈ π𝒫` for every `m`, and the set of atoms is
  finite.  No hypothesis on the moments, and none that `H` is algebraic; the singular set of the
  continuation is an arbitrary finite set, not required to be `E'` or to consist of algebraic
  numbers.  This contains `bridgeTwo_rational`, which assumes the germ *rational*: see
  `germSingleValuedOff_of_germIs` (a rational germ is single-valued, so the hypothesis is not
  vacuous) and `bridgeTwo_rational_of_gaussManin` (the chain recovers the unconditional result).
* `polyPair_not_germSingleValuedOff`, `polyPair_not_germSingleValued`: **the germ at `∞` of a
  nonzero polynomial cube moment series over `ℚ̄` with nonconstant observables is not
  single-valued** — it admits no single-valued holomorphic continuation to the complement of any
  finite set.  This is the one-branch case of the first step of the proof of
  the dilation independence theorem.

## What is *not* derived, and why

* The general case of the algebraic-transform claim allows `H` algebraic over `ℂ(s)` with
  **nontrivial monodromy**. It can be handled by comparing two continuations through the relative
  tube formula and averaging over the branches.  Neither step is a consequence of Gauss–Manin
  regularity.
* The dilation independence theorem needs *infinitely many* branches, not merely more than one.
  Passing from "finitely many branches" to the single-valued case needs the monodromy action on the
  finite set of branches and the elementary symmetric functions of germs, which are not formalised;
  and the passage from `ℚ̄` to arbitrary complex coefficients is the Nullstellensatz specialisation
  of `theorem_alg_ii`, which transfers algebraic relations but not an analytic condition such as
  single-valuedness.  The remaining steps of the dilation independence theorem are in
  `SemialgMoments.Independence.Dilations` and `SemialgMoments.New.Dilations`.
* The algebraic-transform claim in full is *not* the single-valued case: an algebraic germ can be
  genuinely multivalued (the arcsine law has `H(s) = (s²-1)^{-1/2}`), which is exactly why a
  proof has to average over the branches.
-/

@[expose] public section
noncomputable section

namespace SemialgMoments

open Filter Topology Set unitInterval MeasureTheory Problem26
open SemialgMoments.Monodromy

/-! ## Sectors -/

/-- The open sector at `e` of radius `r` and opening `(α, β)`:
`{s : 0 < |s-e| < r, arg(s-e) ∈ (α, β) mod 2π}`. -/
def sector (e : ℂ) (α β r : ℝ) : Set ℂ :=
  {s : ℂ | 0 < ‖s - e‖ ∧ ‖s - e‖ < r ∧
    ∃ θ ∈ Set.Ioo α β, s - e = (‖s - e‖ : ℂ) * Complex.exp (θ * Complex.I)}

theorem mem_sector_iff {e : ℂ} {α β r : ℝ} {s : ℂ} :
    s ∈ sector e α β r ↔ 0 < ‖s - e‖ ∧ ‖s - e‖ < r ∧
      ∃ θ ∈ Set.Ioo α β, s - e = (‖s - e‖ : ℂ) * Complex.exp (θ * Complex.I) := Iff.rfl

/-- A sector is contained in the punctured disc of its radius. -/
theorem sector_subset {e : ℂ} {α β r : ℝ} :
    sector e α β r ⊆ {s : ℂ | 0 < ‖s - e‖ ∧ ‖s - e‖ < r} :=
  fun _ hs => ⟨hs.1, hs.2.1⟩

/-- Shrinking the radius shrinks the sector. -/
theorem sector_mono_radius {e : ℂ} {α β r r' : ℝ} (h : r ≤ r') :
    sector e α β r ⊆ sector e α β r' :=
  fun _ hs => ⟨hs.1, hs.2.1.trans_le h, hs.2.2⟩

/-- Two sectors of opening `π + 2 < 2π` cover a punctured disc.  This is the paper's "finitely
many sectors which cover a punctured neighbourhood". -/
theorem punctured_subset_sectors (e : ℂ) (r : ℝ) :
    {s : ℂ | 0 < ‖s - e‖ ∧ ‖s - e‖ < r} ⊆
      sector e (-Real.pi - Real.pi / 4) (Real.pi / 4) r ∪
        sector e (-(Real.pi / 4)) (Real.pi + Real.pi / 4) r := by
  intro s hs
  set θ := Complex.arg (s - e) with hθ
  have hrep : s - e = (‖s - e‖ : ℂ) * Complex.exp (θ * Complex.I) :=
    (Complex.norm_mul_exp_arg_mul_I (s - e)).symm
  have hlb : -Real.pi < θ := Complex.neg_pi_lt_arg _
  have hub : θ ≤ Real.pi := Complex.arg_le_pi _
  have hπ : (0 : ℝ) < Real.pi := Real.pi_pos
  rcases lt_or_ge θ (Real.pi / 4) with h | h
  · exact Or.inl ⟨hs.1, hs.2, θ, ⟨by linarith, h⟩, hrep⟩
  · exact Or.inr ⟨hs.1, hs.2, θ, ⟨by linarith, by linarith⟩, hrep⟩

/-! ## Branches -/

/-- `F` is a **branch** of the germ `H` on the set `S`: `F` is holomorphic on `S`, and at some
point of `S` its germ is the terminal germ of an analytic continuation of `H` along a path in
`ℂ ∖ E'` beginning in the region `‖s‖ > ρ` where the germ at `∞` lives. -/
def IsBranchOn (E' : Finset ℂ) (ρ : ℝ) (H : ℂ → ℂ) (S : Set ℂ) (F : ℂ → ℂ) : Prop :=
  (∀ s ∈ S, DifferentiableAt ℂ F s) ∧
    ∃ (γ : I → ℂ) (G : I → ℂ → ℂ), Continuous γ ∧ (∀ t, γ t ∉ (E' : Set ℂ)) ∧ ρ < ‖γ 0‖ ∧
      IsContinuation γ G ∧ G 0 =ᶠ[𝓝 (γ 0)] H ∧ γ 1 ∈ S ∧ G 1 =ᶠ[𝓝 (γ 1)] F

/-! ## The statement of Gauss–Manin regularity -/

/-- **The conclusion of Gauss–Manin regularity for the pair `P`, with the data `(E', ρ, H)`.**

* `qbar`: `E' ⊂ K`.  For `k` the real algebraic numbers, `K = k(i)` is all of `ℚ̄`.
* `germ`: `H` is the germ at `∞` of `Σ_m M_m s^{-m-1}`, which converges for `‖s‖ > ρ`.
* `mem_closedBall`, `nonneg`: `ρ` is large enough that `E'` lies in `‖s‖ ≤ ρ`.  Harmless: every
  other clause only becomes weaker when `ρ` is enlarged, so this constrains nothing.
* `continues`: the germ continues analytically along every path in `ℂ ∖ E'` that starts
  sufficiently far out.
* `moderate`: at each `e ∈ E'`, on every sector of finite opening (`β - α < 2π`), each branch is
  `O(|s-e|^{-M})` **as `s → e`**: the bound is asserted on a possibly smaller sector `r' ≤ r`.
  This matters: a branch on a large sector may blow up at a point of `E'` on the boundary of the
  sector, so demanding the bound on all of `sector e α β r` would be strictly stronger than the
  proposition, and could well be false.  `C`, `M` and `r'` are all allowed to depend on the
  sector and on the branch, which is the weakest reading of the proposition, hence the safest
  hypothesis.  Taking `M` a natural number is no loss, since `r'` may be taken `≤ 1`. -/
structure GaussManinData (P : SemialgPair) (E' : Finset ℂ) (ρ : ℝ) (H : ℂ → ℂ) : Prop where
  /-- the exceptional set consists of algebraic numbers -/
  qbar : ∀ e ∈ E', e ∈ KZ.Qbar
  /-- `ρ ≥ 0` -/
  nonneg : 0 ≤ ρ
  /-- the exceptional set lies in the disc `‖s‖ ≤ ρ` -/
  mem_closedBall : ∀ e ∈ E', ‖e‖ ≤ ρ
  /-- `H` is the sum of the series `Σ M_m s^{-m-1}` for `‖s‖ > ρ` -/
  germ : ∀ s : ℂ, ρ < ‖s‖ → HasSum (fun m => P.moment m * s⁻¹ ^ (m + 1)) (H s)
  /-- the germ continues along every path in `ℂ ∖ E'` starting far out -/
  continues : ∀ γ : I → ℂ, Continuous γ → (∀ t, γ t ∉ (E' : Set ℂ)) → ρ < ‖γ 0‖ →
    ∃ G : I → ℂ → ℂ, IsContinuation γ G ∧ G 0 =ᶠ[𝓝 (γ 0)] H
  /-- moderate growth of every branch on every sector of finite opening at every `e ∈ E'` -/
  moderate : ∀ e ∈ E', ∀ α β r : ℝ, β - α < 2 * Real.pi → 0 < r →
    ∀ F : ℂ → ℂ, IsBranchOn E' ρ H (sector e α β r) F →
      ∃ (C : ℝ) (M : ℕ) (r' : ℝ), 0 < r' ∧ r' ≤ r ∧
        ∀ s ∈ sector e α β r', ‖F s‖ ≤ C / ‖s - e‖ ^ M

/-- **Gauss–Manin regularity.**  Every semialgebraic pair over the real
algebraic numbers admits Gauss–Manin data.

Not proved: the proof uses the comparison theorem and the regularity theorem for the Gauss–Manin
connection of the relative de Rham cohomology of the family `(𝒳_s, 𝒟_s)`, none of which exists in
Mathlib.  It is taken as an explicit hypothesis by the theorems below. -/
def GaussManinRegularity : Prop :=
  ∀ P : SemialgPair, ∃ (E' : Finset ℂ) (ρ : ℝ) (H : ℂ → ℂ), GaussManinData P E' ρ H

/-! ## Consistency: the hypothesis is satisfiable -/

/-- The empty pair: no summands, so all moments and all masses vanish. -/
def emptyPair : SemialgPair where
  r := 0
  N := fun i => i.elim0
  f := fun i => i.elim0
  g := fun i => i.elim0
  semialg_f := fun i => i.elim0
  semialg_g := fun i => i.elim0
  integrable := fun i => i.elim0

theorem emptyPair_moment (m : ℕ) : emptyPair.moment m = 0 :=
  Finset.sum_eq_zero fun i _ => i.elim0

/-- **`GaussManinData` is satisfiable**: the empty pair has Gauss–Manin data with `E' = ∅`.  This
only records that the five clauses are not jointly contradictory; it does not exercise the
moderate growth clause, which is vacuous when `E'` is empty. -/
theorem gaussManinData_emptyPair : GaussManinData emptyPair ∅ 0 (fun _ => 0) where
  qbar := by simp
  nonneg := le_rfl
  mem_closedBall := by simp
  germ := fun s _ => by simp [emptyPair_moment]
  continues := fun γ _ _ _ =>
    ⟨fun _ _ => 0, ⟨fun _ => analyticAt_const, fun _ => Eventually.of_forall fun _ =>
      EventuallyEq.rfl⟩, EventuallyEq.rfl⟩
  moderate := by simp

/-! ## Single-valued germs -/

/-- The germ `H` at `∞` extends to **one** function `Φ` holomorphic outside *some* finite set:
the monodromy of `H` is trivial, and `H` has no essential boundary.

Note that the finite set is arbitrary; it is **not** required to be the Gauss–Manin exceptional
set `E'`.  That they may be taken equal is a consequence, which is derived below
(`exists_analyticAt_eventuallyEq`) from the continuation clause of Gauss–Manin regularity.

This hypothesis holds whenever the germ is rational (`SemialgPair.GermIs`).  Constructing such a
`Φ` from triviality of the monodromy representation is the globalisation half of the monodromy
theorem; `Monodromy.monodromy_theorem` proves the homotopy-invariance half, but the globalisation
is not formalised, so the extension is taken here as the hypothesis. -/
def GermSingleValuedOff (ρ : ℝ) (H : ℂ → ℂ) : Prop :=
  ∃ (Z : Finset ℂ) (Φ : ℂ → ℂ) (ρ' : ℝ), ρ ≤ ρ' ∧
    (∀ s ∉ (Z : Set ℂ), DifferentiableAt ℂ Φ s) ∧ ∀ s : ℂ, ρ' < ‖s‖ → Φ s = H s

/-- The germ at `∞` of `P` is single-valued for *every* choice of Gauss–Manin data for `P`.
The theorems below are proved in the sharper form, for one choice of data at a time; this is only
a convenient packaging. -/
def SemialgPair.GermSingleValued (P : SemialgPair) : Prop :=
  ∀ (E' : Finset ℂ) (ρ : ℝ) (H : ℂ → ℂ), GaussManinData P E' ρ H → GermSingleValuedOff ρ H

/-! ## A single-valued continuation is a branch on every sector -/

/-- The complement of a finite subset of `ℂ` is path connected: a point outside `E'` can be
joined to a point far out by a path avoiding `E'`. -/
theorem exists_path_avoiding {E' : Finset ℂ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hball : ∀ e ∈ E', ‖e‖ ≤ ρ) {s₁ : ℂ} (hs₁ : s₁ ∉ (E' : Set ℂ)) :
    ∃ γ : I → ℂ, Continuous γ ∧ (∀ t, γ t ∉ (E' : Set ℂ)) ∧ ρ < ‖γ 0‖ ∧ γ 1 = s₁ := by
  set z₀ : ℂ := ((ρ + 1 : ℝ) : ℂ) with hz₀
  have hnz₀ : ‖z₀‖ = ρ + 1 := by
    rw [hz₀, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  have hz₀ρ : ρ < ‖z₀‖ := by rw [hnz₀]; linarith
  have hz₀E : z₀ ∉ (E' : Set ℂ) := fun h => absurd (hball _ (by simpa using h)) (by
    simp only [not_le]; exact hz₀ρ)
  have hpc : IsPathConnected ((E' : Set ℂ)ᶜ) :=
    Set.Countable.isPathConnected_compl_of_one_lt_rank
      (Complex.rank_real_complex ▸ Nat.one_lt_ofNat) (E' : Set ℂ).to_countable
  obtain ⟨p, hp⟩ := (hpc.joinedIn _ hz₀E _ hs₁)
  exact ⟨fun t => p t, p.continuous, hp, by simpa [p.source] using hz₀ρ, p.target⟩

/-- A single-valued analytic continuation `Φ` of the germ `H` to `ℂ ∖ W` (`W` any finite set
containing `E'`) is a branch of `H` on every subset of `ℂ ∖ W`. -/
theorem isBranchOn_of_singleValued {E' W : Finset ℂ} {ρ ρ₁ : ℝ} {H Φ : ℂ → ℂ}
    (hρρ₁ : ρ ≤ ρ₁) (hρ₁ : 0 ≤ ρ₁) (hball : ∀ w ∈ W, ‖w‖ ≤ ρ₁) (hE'W : E' ⊆ W)
    (hΦd : ∀ s ∉ (W : Set ℂ), DifferentiableAt ℂ Φ s)
    (hΦH : ∀ s : ℂ, ρ₁ < ‖s‖ → Φ s = H s) {S : Set ℂ} (hS : S ⊆ (W : Set ℂ)ᶜ) {s₁ : ℂ}
    (hs₁ : s₁ ∈ S) : IsBranchOn E' ρ H S Φ := by
  have hopen : IsOpen ((W : Set ℂ)ᶜ) := (W : Set ℂ).toFinite.isClosed.isOpen_compl
  have hΦon : DifferentiableOn ℂ Φ ((W : Set ℂ)ᶜ) := fun s hs =>
    (hΦd s hs).differentiableWithinAt
  have hana : ∀ s ∉ (W : Set ℂ), AnalyticAt ℂ Φ s := fun s hs =>
    hΦon.analyticAt (hopen.mem_nhds hs)
  obtain ⟨γ, hγc, hγW, hγ0, hγ1⟩ := exists_path_avoiding hρ₁ hball (hS hs₁)
  have hγ0' : ρ < ‖γ 0‖ := lt_of_le_of_lt hρρ₁ hγ0
  refine ⟨fun s hs => hΦd s (hS hs), γ, fun _ => Φ, hγc,
    fun t hmem => hγW t (hE'W (by simpa using hmem)), hγ0',
    ⟨fun t => hana _ (hγW t), fun _ => Eventually.of_forall fun _ => EventuallyEq.rfl⟩, ?_,
    by rw [hγ1]; exact hs₁, EventuallyEq.rfl⟩
  have hmem : {s : ℂ | ρ₁ < ‖s‖} ∈ 𝓝 (γ 0) :=
    (isOpen_lt continuous_const continuous_norm).mem_nhds hγ0
  exact eventually_of_mem hmem fun s hs => hΦH s hs

/-- **The continuation clause in use.**  The germ at `∞` continues analytically to every point
outside `E'`: for `b ∉ E'` there is a path in `ℂ ∖ E'` from the region `‖s‖ > ρ` to `b` and a
continuation of `H` along it whose terminal germ is analytic at `b`. -/
theorem exists_continuation_analyticAt {P : SemialgPair} {E' : Finset ℂ} {ρ : ℝ} {H : ℂ → ℂ}
    (hD : GaussManinData P E' ρ H) {b : ℂ} (hb : b ∉ (E' : Set ℂ)) :
    ∃ (γ : I → ℂ) (G : I → ℂ → ℂ), Continuous γ ∧ (∀ t, γ t ∉ (E' : Set ℂ)) ∧ ρ < ‖γ 0‖ ∧
      IsContinuation γ G ∧ G 0 =ᶠ[𝓝 (γ 0)] H ∧ γ 1 = b ∧ AnalyticAt ℂ (G 1) b := by
  obtain ⟨γ, hγc, hγE, hγ0, hγ1⟩ := exists_path_avoiding hD.nonneg hD.mem_closedBall hb
  obtain ⟨G, hG, hG0⟩ := hD.continues γ hγc hγE hγ0
  exact ⟨γ, G, hγc, hγE, hγ0, hG, hG0, hγ1, hγ1 ▸ hG.analyticAt 1⟩

/-! ## Moderate growth gives meromorphy -/

/-- **The analytic consequence of Gauss–Manin regularity.**  If the germ at `∞` has a single-valued
analytic continuation `Φ` to `ℂ ∖ W` (`W` any finite set containing `E'`), then `Φ` is *meromorphic*
at each point of `E'`: the moderate growth of the branches turns every point of `E'` into at worst
a pole, excluding an essential singularity. -/
theorem meromorphicAt_of_singleValued {P : SemialgPair} {E' W : Finset ℂ} {ρ ρ₁ : ℝ}
    {H Φ : ℂ → ℂ} (hD : GaussManinData P E' ρ H) (hρρ₁ : ρ ≤ ρ₁) (hρ₁ : 0 ≤ ρ₁)
    (hball : ∀ w ∈ W, ‖w‖ ≤ ρ₁) (hE'W : E' ⊆ W)
    (hΦd : ∀ s ∉ (W : Set ℂ), DifferentiableAt ℂ Φ s)
    (hΦH : ∀ s : ℂ, ρ₁ < ‖s‖ → Φ s = H s) {e : ℂ} (he : e ∈ E') : MeromorphicAt Φ e := by
  classical
  -- a radius `r ≤ 1` whose punctured disc at `e` misses `E'`
  have hcl : IsClosed (((W.erase e : Finset ℂ) : Set ℂ)) := (Finset.finite_toSet _).isClosed
  have hmemc : e ∈ (((W.erase e : Finset ℂ) : Set ℂ))ᶜ := by simp
  obtain ⟨r₀, hr₀, hsub⟩ := Metric.isOpen_iff.1 hcl.isOpen_compl e hmemc
  set r : ℝ := min 1 r₀ with hrdef
  have hr0 : 0 < r := lt_min one_pos hr₀
  have hr1 : r ≤ 1 := min_le_left _ _
  have hnotE : ∀ s : ℂ, 0 < ‖s - e‖ → ‖s - e‖ < r → s ∉ (W : Set ℂ) := by
    intro s h1 h2 hsE
    have hball : s ∈ Metric.ball e r₀ := by
      rw [Metric.mem_ball, dist_eq_norm]
      exact h2.trans_le (min_le_right _ _)
    have hne : s ≠ e := fun h => by simp [h] at h1
    have := hsub hball
    simp only [Finset.coe_erase, Set.mem_compl_iff, Set.mem_sdiff, Finset.mem_coe,
      Set.mem_singleton_iff, not_and, not_not] at this
    exact hne (this (by simpa using hsE))
  -- the two sectors covering the punctured disc
  have hsect : ∀ α β : ℝ, α < β → β - α < 2 * Real.pi →
      ∃ (C : ℝ) (M : ℕ) (r' : ℝ), 0 < r' ∧ r' ≤ r ∧
        ∀ s ∈ sector e α β r', ‖Φ s‖ ≤ C / ‖s - e‖ ^ M := by
    intro α β hαβ hop
    refine hD.moderate e he α β r hop hr0 Φ ?_
    have hSsub : sector e α β r ⊆ (W : Set ℂ)ᶜ := fun s hs => hnotE s hs.1 hs.2.1
    refine isBranchOn_of_singleValued hρρ₁ hρ₁ hball hE'W hΦd hΦH hSsub
      (s₁ := e + ((r / 2 : ℝ) : ℂ) * Complex.exp ((((α + β) / 2 : ℝ) : ℂ) * Complex.I)) ?_
    have hnm : ‖e + ((r / 2 : ℝ) : ℂ) * Complex.exp ((((α + β) / 2 : ℝ) : ℂ) * Complex.I) - e‖
        = r / 2 := by
      rw [add_sub_cancel_left, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    refine ⟨by rw [hnm]; positivity, by rw [hnm]; linarith, (α + β) / 2,
      ⟨by linarith, by linarith⟩, ?_⟩
    rw [hnm, add_sub_cancel_left]
  have hπ : (0 : ℝ) < Real.pi := Real.pi_pos
  obtain ⟨C₁, M₁, r₁, hr₁, hr₁r, hb₁⟩ := hsect (-Real.pi - Real.pi / 4) (Real.pi / 4)
    (by linarith) (by linarith)
  obtain ⟨C₂, M₂, r₂, hr₂, hr₂r, hb₂⟩ := hsect (-(Real.pi / 4)) (Real.pi + Real.pi / 4)
    (by linarith) (by linarith)
  set R : ℝ := min r₁ r₂ with hR
  have hR0 : 0 < R := lt_min hr₁ hr₂
  have hRr : R ≤ r := (min_le_left _ _).trans hr₁r
  set M : ℕ := max M₁ M₂ with hM
  set C : ℝ := max (max C₁ C₂) 0 with hC
  have hC0 : 0 ≤ C := le_max_right _ _
  -- the combined bound on the punctured disc of radius `R`
  have hbound : ∀ s : ℂ, 0 < ‖s - e‖ → ‖s - e‖ < R → ‖Φ s‖ ≤ C / ‖s - e‖ ^ M := by
    intro s h1 h2
    have hle1 : ‖s - e‖ ≤ 1 := ((h2.trans_le hRr).trans_le hr1).le
    have key : ∀ (D : ℝ) (K : ℕ), K ≤ M → D ≤ C → ‖Φ s‖ ≤ D / ‖s - e‖ ^ K →
        ‖Φ s‖ ≤ C / ‖s - e‖ ^ M := by
      intro D K hKM hDC hb
      refine hb.trans ?_
      have hxK : (0 : ℝ) < ‖s - e‖ ^ K := pow_pos h1 K
      have hxM : (0 : ℝ) < ‖s - e‖ ^ M := pow_pos h1 M
      have hpow : ‖s - e‖ ^ M ≤ ‖s - e‖ ^ K := pow_le_pow_of_le_one h1.le hle1 hKM
      rw [div_le_div_iff₀ hxK hxM]
      calc D * ‖s - e‖ ^ M ≤ C * ‖s - e‖ ^ M :=
            mul_le_mul_of_nonneg_right hDC (pow_nonneg h1.le M)
        _ ≤ C * ‖s - e‖ ^ K := mul_le_mul_of_nonneg_left hpow hC0
    rcases punctured_subset_sectors e R ⟨h1, h2⟩ with hs | hs
    · exact key C₁ M₁ (le_max_left _ _) ((le_max_left _ _).trans (le_max_left _ _))
        (hb₁ s (sector_mono_radius (min_le_left _ _) hs))
    · exact key C₂ M₂ (le_max_right _ _) ((le_max_right _ _).trans (le_max_left _ _))
        (hb₂ s (sector_mono_radius (min_le_right _ _) hs))
  -- removable singularity: `(z - e)^(M+1) Φ` extends analytically
  refine ⟨M + 1, ?_⟩
  have hg0 : ((e - e) ^ (M + 1) : ℂ) • Φ e = 0 := by simp
  refine Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_ ?_
  · have hmem : Metric.ball e R ∈ 𝓝 e := Metric.ball_mem_nhds _ hR0
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hmem] with z hz hzb
    have hz1 : 0 < ‖z - e‖ := norm_pos_iff.2 (sub_ne_zero.2 hz)
    have hz2 : ‖z - e‖ < R := by rwa [Metric.mem_ball, dist_eq_norm] at hzb
    exact ((differentiableAt_id.sub_const e).pow _).smul
      (hΦd z (hnotE z hz1 (hz2.trans_le hRr)))
  · rw [ContinuousAt, hg0]
    have hsq : ∀ᶠ z in 𝓝 e, ‖((z - e) ^ (M + 1) : ℂ) • Φ z‖ ≤ C * ‖z - e‖ := by
      filter_upwards [Metric.ball_mem_nhds e hR0] with z hzb
      have hz2 : ‖z - e‖ < R := by rwa [Metric.mem_ball, dist_eq_norm] at hzb
      rcases eq_or_ne z e with rfl | hz
      · simp
      · have hz1 : 0 < ‖z - e‖ := norm_pos_iff.2 (sub_ne_zero.2 hz)
        rw [smul_eq_mul, norm_mul, norm_pow]
        calc ‖z - e‖ ^ (M + 1) * ‖Φ z‖
            ≤ ‖z - e‖ ^ (M + 1) * (C / ‖z - e‖ ^ M) := by
              gcongr
              exact hbound z hz1 hz2
          _ = C * ‖z - e‖ := by
              field_simp [pow_succ]
              ring
    have htd : Filter.Tendsto (fun z : ℂ => C * ‖z - e‖) (𝓝 e) (𝓝 0) := by
      have hc : Continuous (fun z : ℂ => C * ‖z - e‖) := by continuity
      have := hc.tendsto e
      simpa using this
    exact squeeze_zero_norm' hsq htd

/-! ## The continuation clause: removability away from `E'` (the paper's `cor:poles`) -/

/-- An analytic continuation along a path may be reparametrised. -/
theorem isContinuation_comp {γ : I → ℂ} {G : I → ℂ → ℂ} (hG : IsContinuation γ G)
    {φ : I → I} (hφ : Continuous φ) : IsContinuation (γ ∘ φ) (G ∘ φ) where
  analyticAt t := hG.analyticAt (φ t)
  locally_eq t := hφ.continuousAt (hG.locally_eq (φ t))

/-- A punctured disc in `ℂ` is preconnected: it is the image of a half plane under `exp`. -/
theorem isPreconnected_punctured (b : ℂ) {δ : ℝ} (hδ : 0 < δ) :
    IsPreconnected {z : ℂ | 0 < ‖z - b‖ ∧ ‖z - b‖ < δ} := by
  have hc : IsPreconnected {w : ℂ | w.re < Real.log δ} :=
    (convex_halfSpace_re_lt (Real.log δ)).isPreconnected
  have himg : (fun w : ℂ => b + Complex.exp w) '' {w : ℂ | w.re < Real.log δ}
      = {z : ℂ | 0 < ‖z - b‖ ∧ ‖z - b‖ < δ} := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      have h1 : ‖b + Complex.exp w - b‖ = Real.exp w.re := by
        rw [add_sub_cancel_left, Complex.norm_exp]
      refine ⟨by rw [h1]; positivity, ?_⟩
      rw [h1]
      calc Real.exp w.re < Real.exp (Real.log δ) := Real.exp_lt_exp.2 hw
        _ = δ := Real.exp_log hδ
    · rintro ⟨h1, h2⟩
      have hne : z - b ≠ 0 := norm_pos_iff.1 h1
      refine ⟨Complex.log (z - b), ?_, ?_⟩
      · show (Complex.log (z - b)).re < Real.log δ
        rw [Complex.log_re]
        exact Real.log_lt_log h1 h2
      · show b + Complex.exp (Complex.log (z - b)) = z
        rw [Complex.exp_log hne, add_sub_cancel]
  rw [← himg]
  have hcont : Continuous (fun w : ℂ => b + Complex.exp w) := by fun_prop
  exact hc.image _ hcont.continuousOn

/-- A property holding near the endpoint `1` of `[0,1]` holds at some time strictly before it. -/
theorem exists_lt_one_of_eventually {p : I → Prop} (hp : ∀ᶠ t in 𝓝 (1 : I), p t) :
    ∃ t : I, (t : ℝ) < 1 ∧ p t := by
  rw [Metric.eventually_nhds_iff] at hp
  obtain ⟨ε, hε, hpe⟩ := hp
  refine ⟨⟨max 0 (1 - ε / 2), le_max_left _ _, by
    rcases le_or_gt (ε / 2) 1 with h | h
    · rw [max_eq_right (by linarith)]; linarith
    · rw [max_eq_left (by linarith)]; norm_num⟩, ?_, hpe ?_⟩
  · rcases le_or_gt (ε / 2) 1 with h | h
    · simp only [max_eq_right (show (0:ℝ) ≤ 1 - ε/2 by linarith)]; linarith
    · simp only [max_eq_left (show (1:ℝ) - ε/2 ≤ 0 by linarith)]; norm_num
  · rw [Subtype.dist_eq, Real.dist_eq]
    show |max 0 (1 - ε / 2) - ((1 : I) : ℝ)| < ε
    rcases le_or_gt (ε / 2) 1 with h | h
    · rw [max_eq_right (show (0:ℝ) ≤ 1 - ε/2 by linarith)]
      show |1 - ε/2 - 1| < ε
      rw [show (1 : ℝ) - ε/2 - 1 = -(ε/2) by ring, abs_neg, abs_of_nonneg (by linarith)]
      linarith
    · rw [max_eq_left (show (1:ℝ) - ε/2 ≤ 0 by linarith)]
      show |0 - 1| < ε
      rw [show (0:ℝ) - 1 = -1 by ring, abs_neg, abs_one]
      linarith

/-- A path from far out to an arbitrary point `b`, meeting the finite set `insert b W` only at
its endpoint: go to a nearby point of `ℂ ∖ (insert b W)` and then radially into `b`. -/
theorem exists_path_to_point {W : Finset ℂ} {ρ₁ : ℝ} (hρ : 0 ≤ ρ₁)
    (hball : ∀ w ∈ W, ‖w‖ ≤ ρ₁) (b : ℂ) :
    ∃ γ : I → ℂ, Continuous γ ∧ ρ₁ < ‖γ 0‖ ∧ γ 1 = b ∧
      ∀ t : I, (t : ℝ) < 1 → γ t ∉ (insert b W : Set ℂ) := by
  classical
  have hcl : IsClosed (((W.erase b : Finset ℂ) : Set ℂ)) := (Finset.finite_toSet _).isClosed
  have hbc : b ∈ (((W.erase b : Finset ℂ) : Set ℂ))ᶜ := by simp
  obtain ⟨δ, hδ, hδsub⟩ := Metric.isOpen_iff.1 hcl.isOpen_compl b hbc
  have hkey : ∀ z : ℂ, ‖z - b‖ < δ → z ≠ b → z ∉ ((insert b W : Finset ℂ) : Set ℂ) := by
    intro z hz hzb hmem
    have h1 : z ∈ Metric.ball b δ := by rwa [Metric.mem_ball, dist_eq_norm]
    have h2 := hδsub h1
    simp only [Finset.coe_erase, Set.mem_compl_iff, Set.mem_sdiff, Finset.mem_coe,
      Set.mem_singleton_iff, not_and, not_not] at h2
    simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hmem
    rcases hmem with h | h
    · exact hzb h
    · exact hzb (h2 h)
  set ρ₂ : ℝ := max ρ₁ ‖b‖ with hρ₂
  have hρ₂0 : 0 ≤ ρ₂ := le_max_of_le_left hρ
  set z₀ : ℂ := ((ρ₂ + 1 : ℝ) : ℂ) with hz₀def
  have hnz : ‖z₀‖ = ρ₂ + 1 := by
    rw [hz₀def, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  have hz₀V : z₀ ∉ ((insert b W : Finset ℂ) : Set ℂ) := by
    simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe, not_or]
    constructor
    · intro h
      have : ‖b‖ ≤ ρ₂ := le_max_right _ _
      rw [← h, hnz] at this; linarith
    · intro h
      have := hball _ h
      have h2 : ρ₁ ≤ ρ₂ := le_max_left _ _
      rw [hnz] at this; linarith
  set b' : ℂ := b + ((δ / 2 : ℝ) : ℂ) with hb'def
  have hb'b : ‖b' - b‖ = δ / 2 := by
    rw [hb'def, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity)]
  have hb'ne : b' ≠ b := by
    intro h; rw [h, sub_self, norm_zero] at hb'b; linarith
  have hb'V : b' ∉ ((insert b W : Finset ℂ) : Set ℂ) :=
    hkey b' (by rw [hb'b]; linarith) hb'ne
  have hpc : IsPathConnected (((insert b W : Finset ℂ) : Set ℂ)ᶜ) :=
    Set.Countable.isPathConnected_compl_of_one_lt_rank
      (Complex.rank_real_complex ▸ Nat.one_lt_ofNat) (_ : Set ℂ).to_countable
  obtain ⟨p, hp⟩ := hpc.joinedIn _ hz₀V _ hb'V
  have hq1 : ∀ t : I, (0:ℝ) ≤ 1 - (t : ℝ) := fun t => by
    have := t.2.2; linarith
  let q : Path b' b :=
    { toFun := fun t => b + (((1 - (t : ℝ)) * (δ / 2) : ℝ) : ℂ)
      continuous_toFun := by fun_prop
      source' := by simp [hb'def]
      target' := by simp }
  have hqnorm : ∀ t : I, ‖q t - b‖ = (1 - (t : ℝ)) * (δ / 2) := by
    intro t
    show ‖b + (((1 - (t : ℝ)) * (δ / 2) : ℝ) : ℂ) - b‖ = _
    rw [add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by have := hq1 t; positivity)]
  refine ⟨⇑(p.trans q), (p.trans q).continuous, ?_, ?_, ?_⟩
  · rw [show ((p.trans q) 0 : ℂ) = z₀ from (p.trans q).source, hnz]
    have : ρ₁ ≤ ρ₂ := le_max_left _ _
    linarith
  · exact (p.trans q).target
  · intro t ht
    rw [Path.trans_apply, ← Finset.coe_insert]
    split_ifs with h
    · exact hp _
    · push Not at h
      set u : I := ⟨2 * (t : ℝ) - 1, by constructor <;> [linarith; (have := t.2.2; linarith)]⟩
      show q u ∉ _
      refine hkey _ ?_ ?_
      · rw [hqnorm u]
        have hu : (0:ℝ) ≤ 1 - (u : ℝ) := hq1 u
        have : (1 - (u:ℝ)) ≤ 1 := by have := u.2.1; linarith
        nlinarith
      · intro hcon
        have : ‖q u - b‖ = 0 := by rw [hcon, sub_self, norm_zero]
        rw [hqnorm u] at this
        have hu : (u : ℝ) = 2 * (t:ℝ) - 1 := rfl
        have : (1 - (u:ℝ)) * (δ/2) = 0 := this
        have h2 : (1 - (u:ℝ)) = 0 := by
          rcases mul_eq_zero.1 this with h | h
          · exact h
          · linarith
        rw [hu] at h2; linarith

/-- **The paper's `cor:poles`.**  If `Φ` is a single-valued analytic continuation of the germ `H`
to the complement of a finite set `W ⊇ E'`, then at every point `b ∉ E'` the germ of `Φ` is the
germ of a function analytic at `b`: `Φ` has at worst a removable singularity there, so the
singularities of `Φ` really do lie in the Gauss–Manin exceptional set.

This is the only place where the *continuation* clause of Gauss–Manin regularity does the work.  The
proof is the classical one: continue `H` along a path running from `‖s‖ > ρ` into `b`, note that `Φ`
is a continuation along every initial segment of that path (its interior avoids `W`), so `Φ` agrees
with the terminal branch near a point close to `b`, and conclude by the identity theorem on the
punctured disc, which is connected. -/
theorem exists_analyticAt_eventuallyEq {P : SemialgPair} {E' : Finset ℂ} {ρ : ℝ} {H : ℂ → ℂ}
    (hD : GaussManinData P E' ρ H) {W : Finset ℂ} {Φ : ℂ → ℂ} {ρ₁ : ℝ}
    (hρ₁ : ρ ≤ ρ₁) (hρ₁0 : 0 ≤ ρ₁) (hWball : ∀ w ∈ W, ‖w‖ ≤ ρ₁) (hE'W : E' ⊆ W)
    (hΦd : ∀ s ∉ (W : Set ℂ), DifferentiableAt ℂ Φ s)
    (hΦH : ∀ s : ℂ, ρ₁ < ‖s‖ → Φ s = H s) {b : ℂ} (hb : b ∉ (E' : Set ℂ)) :
    ∃ F : ℂ → ℂ, AnalyticAt ℂ F b ∧ Φ =ᶠ[𝓝[≠] b] F := by
  classical
  have hWopen : IsOpen ((W : Set ℂ)ᶜ) := (W : Set ℂ).toFinite.isClosed.isOpen_compl
  have hΦon : DifferentiableOn ℂ Φ ((W : Set ℂ)ᶜ) := fun z hz => (hΦd z hz).differentiableWithinAt
  have hΦa : ∀ s ∉ (W : Set ℂ), AnalyticAt ℂ Φ s := fun s hs =>
    hΦon.analyticAt (hWopen.mem_nhds hs)
  obtain ⟨γ, hγc, hγ0, hγ1, hγW⟩ := exists_path_to_point hρ₁0 hWball b
  have hγWt : ∀ t : I, (t : ℝ) < 1 → γ t ∉ (W : Set ℂ) := by
    intro t ht hmem
    exact hγW t ht (by
      simp only [Set.mem_insert_iff, Finset.mem_coe]
      exact Or.inr (by simpa using hmem))
  have hγb : ∀ t : I, (t : ℝ) < 1 → γ t ≠ b := by
    intro t ht hcon
    exact hγW t ht (by simp [hcon])
  have hγE : ∀ t : I, γ t ∉ (E' : Set ℂ) := by
    intro t
    rcases lt_or_ge (t : ℝ) 1 with h | h
    · intro hmem
      exact hγWt t h (by simpa using hE'W (by simpa using hmem))
    · have ht : t = 1 := Subtype.ext (le_antisymm t.2.2 h)
      rw [ht, hγ1]; exact hb
  obtain ⟨G, hG, hG0⟩ := hD.continues γ hγc hγE (lt_of_le_of_lt hρ₁ hγ0)
  have hGb : AnalyticAt ℂ (G 1) b := hγ1 ▸ hG.analyticAt 1
  refine ⟨G 1, hGb, ?_⟩
  have hcl : IsClosed (((W.erase b : Finset ℂ) : Set ℂ)) := (Finset.finite_toSet _).isClosed
  have hbc : b ∈ (((W.erase b : Finset ℂ) : Set ℂ))ᶜ := by simp
  obtain ⟨δ₀, hδ₀, hδ₀sub⟩ := Metric.isOpen_iff.1 hcl.isOpen_compl b hbc
  obtain ⟨δ₁, hδ₁, hGa⟩ := hGb.exists_ball_analyticOnNhd
  set δ : ℝ := min δ₀ δ₁ with hδdef
  have hδ : 0 < δ := lt_min hδ₀ hδ₁
  set U : Set ℂ := {z : ℂ | 0 < ‖z - b‖ ∧ ‖z - b‖ < δ} with hU
  have hUnotW : ∀ z ∈ U, z ∉ (W : Set ℂ) := by
    intro z hz hmem
    have h1 : z ∈ Metric.ball b δ₀ := by
      rw [Metric.mem_ball, dist_eq_norm]; exact hz.2.trans_le (min_le_left _ _)
    have h2 := hδ₀sub h1
    simp only [Finset.coe_erase, Set.mem_compl_iff, Set.mem_sdiff, Finset.mem_coe,
      Set.mem_singleton_iff, not_and, not_not] at h2
    have hzb : z ≠ b := sub_ne_zero.1 (norm_pos_iff.1 hz.1)
    exact hzb (h2 (by simpa using hmem))
  have hΦU : AnalyticOnNhd ℂ Φ U := fun z hz => hΦa z (hUnotW z hz)
  have hGU : AnalyticOnNhd ℂ (G 1) U := by
    intro z hz
    refine hGa z ?_
    rw [Metric.mem_ball, dist_eq_norm]
    exact hz.2.trans_le (min_le_right _ _)
  obtain ⟨t₁, ht₁, hA, hB⟩ : ∃ t : I, (t : ℝ) < 1 ∧ (G t =ᶠ[𝓝 (γ t)] G 1) ∧ ‖γ t - b‖ < δ := by
    have hev1 : ∀ᶠ t in 𝓝 (1 : I), G t =ᶠ[𝓝 (γ t)] G 1 := hG.locally_eq 1
    have hev2 : ∀ᶠ t in 𝓝 (1 : I), ‖γ t - b‖ < δ := by
      have h : Filter.Tendsto (fun t : I => ‖γ t - b‖) (𝓝 1) (𝓝 ‖γ 1 - b‖) :=
        ((hγc.tendsto 1).sub tendsto_const_nhds).norm
      rw [hγ1, sub_self, norm_zero] at h
      exact h.eventually (eventually_lt_nhds hδ)
    obtain ⟨t, ht, hp⟩ := exists_lt_one_of_eventually (hev1.and hev2)
    exact ⟨t, ht, hp.1, hp.2⟩
  have hagree : Φ =ᶠ[𝓝 (γ t₁)] G 1 := by
    obtain ⟨φ, hφc, hφ0, hφ1, hφlt⟩ :
        ∃ φ : I → I, Continuous φ ∧ φ 0 = 0 ∧ φ 1 = t₁ ∧ ∀ u : I, ((φ u : I) : ℝ) < 1 := by
      have hmem : ∀ u : I, (t₁ : ℝ) * (u : ℝ) ∈ I := by
        intro u
        refine Set.mem_Icc.2 ⟨?_, ?_⟩
        · have h1 := t₁.2.1; have h2 := u.2.1; positivity
        · have h1 := t₁.2.2; have h2 := u.2.2; have h3 := t₁.2.1; have h4 := u.2.1; nlinarith
      refine ⟨fun u => ⟨(t₁ : ℝ) * (u : ℝ), hmem u⟩, ?_, ?_, ?_, ?_⟩
      · exact Continuous.subtype_mk (continuous_const.mul continuous_subtype_val) _
      · exact Subtype.ext (by show (t₁ : ℝ) * ((0 : I) : ℝ) = ((0 : I) : ℝ); simp)
      · exact Subtype.ext (by show (t₁ : ℝ) * ((1 : I) : ℝ) = (t₁ : ℝ); simp)
      · intro u
        show (t₁ : ℝ) * (u : ℝ) < 1
        have h1 := u.2.2; have h2 := u.2.1; have h3 := t₁.2.1
        nlinarith
    have hC1 : IsContinuation (γ ∘ φ) (fun _ => Φ) :=
      ⟨fun u => hΦa _ (hγWt _ (hφlt u)), fun _ => Eventually.of_forall fun _ => EventuallyEq.rfl⟩
    have hC2 : IsContinuation (γ ∘ φ) (G ∘ φ) := isContinuation_comp hG hφc
    have h0 : (fun _ => Φ) (0 : I) =ᶠ[𝓝 ((γ ∘ φ) 0)] (G ∘ φ) 0 := by
      show Φ =ᶠ[𝓝 (γ (φ 0))] G (φ 0)
      rw [hφ0]
      have hmem : {s : ℂ | ρ₁ < ‖s‖} ∈ 𝓝 (γ 0) :=
        (isOpen_lt continuous_const continuous_norm).mem_nhds hγ0
      have hE1 : Φ =ᶠ[𝓝 (γ 0)] H := eventually_of_mem hmem fun s hs => hΦH s hs
      exact hE1.trans hG0.symm
    have key := hC1.eventuallyEq (hγc.comp hφc) hC2 h0 1
    have h1 : (γ ∘ φ) 1 = γ t₁ := by rw [Function.comp_apply, hφ1]
    have h2 : (G ∘ φ) 1 = G t₁ := by rw [Function.comp_apply, hφ1]
    rw [h1, h2] at key
    exact key.trans hA
  have hmemU : γ t₁ ∈ U := ⟨norm_pos_iff.2 (sub_ne_zero.2 (hγb t₁ ht₁)), hB⟩
  have hEq := hΦU.eqOn_of_preconnected_of_eventuallyEq hGU (isPreconnected_punctured b hδ)
    hmemU hagree
  have hUmem : U ∈ 𝓝[≠] b := by
    rw [hU]
    refine mem_nhdsWithin.2 ⟨Metric.ball b δ, Metric.isOpen_ball, Metric.mem_ball_self hδ, ?_⟩
    rintro z ⟨hz1, hz2⟩
    rw [Metric.mem_ball, dist_eq_norm] at hz1
    exact ⟨norm_pos_iff.2 (sub_ne_zero.2 hz2), hz1⟩
  exact eventually_of_mem hUmem fun z hz => hEq hz

/-! ## The algebraic-transform claim for a single-valued germ -/

/-- **The algebraic-transform claim, conditional on Gauss–Manin regularity, for a pair whose germ
at `∞` is single-valued.**  Every `M*_m` lies in `π𝒫`.

There is no hypothesis on the moments, and none that `H` is algebraic: the singular set of `Φ`
is an arbitrary finite set, removability away from `E'` is supplied by the continuation clause
and moderate growth makes every remaining point of `E'` a pole, so `theorem_mero_moments`
applies.  In particular this contains `bridgeTwo_rational` (a rational germ is single-valued off
its poles) but is strictly more general.

What is *not* covered is the case the proof is really about: `H` algebraic over `ℂ(s)`
with nontrivial monodromy.  There Gauss–Manin regularity gives moderate growth of each branch
separately, and one has to compare two continuations by the relative tube formula and average over
the branches. Neither step follows from Gauss–Manin regularity. -/
theorem bridgeTwo_of_singleValued {P : SemialgPair} {E' : Finset ℂ} {ρ : ℝ} {H : ℂ → ℂ}
    (hD : GaussManinData P E' ρ H) (hsv : GermSingleValuedOff ρ H) :
    {a : ℂ | P.mass {a} ≠ 0}.Finite ∧ ∀ m, piP (P.momentStar m) := by
  classical
  obtain ⟨Z, Φ, ρ', hρ', hΦd, hΦH0⟩ := hsv
  set W : Finset ℂ := E' ∪ Z with hWdef
  obtain ⟨C, hC⟩ := (W : Set ℂ).toFinite.isBounded.exists_norm_le
  set ρ₁ : ℝ := max (max ρ C) ρ' with hρ₁def
  have hρρ₁ : ρ ≤ ρ₁ := le_trans (le_max_left ρ C) (le_max_left _ _)
  have hρ₁0 : 0 ≤ ρ₁ := le_trans hD.nonneg hρρ₁
  have hΦH : ∀ s : ℂ, ρ₁ < ‖s‖ → Φ s = H s :=
    fun s hs => hΦH0 s (lt_of_le_of_lt (le_max_right _ _) hs)
  have hWball : ∀ w ∈ W, ‖w‖ ≤ ρ₁ :=
    fun w hw => le_trans (hC w (by simpa using hw)) (le_trans (le_max_right ρ C) (le_max_left _ _))
  have hE'W : E' ⊆ W := Finset.subset_union_left
  have hΦdW : ∀ s ∉ (W : Set ℂ), DifferentiableAt ℂ Φ s := by
    intro s hs
    exact hΦd s fun h => hs (by simp only [hWdef, Finset.coe_union, Set.mem_union]; exact Or.inr h)
  -- the points at which `Φ` may be singular but which Gauss–Manin regularity does not account for
  set D : Finset ℂ := Z \ E' with hDdef
  have hDW : ∀ d ∈ D, d ∈ W := by
    intro d hd
    simp only [hDdef, Finset.mem_sdiff] at hd
    simp only [hWdef, Finset.mem_union]
    exact Or.inr hd.1
  have hDnotE : ∀ b ∈ D, b ∉ (E' : Set ℂ) := by
    intro b hb
    simp only [hDdef, Finset.mem_sdiff] at hb
    simpa using hb.2
  choose! F hFa hFeq using fun (b : ℂ) (hb : b ∈ D) =>
    exists_analyticAt_eventuallyEq hD hρρ₁ hρ₁0 hWball hE'W hΦdW hΦH (hDnotE b hb)
  -- correct `Φ` at those points
  set Φ' : ℂ → ℂ := fun s => if s ∈ D then F s s else Φ s with hΦ'def
  have hDcl : IsClosed ((D : Set ℂ)) := (D : Set ℂ).toFinite.isClosed
  have hout : ∀ s ∉ (D : Set ℂ), Φ' =ᶠ[𝓝 s] Φ := by
    intro s hs
    refine eventually_of_mem (hDcl.isOpen_compl.mem_nhds hs) fun z hz => ?_
    have : z ∉ D := by simpa using hz
    simp [hΦ'def, this]
  have hin : ∀ s ∈ (D : Set ℂ), Φ' =ᶠ[𝓝[≠] s] Φ := by
    intro s _
    have hcl : IsClosed (((D.erase s : Finset ℂ) : Set ℂ)) := (Finset.finite_toSet _).isClosed
    have hmem : ∀ᶠ z in 𝓝 s, z ∉ ((D.erase s : Finset ℂ) : Set ℂ) :=
      eventually_of_mem (hcl.isOpen_compl.mem_nhds (by simp)) fun z hz => hz
    filter_upwards [hmem.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with z hz hzs
    have hzD : z ∉ D := fun h => hz (by simp only [Finset.coe_erase, Set.mem_sdiff,
      Finset.mem_coe, Set.mem_singleton_iff]; exact ⟨h, by simpa using hzs⟩)
    simp [hΦ'def, hzD]
  -- `Φ'` is holomorphic off `E'`
  have hΦ'd : ∀ s ∉ (E' : Set ℂ), DifferentiableAt ℂ Φ' s := by
    intro s hs
    by_cases hsD : s ∈ (D : Set ℂ)
    · have hsD' : s ∈ D := by simpa using hsD
      have heq : Φ' =ᶠ[𝓝 s] F s := by
        have h1 : Φ' =ᶠ[𝓝[≠] s] F s := (hin s hsD).trans (hFeq s hsD')
        have h2 : Φ' s = F s s := by simp [hΦ'def, hsD']
        rw [Filter.EventuallyEq, ← nhdsNE_sup_pure s, eventually_sup]
        exact ⟨h1, by simpa using h2⟩
      exact heq.differentiableAt_iff.2 (hFa s hsD').differentiableAt
    · refine (hout s hsD).differentiableAt_iff.2 (hΦd s fun h => hsD ?_)
      simp only [hDdef, Finset.coe_sdiff, Set.mem_sdiff]
      exact ⟨h, hs⟩
  -- `Φ'` is meromorphic at each point of `E'`
  have hΦ'm : ∀ e ∈ E', MeromorphicAt Φ' e := by
    intro e he
    have heD : e ∉ (D : Set ℂ) := by
      simp only [hDdef, Finset.coe_sdiff, Set.mem_sdiff, not_and, not_not]
      exact fun _ => by simpa using he
    have hm : MeromorphicAt Φ e :=
      meromorphicAt_of_singleValued hD hρρ₁ hρ₁0 hWball hE'W hΦdW hΦH he
    exact hm.congr ((hout e heD).filter_mono nhdsWithin_le_nhds).symm
  -- `Φ'` still represents the germ at `∞`
  have hger : ∃ ρ₂ : ℝ, ∀ s : ℂ, ρ₂ < ‖s‖ →
      HasSum (fun m => P.moment m * s⁻¹ ^ (m + 1)) (Φ' s) := by
    refine ⟨ρ₁, fun s hs => ?_⟩
    have hsD : s ∉ D := fun h => absurd (hWball s (hDW s h)) (by simp only [not_le]; exact hs)
    have hΦ's : Φ' s = Φ s := by simp [hΦ'def, hsD]
    rw [hΦ's, hΦH s hs]
    exact hD.germ s (lt_of_le_of_lt hρρ₁ hs)
  have key := theorem_mero_moments P (r := Φ') (Z := E') hD.qbar hΦ'd hΦ'm hger
  exact ⟨key.1, fun m => by rw [SemialgPair.momentStar]; exact key.2 m⟩

/-- The same, packaged with `GaussManinRegularity`. -/
theorem bridgeTwo_of_gaussManin (hGM : GaussManinRegularity) (P : SemialgPair)
    (hsv : P.GermSingleValued) (m : ℕ) : piP (P.momentStar m) := by
  obtain ⟨E', ρ, H, hD⟩ := hGM P
  exact (bridgeTwo_of_singleValued hD (hsv E' ρ H hD)).2 m

/-- The set of atoms of such a pair is finite. -/
theorem finite_atoms_of_gaussManin (hGM : GaussManinRegularity) (P : SemialgPair)
    (hsv : P.GermSingleValued) : {a : ℂ | P.mass {a} ≠ 0}.Finite := by
  obtain ⟨E', ρ, H, hD⟩ := hGM P
  exact (bridgeTwo_of_singleValued hD (hsv E' ρ H hD)).1

/-! ## The hypothesis is satisfiable: a rational germ is single-valued -/

/-- A **rational** germ is single-valued: `SemialgPair.GermIs` implies `GermSingleValuedOff`.
So the hypothesis of `bridgeTwo_of_singleValued` is not vacuous, and that theorem genuinely
contains the rational case. -/
theorem germSingleValuedOff_of_germIs {P : SemialgPair} {E' : Finset ℂ} {ρ : ℝ} {H : ℂ → ℂ}
    (hD : GaussManinData P E' ρ H) {r : RatFunc ℂ} (hr : P.GermIs r) :
    GermSingleValuedOff ρ H := by
  classical
  obtain ⟨ρ₀, hρ₀⟩ := hr
  have hd0 : r.denom ≠ 0 := r.denom_ne_zero
  have hZf : {s : ℂ | r.denom.eval s = 0}.Finite := by
    simpa using Polynomial.finite_setOfPred_isRoot hd0
  set Z : Finset ℂ := hZf.toFinset with hZ
  have hev : ∀ s : ℂ, r.eval (RingHom.id ℂ) s = r.num.eval s / r.denom.eval s := fun s => by
    simp [RatFunc.eval, Polynomial.eval₂_id]
  refine ⟨Z, fun s => r.eval (RingHom.id ℂ) s, max ρ ρ₀, le_max_left _ _, ?_, ?_⟩
  · intro s hs
    have hs' : r.denom.eval s ≠ 0 := by simpa [hZ] using hs
    simp only [hev]
    exact (r.num.differentiable s).div (r.denom.differentiable s) hs'
  · intro s hs
    exact (hρ₀ s (lt_of_le_of_lt (le_max_right _ _) hs)).unique
      (hD.germ s (lt_of_le_of_lt (le_max_left _ _) hs))

/-- **Consistency check.**  Routing a rational germ through the Gauss–Manin chain recovers
`bridgeTwo_rational`, which is proved unconditionally in `SemialgMoments.New.BridgeTwo`.  The
conditional chain therefore agrees with what is known, and is not vacuous. -/
theorem bridgeTwo_rational_of_gaussManin (hGM : GaussManinRegularity) (P : SemialgPair)
    (r : RatFunc ℂ) (hr : P.GermIs r) (m : ℕ) : piP (P.momentStar m) := by
  obtain ⟨E', ρ, H, hD⟩ := hGM P
  exact (bridgeTwo_of_singleValued hD (germSingleValuedOff_of_germIs hD hr)).2 m

/-! ## Towards the dilation independence theorem: nontrivial monodromy

The proof of the dilation independence theorem opens with: *"Continuation of `G` has infinitely many
branches.  Otherwise the elementary symmetric functions of its branches would be single-valued
with at most poles at the exceptional points by the moderate growth theorem.  They would be
rational, contradicting the transcendence theorem for polynomials."*

The case of one branch — a single-valued germ — is formalised here for polynomial cube data over
`ℚ̄`: Gauss–Manin regularity forbids it outright.  The step from "finitely many branches" to "one
branch" needs the monodromy action on the finite set of branches and the elementary symmetric
functions of germs, which are not formalised; and the passage from `ℚ̄` to arbitrary complex
coefficients is the Nullstellensatz specialisation of `theorem_alg_ii`, which transfers algebraic
relations but not an analytic condition such as single-valuedness. -/

section PolyData

variable {N : ℕ}

private theorem coeff_mul_mem_qbar {p q : MvPolynomial (Fin N) ℂ}
    (hp : ∀ s, p.coeff s ∈ KZ.Qbar) (hq : ∀ s, q.coeff s ∈ KZ.Qbar) (s) :
    (p * q).coeff s ∈ KZ.Qbar := by
  classical
  rw [MvPolynomial.coeff_mul_apply]
  exact sum_mem fun x _ => mul_mem (hp _) (hq _)

private theorem coeff_pow_mem_qbar {p : MvPolynomial (Fin N) ℂ}
    (hp : ∀ s, p.coeff s ∈ KZ.Qbar) : ∀ (m : ℕ) (s), (p ^ m).coeff s ∈ KZ.Qbar := by
  intro m
  induction m with
  | zero =>
    intro s
    classical
    rw [pow_zero, MvPolynomial.coeff_one_apply]
    split_ifs
    · exact one_mem _
    · exact zero_mem _
  | succ m ih => intro s; rw [pow_succ]; exact coeff_mul_mem_qbar ih hp s

/-- The formal cube integral of a polynomial with algebraic coefficients is algebraic. -/
theorem cubeIntC_mem_qbar {g : MvPolynomial (Fin N) ℂ} (hg : ∀ s, g.coeff s ∈ KZ.Qbar) :
    Qbar.cubeIntC g ∈ KZ.Qbar := by
  rw [Qbar.cubeIntC]
  refine sum_mem fun s _ => div_mem (hg s) (prod_mem fun i _ => ?_)
  exact add_mem (natCast_mem _ _) (one_mem _)

/-- **The moments of polynomial cube data over `ℚ̄` are algebraic numbers.** -/
theorem polyMoment_mem_qbar {r : ℕ} {n : Fin r → ℕ} (f h : ∀ i, MvPolynomial (Fin (n i)) ℂ)
    (hf : ∀ i s, (f i).coeff s ∈ KZ.Qbar) (hh : ∀ i s, (h i).coeff s ∈ KZ.Qbar) (m : ℕ) :
    polyMoment f h m ∈ KZ.Qbar := by
  rw [polyMoment_eq_cubeIntC]
  exact sum_mem fun i _ =>
    cubeIntC_mem_qbar (coeff_mul_mem_qbar (coeff_pow_mem_qbar (hf i) m) (hh i))

/-- A nonconstant polynomial observable has no atoms. -/
theorem polyPair_mass_eq_zero {r : ℕ} {n : Fin r → ℕ} (f h : ∀ i, MvPolynomial (Fin (n i)) ℂ)
    (hf : ∀ i s, (f i).coeff s ∈ KZ.Qbar) (hh : ∀ i s, (h i).coeff s ∈ KZ.Qbar)
    (hnc : ∀ i c, f i ≠ MvPolynomial.C c) (a : ℂ) : (polyPair f h hf hh).mass {a} = 0 := by
  have hnull : ∀ i : Fin r, volume (evR (f i) ⁻¹' {a}) = 0 := by
    intro i
    have h4 := ae_evR_ne_zero (f := f i - MvPolynomial.C a) (sub_ne_zero.2 (hnc i a))
    rw [ae_iff] at h4
    refine measure_mono_null (fun x hx => ?_) h4
    have hx : evR (f i) x = a := hx
    simp only [mem_ofPred_eq, not_not]
    simp only [evR, map_sub, MvPolynomial.eval_C] at hx ⊢
    rw [hx, sub_self]
  exact Finset.sum_eq_zero fun i _ => setIntegral_measure_zero _ (hnull i)

/-- **The germ at `∞` of a nonzero polynomial moment series over `ℚ̄` is not single-valued**, if
Gauss–Manin regularity holds and no `f_i` is constant.

This is the one-branch case of the first step of the proof of the dilation independence theorem.
The argument: a single-valued germ has moderate growth, so it is meromorphic with
poles in `ℚ̄`; the algebraic-transform claim then puts every moment in `π𝒫`; the moments of
polynomial cube data over `ℚ̄` are algebraic; and `π𝒫 ∩ ℚ̄ = {0}` (which is where `1/π ∉ 𝒫` enters).
So all the moments vanish, contrary to hypothesis. -/
theorem polyPair_not_germSingleValuedOff {r : ℕ} {n : Fin r → ℕ}
    (f h : ∀ i, MvPolynomial (Fin (n i)) ℂ) (hf : ∀ i s, (f i).coeff s ∈ KZ.Qbar)
    (hh : ∀ i s, (h i).coeff s ∈ KZ.Qbar) (hnc : ∀ i c, f i ≠ MvPolynomial.C c)
    (hne : ∃ m, polyMoment f h m ≠ 0) {E' : Finset ℂ} {ρ : ℝ} {H : ℂ → ℂ}
    (hD : GaussManinData (polyPair f h hf hh) E' ρ H) : ¬ GermSingleValuedOff ρ H := by
  intro hsv
  obtain ⟨m, hm⟩ := hne
  refine hm ?_
  have hpi := (bridgeTwo_of_singleValued hD hsv).2 m
  rw [SemialgPair.momentStar] at hpi
  have hz : ∑ᶠ a : ℂ, (polyPair f h hf hh).mass {a} * a ^ m = 0 := by
    have : (fun a : ℂ => (polyPair f h hf hh).mass {a} * a ^ m) = fun _ => 0 := by
      funext a; rw [polyPair_mass_eq_zero f h hf hh hnc a, zero_mul]
    rw [this, finsum_zero]
  rw [hz, sub_zero, polyPair_moment] at hpi
  exact eq_zero_of_piP (polyMoment_mem_qbar f h hf hh m) hpi

/-- The same, packaged with `GaussManinRegularity`. -/
theorem polyPair_not_germSingleValued (hGM : GaussManinRegularity) {r : ℕ} {n : Fin r → ℕ}
    (f h : ∀ i, MvPolynomial (Fin (n i)) ℂ) (hf : ∀ i s, (f i).coeff s ∈ KZ.Qbar)
    (hh : ∀ i s, (h i).coeff s ∈ KZ.Qbar) (hnc : ∀ i c, f i ≠ MvPolynomial.C c)
    (hne : ∃ m, polyMoment f h m ≠ 0) : ¬ (polyPair f h hf hh).GermSingleValued := by
  intro hsv
  obtain ⟨E', ρ, H, hD⟩ := hGM (polyPair f h hf hh)
  exact polyPair_not_germSingleValuedOff f h hf hh hnc hne hD (hsv E' ρ H hD)

end PolyData

end SemialgMoments

end
end
