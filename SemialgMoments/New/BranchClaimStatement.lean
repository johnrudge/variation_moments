module

public import SemialgMoments.New.BranchSpace
public import SemialgMoments.Monodromy.Continuation
public import SemialgMoments.Monodromy.ContOps
public import Mathlib.Order.Filter.Germ.Basic
public import Mathlib.Topology.Path
public import Mathlib.Algebra.FreeMonoid.Basic

/-!
# Survey Claim 11.4 (branch space): the statement for actual analytic continuations

`New/BranchSpace.lean` treats an abstract representation.  This file states the survey's claim
for the object it is about: the germ of a moment series, its analytic continuations along loops
(in the sense of `Monodromy.IsContinuation`), and the span of the germs so obtained.

## Definitions

* `GermAt t₀` — germs of functions at `t₀`, a `ℂ`-vector space (`Filter.Germ (𝓝 t₀) ℂ`).
* `Loop S t₀` — loops based at `t₀` in the complement of `S`.
* `Cont γ g h` — the germ `g` has an analytic continuation along the loop `γ` ending with the
  germ `h`.  It is functional (`Cont.unique`) and linear (`Cont.add`, `Cont.smul`).
* `branches S t₀ Y`, `branchSpace S t₀ Y` (`V`), `diffSpace S t₀ Y` (`W`) — the germs obtained
  from `Y` by continuation along loops, their span, and the span of the differences `γY - Y`.
* `IsInv S t₀ U` — `U` is stable under continuation along loops.
* `ClaimAt S t₀ Y` — **the conclusion of Claim 11.4** for the germ `Y`: `Y` continues along every
  loop avoiding `S`; `V` is finite-dimensional; `W` is invariant, different from `V`, and contains
  every invariant subspace of `V` different from `V`; `V / W` is one-dimensional; and loops act
  trivially on `V / W`.
* `ClaimFor M` — for the power series `Σ M_m t^m`: positive radius of convergence, and a finite
  set `S` such that `ClaimAt S t₀ Y` holds at every `t₀ ∉ S` on the positive real axis in the
  disc, `Y` the germ of the sum.  `ClaimForDisc M` is the same with every `t₀ ∉ S` of the disc.
* `BranchSpaceClaim` — `ClaimFor P.moment` for every `SemialgPair` `P` (over `ℝ_alg`, the
  library's and the survey's default) with algebraic moments, not all zero.

Finite-dimensionality of `V`, the positive radius of convergence and the existence of a finite
singular set are tacit in the survey ("the complex span of its branches at an ordinary point")
and are part of the conclusion here.  The set `S` is existentially quantified.  This loses
nothing: `ClaimAt` contains "`Y` continues along every loop avoiding `S`", so `S` contains every
singular point met by a branch, and enlarging such an `S` by finitely many points changes
neither the branches nor the invariant subspaces (monodromy theorem; this remark is not
formalised).  Loops rather than arbitrary paths are used for continuability; every path from
`t₀` is the first half of a loop, so this is the same notion.

## The representation

Under the continuability hypothesis the loops act linearly on `V`: `loopAct` is defined from
actual continuations, `loopRep : FreeMonoid (Loop S t₀) →* Module.End ℂ V` is the representation
of the free monoid on the loops, and

* `span_orbit_loopRep` — the orbit of `Y` spans `V`;
* `map_branchDiff_loopRep` — `BranchSpace.branchDiff` for `loopRep` is `W`;
* `isInvariant_loopRep_iff` — `BranchSpace.IsInvariant` for `loopRep` is `IsInv`;
* `claimAt_iff_trivialCosocle` — **cross-check with `BranchSpace.branchSpace_iff`**: for `Y ≠ 0`
  continuable with `V` finite-dimensional, `ClaimAt` holds if and only if every simple quotient
  of the branch representation is trivial (`BranchSpace.TrivialCosocle`).
-/

@[expose] public section
noncomputable section

open Filter Topology unitInterval

namespace SemialgMoments

namespace Monodromy

/-! ### Operations on continuations -/

-- `IsContinuation.comp`, `IsContinuation.add`: see `Monodromy/ContOps`.

theorem IsContinuation.const_smul {γ : I → ℂ} {F : I → ℂ → ℂ} (hF : IsContinuation γ F)
    (c : ℂ) : IsContinuation γ (fun t => c • F t) where
  analyticAt t := (hF.analyticAt t).const_smul
  locally_eq t := by
    filter_upwards [hF.locally_eq t] with s h1
    exact h1.const_smul c

/-- A function holomorphic at every point of the path is its own continuation. -/
theorem isContinuation_const {γ : I → ℂ} {f : ℂ → ℂ} (hf : ∀ t, AnalyticAt ℂ f (γ t)) :
    IsContinuation γ (fun _ => f) where
  analyticAt := hf
  locally_eq _ := Eventually.of_forall fun _ => EventuallyEq.rfl

end Monodromy

namespace BranchClaim

open Monodromy Submodule

/-- Germs of functions at `t₀`. -/
abbrev GermAt (t₀ : ℂ) : Type := Germ (𝓝 t₀) ℂ

/-- Loops based at `t₀` in the complement of `S`. -/
def Loop (S : Set ℂ) (t₀ : ℂ) : Type := {γ : Path t₀ t₀ // ∀ t, γ t ∉ S}

variable {S : Set ℂ} {t₀ : ℂ}

/-- The germ `g` at `t₀` has an analytic continuation along the loop `γ` ending with `h`. -/
def Cont (γ : Path t₀ t₀) (g h : GermAt t₀) : Prop :=
  ∃ F : I → ℂ → ℂ, IsContinuation γ F ∧ ((F 0 : ℂ → ℂ) : GermAt t₀) = g ∧
    ((F 1 : ℂ → ℂ) : GermAt t₀) = h

theorem Cont.unique {γ : Path t₀ t₀} {g h h' : GermAt t₀} (H : Cont γ g h) (H' : Cont γ g h') :
    h = h' := by
  obtain ⟨F, hF, rfl, rfl⟩ := H
  obtain ⟨F', hF', h0, rfl⟩ := H'
  have h0' : F 0 =ᶠ[𝓝 (γ 0)] F' 0 := by
    rw [γ.source]; exact (Germ.coe_eq.1 h0).symm
  have := hF.eventuallyEq γ.continuous hF' h0' 1
  rw [γ.target] at this
  exact Germ.coe_eq.2 this

theorem Cont.add {γ : Path t₀ t₀} {g h g' h' : GermAt t₀} (H : Cont γ g h) (H' : Cont γ g' h') :
    Cont γ (g + g') (h + h') := by
  obtain ⟨F, hF, rfl, rfl⟩ := H
  obtain ⟨F', hF', rfl, rfl⟩ := H'
  exact ⟨_, hF.add hF', rfl, rfl⟩

theorem Cont.smul {γ : Path t₀ t₀} {g h : GermAt t₀} (c : ℂ) (H : Cont γ g h) :
    Cont γ (c • g) (c • h) := by
  obtain ⟨F, hF, rfl, rfl⟩ := H
  exact ⟨_, hF.const_smul c, rfl, rfl⟩

theorem Cont.sub {γ : Path t₀ t₀} {g h g' h' : GermAt t₀} (H : Cont γ g h) (H' : Cont γ g' h') :
    Cont γ (g - g') (h - h') := by
  have := H.add (H'.smul (-1))
  simpa [sub_eq_add_neg] using this

theorem Cont.zero (γ : Path t₀ t₀) : Cont γ (0 : GermAt t₀) 0 :=
  ⟨fun _ _ => 0, isContinuation_const fun _ => analyticAt_const, rfl, rfl⟩

/-- A function holomorphic along the loop continues to itself. -/
theorem Cont.of_analytic (γ : Path t₀ t₀) {f : ℂ → ℂ} (hf : ∀ t, AnalyticAt ℂ f (γ t)) :
    Cont γ (f : GermAt t₀) (f : GermAt t₀) :=
  ⟨fun _ => f, isContinuation_const hf, rfl, rfl⟩

/-- The first half of the unit interval. -/
def halfL (t : I) : I := ⟨(t : ℝ) / 2, by
  have := t.2.1; have := t.2.2; constructor <;> linarith⟩

/-- The second half of the unit interval. -/
def halfR (t : I) : I := ⟨((t : ℝ) + 1) / 2, by
  have := t.2.1; have := t.2.2; constructor <;> linarith⟩

theorem continuous_halfL : Continuous halfL := by
  unfold halfL; fun_prop

theorem continuous_halfR : Continuous halfR := by
  unfold halfR; fun_prop

theorem trans_halfL (γ δ : Path t₀ t₀) (t : I) : (γ.trans δ) (halfL t) = γ t := by
  have hle : ((halfL t : I) : ℝ) ≤ 1 / 2 := by have := t.2.2; simp only [halfL]; linarith
  rw [Path.trans_apply]
  split_ifs
  congr 1
  ext
  simp [halfL]
  ring

theorem trans_halfR (γ δ : Path t₀ t₀) (t : I) : (γ.trans δ) (halfR t) = δ t := by
  rw [Path.trans_apply]
  split_ifs with h
  · have h0 : (t : ℝ) = 0 := by
      have := t.2.1; simp only [halfR] at h; linarith
    have ht : t = 0 := Subtype.ext h0
    subst ht
    have : (⟨2 * ((halfR 0 : I) : ℝ), (mul_pos_mem_iff zero_lt_two).2 ⟨(halfR 0).2.1, h⟩⟩ : I)
        = 1 := by
      ext; simp [halfR]
    rw [this, γ.target, δ.source]
  · congr 1
    ext
    simp [halfR]
    ring

/-- A continuation along a concatenation splits. -/
theorem Cont.split {γ δ : Path t₀ t₀} {g k : GermAt t₀} (H : Cont (γ.trans δ) g k) :
    ∃ h, Cont γ g h ∧ Cont δ h k := by
  obtain ⟨F, hF, rfl, rfl⟩ := H
  have h1 := hF.comp continuous_halfL
  have h2 := hF.comp continuous_halfR
  have e1 : ((γ.trans δ : I → ℂ) ∘ halfL) = γ := funext (trans_halfL γ δ)
  have e2 : ((γ.trans δ : I → ℂ) ∘ halfR) = δ := funext (trans_halfR γ δ)
  rw [e1] at h1
  rw [e2] at h2
  have a0 : halfL 0 = 0 := by ext; simp [halfL]
  have a1 : halfL 1 = halfR 0 := by ext; simp [halfL, halfR]
  have a2 : halfR 1 = 1 := by ext; simp [halfR]
  refine ⟨((F (halfL 1) : ℂ → ℂ) : GermAt t₀), ⟨_, h1, ?_, rfl⟩, ⟨_, h2, ?_, ?_⟩⟩
  · simp [a0]
  · simp [a1]
  · simp [a2]

variable (S t₀)

/-- The germs obtained from `Y` by analytic continuation along loops avoiding `S`. -/
def branches (Y : GermAt t₀) : Set (GermAt t₀) := {h | ∃ γ : Loop S t₀, Cont γ.1 Y h}

/-- `V`: the complex span of the branches. -/
def branchSpace (Y : GermAt t₀) : Submodule ℂ (GermAt t₀) := span ℂ (branches S t₀ Y)

/-- `W`: the span of the differences `γY - Y`. -/
def diffSpace (Y : GermAt t₀) : Submodule ℂ (GermAt t₀) :=
  span ℂ {d | ∃ h ∈ branches S t₀ Y, d = h - Y}

/-- A subspace of germs stable under continuation along loops avoiding `S`. -/
def IsInv (U : Submodule ℂ (GermAt t₀)) : Prop :=
  ∀ (γ : Loop S t₀) (g h : GermAt t₀), g ∈ U → Cont γ.1 g h → h ∈ U

/-- `Y` continues along every loop avoiding `S`. -/
def Continuable (Y : GermAt t₀) : Prop := ∀ γ : Loop S t₀, ∃ h, Cont γ.1 Y h

/-- **The conclusion of survey Claim 11.4** for the germ `Y` at `t₀` and the singular set `S`. -/
structure ClaimAt (Y : GermAt t₀) : Prop where
  /-- `Y` continues along every loop avoiding `S`. -/
  continuable : Continuable S t₀ Y
  /-- The branch space is finite-dimensional. -/
  finite : Module.Finite ℂ (branchSpace S t₀ Y)
  /-- `W` is invariant. -/
  diff_inv : IsInv S t₀ (diffSpace S t₀ Y)
  /-- `W` is a proper subspace of `V`. -/
  diff_lt : diffSpace S t₀ Y < branchSpace S t₀ Y
  /-- `W` contains every proper invariant subspace of `V`. -/
  maximal : ∀ U : Submodule ℂ (GermAt t₀), U ≤ branchSpace S t₀ Y → IsInv S t₀ U →
    U ≠ branchSpace S t₀ Y → U ≤ diffSpace S t₀ Y
  /-- `V / W` is one-dimensional. -/
  rank_quot : Module.rank ℂ
    (branchSpace S t₀ Y ⧸ (diffSpace S t₀ Y).comap (branchSpace S t₀ Y).subtype) = 1
  /-- Loops act trivially on `V / W`. -/
  trivial_quot : ∀ (γ : Loop S t₀) (g h : GermAt t₀), g ∈ branchSpace S t₀ Y → Cont γ.1 g h →
    h - g ∈ diffSpace S t₀ Y

/-- The sum of the power series `Σ M_m t^m`. -/
def seriesSum (M : ℕ → ℂ) (t : ℂ) : ℂ := ∑' m, M m * t ^ m

/-- **Claim 11.4 for the power series `Σ M_m t^m`.**  It has a positive radius of convergence,
and there is a finite set `S` such that at every point `t₀ ∉ S` of the positive real axis inside
the disc of convergence the germ of the sum satisfies `ClaimAt`.

The base points are taken on the positive real axis because that is where the arithmetic
statement (Var) lives (`New/BranchClaimVar.lean`).  The branch representations at two ordinary
points are isomorphic by transport along a path, so the choice is immaterial; the transport is
not formalised, and `ClaimForDisc` is the version with every base point of the disc. -/
def ClaimFor (M : ℕ → ℂ) : Prop :=
  ∃ r : ℝ, 0 < r ∧ (∀ t : ℂ, ‖t‖ < r → Summable fun m => M m * t ^ m) ∧
    ∃ S : Set ℂ, S.Finite ∧ ∀ t₀ : ℝ, 0 < t₀ → t₀ < r → (t₀ : ℂ) ∉ S →
      ClaimAt S (t₀ : ℂ) ((seriesSum M : ℂ → ℂ) : GermAt (t₀ : ℂ))

/-- The same with every base point of the disc of convergence outside `S`. -/
def ClaimForDisc (M : ℕ → ℂ) : Prop :=
  ∃ r : ℝ, 0 < r ∧ (∀ t : ℂ, ‖t‖ < r → Summable fun m => M m * t ^ m) ∧
    ∃ S : Set ℂ, S.Finite ∧ ∀ t₀ : ℂ, ‖t₀‖ < r → t₀ ∉ S →
      ClaimAt S t₀ ((seriesSum M : ℂ → ℂ) : GermAt t₀)

theorem ClaimForDisc.claimFor {M : ℕ → ℂ} (h : ClaimForDisc M) : ClaimFor M := by
  obtain ⟨r, hr, hs, S, hS, H⟩ := h
  refine ⟨r, hr, hs, S, hS, fun t₀ h0 h1 h2 => H _ ?_ h2⟩
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos h0]
  exact h1

end BranchClaim

open BranchClaim in
/-- **Survey Claim 11.4 (branch space).**  For every semialgebraic pair over `ℝ_alg` whose
moments are algebraic and not all zero, the moment series `Y = Σ M_m t^m` satisfies `ClaimFor`:
with `V` the span of its branches at an ordinary point and `W` the span of the `γY - Y`, `W` is
the unique maximal proper invariant subspace of `V`, and `V / W` is one-dimensional with trivial
action.

This is a statement, not a theorem of this library.  See `New/BranchClaimOneVar.lean` for the
cases proved and `New/BranchClaimVar.lean` for the reduction to the variation statement. -/
def BranchSpaceClaim : Prop :=
  ∀ P : SemialgPair, (∀ m, P.moment m ∈ Problem26.KZ.Qbar) → (∃ m, P.moment m ≠ 0) →
    ClaimFor P.moment

namespace BranchClaim

open Monodromy Submodule BranchSpace

variable {S : Set ℂ} {t₀ : ℂ} {Y : GermAt t₀}

/-! ### The action of loops on the branch space -/


theorem subset_branchSpace {h : GermAt t₀} (hh : h ∈ branches S t₀ Y) :
    h ∈ branchSpace S t₀ Y := subset_span hh

/-- The constant loop. -/
def constLoop (h0 : t₀ ∉ S) : Loop S t₀ := ⟨Path.refl t₀, fun _ => h0⟩

/-- Concatenation of loops. -/
def Loop.trans (γ δ : Loop S t₀) : Loop S t₀ :=
  ⟨γ.1.trans δ.1, fun t => by
    rw [Path.trans_apply]
    split_ifs
    · exact γ.2 _
    · exact δ.2 _⟩

theorem self_mem_branches (h0 : t₀ ∉ S) (hc : Continuable S t₀ Y) : Y ∈ branches S t₀ Y := by
  obtain ⟨h, F, hF, rfl, rfl⟩ := hc (constLoop h0)
  refine ⟨constLoop h0, F, hF, rfl, ?_⟩
  have hc' : IsContinuation (Path.refl t₀) (fun _ : I => F 0) :=
    isContinuation_const fun t => hF.analyticAt 0
  have := hc'.eventuallyEq (Path.refl t₀).continuous hF (t₀ := 0) EventuallyEq.rfl 1
  exact Germ.coe_eq.2 (by simpa using this.symm)

/-- A branch continues along every loop, to a branch. -/
theorem exists_cont_branch (hc : Continuable S t₀ Y) (δ : Loop S t₀) {b : GermAt t₀}
    (hb : b ∈ branches S t₀ Y) : ∃ k ∈ branches S t₀ Y, Cont δ.1 b k := by
  obtain ⟨γ, hγ⟩ := hb
  obtain ⟨k, hk⟩ := hc (γ.trans δ)
  obtain ⟨h, h1, h2⟩ := Cont.split hk
  rw [h1.unique hγ] at h2
  exact ⟨k, ⟨γ.trans δ, hk⟩, h2⟩

/-- Every element of `V` continues along every loop, inside `V`. -/
theorem exists_cont_mem (hc : Continuable S t₀ Y) (δ : Loop S t₀) {v : GermAt t₀}
    (hv : v ∈ branchSpace S t₀ Y) : ∃ k ∈ branchSpace S t₀ Y, Cont δ.1 v k := by
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨k, hk, hk'⟩ := exists_cont_branch hc δ hx
    exact ⟨k, subset_span hk, hk'⟩
  | zero => exact ⟨0, zero_mem _, Cont.zero _⟩
  | add x y _ _ hx hy =>
    obtain ⟨k, hk, hk'⟩ := hx
    obtain ⟨l, hl, hl'⟩ := hy
    exact ⟨k + l, add_mem hk hl, hk'.add hl'⟩
  | smul a x _ hx =>
    obtain ⟨k, hk, hk'⟩ := hx
    exact ⟨a • k, smul_mem _ a hk, hk'.smul a⟩

/-- **The action of a loop on the branch space**, defined by analytic continuation. -/
def loopAct (hc : Continuable S t₀ Y) (δ : Loop S t₀) :
    branchSpace S t₀ Y →ₗ[ℂ] branchSpace S t₀ Y where
  toFun v := ⟨(exists_cont_mem hc δ v.2).choose, (exists_cont_mem hc δ v.2).choose_spec.1⟩
  map_add' v w := by
    apply Subtype.ext
    exact (exists_cont_mem hc δ (v + w).2).choose_spec.2.unique
      ((exists_cont_mem hc δ v.2).choose_spec.2.add (exists_cont_mem hc δ w.2).choose_spec.2)
  map_smul' c v := by
    apply Subtype.ext
    exact (exists_cont_mem hc δ (c • v).2).choose_spec.2.unique
      ((exists_cont_mem hc δ v.2).choose_spec.2.smul c)

theorem cont_loopAct (hc : Continuable S t₀ Y) (δ : Loop S t₀) (v : branchSpace S t₀ Y) :
    Cont δ.1 (v : GermAt t₀) (loopAct hc δ v : GermAt t₀) :=
  (exists_cont_mem hc δ v.2).choose_spec.2

theorem loopAct_eq (hc : Continuable S t₀ Y) (δ : Loop S t₀) (v : branchSpace S t₀ Y)
    {h : GermAt t₀} (H : Cont δ.1 (v : GermAt t₀) h) : (loopAct hc δ v : GermAt t₀) = h :=
  (cont_loopAct hc δ v).unique H

/-- **The branch representation**: the free monoid on the loops acts on the branch space by
analytic continuation. -/
def loopRep (hc : Continuable S t₀ Y) :
    FreeMonoid (Loop S t₀) →* Module.End ℂ (branchSpace S t₀ Y) :=
  FreeMonoid.lift (loopAct hc)

@[simp] theorem loopRep_of (hc : Continuable S t₀ Y) (δ : Loop S t₀) :
    loopRep hc (FreeMonoid.of δ) = loopAct hc δ := by
  simp [loopRep]

/-- `Y` as an element of its branch space. -/
def baseVec (h0 : t₀ ∉ S) (hc : Continuable S t₀ Y) : branchSpace S t₀ Y :=
  ⟨Y, subset_span (self_mem_branches h0 hc)⟩

theorem orbit_mem_branches (h0 : t₀ ∉ S) (hc : Continuable S t₀ Y) (w : FreeMonoid (Loop S t₀)) :
    (loopRep hc w (baseVec h0 hc) : GermAt t₀) ∈ branches S t₀ Y := by
  induction w using FreeMonoid.inductionOn' with
  | one => simpa [baseVec] using self_mem_branches h0 hc
  | of_mul δ w ih =>
    rw [map_mul, loopRep_of, Module.End.mul_apply]
    obtain ⟨k, hk, hk'⟩ := exists_cont_branch hc δ ih
    rw [loopAct_eq hc δ _ hk']
    exact hk

theorem branch_eq_orbit (h0 : t₀ ∉ S) (hc : Continuable S t₀ Y) {b : GermAt t₀}
    (hb : b ∈ branches S t₀ Y) : ∃ w : FreeMonoid (Loop S t₀),
      (loopRep hc w (baseVec h0 hc) : GermAt t₀) = b := by
  obtain ⟨γ, hγ⟩ := hb
  exact ⟨FreeMonoid.of γ, by rw [loopRep_of]; exact loopAct_eq hc γ _ hγ⟩

theorem image_orbit (h0 : t₀ ∉ S) (hc : Continuable S t₀ Y) :
    (branchSpace S t₀ Y).subtype ''
      (Set.range fun w : FreeMonoid (Loop S t₀) => loopRep hc w (baseVec h0 hc)) =
      branches S t₀ Y := by
  ext b
  constructor
  · rintro ⟨_, ⟨w, rfl⟩, rfl⟩
    exact orbit_mem_branches h0 hc w
  · intro hb
    obtain ⟨w, hw⟩ := branch_eq_orbit h0 hc hb
    exact ⟨_, ⟨w, rfl⟩, hw⟩

/-- The orbit of `Y` under the branch representation spans the branch space. -/
theorem span_orbit_loopRep (h0 : t₀ ∉ S) (hc : Continuable S t₀ Y) :
    span ℂ (Set.range fun w : FreeMonoid (Loop S t₀) => loopRep hc w (baseVec h0 hc)) = ⊤ := by
  apply Submodule.map_injective_of_injective (branchSpace S t₀ Y).injective_subtype
  rw [Submodule.map_span, image_orbit h0 hc, Submodule.map_subtype_top]
  rfl

/-- `BranchSpace.branchDiff` of the branch representation is the span `W` of the differences. -/
theorem map_branchDiff_loopRep (h0 : t₀ ∉ S) (hc : Continuable S t₀ Y) :
    (branchDiff (loopRep hc) (baseVec h0 hc)).map (branchSpace S t₀ Y).subtype =
      diffSpace S t₀ Y := by
  rw [branchDiff, Submodule.map_span, diffSpace]
  congr 1
  ext d
  constructor
  · rintro ⟨_, ⟨w, rfl⟩, rfl⟩
    exact ⟨_, orbit_mem_branches h0 hc w, rfl⟩
  · rintro ⟨b, hb, rfl⟩
    obtain ⟨w, hw⟩ := branch_eq_orbit h0 hc hb
    exact ⟨_, ⟨w, rfl⟩, by simp [← hw, baseVec]⟩

theorem diffSpace_le (h0 : t₀ ∉ S) (hc : Continuable S t₀ Y) :
    diffSpace S t₀ Y ≤ branchSpace S t₀ Y := by
  rw [← map_branchDiff_loopRep h0 hc]
  exact Submodule.map_subtype_le _ _

theorem comap_diffSpace (h0 : t₀ ∉ S) (hc : Continuable S t₀ Y) :
    (diffSpace S t₀ Y).comap (branchSpace S t₀ Y).subtype =
      branchDiff (loopRep hc) (baseVec h0 hc) := by
  rw [← map_branchDiff_loopRep h0 hc]
  exact Submodule.comap_map_eq_of_injective (branchSpace S t₀ Y).injective_subtype _

/-- `BranchSpace.IsInvariant` for the branch representation is stability under continuation. -/
theorem isInvariant_loopRep_iff (hc : Continuable S t₀ Y)
    (U : Submodule ℂ (branchSpace S t₀ Y)) :
    IsInvariant (loopRep hc) U ↔ IsInv S t₀ (U.map (branchSpace S t₀ Y).subtype) := by
  constructor
  · rintro hU γ g h ⟨u, hu, rfl⟩ H
    have := hU (FreeMonoid.of γ) u hu
    rw [loopRep_of] at this
    exact ⟨_, this, loopAct_eq hc γ u H⟩
  · intro hU w
    induction w using FreeMonoid.inductionOn' with
    | one => intro u hu; simpa using hu
    | of_mul δ w ih =>
      intro u hu
      rw [map_mul, loopRep_of, Module.End.mul_apply]
      obtain ⟨u', hu', he⟩ := hU δ _ _ ⟨_, ih u hu, rfl⟩ (cont_loopAct hc δ (loopRep hc w u))
      have : u' = loopAct hc δ (loopRep hc w u) := Subtype.ext he
      rwa [← this]

theorem isInv_comap_iff (hc : Continuable S t₀ Y) {U : Submodule ℂ (GermAt t₀)}
    (hU : U ≤ branchSpace S t₀ Y) :
    IsInvariant (loopRep hc) (U.comap (branchSpace S t₀ Y).subtype) ↔ IsInv S t₀ U := by
  rw [isInvariant_loopRep_iff, Submodule.map_comap_subtype, inf_eq_right.2 hU]

/-- **From the representation-theoretic criterion to the claim.**  If `Y ≠ 0` continues along
every loop, `V` is finite-dimensional and every simple quotient of the branch representation is
trivial, then `ClaimAt` holds. -/
theorem claimAt_of_trivialCosocle (h0 : t₀ ∉ S) (hc : Continuable S t₀ Y) (hY : Y ≠ 0)
    [hfin : Module.Finite ℂ (branchSpace S t₀ Y)]
    (H : TrivialCosocle (loopRep hc) (baseVec h0 hc)) : ClaimAt S t₀ Y := by
  have hY' : baseVec h0 hc ≠ 0 := fun h => hY (congrArg Subtype.val h)
  obtain ⟨hW, hWinv, hmax, hrank, htriv⟩ :=
    branchSpace_of_trivialCosocle (loopRep hc) (baseVec h0 hc) hY' (span_orbit_loopRep h0 hc) H
  have hle := diffSpace_le h0 hc
  refine ⟨hc, hfin, ?_, lt_of_le_of_ne hle fun h => hW ?_, fun U hU hUinv hUne => ?_, ?_,
    fun γ g h hg Hgh => ?_⟩
  · rw [← map_branchDiff_loopRep h0 hc]
    exact (isInvariant_loopRep_iff hc _).1 hWinv
  · rw [← comap_diffSpace h0 hc, h]
    exact Submodule.comap_subtype_self _
  · have h1 := hmax (U.comap (branchSpace S t₀ Y).subtype) (fun h => hUne ?_)
      ((isInv_comap_iff hc hU).2 hUinv)
    · rw [← map_branchDiff_loopRep h0 hc]
      intro u hu
      exact ⟨⟨u, hU hu⟩, h1 hu, rfl⟩
    · exact le_antisymm hU fun v hv => by
        have : (⟨v, hv⟩ : branchSpace S t₀ Y) ∈ U.comap (branchSpace S t₀ Y).subtype :=
          h ▸ mem_top
        exact this
  · rw [comap_diffSpace h0 hc]
    exact hrank
  · have h1 := htriv (FreeMonoid.of γ) ⟨g, hg⟩
    rw [loopRep_of] at h1
    rw [← map_branchDiff_loopRep h0 hc]
    exact ⟨_, h1, by simp [loopAct_eq hc γ ⟨g, hg⟩ Hgh]⟩

/-- **Cross-check with `BranchSpace.branchSpace_iff`.**  For a continuable germ `Y ≠ 0` with
finite-dimensional branch space, the conclusion of Claim 11.4 holds if and only if every simple
quotient of the branch representation is trivial. -/
theorem claimAt_iff_trivialCosocle (h0 : t₀ ∉ S) (hc : Continuable S t₀ Y) (hY : Y ≠ 0)
    [Module.Finite ℂ (branchSpace S t₀ Y)] :
    ClaimAt S t₀ Y ↔ TrivialCosocle (loopRep hc) (baseVec h0 hc) := by
  refine ⟨fun hC => ?_, claimAt_of_trivialCosocle h0 hc hY⟩
  have hY' : baseVec h0 hc ≠ 0 := fun h => hY (congrArg Subtype.val h)
  refine (branchSpace_iff (loopRep hc) (baseVec h0 hc) hY' (span_orbit_loopRep h0 hc)).1 ⟨?_, ?_⟩
  · intro h
    apply hC.diff_lt.ne
    rw [← map_branchDiff_loopRep h0 hc, h, Submodule.map_subtype_top]
  · intro U hUt hU
    have h1 := hC.maximal (U.map (branchSpace S t₀ Y).subtype) (Submodule.map_subtype_le _ _)
      ((isInvariant_loopRep_iff hc U).1 hU) (fun h => hUt ?_)
    · rw [← comap_diffSpace h0 hc]
      intro u hu
      exact h1 ⟨u, hu, rfl⟩
    · apply Submodule.map_injective_of_injective (branchSpace S t₀ Y).injective_subtype
      rw [h, Submodule.map_subtype_top]

end BranchClaim

end SemialgMoments

end
end

#print axioms SemialgMoments.BranchClaim.claimAt_iff_trivialCosocle
#print axioms SemialgMoments.BranchClaim.span_orbit_loopRep
