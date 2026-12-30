module

public import SemialgMoments.New.OneVarClaimStruct
public import SemialgMoments.New.OneVarClaimArith
public import SemialgMoments.New.BranchBasePoint

/-!
# Claim 11.4 for one-variable pairs: from an arc decomposition over `ℚ̄` (milestones B3–B7)

**Status: conditional.**  `claimFor_of_arcDecompQ_hyps` deduces `BranchClaim.ClaimFor M` from an
`ArcDecompQ` of a sequence of algebraic numbers, not all zero, and three classical statements
about the functions involved, which are *not* proved here (`WronskHyp`, `RegHyp`, `QbarHyp`
below).  Everything else of `notes/var_proof.md` §3 is proved from actual continuations:

1. (`ArcDecomp.exists_perm`, `OneVarClaimStruct`) along every loop the series germ `Y` acquires
   `2πi ×` an integer combination of the finitely many germs `A_i(t) = t⁻¹ φ_i(t⁻¹)` (`φ_i` the
   local branches of the curves `p k` at `1/t₀`), and the loop permutes the `A_i`; so the branch
   space is finite-dimensional and the loops act on `W = span {γY - Y}` through a finite group.
2. (`trivialCosocle_of_finite_rigid`, `claimAt_of_perm_rigid`, `OneVarClaimAbs`) for a maximal
   invariant subspace `N` not containing `W`, the average `Z` of `Y` over representatives of the
   finite group lies in `N`; `Z = Y + 2πi Σ q_i A_i` with `q_i ∈ ℚ`.  Hence the claim follows from
   *rigidity*: `W ⊆ span {γZ - Z}` for every such `Z`.
3. (`exists_rational_app`, `diffSpace_le_of_hyps`, `OneVarClaimArith`) rigidity follows from the
   three inputs by the Hankel congruence (`π ∉ ℚ̄`): with `D` the operator of `WronskHyp` for
   `U = span {γZ - Z}`, `D Z` is loop-invariant, hence rational (`RegHyp`); `D Y` has algebraic
   Taylor coefficients at `0` and `D Σ q_i A_i` algebraic Laurent coefficients (`QbarHyp`), so
   `D Y` is rational, so `D (γY - Y) = 0`, so `γY - Y ∈ U`.

## The three inputs (for a base point `t₀ > 0` with `(0, t₀]` off the singular set)

* `WronskHyp` — there is an operator `D` with coefficients in `ℚ̄[t]` whose kernel on
  `span {A_i}` is `U = span {γZ - Z}`.  (`U` is a loop-invariant space spanned by rational
  combinations of the `A_i`, which are algebraic over `ℚ̄(t)`; `D` is its Wronskian operator,
  whose coefficients are single-valued algebraic functions over `ℚ̄(t)`, hence in `ℚ̄(t)`.)
* `RegHyp` — if `D Z` is fixed by all loops, it is a rational function without poles on
  `(0, t₀]`.  (Regular singularities: `Y` and the `A_i` have moderate growth along every
  continuation; a single-valued function of moderate growth on the complement of a finite set
  is rational, with poles in the singular set.)
* `QbarHyp` — if the continuation of `D Σ q_i A_i` along `(0, t₀]` is meromorphic at `0`, its
  Laurent coefficients are algebraic.  (A convergent Laurent series that is algebraic over
  `ℚ̄(t)` has coefficients in `ℚ̄`.)

None of them is the conclusion in disguise, and each is needed (guards, on paper; see the
write-up `onevar_claim.md`):

* for the real counterexample `1/(1-t) + 1/√(1-t)` (acquired term `-2/√(1-t)`, which is `2πi`
  times a root of a curve *not* over `ℚ̄`) `WronskHyp` and `RegHyp` hold and `QbarHyp` fails;
* for `Y = 2πi/√(1-t) - g(1/(1-t))`, `g` a suitable entire function such that `Y ∈ ℚ(i)[[t]]`
  (acquired terms `2πi × ℤ⟨roots of s(s-1)w² = 1⟩`, an essential singularity at `1`),
  `WronskHyp` and `QbarHyp` hold and `RegHyp` fails;

in both cases the conclusion fails.  So `RegHyp` (regular singularities of the continued arc
integrals) is a genuine input: it does not follow from `ArcDecomp.cont` and the arithmetic of
the coefficients alone.  The hypothesis `ArcDecompQ.qbar` is what makes `WronskHyp` and
`QbarHyp` true, and `ArcDecompQ.rational` what makes `RegHyp` true; neither is used otherwise.

Non-vacuity (formal, degenerate instance): `New/OneVarClaimCheck.lean`.  `WronskHyp` is derived
from a statement about the curves alone in `New/OneVarClaimWronsk.lean`.
-/

@[expose] public section
noncomputable section

open Filter Topology unitInterval Polynomial Problem26

namespace SemialgMoments.OneVar

open Monodromy BranchClaim Submodule

variable {M : ℕ → ℂ} {r : ℝ} {K : ℕ} {φ ρ : Fin K → ℂ → ℂ} {a b : Fin K → ℝ}
  {p : Fin K → ℂ[X][X]} {R : ℂ → ℂ} {S₀ : Set ℂ}

/-- **Input 1 (Wronskian operator over `ℚ̄`).**  An operator with coefficients in `ℚ̄[t]` whose
kernel on the span of the acquired terms is the span of the branch differences of
`Z = Y + 2πi Σ q_i A_i`. -/
def WronskHyp (S : Set ℂ) (M : ℕ → ℂ) (p : Fin K → ℂ[X][X]) {t₀ : ℝ}
    (hreg : ∀ k, (t₀ : ℂ)⁻¹ ∈ Regular (p k)) (q : Sheet p → ℚ) : Prop :=
  ∃ D : DiffOp, D.IsAlg ∧
    ∀ v ∈ span ℂ (Set.range fun i => ((acqFun p hreg i : ℂ → ℂ) : GermAt (t₀ : ℂ))),
      (D.appGerm v = 0 ↔
        v ∈ diffSpace S (t₀ : ℂ) ((avgFun M (acqFun p hreg) q : ℂ → ℂ) : GermAt (t₀ : ℂ)))

/-- **Input 2 (regular singularities).**  A loop-invariant `D Z` is a rational function without
poles on `(0, t₀]`. -/
def RegHyp (S : Set ℂ) (M : ℕ → ℂ) (p : Fin K → ℂ[X][X]) {t₀ : ℝ}
    (hreg : ∀ k, (t₀ : ℂ)⁻¹ ∈ Regular (p k)) (q : Sheet p → ℚ) : Prop :=
  ∀ D : DiffOp, D.IsAlg →
    (∀ γ : Loop S (t₀ : ℂ),
      Cont γ.1 ((D.app (avgFun M (acqFun p hreg) q) : ℂ → ℂ) : GermAt (t₀ : ℂ))
        ((D.app (avgFun M (acqFun p hreg) q) : ℂ → ℂ) : GermAt (t₀ : ℂ))) →
    ∃ A B : Polynomial ℂ, (∀ t : ℝ, 0 < t → t ≤ t₀ → B.eval (t : ℂ) ≠ 0) ∧
      ∀ᶠ z in 𝓝 (t₀ : ℂ), B.eval z * D.app (avgFun M (acqFun p hreg) q) z = A.eval z

/-- **Input 3 (algebraic Laurent coefficients).**  If the continuation `H` of `D Σ q_i A_i`
along `(0, t₀]` satisfies `t^K H(t) = g(t)` near `0⁺` with `g` holomorphic at `0`, the Taylor
coefficients of `g` are algebraic. -/
def QbarHyp (p : Fin K → ℂ[X][X]) {t₀ : ℝ} (hreg : ∀ k, (t₀ : ℂ)⁻¹ ∈ Regular (p k))
    (q : Sheet p → ℚ) : Prop :=
  ∀ D : DiffOp, D.IsAlg → ∀ (H : ℂ → ℂ) (K' : ℕ) (g : ℂ → ℂ),
    RayExt t₀ ((D.app (comboFun (acqFun p hreg) q) : ℂ → ℂ) : GermAt (t₀ : ℂ)) H →
    AnalyticAt ℂ g 0 →
    (∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), g (t : ℂ) = (t : ℂ) ^ K' * H (t : ℂ)) →
    ∀ m, taylorCoeff g m ∈ KZ.Qbar

/-- **Rigidity** for the average `Z = Y + 2πi Σ q_i A_i`: the branch differences of `Y` lie in
the span of the branch differences of `Z`.  This is what the three inputs are used for. -/
def Rigid (S : Set ℂ) (M : ℕ → ℂ) (p : Fin K → ℂ[X][X]) {t₀ : ℂ}
    (hreg : ∀ k, t₀⁻¹ ∈ Regular (p k)) : Prop :=
  ∀ q : Sheet p → ℚ, diffSpace S t₀ ((seriesSum M : ℂ → ℂ) : GermAt t₀) ≤
    diffSpace S t₀ (((seriesSum M : ℂ → ℂ) : GermAt t₀) +
      twoPiI • ∑ i, ((q i : ℚ) : ℂ) • acqGerm p hreg i)

/-- **Claim 11.4 at a base point from rigidity** (no arithmetic hypothesis on `M` or `p`). -/
theorem ArcDecomp.claimAt_of_rigid (D : ArcDecomp M r φ ρ a b p R S₀) (hne : ∃ m, M m ≠ 0)
    {t₀ : ℂ} (ht₀ : ‖t₀‖ < r) (h0 : t₀ ∉ ArcDecomp.singSet φ a b p S₀)
    (hrig : Rigid (ArcDecomp.singSet φ a b p S₀) M p (regular_of_notMem_singSet h0)) :
    ClaimAt (ArcDecomp.singSet φ a b p S₀) t₀ ((seriesSum M : ℂ → ℂ) : GermAt t₀) :=
  claimAt_of_perm_rigid h0 (seriesSum_germ_ne_zero D.pos D.summable hne ht₀)
    (acqGerm p (regular_of_notMem_singSet h0)) twoPiI
    (fun γ => D.exists_perm ht₀ (regular_of_notMem_singSet h0) γ) hrig

/-- **Rigidity from the three inputs.** -/
theorem ArcDecomp.rigid_of_hyps (D : ArcDecomp M r φ ρ a b p R S₀) (hM : ∀ m, M m ∈ KZ.Qbar)
    {t₀ : ℝ} (ht₀ : 0 < t₀) (htr : t₀ < r) (h0 : (t₀ : ℂ) ∉ ArcDecomp.singSet φ a b p S₀)
    (H : ∀ q : Sheet p → ℚ,
      WronskHyp (ArcDecomp.singSet φ a b p S₀) M p (regular_of_notMem_singSet h0) q ∧
      RegHyp (ArcDecomp.singSet φ a b p S₀) M p (regular_of_notMem_singSet h0) q ∧
      QbarHyp p (regular_of_notMem_singSet h0) q) :
    Rigid (ArcDecomp.singSet φ a b p S₀) M p (regular_of_notMem_singSet h0) := by
  intro q
  have hnorm : ‖(t₀ : ℂ)‖ < r := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht₀]; exact htr
  have hreg := regular_of_notMem_singSet h0
  have := diffSpace_le_of_hyps D.pos D.summable hM ht₀ htr (acqFun p hreg)
    (analyticAt_acqFun (ne_zero_of_notMem_singSet h0) hreg)
    (fun γ => D.exists_perm hnorm hreg γ) q (H q).1 (H q).2.1 (H q).2.2
  rwa [germ_avgFun] at this

/-- A real base point whose segment to `0` avoids a finite set. -/
theorem exists_ray_avoiding {S : Set ℂ} (hS : S.Finite) {r : ℝ} (hr : 0 < r) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ t₀ < r ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ → (t : ℂ) ∉ S := by
  have hfin : {t : ℝ | (t : ℂ) ∈ S ∧ t ≠ 0}.Finite :=
    (hS.preimage Complex.ofReal_injective.injOn).subset fun t ht => ht.1
  have hopen : {t : ℝ | (t : ℂ) ∈ S ∧ t ≠ 0}ᶜ ∈ 𝓝 (0 : ℝ) :=
    hfin.isClosed.isOpen_compl.mem_nhds (by simp)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hopen
  refine ⟨min ε r / 2, by positivity, ?_, fun t ht ht' hmem => ?_⟩
  · have := min_le_right ε r
    linarith
  · have h1 : t ∈ Metric.ball (0 : ℝ) ε := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht]
      have := min_le_left ε r
      linarith
    exact hball h1 ⟨hmem, ht.ne'⟩

/-- **Claim 11.4 at a base point for an arc decomposition over `ℚ̄`, from the three inputs.** -/
theorem claimAt_of_arcDecompQ_hyps (D : ArcDecompQ M r φ ρ a b p R S₀)
    (hM : ∀ m, M m ∈ KZ.Qbar) (hne : ∃ m, M m ≠ 0)
    {t₀ : ℝ} (ht₀ : 0 < t₀) (htr : t₀ < r) (h0 : (t₀ : ℂ) ∉ ArcDecomp.singSet φ a b p S₀)
    (H : ∀ q : Sheet p → ℚ,
      WronskHyp (ArcDecomp.singSet φ a b p S₀) M p (regular_of_notMem_singSet h0) q ∧
      RegHyp (ArcDecomp.singSet φ a b p S₀) M p (regular_of_notMem_singSet h0) q ∧
      QbarHyp p (regular_of_notMem_singSet h0) q) :
    ClaimAt (ArcDecomp.singSet φ a b p S₀) (t₀ : ℂ)
      ((seriesSum M : ℂ → ℂ) : GermAt (t₀ : ℂ)) := by
  have hnorm : ‖(t₀ : ℂ)‖ < r := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht₀]; exact htr
  exact D.decomp.claimAt_of_rigid hne hnorm h0 (D.decomp.rigid_of_hyps hM ht₀ htr h0 H)

/-- **Claim 11.4 for an arc decomposition over `ℚ̄` of a sequence of algebraic numbers, from the
three inputs** at the real base points `t₀` of the disc whose segment `(0, t₀]` avoids the
singular set. -/
theorem claimFor_of_arcDecompQ_hyps (D : ArcDecompQ M r φ ρ a b p R S₀)
    (hM : ∀ m, M m ∈ KZ.Qbar) (hne : ∃ m, M m ≠ 0)
    (H : ∀ t₀ : ℝ, 0 < t₀ → t₀ < r →
      (∀ t : ℝ, 0 < t → t ≤ t₀ → (t : ℂ) ∉ ArcDecomp.singSet φ a b p S₀) →
      ∀ (hreg : ∀ k, (t₀ : ℂ)⁻¹ ∈ Regular (p k)) (q : Sheet p → ℚ),
        WronskHyp (ArcDecomp.singSet φ a b p S₀) M p hreg q ∧
        RegHyp (ArcDecomp.singSet φ a b p S₀) M p hreg q ∧ QbarHyp p hreg q) :
    ClaimFor M := by
  obtain ⟨t₀, ht₀, htr, hray⟩ := exists_ray_avoiding D.decomp.singSet_finite D.decomp.pos
  have h0 := hray t₀ ht₀ le_rfl
  have hnorm : ‖(t₀ : ℂ)‖ < r := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht₀]; exact htr
  exact claimFor_of_claimAt D.decomp.pos D.decomp.summable D.decomp.singSet_finite hnorm h0
    (claimAt_of_arcDecompQ_hyps D hM hne ht₀ htr h0
      (H t₀ ht₀ htr hray (regular_of_notMem_singSet h0)))

/-- The same from rigidity at one base point. -/
theorem ArcDecomp.claimFor_of_rigid (D : ArcDecomp M r φ ρ a b p R S₀) (hne : ∃ m, M m ≠ 0)
    {t₀ : ℂ} (ht₀ : ‖t₀‖ < r) (h0 : t₀ ∉ ArcDecomp.singSet φ a b p S₀)
    (hrig : Rigid (ArcDecomp.singSet φ a b p S₀) M p (regular_of_notMem_singSet h0)) :
    ClaimFor M :=
  claimFor_of_claimAt D.pos D.summable D.singSet_finite ht₀ h0 (D.claimAt_of_rigid hne ht₀ h0 hrig)

end SemialgMoments.OneVar

end
end

#print axioms SemialgMoments.OneVar.claimFor_of_arcDecompQ_hyps
#print axioms SemialgMoments.OneVar.ArcDecomp.claimFor_of_rigid
