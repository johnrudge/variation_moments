module

public import SemialgMoments.New.SurveyStatements
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.Noetherian.Basic

/-!
# Survey Claim 11.4 (branch space): what is true, what is false, and the exact hypothesis

The survey's Claim 11.4 says that for a nonzero semialgebraic moment series `Y` with algebraic
moments, with `V` the span of the branches of `Y` and `W = span {γY - Y}`, the subspace `W` is the
unique maximal proper invariant subspace of `V`, and `V / W` is one-dimensional with trivial
action.

This file settles the representation-theoretic content.

* `not_branchSpaceStatement`: the encoding `BranchSpaceStatement` of `SurveyStatements.lean` is
  **false**.  It forgets that `V` is spanned by the branches, that loops compose, and — the
  essential point — the arithmetic hypothesis.
* For a monoid `G` acting linearly on `V` and a vector `Y` whose orbit spans `V`
  (`branchDiff_invariant`, `span_sup_branchDiff`, `smul_sub_mem_branchDiff`,
  `finrank_quotient_branchDiff`): `W` is invariant, `V = kY + W`, the action on `V / W` is
  trivial, and `V / W` is one-dimensional as soon as `W ≠ ⊤`.  These parts of the claim are
  pure linear algebra.
* `branchSpace_iff`: in finite dimension, "`W` is proper and contains every proper invariant
  subspace" holds **if and only if** every maximal proper invariant subspace contains every
  difference `γY - Y`, i.e. every simple quotient of `V` is trivial (`TrivialCosocle`).  This is
  the hypothesis that does the work; for moment series it is an arithmetic statement resting on
  `1/π ∉ 𝒫`, and it is not a consequence of the linear algebra.
* `not_branchSpaceStatementSpan`, `exists_proper_not_unique_maximal`: even with the orbit-span
  and group hypotheses restored the abstract statement fails, in two different ways.  The sign
  character (the monodromy of `1/√(1-t)`) has `W = V`; a trivial character plus a nontrivial
  one (the monodromy of `1/(1-t) + 1/√(1-t)`) has `W` proper but not the unique maximal proper
  invariant subspace.
-/

@[expose] public section
noncomputable section

namespace SemialgMoments

namespace BranchSpace

open Module Submodule

variable {k : Type*} [Field k] {V : Type*} [AddCommGroup V] [Module k V]
variable {G : Type*} [Monoid G]

/-- The span of the differences `γY - Y`: the survey's subspace `W`. -/
def branchDiff (ρ : G →* Module.End k V) (Y : V) : Submodule k V :=
  span k {v | ∃ g : G, v = ρ g Y - Y}

/-- A subspace is invariant under the action. -/
def IsInvariant (ρ : G →* Module.End k V) (U : Submodule k V) : Prop :=
  ∀ g : G, ∀ u ∈ U, ρ g u ∈ U

/-- **Every simple quotient of `V` is trivial**, phrased without quotient modules: every
maximal proper invariant subspace contains every difference `γY - Y`.  (When the orbit of `Y`
spans `V`, containing the differences is the same as `G` acting trivially on the quotient.) -/
def TrivialCosocle (ρ : G →* Module.End k V) (Y : V) : Prop :=
  ∀ U : Submodule k V, IsInvariant ρ U → U ≠ ⊤ →
    (∀ U' : Submodule k V, IsInvariant ρ U' → U ≤ U' → U' = U ∨ U' = ⊤) →
    branchDiff ρ Y ≤ U

variable (ρ : G →* Module.End k V) (Y : V)

theorem sub_mem_branchDiff (g : G) : ρ g Y - Y ∈ branchDiff ρ Y :=
  subset_span ⟨g, rfl⟩

/-- `W` is invariant.  This uses only that loops compose. -/
theorem branchDiff_invariant : IsInvariant ρ (branchDiff ρ Y) := by
  intro g u hu
  induction hu using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨h, rfl⟩ := hx
    have : ρ g (ρ h Y - Y) = (ρ (g * h) Y - Y) - (ρ g Y - Y) := by
      simp [map_mul]
    rw [this]
    exact sub_mem (sub_mem_branchDiff ρ Y _) (sub_mem_branchDiff ρ Y _)
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul a x _ hx => rw [map_smul]; exact smul_mem _ a hx

/-- If the branches span `V` then `V = kY + W`. -/
theorem span_sup_branchDiff (hspan : span k (Set.range fun g : G => ρ g Y) = ⊤) :
    span k {Y} ⊔ branchDiff ρ Y = ⊤ := by
  rw [eq_top_iff, ← hspan, span_le]
  rintro _ ⟨g, rfl⟩
  have : ρ g Y = Y + (ρ g Y - Y) := by abel
  simp only [SetLike.mem_coe]
  rw [this]
  exact add_mem (mem_sup_left (mem_span_singleton_self Y))
    (mem_sup_right (sub_mem_branchDiff ρ Y g))

/-- Every vector is a multiple of `Y` modulo `W`. -/
theorem exists_smul_add (hspan : span k (Set.range fun g : G => ρ g Y) = ⊤) (v : V) :
    ∃ c : k, ∃ w ∈ branchDiff ρ Y, v = c • Y + w := by
  have hv : v ∈ span k {Y} ⊔ branchDiff ρ Y := by
    rw [span_sup_branchDiff ρ Y hspan]; trivial
  obtain ⟨y, hy, w, hw, rfl⟩ := mem_sup.1 hv
  obtain ⟨c, rfl⟩ := mem_span_singleton.1 hy
  exact ⟨c, w, hw, rfl⟩

/-- The action on `V / W` is trivial: `γv - v ∈ W` for every `v`. -/
theorem smul_sub_mem_branchDiff (hspan : span k (Set.range fun g : G => ρ g Y) = ⊤)
    (g : G) (v : V) : ρ g v - v ∈ branchDiff ρ Y := by
  obtain ⟨c, w, hw, rfl⟩ := exists_smul_add ρ Y hspan v
  have : ρ g (c • Y + w) - (c • Y + w) = c • (ρ g Y - Y) + (ρ g w - w) := by
    simp only [map_add, map_smul, smul_sub]; abel
  rw [this]
  exact add_mem (smul_mem _ c (sub_mem_branchDiff ρ Y g))
    (sub_mem (branchDiff_invariant ρ Y g w hw) hw)

/-- `W` is proper exactly when `Y ∉ W`. -/
theorem branchDiff_ne_top_iff (hspan : span k (Set.range fun g : G => ρ g Y) = ⊤) :
    branchDiff ρ Y ≠ ⊤ ↔ Y ∉ branchDiff ρ Y := by
  constructor
  · intro h hY
    apply h
    rw [← span_sup_branchDiff ρ Y hspan]
    exact (sup_eq_right.2 ((span_singleton_le_iff_mem _ _).2 hY)).symm
  · intro h htop
    exact h (htop ▸ mem_top)

/-- A proper invariant subspace containing `W` equals `W`. -/
theorem eq_branchDiff_of_le (hspan : span k (Set.range fun g : G => ρ g Y) = ⊤)
    {U : Submodule k V} (hU : U ≠ ⊤) (hW : branchDiff ρ Y ≤ U) : U = branchDiff ρ Y := by
  refine le_antisymm (fun u hu => ?_) hW
  obtain ⟨c, w, hw, rfl⟩ := exists_smul_add ρ Y hspan u
  by_cases hc : c = 0
  · simpa [hc] using hw
  · exfalso
    apply hU
    have hcY : c • Y ∈ U := by
      have := sub_mem hu (hW hw)
      simpa using this
    have hY : Y ∈ U := by
      have := U.smul_mem c⁻¹ hcY
      rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at this
    rw [eq_top_iff, ← span_sup_branchDiff ρ Y hspan]
    exact sup_le ((span_singleton_le_iff_mem _ _).2 hY) hW

/-- If `W` is proper then `V / W` is one-dimensional. -/
theorem finrank_quotient_branchDiff (hspan : span k (Set.range fun g : G => ρ g Y) = ⊤)
    (hW : branchDiff ρ Y ≠ ⊤) : finrank k (V ⧸ branchDiff ρ Y) = 1 := by
  have hY : (Submodule.Quotient.mk Y : V ⧸ branchDiff ρ Y) ≠ 0 := by
    rw [Ne, Submodule.Quotient.mk_eq_zero]
    exact (branchDiff_ne_top_iff ρ Y hspan).1 hW
  rw [finrank_eq_one_iff_of_nonzero' _ hY]
  intro q
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  obtain ⟨c, w, hw, rfl⟩ := exists_smul_add ρ Y hspan v
  refine ⟨c, ?_⟩
  rw [← Submodule.Quotient.mk_smul, eq_comm, ← sub_eq_zero, ← Submodule.Quotient.mk_sub,
    Submodule.Quotient.mk_eq_zero]
  simpa using hw

/-- The same with `Module.rank`. -/
theorem rank_quotient_branchDiff (hspan : span k (Set.range fun g : G => ρ g Y) = ⊤)
    (hW : branchDiff ρ Y ≠ ⊤) : Module.rank k (V ⧸ branchDiff ρ Y) = 1 :=
  rank_eq_one_iff_finrank_eq_one.2 (finrank_quotient_branchDiff ρ Y hspan hW)

/-- In finite dimension every proper invariant subspace lies in a maximal one. -/
theorem exists_maximal_invariant [FiniteDimensional k V] {U : Submodule k V}
    (hU : IsInvariant ρ U) (hUt : U ≠ ⊤) :
    ∃ M : Submodule k V, U ≤ M ∧ IsInvariant ρ M ∧ M ≠ ⊤ ∧
      ∀ U' : Submodule k V, IsInvariant ρ U' → M ≤ U' → U' = M ∨ U' = ⊤ := by
  have wf : WellFounded ((· > ·) : Submodule k V → Submodule k V → Prop) := wellFounded_gt
  let S : Set (Submodule k V) := {M | U ≤ M ∧ IsInvariant ρ M ∧ M ≠ ⊤}
  have hS : S.Nonempty := ⟨U, le_rfl, hU, hUt⟩
  obtain ⟨M, hM, hmin⟩ := wf.has_min S hS
  refine ⟨M, hM.1, hM.2.1, hM.2.2, fun U' hU' hMU' => ?_⟩
  by_contra hcon
  rw [not_or] at hcon
  exact hmin U' ⟨hM.1.trans hMU', hU', hcon.2⟩ (lt_of_le_of_ne hMU' (Ne.symm hcon.1))

/-- **The branch-space claim, with its exact hypothesis.**  Let the orbit of `Y ≠ 0` span the
finite-dimensional space `V`.  Then `W = span {γY - Y}` is a proper subspace containing every
proper invariant subspace **if and only if** every simple quotient of `V` is trivial. -/
theorem branchSpace_iff [FiniteDimensional k V] (hY : Y ≠ 0)
    (hspan : span k (Set.range fun g : G => ρ g Y) = ⊤) :
    (branchDiff ρ Y ≠ ⊤ ∧
        ∀ U : Submodule k V, U ≠ ⊤ → IsInvariant ρ U → U ≤ branchDiff ρ Y) ↔
      TrivialCosocle ρ Y := by
  constructor
  · rintro ⟨hW, hmax⟩ U hU hUt hUmax
    rcases hUmax _ (branchDiff_invariant ρ Y) (hmax U hUt hU) with h | h
    · exact h.le
    · exact absurd h hW
  · intro H
    have key : ∀ U : Submodule k V, U ≠ ⊤ → IsInvariant ρ U →
        branchDiff ρ Y ≠ ⊤ ∧ U ≤ branchDiff ρ Y := by
      intro U hUt hU
      obtain ⟨M, hUM, hM, hMt, hMmax⟩ := exists_maximal_invariant ρ hU hUt
      have hWM := H M hM hMt hMmax
      have hMW := eq_branchDiff_of_le ρ Y hspan hMt hWM
      exact ⟨hMW ▸ hMt, hMW ▸ hUM⟩
    have hbot : (⊥ : Submodule k V) ≠ ⊤ := by
      intro h
      exact hY ((Submodule.mem_bot k).1 (h ▸ mem_top))
    exact ⟨(key ⊥ hbot (fun g u hu => by simp [(Submodule.mem_bot k).1 hu])).1,
      fun U hUt hU => (key U hUt hU).2⟩

/-- **Survey Claim 11.4, in the form that is actually a theorem.**  If the orbit of `Y ≠ 0`
spans the finite-dimensional `V` and every simple quotient of `V` is trivial, then
`W = span {γY - Y}` is invariant, proper, contains every proper invariant subspace (so is the
unique maximal one), `V / W` is one-dimensional, and the action on `V / W` is trivial. -/
theorem branchSpace_of_trivialCosocle [FiniteDimensional k V] (hY : Y ≠ 0)
    (hspan : span k (Set.range fun g : G => ρ g Y) = ⊤) (H : TrivialCosocle ρ Y) :
    branchDiff ρ Y ≠ ⊤ ∧ IsInvariant ρ (branchDiff ρ Y) ∧
      (∀ U : Submodule k V, U ≠ ⊤ → IsInvariant ρ U → U ≤ branchDiff ρ Y) ∧
      Module.rank k (V ⧸ branchDiff ρ Y) = 1 ∧
      ∀ g : G, ∀ v : V, ρ g v - v ∈ branchDiff ρ Y := by
  obtain ⟨hW, hmax⟩ := (branchSpace_iff ρ Y hY hspan).2 H
  exact ⟨hW, branchDiff_invariant ρ Y, hmax, rank_quotient_branchDiff ρ Y hspan hW,
    smul_sub_mem_branchDiff ρ Y hspan⟩

/-! ## Counterexamples -/

/-- A subspace of `ℂ` containing `-2` is everything. -/
theorem eq_top_of_neg_two_mem {T : Submodule ℂ ℂ} (h : (-2 : ℂ) ∈ T) : T = ⊤ := by
  rw [eq_top_iff]
  intro x _
  have := T.smul_mem (-x / 2) h
  convert this using 1
  simp only [smul_eq_mul]
  ring

/-- Scalar action of `ℂˣ` on `ℂ`.  Restricted to `±1` this is the monodromy of `1/√(1-t)`. -/
def scalarRep : ℂˣ →* Module.End ℂ ℂ where
  toFun u := (u : ℂ) • LinearMap.id
  map_one' := by
    ext
    simp
  map_mul' u v := by
    ext
    simp [mul_comm]

theorem branchDiff_scalarRep : branchDiff scalarRep (1 : ℂ) = ⊤ := by
  apply eq_top_of_neg_two_mem
  have h : scalarRep (-1) (1 : ℂ) - 1 ∈ branchDiff scalarRep (1 : ℂ) :=
    sub_mem_branchDiff _ _ _
  have h2 : scalarRep (-1) (1 : ℂ) - 1 = -2 := by
    simp [scalarRep]; norm_num
  rwa [h2] at h

/-- The action of `ℂˣ` on `ℂ × ℂ`, trivially on the first factor and by scalars on the second.
Restricted to `±1` this is the monodromy of `1/(1-t) + 1/√(1-t)` in the basis
`1/(1-t)`, `1/√(1-t)`. -/
def mixedRep : ℂˣ →* Module.End ℂ (ℂ × ℂ) where
  toFun u := LinearMap.prodMap LinearMap.id ((u : ℂ) • LinearMap.id)
  map_one' := by
    ext <;> simp
  map_mul' u v := by
    ext <;> simp

theorem mixedRep_apply (u : ℂˣ) (p : ℂ × ℂ) : mixedRep u p = (p.1, (u : ℂ) * p.2) := by
  simp [mixedRep]

end BranchSpace

open BranchSpace Submodule in
/-- **The encoding `BranchSpaceStatement` is false.**  Take `V = ℂ`, a single loop acting by
`-1`, and `Y = 1`: then `γY - Y = -2` spans `V`, so `W` is not proper. -/
theorem not_branchSpaceStatement : ¬ BranchSpaceStatement := by
  intro h
  have h1 := h ℂ inferInstance inferInstance inferInstance Unit
    (fun _ => LinearEquiv.neg ℂ) (1 : ℂ) one_ne_zero
  apply h1.1
  apply eq_top_of_neg_two_mem
  exact subset_span ⟨(), by simp; norm_num⟩

open BranchSpace Submodule in
/-- The encoding repaired in the two obvious ways — loops form a group acting linearly, and the
branches of `Y` span `V` — but still with no arithmetic hypothesis. -/
def BranchSpaceStatementSpan : Prop :=
  ∀ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V) (_ : Module.Finite ℂ V)
    (G : Type) (_ : Group G) (ρ : G →* Module.End ℂ V) (Y : V),
    Y ≠ 0 → span ℂ (Set.range fun g : G => ρ g Y) = ⊤ →
    (branchDiff ρ Y ≠ ⊤ ∧ IsInvariant ρ (branchDiff ρ Y) ∧
      (∀ U : Submodule ℂ V, U ≠ ⊤ → IsInvariant ρ U → U ≤ branchDiff ρ Y) ∧
      Module.rank ℂ (V ⧸ branchDiff ρ Y) = 1)

open BranchSpace Submodule in
/-- **The repaired abstract statement is still false**: for the sign character (the monodromy of
the algebraic function `1/√(1-t)`) the differences span everything. -/
theorem not_branchSpaceStatementSpan : ¬ BranchSpaceStatementSpan := by
  intro h
  have hspan : span ℂ (Set.range fun g : ℂˣ => scalarRep g (1 : ℂ)) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have h1 : (1 : ℂ) ∈ span ℂ (Set.range fun g : ℂˣ => scalarRep g (1 : ℂ)) :=
      subset_span ⟨1, by simp⟩
    simpa using (span ℂ (Set.range fun g : ℂˣ => scalarRep g (1 : ℂ))).smul_mem x h1
  exact (h ℂ inferInstance inferInstance inferInstance ℂˣ inferInstance scalarRep 1
    one_ne_zero hspan).1 branchDiff_scalarRep

open BranchSpace Submodule in
/-- **Properness does not give uniqueness.**  For `Y = (1,1)` under `mixedRep` (the monodromy of
`1/(1-t) + 1/√(1-t)`), the orbit spans, `W` is proper with one-dimensional trivial quotient, and
yet the invariant line `ℂ × 0` is proper and not contained in `W`. -/
theorem exists_proper_not_unique_maximal :
    span ℂ (Set.range fun g : ℂˣ => mixedRep g ((1, 1) : ℂ × ℂ)) = ⊤ ∧
      branchDiff mixedRep ((1, 1) : ℂ × ℂ) ≠ ⊤ ∧
      ∃ U : Submodule ℂ (ℂ × ℂ), U ≠ ⊤ ∧ IsInvariant mixedRep U ∧
        ¬ U ≤ branchDiff mixedRep ((1, 1) : ℂ × ℂ) := by
  have hW : branchDiff mixedRep ((1, 1) : ℂ × ℂ) ≤ LinearMap.ker (LinearMap.fst ℂ ℂ ℂ) := by
    rw [branchDiff, span_le]
    rintro _ ⟨g, rfl⟩
    simp [mixedRep_apply]
  have h10 : ((1, 0) : ℂ × ℂ) ∉ branchDiff mixedRep ((1, 1) : ℂ × ℂ) := by
    intro hmem
    have := hW hmem
    simp at this
  refine ⟨?_, ?_, LinearMap.ker (LinearMap.snd ℂ ℂ ℂ), ?_, ?_, ?_⟩
  · rw [eq_top_iff]
    rintro ⟨a, b⟩ _
    set S := span ℂ (Set.range fun g : ℂˣ => mixedRep g ((1, 1) : ℂ × ℂ))
    have h1 : ((1, 1) : ℂ × ℂ) ∈ S := subset_span ⟨1, by simp⟩
    have h2 : ((1, -1) : ℂ × ℂ) ∈ S := subset_span ⟨-1, by simp [mixedRep_apply]⟩
    have := add_mem (S.smul_mem ((a + b) / 2) h1) (S.smul_mem ((a - b) / 2) h2)
    convert this using 1
    ext <;> simp <;> ring
  · intro htop
    exact h10 (htop ▸ mem_top)
  · intro htop
    have : ((0, 1) : ℂ × ℂ) ∈ LinearMap.ker (LinearMap.snd ℂ ℂ ℂ) := htop ▸ mem_top
    simp at this
  · intro g u hu
    simp only [LinearMap.mem_ker, LinearMap.snd_apply] at hu ⊢
    rw [mixedRep_apply]
    simp [hu]
  · intro hle
    exact h10 (hle (by simp))

end SemialgMoments

end
end

#print axioms SemialgMoments.BranchSpace.branchSpace_iff
#print axioms SemialgMoments.BranchSpace.branchSpace_of_trivialCosocle
#print axioms SemialgMoments.not_branchSpaceStatement
#print axioms SemialgMoments.not_branchSpaceStatementSpan
#print axioms SemialgMoments.exists_proper_not_unique_maximal
