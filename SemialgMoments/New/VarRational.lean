module

public import SemialgMoments.New.BranchArith
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Claim 11.4: the rational structure of the monodromy supplies the combination of branches

`New/BranchArith.lean` proves the arithmetic branch theorem
(`BranchArith.trivialCosocle_of_periodCoeff`): period coefficient data `PeriodCoeff ρ Y U c` for
the radical `U`, **together with one combination `Z = Σ a_g · gY` of branches, with weights in `𝒫`
summing to `1`, that is invariant modulo `U`**, give survey Claim 11.4.  The combination was a
hypothesis there; on paper it comes from the rational structure of the local system
(`notes/questions/q1_globally_bounded_collapse.md`, Theorem 1: lift the idempotent of the trivial
block of the semisimple quotient of the image of `ℚ[Γ]`).

This file proves that step.  The rational structure enters only through

> `hfin`: there are finitely many loops `g₁, …, g_N` such that every monodromy operator `ρ g` is
> an `F`-linear combination of `ρ g₁, …, ρ g_N`, for a subfield `F ⊆ 𝒫` of `ℂ`

(for a branch space that is a subquotient of `H ⊗ ℂ`, `H` a local system of finite-dimensional
`ℚ`-vector spaces, this holds with `F = ℚ`: the image of `ℚ[Γ]` in `End_ℚ H` is finite-dimensional
and acts on every subquotient).

## Main results

* `one_mem_aug_of_simple` — **the algebraic core.**  Let `S` be a finite-dimensional *simple*
  representation satisfying `hfin` on which some loop acts non-trivially.  Then `1` is an
  `F`-linear combination of the operators `ρ g - 1`; equivalently some `F`-combination of the
  `ρ g` with weights summing to `1` acts as `0`.  No Wedderburn theory is used: (a) an element of
  the `F`-span `K` of the `ρ g - 1` that is injective is invertible inside `K ∪ {1}` by counting
  dimensions over `F` (`one_mem_of_injective`); (b) non-injectivity passes from `F`-combinations
  to `ℂ`-combinations one coefficient at a time, because an endomorphism has finitely many
  eigenvalues (`not_injective_add_smul`, `one_not_mem_aug_complex`); (c) if `1` is not in the
  complex span `I` of the `ρ g - 1` there is `v ≠ 0` with `v ∉ I v`
  (`exists_not_fixed_by_aug`), and `I v` is then a proper invariant subspace, so `v` is fixed.
* `exists_combo_mod_radical` — under `hfin` there is one combination `T = Σ a_g ρ g`, `a_g ∈ F`,
  `Σ a_g = 1`, mapping `V` into **every** maximal proper invariant subspace with non-trivial
  quotient.  (Products of the combinations for the single subspaces; a minimal range exists
  because `V` is finite-dimensional.)
* `trivialCosocle_of_rational` — **Claim 11.4 from period coefficient data on the radical and the
  rational structure**: the combination `Z` is no longer a hypothesis.

## Checks

* Non-vacuity / cross-check: `logRep_fin`, `logModel_rational` — the monodromy of `-log(1-t)/t`
  satisfies `hfin` over `ℚ̄` with the two loops `1, γ`, the line `⟨1/t⟩` is the radical, and the
  theorem returns `TrivialCosocle`, in agreement with `BranchArith.logModel_claim`.
* Guard for `hfin`: `guard_fin` — for the character with eigenvalue `1 + π`
  (`BranchArith.powRep`) the radical is `0`, period coefficient data exist for it, and Claim 11.4
  fails; so `hfin` cannot be dropped.  `powRep_not_fin` is the contrapositive: no finite set of
  powers of `1 + π` spans all of them over `ℚ̄`.
* Guard for `simple` in the core: `guard_simple` — for `logRep` (not simple) `1` is not in the
  span of the `ρ g - 1`, although `hfin` holds and the action is non-trivial.

## What is not formalised

That the branch space of a `SemialgPair` satisfies `hfin`, and the period coefficient data for
its radical (clause `var` is the statement (Var) of the write-up).
-/

open Problem26 Finset

@[expose] public section
noncomputable section

namespace SemialgMoments

namespace VarRational

open BranchSpace BranchArith Submodule

/-! ## The span of the operators `ρ g - 1` -/

section Core

variable {S : Type*} [AddCommGroup S] [Module ℂ S] {G : Type*} [Monoid G]
variable (ρ : G →* Module.End ℂ S)

/-- The `R`-span of the operators `ρ g - 1` (the image of the augmentation ideal). -/
def aug (R : Type*) [CommRing R] [Algebra R (Module.End ℂ S)] :
    Submodule R (Module.End ℂ S) :=
  span R (Set.range fun g : G => ρ g - 1)

variable {R : Type*} [CommRing R] [Algebra R (Module.End ℂ S)]

theorem sub_one_mem_aug (g : G) : ρ g - 1 ∈ aug ρ R := subset_span ⟨g, rfl⟩

theorem sub_one_mul_sub_one (g h : G) :
    (ρ g - 1) * (ρ h - 1) = (ρ (g * h) - 1) - (ρ g - 1) - (ρ h - 1) := by
  rw [map_mul]; noncomm_ring

/-- The span of the `ρ g - 1` is closed under multiplication. -/
theorem aug_mul {x y : Module.End ℂ S} (hx : x ∈ aug ρ R) (hy : y ∈ aug ρ R) :
    x * y ∈ aug ρ R := by
  induction hx using span_induction with
  | mem x hx =>
    obtain ⟨g, rfl⟩ := hx
    induction hy using span_induction with
    | mem y hy =>
      obtain ⟨h, rfl⟩ := hy
      rw [sub_one_mul_sub_one]
      exact sub_mem (sub_mem (sub_one_mem_aug ρ _) (sub_one_mem_aug ρ _)) (sub_one_mem_aug ρ _)
    | zero => rw [mul_zero]; exact zero_mem _
    | add y z _ _ hy hz => rw [mul_add]; exact add_mem hy hz
    | smul a y _ hy => rw [mul_smul_comm]; exact smul_mem _ a hy
  | zero => rw [zero_mul]; exact zero_mem _
  | add x z _ _ hx hz => rw [add_mul]; exact add_mem hx hz
  | smul a x _ hx => rw [smul_mul_assoc]; exact smul_mem _ a hx

theorem rho_mul_mem_aug (g : G) {x : Module.End ℂ S} (hx : x ∈ aug ρ R) :
    ρ g * x ∈ aug ρ R := by
  have : ρ g * x = (ρ g - 1) * x + x := by rw [sub_mul, one_mul, sub_add_cancel]
  rw [this]
  exact add_mem (aug_mul ρ (sub_one_mem_aug ρ g) hx) hx

/-- The finiteness hypothesis makes the span of the `ρ g - 1` finite-dimensional over `F`. -/
theorem aug_finite (F : Subfield ℂ)
    (hfin : ∃ t : Finset G, ∀ g, ρ g ∈ span F (ρ '' (t : Set G))) :
    FiniteDimensional F (aug ρ F) := by
  obtain ⟨t, ht⟩ := hfin
  have hfinite : ((ρ '' (t : Set G)) ∪ {1}).Finite :=
    (t.finite_toSet.image _).union (Set.finite_singleton _)
  have : FiniteDimensional F (span F ((ρ '' (t : Set G)) ∪ {1})) :=
    FiniteDimensional.span_of_finite F hfinite
  refine Submodule.finiteDimensional_of_le
    (S₂ := span F ((ρ '' (t : Set G)) ∪ {1})) (span_le.2 ?_)
  rintro _ ⟨g, rfl⟩
  exact sub_mem (span_mono Set.subset_union_left (ht g)) (subset_span (Or.inr rfl))

/-- **Step (a).**  If the span `K` of the `ρ g - 1` is finite-dimensional over `F` and contains
an injective operator `y`, then `1 ∈ K`: left multiplication by `y` is an injective, hence
surjective, `F`-linear endomorphism of `K`, so `y k = y` for some `k ∈ K`, and `k = 1`. -/
theorem one_mem_of_injective (F : Subfield ℂ) [FiniteDimensional F (aug ρ F)]
    {y : Module.End ℂ S} (hy : y ∈ aug ρ F) (hinj : Function.Injective y) :
    (1 : Module.End ℂ S) ∈ aug ρ F := by
  let L : aug ρ F →ₗ[F] aug ρ F :=
    (LinearMap.mulLeft F y).restrict (fun k hk => aug_mul ρ hy hk)
  have hL : Function.Injective L := by
    intro a b hab
    have h1 : y * (a : Module.End ℂ S) = y * b := congrArg Subtype.val hab
    apply Subtype.ext
    apply LinearMap.ext
    intro v
    apply hinj
    have := congrArg (fun T : Module.End ℂ S => T v) h1
    simpa using this
  obtain ⟨k, hk⟩ := (LinearMap.injective_iff_surjective.1 hL) ⟨y, hy⟩
  have h1 : y * (k : Module.End ℂ S) = y := congrArg Subtype.val hk
  have h2 : (k : Module.End ℂ S) = 1 := by
    apply LinearMap.ext
    intro v
    apply hinj
    have := congrArg (fun T : Module.End ℂ S => T v) h1
    simpa using this
  rw [← h2]
  exact k.2

/-- **Step (b), one coefficient.**  If `y₀ + n·y₁` fails to be injective for every natural
number `n`, then `y₀ + t·y₁` fails to be injective for every complex `t`: otherwise
`(y₀ + t y₁)⁻¹ y₁` would have the infinitely many eigenvalues `-1/(n - t)`. -/
theorem not_injective_add_smul [FiniteDimensional ℂ S] {y0 y1 : Module.End ℂ S}
    (h : ∀ n : ℕ, ¬ Function.Injective (y0 + (n : ℂ) • y1)) (t : ℂ) :
    ¬ Function.Injective (y0 + t • y1) := by
  intro hinj
  obtain ⟨z, hz⟩ : ∃ z : Module.End ℂ S, z = y0 + t • y1 := ⟨_, rfl⟩
  rw [← hz] at hinj
  let e : S ≃ₗ[ℂ] S := LinearEquiv.ofInjectiveEndo z hinj
  obtain ⟨w, hw⟩ : ∃ w : Module.End ℂ S, w = e.symm.toLinearMap ∘ₗ y1 := ⟨_, rfl⟩
  have hne : ∀ n : ℕ, (n : ℂ) ≠ t := fun n hn => h n (by rw [hn, ← hz]; exact hinj)
  have hev : ∀ n : ℕ, w.HasEigenvalue (-((n : ℂ) - t)⁻¹) := by
    intro n
    obtain ⟨v, hv, hv0⟩ : ∃ v, (y0 + (n : ℂ) • y1) v = 0 ∧ v ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact h n ((injective_iff_map_eq_zero _).2 fun v hv => hcon v hv)
    have h1 : z v + ((n : ℂ) - t) • y1 v = 0 := by
      rw [hz, ← hv]
      simp only [LinearMap.add_apply, LinearMap.smul_apply, sub_smul]
      abel
    have h2 : v + ((n : ℂ) - t) • w v = 0 := by
      have := congrArg e.symm h1
      rw [map_add, map_smul, map_zero] at this
      have hev' : e.symm (z v) = v := by
        rw [LinearEquiv.symm_apply_eq]; rfl
      rw [hev'] at this
      rw [hw]
      exact this
    have hnt : (n : ℂ) - t ≠ 0 := sub_ne_zero.2 (hne n)
    have h3 : w v = (-((n : ℂ) - t)⁻¹) • v := by
      have h4 : ((n : ℂ) - t) • w v = -v := by
        rw [eq_neg_iff_add_eq_zero, add_comm]; exact h2
      have h5 := congrArg (fun u => ((n : ℂ) - t)⁻¹ • u) h4
      simp only [smul_smul, inv_mul_cancel₀ hnt, one_smul, smul_neg] at h5
      rw [h5, neg_smul]
    exact Module.End.hasEigenvalue_of_hasEigenvector
      ⟨Module.End.mem_eigenspace_iff.2 h3, hv0⟩
  have hfinite := Module.End.finite_hasEigenvalue w
  have hinj' : Function.Injective fun n : ℕ => -((n : ℂ) - t)⁻¹ := by
    intro a b hab
    simp only [neg_inj, inv_inj, sub_left_inj, Nat.cast_inj] at hab
    exact hab
  exact Set.infinite_of_injective_forall_mem hinj' hev hfinite

/-- **Step (b).**  If `1` is not in the `F`-span of the `ρ g - 1`, it is not in their
`ℂ`-span either. -/
theorem one_not_mem_aug_complex [FiniteDimensional ℂ S] (F : Subfield ℂ)
    [FiniteDimensional F (aug ρ F)] (h1 : (1 : Module.End ℂ S) ∉ aug ρ F) :
    (1 : Module.End ℂ S) ∉ aug ρ ℂ := by
  classical
  have key : ∀ (s : Finset G) (c : G → ℂ) (k0 : Module.End ℂ S), k0 ∈ aug ρ F →
      ¬ Function.Injective (k0 + ∑ g ∈ s, c g • (ρ g - 1)) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro c k0 hk0 hinj
      rw [Finset.sum_empty, add_zero] at hinj
      exact h1 (one_mem_of_injective ρ F hk0 hinj)
    | insert g s hg ih =>
      intro c k0 hk0
      rw [Finset.sum_insert hg, ← add_assoc, add_right_comm]
      refine not_injective_add_smul (fun n => ?_) (c g)
      rw [add_right_comm]
      refine ih c _ (add_mem hk0 ?_)
      rw [Nat.cast_smul_eq_nsmul]
      exact nsmul_mem (sub_one_mem_aug ρ g) n
  intro h
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 h
  have h2 := key c.support c 0 (zero_mem _)
  rw [zero_add] at h2
  apply h2
  have h3 : ∑ g ∈ c.support, c g • (ρ g - 1) = 1 := hc
  rw [h3]
  exact fun a b hab => hab

/-- **Step (c).**  If `1` is not in the complex span `I` of the `ρ g - 1`, some non-zero vector
`v` is not of the form `k v` with `k ∈ I`.  Otherwise one builds `a ∈ 1 + I` with larger and
larger kernel, ending with `0 ∈ 1 + I`. -/
theorem exists_not_fixed_by_aug [FiniteDimensional ℂ S]
    (h1 : (1 : Module.End ℂ S) ∉ aug ρ ℂ) :
    ∃ v : S, v ≠ 0 ∧ ∀ k ∈ aug ρ ℂ, k v ≠ v := by
  by_contra hcon
  push Not at hcon
  have key : ∀ n : ℕ, ∃ a : Module.End ℂ S, a - 1 ∈ aug ρ ℂ ∧
      n ≤ Module.finrank ℂ (LinearMap.ker a) := by
    intro n
    induction n with
    | zero => exact ⟨1, by rw [sub_self]; exact zero_mem _, Nat.zero_le _⟩
    | succ n ih =>
      obtain ⟨a, ha, hn⟩ := ih
      by_cases ha0 : a = 0
      · exfalso
        apply h1
        have := neg_mem ha
        rw [ha0, zero_sub, neg_neg] at this
        exact this
      · obtain ⟨w, hw⟩ : ∃ w, a w ≠ 0 := by
          by_contra h
          push Not at h
          exact ha0 (LinearMap.ext h)
        obtain ⟨k, hk, hkw⟩ := hcon (a w) hw
        have hka : k * a ∈ aug ρ ℂ := by
          have : k * a = k * (a - 1) + k := by rw [mul_sub, mul_one, sub_add_cancel]
          rw [this]
          exact add_mem (aug_mul ρ hk ha) hk
        refine ⟨a - k * a, ?_, ?_⟩
        · have : a - k * a - 1 = (a - 1) - k * a := by abel
          rw [this]
          exact sub_mem ha hka
        · have hlt : LinearMap.ker a < LinearMap.ker (a - k * a) := by
            refine lt_of_le_of_ne (fun x hx => ?_) (fun heq => ?_)
            · rw [LinearMap.mem_ker] at hx ⊢
              simp [hx]
            · have hwk : w ∈ LinearMap.ker (a - k * a) := by
                rw [LinearMap.mem_ker]
                simp [hkw]
              rw [← heq, LinearMap.mem_ker] at hwk
              exact hw hwk
          have := Submodule.finrank_lt_finrank_of_lt hlt
          omega
  obtain ⟨a, _, ha⟩ := key (Module.finrank ℂ S + 1)
  have := Submodule.finrank_le (LinearMap.ker a)
  omega

/-- A simple representation in which `1` is not a complex combination of the `ρ g - 1` is
trivial. -/
theorem trivial_of_one_not_mem [FiniteDimensional ℂ S]
    (hsimple : ∀ N : Submodule ℂ S, IsInvariant ρ N → N = ⊥ ∨ N = ⊤)
    (h1 : (1 : Module.End ℂ S) ∉ aug ρ ℂ) (g : G) : ρ g = 1 := by
  obtain ⟨v, hv0, hv⟩ := exists_not_fixed_by_aug ρ h1
  let N : Submodule ℂ S := (aug ρ ℂ).map (LinearMap.applyₗ v)
  have hNinv : IsInvariant ρ N := by
    rintro h _ ⟨k, hk, rfl⟩
    exact ⟨ρ h * k, rho_mul_mem_aug ρ h hk, rfl⟩
  have hvN : v ∉ N := by
    rintro ⟨k, hk, hkv⟩
    exact hv k hk hkv
  have hNbot : N = ⊥ := (hsimple N hNinv).resolve_right fun h => hvN (h ▸ mem_top)
  have hfix : ∀ h : G, ρ h v = v := by
    intro h
    have h2 : (ρ h - 1) v ∈ N := ⟨ρ h - 1, sub_one_mem_aug ρ h, rfl⟩
    rw [hNbot, mem_bot] at h2
    have h3 : ρ h v - v = 0 := h2
    exact sub_eq_zero.1 h3
  let Fix : Submodule ℂ S :=
    { carrier := {u | ∀ h, ρ h u = u}
      add_mem' := fun {x y} hx hy h => by rw [map_add, hx h, hy h]
      zero_mem' := fun h => map_zero _
      smul_mem' := fun a x hx h => by rw [map_smul, hx h] }
  have hFinv : IsInvariant ρ Fix := fun h u hu h' => by
    show ρ h' (ρ h u) = ρ h u
    rw [hu h, hu h']
  have hFtop : Fix = ⊤ := (hsimple Fix hFinv).resolve_left fun hb => hv0 (by
    have h2 : v ∈ Fix := hfix
    rw [hb, mem_bot] at h2
    exact h2)
  apply LinearMap.ext
  intro u
  have h2 : u ∈ Fix := hFtop ▸ mem_top
  exact h2 g

/-- **The algebraic core.**  In a finite-dimensional simple representation with the finiteness
property over `F` on which some `g` acts non-trivially, `1` is an `F`-linear combination of the
operators `ρ g - 1`. -/
theorem one_mem_aug_of_simple [FiniteDimensional ℂ S] (F : Subfield ℂ)
    (hfin : ∃ t : Finset G, ∀ g, ρ g ∈ span F (ρ '' (t : Set G)))
    (hsimple : ∀ N : Submodule ℂ S, IsInvariant ρ N → N = ⊥ ∨ N = ⊤)
    {g : G} (hg : ρ g ≠ 1) : (1 : Module.End ℂ S) ∈ aug ρ F := by
  have : FiniteDimensional F (aug ρ F) := aug_finite ρ F hfin
  by_contra h1
  exact hg (trivial_of_one_not_mem ρ hsimple (one_not_mem_aug_complex ρ F h1) g)

/-! ## Combinations with their weight -/

/-- The `F`-span of the pairs `(ρ g, 1)`: operators `Σ a_g ρ g`, `a_g ∈ F`, together with the
sum `Σ a_g` of the weights. -/
def augGraph (F : Subfield ℂ) : Submodule F (Module.End ℂ S × ℂ) :=
  span F (Set.range fun g : G => (ρ g, (1 : ℂ)))

variable (F : Subfield ℂ)

theorem zero_zero_mem_graph : ((0, 0) : Module.End ℂ S × ℂ) ∈ augGraph ρ F := zero_mem _

theorem augGraph_mul {x y : Module.End ℂ S × ℂ} (hx : x ∈ augGraph ρ F)
    (hy : y ∈ augGraph ρ F) : (x.1 * y.1, x.2 * y.2) ∈ augGraph ρ F := by
  induction hx using span_induction with
  | mem x hx =>
    obtain ⟨g, rfl⟩ := hx
    induction hy using span_induction with
    | mem y hy =>
      obtain ⟨h, rfl⟩ := hy
      refine subset_span ⟨g * h, ?_⟩
      simp [map_mul]
    | zero =>
      simp only [Prod.fst_zero, Prod.snd_zero, mul_zero]
      exact zero_zero_mem_graph ρ F
    | add y z _ _ hy hz =>
      have := add_mem hy hz
      simpa [mul_add] using this
    | smul a y _ hy =>
      have := smul_mem _ a hy
      simpa [Prod.smul_mk, mul_smul_comm] using this
  | zero =>
    simp only [Prod.fst_zero, Prod.snd_zero, zero_mul]
    exact zero_zero_mem_graph ρ F
  | add x z _ _ hx hz =>
    have := add_mem hx hz
    simpa [add_mul] using this
  | smul a x _ hx =>
    have := smul_mem _ a hx
    simpa [Prod.smul_mk, smul_mul_assoc] using this

theorem aug_le_graph {x : Module.End ℂ S} (hx : x ∈ aug ρ F) :
    (x, (0 : ℂ)) ∈ augGraph ρ F := by
  induction hx using span_induction with
  | mem x hx =>
    obtain ⟨g, rfl⟩ := hx
    have h1 : ((ρ g, (1 : ℂ)) : Module.End ℂ S × ℂ) ∈ augGraph ρ F := subset_span ⟨g, rfl⟩
    have h2 : ((ρ 1, (1 : ℂ)) : Module.End ℂ S × ℂ) ∈ augGraph ρ F := subset_span ⟨1, rfl⟩
    have := sub_mem h1 h2
    simpa using this
  | zero => exact zero_zero_mem_graph ρ F
  | add x z _ _ hx hz =>
    have := add_mem hx hz
    simpa using this
  | smul a x _ hx =>
    have := smul_mem _ a hx
    simpa [Prod.smul_mk] using this

theorem one_one_mem_graph : ((1, 1) : Module.End ℂ S × ℂ) ∈ augGraph ρ F := by
  have : ((ρ 1, (1 : ℂ)) : Module.End ℂ S × ℂ) ∈ augGraph ρ F := subset_span ⟨1, rfl⟩
  simpa using this

/-- If `1` is an `F`-combination of the `ρ g - 1`, some `F`-combination of the `ρ g` with weights
summing to `1` is the zero operator. -/
theorem zero_one_mem_graph (h : (1 : Module.End ℂ S) ∈ aug ρ F) :
    ((0, 1) : Module.End ℂ S × ℂ) ∈ augGraph ρ F := by
  have := sub_mem (one_one_mem_graph ρ F) (aug_le_graph ρ F h)
  simpa using this

theorem augGraph_preserves {x : Module.End ℂ S × ℂ} (hx : x ∈ augGraph ρ F)
    {M : Submodule ℂ S} (hM : IsInvariant ρ M) {v : S} (hv : v ∈ M) : x.1 v ∈ M := by
  induction hx using span_induction with
  | mem x hx => obtain ⟨g, rfl⟩ := hx; exact hM g v hv
  | zero => simp
  | add x z _ _ hx hz => simpa using add_mem hx hz
  | smul a x _ hx =>
    have : (a • x).1 v = (a : ℂ) • x.1 v := rfl
    rw [this]
    exact M.smul_mem _ hx

/-- An element of `augGraph` is a finite combination of the `ρ g` in the sense of
`BranchArith.combo`, with weights in `F` whose sum is the second component. -/
theorem augGraph_combo {x : Module.End ℂ S × ℂ} (hx : x ∈ augGraph ρ F) :
    ∃ (s : Finset G) (a : G → ℂ), (∀ g ∈ s, a g ∈ F) ∧ ∑ g ∈ s, a g = x.2 ∧
      ∀ Y : S, x.1 Y = combo ρ Y s a := by
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hx
  have hc' : ∑ g ∈ c.support, c g • ((ρ g, (1 : ℂ)) : Module.End ℂ S × ℂ) = x := hc
  refine ⟨c.support, fun g => (c g : ℂ), fun g _ => (c g).2, ?_, fun Y => ?_⟩
  · have := congrArg Prod.snd hc'
    rw [Prod.snd_sum] at this
    rw [← this]
    refine Finset.sum_congr rfl fun g _ => ?_
    show (c g : ℂ) = (c g : ℂ) • (1 : ℂ)
    rw [smul_eq_mul, mul_one]
  · have := congrArg Prod.fst hc'
    rw [Prod.fst_sum] at this
    rw [← this, combo, LinearMap.sum_apply]
    rfl

end Core

/-! ## The quotient by an invariant subspace -/

section Quotient

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {G : Type*} [Monoid G]
variable (ρ : G →* Module.End ℂ V) (M : Submodule ℂ V) (hM : IsInvariant ρ M)

/-- The representation induced on the quotient by an invariant subspace. -/
def quotRep : G →* Module.End ℂ (V ⧸ M) where
  toFun g := M.mapQ M (ρ g) (fun v hv => hM g v hv)
  map_one' := by
    apply LinearMap.ext
    intro x
    obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective M x
    simp
  map_mul' g h := by
    apply LinearMap.ext
    intro x
    obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective M x
    simp [map_mul]

theorem quotRep_mkQ (g : G) (v : V) : quotRep ρ M hM g (M.mkQ v) = M.mkQ (ρ g v) := rfl

/-- The quotient by a maximal invariant subspace is simple. -/
theorem quotRep_simple
    (hmax : ∀ U' : Submodule ℂ V, IsInvariant ρ U' → M ≤ U' → U' = M ∨ U' = ⊤)
    (N : Submodule ℂ (V ⧸ M)) (hN : IsInvariant (quotRep ρ M hM) N) : N = ⊥ ∨ N = ⊤ := by
  have hinv : IsInvariant ρ (N.comap M.mkQ) := fun g v hv => by
    have := hN g _ hv
    rw [quotRep_mkQ] at this
    exact this
  have hle : M ≤ N.comap M.mkQ := fun v hv => by
    rw [Submodule.mem_comap, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero M).2 hv]
    exact zero_mem _
  have hN' : N = (N.comap M.mkQ).map M.mkQ :=
    (Submodule.map_comap_eq_of_surjective (Submodule.mkQ_surjective M) N).symm
  rcases hmax _ hinv hle with h | h
  · left; rw [hN', h, Submodule.mkQ_map_self]
  · right; rw [hN', h, Submodule.map_top, Submodule.range_mkQ]

variable (F : Subfield ℂ)

/-- The finiteness property passes to the quotient. -/
theorem quotRep_fin (hfin : ∃ t : Finset G, ∀ g, ρ g ∈ span F (ρ '' (t : Set G))) :
    ∃ t : Finset G, ∀ g, quotRep ρ M hM g ∈ span F (quotRep ρ M hM '' (t : Set G)) := by
  obtain ⟨t, ht⟩ := hfin
  refine ⟨t, fun g => ?_⟩
  have key : ∀ T ∈ span F (ρ '' (t : Set G)),
      ∃ T' ∈ span F (quotRep ρ M hM '' (t : Set G)), ∀ v, T' (M.mkQ v) = M.mkQ (T v) := by
    intro T hT
    induction hT using span_induction with
    | mem T hT =>
      obtain ⟨h, hh, rfl⟩ := hT
      exact ⟨_, subset_span ⟨h, hh, rfl⟩, fun v => rfl⟩
    | zero => exact ⟨0, zero_mem _, fun v => by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨x', hx', hx''⟩ := hx
      obtain ⟨y', hy', hy''⟩ := hy
      exact ⟨x' + y', add_mem hx' hy', fun v => by
        rw [LinearMap.add_apply, LinearMap.add_apply, map_add, hx'', hy'']⟩
    | smul a x _ hx =>
      obtain ⟨x', hx', hx''⟩ := hx
      refine ⟨a • x', smul_mem _ _ hx', fun v => ?_⟩
      show (a : ℂ) • x' (M.mkQ v) = M.mkQ ((a : ℂ) • x v)
      rw [hx'', map_smul]
  obtain ⟨T', hT', h⟩ := key _ (ht g)
  have : T' = quotRep ρ M hM g := by
    apply LinearMap.ext
    intro x
    obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective M x
    rw [h, quotRep_mkQ]
  exact this ▸ hT'

/-- A weighted combination on the quotient lifts to one on `V` with the same weights. -/
theorem augGraph_lift {x : Module.End ℂ (V ⧸ M) × ℂ}
    (hx : x ∈ augGraph (quotRep ρ M hM) F) :
    ∃ T : Module.End ℂ V, (T, x.2) ∈ augGraph ρ F ∧ ∀ v, M.mkQ (T v) = x.1 (M.mkQ v) := by
  induction hx using span_induction with
  | mem x hx =>
    obtain ⟨g, rfl⟩ := hx
    exact ⟨ρ g, subset_span ⟨g, rfl⟩, fun v => rfl⟩
  | zero => exact ⟨0, zero_zero_mem_graph ρ F, fun v => by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨T, hT, hT'⟩ := hx
    obtain ⟨T₂, hT₂, hT₂'⟩ := hy
    refine ⟨T + T₂, ?_, fun v => by
      rw [LinearMap.add_apply, map_add, hT', hT₂', Prod.fst_add, LinearMap.add_apply]⟩
    have := add_mem hT hT₂
    simpa using this
  | smul a x _ hx =>
    obtain ⟨T, hT, hT'⟩ := hx
    refine ⟨a • T, ?_, fun v => ?_⟩
    · have := smul_mem _ a hT
      simpa [Prod.smul_mk] using this
    · show M.mkQ ((a : ℂ) • T v) = (a : ℂ) • x.1 (M.mkQ v)
      rw [map_smul, hT']

include hM in
/-- **One maximal subspace.**  If the quotient by a maximal invariant subspace `M` is not
trivial, some combination of the `ρ g` with weights in `F` summing to `1` maps `V` into `M`. -/
theorem exists_graph_into [FiniteDimensional ℂ V]
    (hfin : ∃ t : Finset G, ∀ g, ρ g ∈ span F (ρ '' (t : Set G)))
    (hmax : ∀ U' : Submodule ℂ V, IsInvariant ρ U' → M ≤ U' → U' = M ∨ U' = ⊤)
    {g : G} {v : V} (hgv : ρ g v - v ∉ M) :
    ∃ T : Module.End ℂ V, (T, (1 : ℂ)) ∈ augGraph ρ F ∧ ∀ v, T v ∈ M := by
  have hne : quotRep ρ M hM g ≠ 1 := by
    intro h
    apply hgv
    have h1 := congrArg (fun T : Module.End ℂ (V ⧸ M) => T (M.mkQ v)) h
    simp only [quotRep_mkQ, Module.End.one_apply] at h1
    rw [← Submodule.Quotient.mk_eq_zero M, Submodule.Quotient.mk_sub, sub_eq_zero]
    exact h1
  have h1 := one_mem_aug_of_simple (quotRep ρ M hM) F (quotRep_fin ρ M hM F hfin)
    (quotRep_simple ρ M hM hmax) hne
  obtain ⟨T, hT, hTv⟩ := augGraph_lift ρ M hM F (zero_one_mem_graph _ F h1)
  refine ⟨T, hT, fun v => ?_⟩
  have := hTv v
  rw [LinearMap.zero_apply, Submodule.mkQ_apply] at this
  exact (Submodule.Quotient.mk_eq_zero M).1 this

end Quotient

/-! ## The combination for the radical -/

section Radical

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {G : Type*} [Monoid G]
variable (ρ : G →* Module.End ℂ V) (F : Subfield ℂ)

/-- **The combination of branches.**  Under the finiteness hypothesis there is a single
combination `T = Σ a_g ρ g`, `a_g ∈ F`, `Σ a_g = 1`, mapping `V` into every maximal proper
invariant subspace whose quotient is not trivial. -/
theorem exists_combo_mod_radical [FiniteDimensional ℂ V]
    (hfin : ∃ t : Finset G, ∀ g, ρ g ∈ span F (ρ '' (t : Set G))) :
    ∃ T : Module.End ℂ V, (T, (1 : ℂ)) ∈ augGraph ρ F ∧
      ∀ M : Submodule ℂ V, IsInvariant ρ M →
        (∀ U' : Submodule ℂ V, IsInvariant ρ U' → M ≤ U' → U' = M ∨ U' = ⊤) →
        (∃ g v, ρ g v - v ∉ M) → ∀ v, T v ∈ M := by
  let 𝒮 : Set (Submodule ℂ V) :=
    {N | ∃ T : Module.End ℂ V, (T, (1 : ℂ)) ∈ augGraph ρ F ∧ N = LinearMap.range T}
  have hne : 𝒮.Nonempty := ⟨_, 1, one_one_mem_graph ρ F, rfl⟩
  obtain ⟨N, ⟨T0, hT0, rfl⟩, hmin⟩ :=
    (wellFounded_lt : WellFounded ((· < ·) : Submodule ℂ V → Submodule ℂ V → Prop)).has_min
      𝒮 hne
  refine ⟨T0, hT0, fun M hM hmax ⟨g, v, hgv⟩ w => ?_⟩
  obtain ⟨TM, hTM, hTMv⟩ := exists_graph_into ρ M hM F hfin hmax hgv
  have hprod : (T0 * TM, (1 : ℂ)) ∈ augGraph ρ F := by
    have := augGraph_mul ρ F hT0 hTM
    simpa using this
  have hle : LinearMap.range (T0 * TM) ≤ LinearMap.range T0 := by
    rintro _ ⟨x, rfl⟩
    exact ⟨TM x, rfl⟩
  have heq : LinearMap.range (T0 * TM) = LinearMap.range T0 := by
    by_contra hne'
    exact hmin _ ⟨_, hprod, rfl⟩ (lt_of_le_of_ne hle hne')
  have hw : T0 w ∈ LinearMap.range (T0 * TM) := heq ▸ ⟨w, rfl⟩
  obtain ⟨x, hx⟩ := hw
  rw [← hx]
  exact augGraph_preserves ρ F hT0 hM (hTMv x)

/-- **Claim 11.4 from period coefficient data on the radical and the rational structure.**

Let `V` be finite-dimensional, let every `ρ g` be an `F`-combination of finitely many of them,
`F ⊆ 𝒫` a subfield of `ℂ`, and let `U` be the radical (the intersection of the maximal proper
invariant subspaces: clauses `hUle`, `hUrad`).  If `(ρ, Y, U)` carries period coefficient data,
every simple quotient of `V` is trivial.  Compared with
`BranchArith.trivialCosocle_of_periodCoeff`, the combination of branches is constructed, not
assumed. -/
theorem trivialCosocle_of_rational [FiniteDimensional ℂ V]
    (hF : ∀ x ∈ F, x ∈ KZ.periodRing)
    (hfin : ∃ t : Finset G, ∀ g, ρ g ∈ span F (ρ '' (t : Set G)))
    {Y : V} {U : Submodule ℂ V} {c : V →ₗ[ℂ] (ℕ → ℂ)} (hc : PeriodCoeff ρ Y U c)
    (hUle : ∀ M : Submodule ℂ V, IsInvariant ρ M → M ≠ ⊤ →
      (∀ U' : Submodule ℂ V, IsInvariant ρ U' → M ≤ U' → U' = M ∨ U' = ⊤) → U ≤ M)
    (hUrad : ∀ v : V, (∀ M : Submodule ℂ V, IsInvariant ρ M → M ≠ ⊤ →
      (∀ U' : Submodule ℂ V, IsInvariant ρ U' → M ≤ U' → U' = M ∨ U' = ⊤) → v ∈ M) → v ∈ U) :
    TrivialCosocle ρ Y := by
  obtain ⟨T, hT, hTM⟩ := exists_combo_mod_radical ρ F hfin
  obtain ⟨s, a, ha, hsum, hcombo⟩ := augGraph_combo ρ F hT
  refine trivialCosocle_of_periodCoeff hc (s := s) (a := a) (fun g hg => hF _ (ha g hg)) hsum
    (fun h => ?_) hUle
  apply hUrad
  intro M hM _ hmax
  rw [← hcombo]
  by_cases htriv : ∃ g v, ρ g v - v ∉ M
  · exact sub_mem (hM h _ (hTM M hM hmax htriv Y)) (hTM M hM hmax htriv Y)
  · push Not at htriv
    exact htriv h _

end Radical

/-! ## Checks -/

section Checks

/-- **Non-vacuity of `hfin`.**  The monodromy of `-log(1-t)/t` is spanned over any subfield by
the two operators `ρ 1` and `ρ γ`: `ρ γⁿ = (1 - n)·ρ 1 + n·ρ γ`. -/
theorem logRep_fin (F : Subfield ℂ) : ∃ t : Finset (Multiplicative ℤ),
    ∀ g, logRep g ∈ span F (logRep '' (t : Set (Multiplicative ℤ))) := by
  refine ⟨{Multiplicative.ofAdd 0, Multiplicative.ofAdd 1}, fun g => ?_⟩
  have h0 : logRep (Multiplicative.ofAdd 0) ∈
      span F (logRep '' (({Multiplicative.ofAdd 0, Multiplicative.ofAdd 1} :
        Finset (Multiplicative ℤ)) : Set (Multiplicative ℤ))) :=
    subset_span ⟨_, by simp, rfl⟩
  have h1 : logRep (Multiplicative.ofAdd 1) ∈
      span F (logRep '' (({Multiplicative.ofAdd 0, Multiplicative.ofAdd 1} :
        Finset (Multiplicative ℤ)) : Set (Multiplicative ℤ))) :=
    subset_span ⟨_, by simp, rfl⟩
  have key : logRep g = ((1 - Multiplicative.toAdd g : ℤ) : F) • logRep (Multiplicative.ofAdd 0) +
      ((Multiplicative.toAdd g : ℤ) : F) • logRep (Multiplicative.ofAdd 1) := by
    apply LinearMap.ext
    intro p
    show logRep g p = (((1 - Multiplicative.toAdd g : ℤ) : F) : ℂ) • logRep (Multiplicative.ofAdd 0) p +
      (((Multiplicative.toAdd g : ℤ) : F) : ℂ) • logRep (Multiplicative.ofAdd 1) p
    rw [logRep_apply, logRep_apply, logRep_apply]
    ext
    · simp
      ring
    · simp
      ring
  rw [key]
  exact add_mem (smul_mem _ _ h0) (smul_mem _ _ h1)

/-- The line `⟨1/t⟩` is a maximal proper invariant subspace for `logRep`. -/
theorem logU_maximal (U' : Submodule ℂ (ℂ × ℂ)) (hU' : IsInvariant logRep U')
    (hle : logU ≤ U') : U' = logU ∨ U' = ⊤ := by
  by_cases h : U' = ⊤
  · exact Or.inr h
  · exact Or.inl (le_antisymm (logRep_le_logU hU' h) hle)

/-- **Cross-check.**  For the monodromy of `-log(1-t)/t` the line `⟨1/t⟩` is the radical, the
finiteness hypothesis holds over `ℚ̄`, and `trivialCosocle_of_rational` returns the conclusion of
`BranchArith.logModel_claim` without being given a combination of branches. -/
theorem logModel_rational : TrivialCosocle logRep ((1, 0) : ℂ × ℂ) := by
  refine trivialCosocle_of_rational logRep KZ.Qbar.toSubfield
    (fun x hx => qbar_mem_periodRing hx) (logRep_fin _) logModel_periodCoeff
    (fun M hM hMt hmax => ?_) (fun v hv => ?_)
  · rcases hmax logU logU_invariant (logRep_le_logU hM hMt) with h | h
    · exact h.le
    · exact absurd h logU_ne_top
  · exact hv logU logU_invariant logU_ne_top logU_maximal

/-- **Guard: `simple` is needed in `one_mem_aug_of_simple`.**  For `logRep` the finiteness
hypothesis holds and the action is not trivial, but `1` is not a combination of the `ρ g - 1`
(each of them kills the first coordinate); `logRep` is not simple. -/
theorem guard_simple (F : Subfield ℂ) :
    (∃ t : Finset (Multiplicative ℤ),
      ∀ g, logRep g ∈ span F (logRep '' (t : Set (Multiplicative ℤ)))) ∧
    logRep (Multiplicative.ofAdd 1) ≠ 1 ∧ (1 : Module.End ℂ (ℂ × ℂ)) ∉ aug logRep F := by
  refine ⟨logRep_fin F, fun h => ?_, fun h => ?_⟩
  · have h1 := congrArg (fun T : Module.End ℂ (ℂ × ℂ) => (T (1, 0)).2) h
    simp only [logRep_apply, Module.End.one_apply] at h1
    have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
    apply hpi
    simp at h1
  · have key : ∀ x ∈ aug logRep F, ∀ p : ℂ × ℂ, (x p).1 = 0 := by
      intro x hx
      induction hx using span_induction with
      | mem x hx =>
        obtain ⟨g, rfl⟩ := hx
        intro p
        simp [logRep_apply]
      | zero => intro p; simp
      | add x y _ _ hx hy =>
        intro p
        rw [LinearMap.add_apply, Prod.fst_add, hx p, hy p, add_zero]
      | smul a x _ hx =>
        intro p
        show ((a : ℂ) • x p).1 = 0
        rw [Prod.smul_fst, hx p, smul_zero]
    have := key 1 h (1, 0)
    simp at this

/-- The coordinate axis `{p | p.2 = 0}`. -/
def axis1 : Submodule ℂ (ℂ × ℂ) := LinearMap.ker (LinearMap.snd ℂ ℂ ℂ)

/-- The coordinate axis `{p | p.1 = 0}`. -/
def axis2 : Submodule ℂ (ℂ × ℂ) := LinearMap.ker (LinearMap.fst ℂ ℂ ℂ)

theorem axis1_invariant : IsInvariant powRep axis1 := fun g u hu => by
  have h : u.2 = 0 := hu
  show (powRep g u).2 = 0
  rw [powRep_apply]
  simp [h]

theorem axis2_invariant : IsInvariant powRep axis2 := fun g u hu => by
  have h : u.1 = 0 := hu
  show (powRep g u).1 = 0
  rw [powRep_apply]
  simp [h]

theorem axis1_coatom : IsCoatom axis1 :=
  LinearMap.isCoatom_ker_of_surjective LinearMap.snd_surjective

theorem axis2_coatom : IsCoatom axis2 :=
  LinearMap.isCoatom_ker_of_surjective LinearMap.fst_surjective

theorem maximal_of_coatom {M : Submodule ℂ (ℂ × ℂ)} (hM : IsCoatom M)
    (U' : Submodule ℂ (ℂ × ℂ)) (hle : M ≤ U') : U' = M ∨ U' = ⊤ := by
  rcases eq_or_lt_of_le hle with h | h
  · exact Or.inl h.symm
  · exact Or.inr (hM.2 U' h)

/-- **Guard: the finiteness hypothesis `hfin` cannot be dropped.**  For the character with
eigenvalue `1 + π` the radical is `0`, period coefficient data exist for `(ρ, Y, 0)`, both
radical clauses of `trivialCosocle_of_rational` hold, and the conclusion fails. -/
theorem guard_fin : ∃ c : (ℂ × ℂ) →ₗ[ℂ] (ℕ → ℂ),
    PeriodCoeff powRep ((1, 1) : ℂ × ℂ) ⊥ c ∧
    (∀ M : Submodule ℂ (ℂ × ℂ), IsInvariant powRep M → M ≠ ⊤ →
      (∀ U' : Submodule ℂ (ℂ × ℂ), IsInvariant powRep U' → M ≤ U' → U' = M ∨ U' = ⊤) →
      (⊥ : Submodule ℂ (ℂ × ℂ)) ≤ M) ∧
    (∀ v : ℂ × ℂ, (∀ M : Submodule ℂ (ℂ × ℂ), IsInvariant powRep M → M ≠ ⊤ →
      (∀ U' : Submodule ℂ (ℂ × ℂ), IsInvariant powRep U' → M ≤ U' → U' = M ∨ U' = ⊤) →
      v ∈ M) → v ∈ (⊥ : Submodule ℂ (ℂ × ℂ))) ∧
    ¬ TrivialCosocle powRep ((1, 1) : ℂ × ℂ) := by
  refine ⟨_, powRep_periodCoeff, fun M _ _ _ => bot_le, fun v hv => ?_, fun H => ?_⟩
  · have h1 : v.2 = 0 := hv axis1 axis1_invariant axis1_coatom.1
      (fun U' _ hle => maximal_of_coatom axis1_coatom U' hle)
    have h2 : v.1 = 0 := hv axis2 axis2_invariant axis2_coatom.1
      (fun U' _ hle => maximal_of_coatom axis2_coatom U' hle)
    rw [Submodule.mem_bot]
    exact Prod.ext h2 h1
  · have h1 := H axis1 axis1_invariant axis1_coatom.1
      (fun U' _ hle => maximal_of_coatom axis1_coatom U' hle)
      (sub_mem_branchDiff powRep ((1, 1) : ℂ × ℂ) (Multiplicative.ofAdd 1))
    have h2 : (powRep (Multiplicative.ofAdd 1) ((1, 1) : ℂ × ℂ) - (1, 1)).2 = 0 := h1
    rw [powRep_apply] at h2
    have h3 : (1 + (Real.pi : ℂ)) ^ 1 * 1 - 1 = 0 := h2
    have h4 : (Real.pi : ℂ) = 0 := by linear_combination h3
    exact Real.pi_ne_zero (by exact_mod_cast h4)

/-- The contrapositive of the theorem on the guard: over a subfield of `𝒫`, no finite set of
powers of `1 + π` spans all of them.  (For `F = ℚ̄` this is the transcendence of `π`, here
obtained from `1/π ∉ 𝒫`.) -/
theorem powRep_not_fin (F : Subfield ℂ) (hF : ∀ x ∈ F, x ∈ KZ.periodRing) :
    ¬ ∃ t : Finset (Multiplicative ℕ),
      ∀ g, powRep g ∈ span F (powRep '' (t : Set (Multiplicative ℕ))) := by
  intro hfin
  obtain ⟨c, hc, hUle, hUrad, hnot⟩ := guard_fin
  exact hnot (trivialCosocle_of_rational powRep F hF hfin hc hUle hUrad)

end Checks

end VarRational

end SemialgMoments

end
end

#print axioms SemialgMoments.VarRational.one_mem_aug_of_simple
#print axioms SemialgMoments.VarRational.exists_combo_mod_radical
#print axioms SemialgMoments.VarRational.trivialCosocle_of_rational
#print axioms SemialgMoments.VarRational.logModel_rational
#print axioms SemialgMoments.VarRational.guard_simple
#print axioms SemialgMoments.VarRational.guard_fin
#print axioms SemialgMoments.VarRational.powRep_not_fin
