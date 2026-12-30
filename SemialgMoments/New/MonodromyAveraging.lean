module

public import Mathlib.RepresentationTheory.Basic
public import Mathlib.LinearAlgebra.Finsupp.LSum
public import Mathlib.LinearAlgebra.Span.Basic

/-!
# The averaging mechanism behind the invariant cycle argument

`notes/shape/orbit.tex` (Proposition 4, "A residue obstruction for integrals on level curves")
and `notes/quadrature/three_levels_dec18.md` (§1.1, "Averaging on the disc") both turn the
Hodge-theoretic input into a concrete statement about *germs* by the same purely algebraic
device:

> the rational orbit span of the cycle has zero coinvariants, so there is a finite rational
> combination `P = Σ c_γ γ` of monodromy continuations with `Σ c_γ = 1` and `P·v = 0`.

That device is what this file proves.  Nothing here is conditional, and nothing here is about
cohomology: it is a statement about a group acting linearly on a vector space.

## Main definitions

* `aug` — the augmentation `ε : k[G] → k`.
* `gact ρ v` — the action of the group algebra on a *fixed* vector, as a linear map `k[G] → V`.
* `KilledByAugOne ρ v` — there is `P ∈ k[G]` with `ε P = 1` and `P · v = 0`.
* `IsOrbitCoboundary ρ v` — `v` lies in the span of `{ρ g u - u}` with `u` in the orbit span of
  `v`; i.e. the orbit span `k[G]·v` has zero coinvariants.

## Main results

* `eq_zero_of_invariant_of_killed` — **the punchline**.  An *invariant* vector that is killed by
  an augmentation-one operator is zero.  In `orbit.tex` the invariant vector is the class of the
  rational germ `J`, and this is the step "a rational germ is invariant, so `J ∈ V_a`".
* `killedByAugOne_of_isOrbitCoboundary` — zero coinvariants on the orbit span produces the
  averaging operator.  This is the general form of the argument; the hypothesis is exactly what
  Deligne's semisimplicity-plus-invariant-cycle input supplies for the compact part.
* `killedByAugOne_perm` — **the endpoint clause, proved outright**.  For a transitive action of a
  finite group on a finite set, every vector of the augmentation kernel of the permutation module
  is killed by the Reynolds average.  This is the bullet

  > "The endpoint part is a submodule of the augmentation kernel of a transitive finite
  > permutation action"

  of `three_levels_dec18.md` §1.1, and the paragraph "Removing the endpoints" of `orbit.tex`.
* `KilledByAugOne.of_comp` — the operator may be built on any quotient through which the
  representation factors, so `killedByAugOne_perm`'s finiteness hypothesis on the *group* costs
  nothing: only the image in `Sym(D_s)` has to be finite, which is automatic.

What is **not** here is the geometric input: that the compact part of the relative homology of
the fibre has no trivial constituent.  That is Deligne's global invariant cycle theorem together
with semisimplicity for smooth projective families, and it is taken as a hypothesis in
`SemialgMoments/New/InvariantCycle.lean`.
-/

@[expose] public section
noncomputable section

namespace SemialgMoments.Averaging

open Finsupp

variable {k G V : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]

/-! ## The group algebra acting on one vector -/

/-- The augmentation `ε : k[G] → k`, `Σ c_g g ↦ Σ c_g`. -/
def aug : (G →₀ k) →ₗ[k] k := Finsupp.lsum k fun _ => LinearMap.id

@[simp] theorem aug_single (g : G) (c : k) : aug (Finsupp.single g c) = c := by
  simp [aug]

/-- The action of a group-algebra element on the *fixed* vector `v`, as a linear map in the
group-algebra variable.  Writing it this way makes all the manipulations below linear. -/
def gact (ρ : Representation k G V) (v : V) : (G →₀ k) →ₗ[k] V :=
  Finsupp.lsum k fun g => LinearMap.toSpanSingleton k V (ρ g v)

@[simp] theorem gact_single (ρ : Representation k G V) (v : V) (g : G) (c : k) :
    gact ρ v (Finsupp.single g c) = c • ρ g v := by
  simp [gact, LinearMap.toSpanSingleton_apply]

/-- Left translation by `g` on the group algebra. -/
def trans (g : G) : (G →₀ k) →ₗ[k] (G →₀ k) := Finsupp.lmapDomain k k (fun x => g * x)

@[simp] theorem trans_single (g h : G) (c : k) :
    trans (k := k) g (Finsupp.single h c) = Finsupp.single (g * h) c := by
  simp [trans, Finsupp.lmapDomain_apply]

@[simp] theorem aug_trans (g : G) (P : G →₀ k) : aug (trans g P) = aug P := by
  induction P using Finsupp.induction_linear with
  | zero => simp
  | add p q hp hq => simp [hp, hq]
  | single a b => simp

theorem gact_trans (ρ : Representation k G V) (v : V) (g : G) (P : G →₀ k) :
    gact ρ v (trans g P) = ρ g (gact ρ v P) := by
  induction P using Finsupp.induction_linear with
  | zero => simp
  | add p q hp hq => simp [hp, hq]
  | single a b => simp [map_mul]

/-- On an invariant vector the group algebra acts through the augmentation. -/
theorem gact_of_invariant {ρ : Representation k G V} {v : V} (hv : ∀ g : G, ρ g v = v)
    (P : G →₀ k) : gact ρ v P = aug P • v := by
  induction P using Finsupp.induction_linear with
  | zero => simp
  | add p q hp hq => simp [hp, hq, add_smul]
  | single a b => simp [hv a]

/-! ## Averaging operators -/

/-- `v` is **killed by an averaging operator**: some element of the group algebra with
augmentation `1` annihilates `v`.  In `orbit.tex` this is the element `P = Σ c_γ γ` with
`Σ c_γ = 1` produced from the vanishing of the coinvariants. -/
def KilledByAugOne (ρ : Representation k G V) (v : V) : Prop :=
  ∃ P : G →₀ k, aug P = 1 ∧ gact ρ v P = 0

/-- **The punchline.**  A monodromy-*invariant* vector killed by an augmentation-one operator is
zero.  In `orbit.tex` the invariant vector is the class carrying a rational germ `J`: rational
germs are single valued, hence monodromy invariant, so once the averaging operator exists the
class vanishes and `J` is a combination of puncture periods. -/
theorem eq_zero_of_invariant_of_killed {ρ : Representation k G V} {v : V}
    (hv : ∀ g : G, ρ g v = v) (h : KilledByAugOne ρ v) : v = 0 := by
  obtain ⟨P, hP, h0⟩ := h
  rw [gact_of_invariant hv, hP, one_smul] at h0
  exact h0

/-- The orbit span `k[G]·v`. -/
def orbitSpan (ρ : Representation k G V) (v : V) : Submodule k V := LinearMap.range (gact ρ v)

theorem mem_orbitSpan_iff {ρ : Representation k G V} {v u : V} :
    u ∈ orbitSpan ρ v ↔ ∃ P : G →₀ k, gact ρ v P = u := Iff.rfl

/-- `v` is a coboundary **inside its own orbit span**: the coinvariants of `k[G]·v` vanish.

This is the form in which the hypothesis is used: `orbit.tex` and `three_levels_dec18.md` both
deduce it from the statement that the ambient module is *semisimple with no trivial constituent*
(which passes to submodules), not merely that the ambient module has no invariants. -/
def IsOrbitCoboundary (ρ : Representation k G V) (v : V) : Prop :=
  v ∈ Submodule.span k {w : V | ∃ (g : G) (P : G →₀ k), w = ρ g (gact ρ v P) - gact ρ v P}

/-- **Zero coinvariants on the orbit span produce the averaging operator.**

If `v = Σ c_i (ρ g_i u_i - u_i)` with each `u_i = P_i · v` in the orbit span, then
`B = Σ c_i (g_i P_i - P_i)` has augmentation `0` and `B · v = v`, so `1 - B` has augmentation `1`
and kills `v`. -/
theorem killedByAugOne_of_isOrbitCoboundary {ρ : Representation k G V} {v : V}
    (h : IsOrbitCoboundary ρ v) : KilledByAugOne ρ v := by
  classical
  obtain ⟨n, c, w, hw⟩ := Submodule.mem_span_set'.mp h
  -- choose the data witnessing membership of each `w i` in the generating set
  choose g P hgP using fun i : Fin n => (w i).2
  set B : (G →₀ k) := ∑ i : Fin n, c i • (trans (g i) (P i) - P i) with hB
  have haugB : aug B = 0 := by
    simp only [hB, map_sum, map_smul, map_sub, aug_trans, sub_self, smul_zero,
      Finset.sum_const_zero]
  have hgactB : gact ρ v B = v := by
    have : gact ρ v B = ∑ i : Fin n, c i • ((w i : V)) := by
      simp only [hB, map_sum, map_smul, map_sub, gact_trans]
      exact Finset.sum_congr rfl fun i _ => by rw [← hgP i]
    rw [this, hw]
  refine ⟨Finsupp.single (1 : G) 1 - B, ?_, ?_⟩
  · simp [haugB]
  · simp [hgactB]

/-- The averaging operator may be built on any group through which the representation factors.
This is what makes the finiteness hypothesis in `killedByAugOne_perm` costless: one applies it to
the image of the monodromy group in the (finite) symmetric group of the marked points. -/
theorem aug_mapDomain {H : Type*} [Group H] (ψ : H → G) (P : H →₀ k) :
    aug (P.mapDomain ψ) = aug P := by
  induction P using Finsupp.induction_linear with
  | zero => simp
  | add p q hp hq => simp [Finsupp.mapDomain_add, hp, hq]
  | single a b => simp

theorem gact_mapDomain {H : Type*} [Group H] (φ : G →* H) (ψ : H → G)
    (hψ : ∀ b, φ (ψ b) = b) (σ : Representation k H V) (v : V) (P : H →₀ k) :
    gact (σ.comp φ) v (P.mapDomain ψ) = gact σ v P := by
  induction P using Finsupp.induction_linear with
  | zero => simp
  | add p q hp hq => simp [Finsupp.mapDomain_add, hp, hq]
  | single a b => simp [hψ a]

theorem KilledByAugOne.of_comp {H : Type*} [Group H] (φ : G →* H) (hφ : Function.Surjective φ)
    {σ : Representation k H V} {v : V} (h : KilledByAugOne σ v) :
    KilledByAugOne (σ.comp φ) v := by
  classical
  obtain ⟨P, hP, h0⟩ := h
  choose ψ hψ using hφ
  exact ⟨P.mapDomain ψ, by rw [aug_mapDomain, hP], by rw [gact_mapDomain φ ψ hψ, h0]⟩

/-! ## The endpoint clause: transitive finite permutation modules

`orbit.tex`, "Removing the endpoints":

> The permutation group on `D_s` is finite and transitive by irreducibility of `B`.  The
> displayed representation has no invariant vector, and averaging shows the same for its
> subquotients.

What is proved here is the averaging statement itself, in the only form it is used: a vector of
the permutation module whose coordinates sum to zero is killed by the Reynolds average.  No
Hodge theory enters. -/

section Perm

variable (k)
variable {X : Type*} [MulAction G X]

/-- The permutation representation of `G` on functions `X → k`. -/
def permRep : Representation k G (X → k) where
  toFun g :=
    { toFun := fun v x => v (g⁻¹ • x)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_one' := by ext v x; simp
  map_mul' g h := by
    ext v x
    simp only [LinearMap.coe_mk, AddHom.coe_mk, Module.End.mul_apply, mul_inv_rev, mul_smul]

@[simp] theorem permRep_apply (g : G) (v : X → k) (x : X) :
    permRep k (G := G) (X := X) g v x = v (g⁻¹ • x) := rfl

variable {k}

/-- **The endpoint clause of the invariant cycle argument, proved.**

For a transitive action of a finite group on a finite nonempty set, every vector of the
permutation module whose coordinates sum to zero is killed by an augmentation-one operator,
namely the Reynolds average `|G|⁻¹ Σ_g g`. -/
theorem killedByAugOne_perm [CharZero k] [Fintype G] [Fintype X] [Nonempty X]
    (htrans : ∀ x y : X, ∃ g : G, g • x = y) {v : X → k} (hv : ∑ x, v x = 0) :
    KilledByAugOne (permRep k (G := G) (X := X)) v := by
  classical
  set n : ℕ := Fintype.card G with hn
  have hn0 : (n : k) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  set c : k := (n : k)⁻¹ with hc
  set P : G →₀ k := ∑ g : G, Finsupp.single g c with hP
  -- the averaged vector
  set w : X → k := gact (permRep k (G := G) (X := X)) v P with hw
  have hwval : ∀ x : X, w x = c * ∑ g : G, v (g⁻¹ • x) := by
    intro x
    have : w = ∑ g : G, c • permRep k (G := G) (X := X) g v := by
      simp [hw, hP, map_sum]
    rw [this]
    simp [Finset.sum_apply, Finset.mul_sum]
  -- the averaged vector is constant
  have hconst : ∀ x y : X, w x = w y := by
    intro x y
    obtain ⟨h, rfl⟩ := htrans x y
    rw [hwval, hwval]
    congr 1
    refine Fintype.sum_bijective (fun g => h * g) (Group.mulLeft_bijective h) _ _ ?_
    intro g
    simp [mul_inv_rev, mul_smul]
  -- the averaged vector has zero total sum
  have hsum : ∑ x, w x = 0 := by
    simp only [hwval, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    have : ∀ g : G, ∑ x : X, v (g⁻¹ • x) = ∑ x : X, v x := fun g =>
      Fintype.sum_bijective (fun x => g⁻¹ • x) (MulAction.bijective g⁻¹) _ _ fun _ => rfl
    simp only [this, hv, Finset.sum_const_zero, mul_zero]
  -- hence it is zero
  obtain ⟨x₀⟩ := ‹Nonempty X›
  have hzero : w = 0 := by
    have hcard : (Fintype.card X : k) * w x₀ = 0 := by
      rw [← hsum]
      rw [Finset.sum_congr rfl (fun x _ => hconst x x₀)]
      simp [Finset.sum_const, nsmul_eq_mul]
    have : w x₀ = 0 := by
      rcases mul_eq_zero.mp hcard with h | h
      · exact absurd h (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
      · exact h
    funext x
    rw [hconst x x₀, this]
    rfl
  refine ⟨P, ?_, hzero⟩
  simp only [hP, map_sum, aug_single, Finset.sum_const, nsmul_eq_mul, hc]
  exact mul_inv_cancel₀ hn0

end Perm

end SemialgMoments.Averaging

end
end

#print axioms SemialgMoments.Averaging.eq_zero_of_invariant_of_killed
#print axioms SemialgMoments.Averaging.killedByAugOne_of_isOrbitCoboundary
#print axioms SemialgMoments.Averaging.killedByAugOne_perm
#print axioms SemialgMoments.Averaging.KilledByAugOne.of_comp
