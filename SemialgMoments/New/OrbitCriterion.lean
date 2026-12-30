module

public import SemialgMoments.New.KZDegreeBase

/-!
# The master orbit criterion for `π · 𝒫`

Let `z` be a Kontsevich–Zagier period of the form `z = π · x` with `x` again a period, and let
`z` be *presented* on a geometric system `X` by a polynomial `p` in the entries of the
comparison matrix (`read X 1 p = z`).  Then for **every** pair `g, h` in the Mumford–Tate group
`X.mt id` and every field automorphism `σ` of `ℂ`, the deformation
`t ↦ read X (g · ν_σ(t) · h) p` of `z` along the two-sided translate of the `σ`-conjugate
`ν_σ` of the Hodge cocharacter is a polynomial in `t` **divisible by `t`**.

This is unconditional.  The reason is that `π` itself transforms by `t`: the Tate system `T`
is one-dimensional, so a two-sided translate of `ν_σ` acts on it by `c · t` with `c ≠ 0`,
while the cofactor `x`, being an effective period, deforms to a polynomial in `t`.

Main statements:
* `read_tate`, `nu_unit_val`: the behaviour of `π` on the Tate line.
* `orbit_criterion`: the criterion for an arbitrary class `geo` of systems.
* `orbit_criterion_hGeometric`: the same for `geo = HGeometric`, with all inputs discharged.
* `profileAt`, `profileAt_spec`, `profileAt_eval_zero`: the canonical `σ`-twisted Hodge
  profile of a period, and the criterion in the untranslated case `g = h = 1`.
-/

set_option linter.unusedSectionVars false

@[expose] public section
noncomputable section

namespace SemialgMoments

open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.KZ
open OAI.NumberTheory.Transcendence.KZ.Degree
open OAI.NumberTheory.Transcendence.MumfordTate
open OAI.NumberTheory.Transcendence.Groups

/-! ## The Tate line -/

/-- The polynomial presenting `π` on a one-dimensional Tate system. -/
def tatePoly (a : qbar) : Poly Unit := .C a * .X (false, (), ())

variable {T : HSys Unit} {a : qbar}

/-- On a one-dimensional system whose period is `π`, reading `tatePoly` at `u` gives
`u · π`. -/
theorem read_tate (hTP : (a : ℂ) * (T.P⁻¹).val () () = (Real.pi : ℂ)) (u : GL Unit ℂ) :
    Degree.read T u (tatePoly a) = u.val () () * (Real.pi : ℂ) := by
  have h : Degree.read T u (tatePoly a)
      = (u.val () ()) * ((a : ℂ) * (T.P⁻¹).val () ()) := by
    simp [Degree.read, tatePoly, Matrix.mul_apply]
    ring
  rw [h, hTP]

/-- On a one-dimensional Tate system the `σ`-conjugate cocharacter still acts by `t`. -/
theorem nu_unit_val (hTact : ∀ t : ℂˣ, (T.T (t, 1)).val () () = (t : ℂ))
    (σ : GalC) (t : ℂˣ) : (nu T σ t).val () () = (t : ℂ) := by
  show σ ((T.T (twist σ.symm t, 1)).val () ()) = (t : ℂ)
  rw [hTact]
  exact σ.apply_symm_apply (t : ℂ)

/-! ## The master criterion -/

section Criterion

variable {geo : HPred} [Closed geo] [Comparison geo] [Capture geo]

/-- Lift an element of `X.mt id` to the Mumford–Tate group of a sum. -/
theorem exists_lift_mt {m n : Type} [DecidableEq m] [Fintype m] [DecidableEq n] [Fintype n]
    (X : HSys m) (Y : HSys n) {g : GL m ℂ} (hg : g ∈ X.mt id) :
    ∃ b ∈ Y.mt id, glSum (g, b) ∈ (X.sum Y).mt id := by
  have : ∃ b : GL n ℂ, glSum (g, b) ∈ (X.sum Y).mt id := by
    simp_rw [RSys.mt, RSys.restrict_sum, ← RSys.mem_joint]
    exact (RSys.mem_group_iff_joint_left _ _).mp hg
  obtain ⟨b, hb⟩ := this
  obtain ⟨a', _, b', hb', e⟩ := sum_mt X Y hb
  have h2 := glSum_injective e
  simp only [Prod.mk.injEq] at h2
  obtain ⟨rfl, rfl⟩ := h2
  exact ⟨b', hb', hb⟩

/-- **Master orbit criterion (unconditional).**
If `z = π · x` with `x` a Kontsevich–Zagier period, and `z` is presented by the polynomial `p`
on the geometric system `X`, then for all `g, h` in the Mumford–Tate group of `X` and every
`σ : ℂ ≃+* ℂ`, the function `t ↦ read X (g · ν_σ(t) · h) p` is given by a polynomial
divisible by `t`. -/
theorem orbit_criterion
    {T : HSys Unit} (hT : geo T) {a : qbar}
    (hTP : (a : ℂ) * (T.P⁻¹).val () () = (Real.pi : ℂ))
    (hTact : ∀ t : ℂˣ, (T.T (t, 1)).val () () = (t : ℂ))
    {m : Type} [DecidableEq m] [Fintype m] {X : HSys m} (hX : geo X) (p : Poly m)
    {x : ℂ} (hx : x ∈ periodRing)
    (hz : Degree.read X 1 p = (Real.pi : ℂ) * x)
    {g h : GL m ℂ} (hg : g ∈ X.mt id) (hh : h ∈ X.mt id) (σ : GalC) :
    ∃ q : Polynomial ℂ,
      (∀ t : ℂˣ, q.eval (t : ℂ) = Degree.read X (g * nu X σ t * h) p) ∧
        Polynomial.X ∣ q := by
  classical
  obtain ⟨d, n, Y, hY, qY, hqY, eY⟩ := exists_cost (geo := geo) hx
  have hZ : geo (T.sum Y) := Closed.sum hT hY
  have hS : geo (X.sum (T.sum Y)) := Closed.sum hX hZ
  have hpi1 : Degree.read T 1 (tatePoly a) = (Real.pi : ℂ) := by
    rw [read_tate hTP]; simp
  have hsame : Degree.read (X.sum (T.sum Y)) 1 (left p)
      = Degree.read (X.sum (T.sum Y)) 1 (right (left (tatePoly a) * right qY)) := by
    rw [read_left_one, read_right_one, map_mul, read_left_one, read_right_one, hz, hpi1, eY]
  obtain ⟨c, hcZ, hcS⟩ := exists_lift_mt X (T.sum Y) hg
  obtain ⟨c', hc'Z, hc'S⟩ := exists_lift_mt X (T.sum Y) hh
  obtain ⟨c1, hc1, c2, hc2, rfl⟩ := sum_mt T Y hcZ
  obtain ⟨c1', hc1', c2', hc2', rfl⟩ := sum_mt T Y hc'Z
  obtain ⟨E, _, hE⟩ := hqY c2 hc2 c2' hc2' σ
  refine ⟨Polynomial.C ((c1.val () ()) * (c1'.val () ()) * (Real.pi : ℂ)) * Polynomial.X * E,
    fun t => ?_, ⟨Polynomial.C ((c1.val () ()) * (c1'.val () ()) * (Real.pi : ℂ)) * E, by ring⟩⟩
  have hmem : glSum (g, glSum (c1, c2)) * nu (X.sum (T.sum Y)) σ t
      * glSum (h, glSum (c1', c2')) ∈ (X.sum (T.sum Y)).mt id :=
    mul_mem (mul_mem hcS (nu_mem _ σ t)) hc'S
  have key := Comparison.eq hS hsame hmem
  rw [nu_sum, nu_sum] at key
  simp only [← map_mul, Prod.mk_mul_mk] at key
  rw [read_left, read_right, map_mul, read_left, read_right, read_tate hTP,
    show Degree.read Y (c2 * nu Y σ t * c2') qY = E.eval (t : ℂ) from (hE t).symm] at key
  have hval : (c1 * nu T σ t * c1').val () () = c1.val () () * (t : ℂ) * c1'.val () () := by
    simp [Matrix.mul_apply, nu_unit_val hTact]
  rw [key, hval]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  ring

end Criterion

/-! ## The case `geo = HGeometric` -/

/-- **Master orbit criterion** for the geometric systems of the OAI library, with all
hypotheses discharged. -/
theorem orbit_criterion_hGeometric
    {m : Type} [DecidableEq m] [Fintype m] {X : HSys m} (hX : HGeometric X) (p : Poly m)
    {x : ℂ} (hx : x ∈ periodRing)
    (hz : Degree.read X 1 p = (Real.pi : ℂ) * x)
    {g h : GL m ℂ} (hg : g ∈ X.mt id) (hh : h ∈ X.mt id) (σ : GalC) :
    ∃ q : Polynomial ℂ,
      (∀ t : ℂˣ, q.eval (t : ℂ) = Degree.read X (g * nu X σ t * h) p) ∧
        Polynomial.X ∣ q :=
  orbit_criterion hTate_dual_geometric hTate_dual_period hTate_dual_act hX p hx hz hg hh σ

/-! ## The canonical `σ`-twisted profile of a period -/

section Profile

variable {geo : HPred} [Closed geo] [Comparison geo] [Capture geo]

/-- `z` deforms, along the `σ`-conjugate `ν_σ` of the Hodge cocharacter, to the polynomial
`P`. -/
def ExhibitsAt (geo : HPred) (σ : GalC) (z : ℂ) (P : Polynomial ℂ) : Prop :=
  ∃ (m : FI) (X : HSys m) (_ : geo X) (p : Poly m),
    Degree.read X 1 p = z ∧ ∀ t : ℂˣ, Degree.read X (nu X σ t) p = P.eval (t : ℂ)

private theorem poly_ext' {P Q : Polynomial ℂ}
    (h : ∀ t : ℂˣ, P.eval (t : ℂ) = Q.eval (t : ℂ)) : P = Q :=
  Polynomial.eq_of_infinite_eval_eq _ _ ((Set.finite_singleton (0 : ℂ)).infinite_compl.mono
    (fun z hz => h (.mk0 z hz)))

theorem ExhibitsAt.unique {σ : GalC} {z : ℂ} {P Q : Polynomial ℂ}
    (h : ExhibitsAt geo σ z P) (h' : ExhibitsAt geo σ z Q) : P = Q := by
  obtain ⟨m, X, hX, p, e, h⟩ := h
  obtain ⟨n, Y, hY, q, e', h'⟩ := h'
  refine poly_ext' fun t => ?_
  have hre : Degree.read (X.sum Y) 1 (left p) = Degree.read (X.sum Y) 1 (right q) := by
    simp [e, e']
  have := Comparison.eq (Closed.sum hX hY) hre (nu_mem (X.sum Y) σ t)
  rw [nu_sum, read_left, read_right] at this
  rw [← h, ← h', this]

theorem exists_exhibitsAt (σ : GalC) {z : ℂ} (hz : z ∈ periodRing) :
    ∃ P, ExhibitsAt geo σ z P := by
  obtain ⟨d, m, X, hX, p, hp, e⟩ := exists_cost (geo := geo) hz
  obtain ⟨P, _, hP⟩ := hp _ (one_mem _) _ (one_mem _) σ
  exact ⟨P, m, X, hX, p, e, fun t => by simpa using (hP t).symm⟩

/-- The `σ`-twisted Hodge profile of a period. -/
def profileAt (geo : HPred) (σ : GalC) (z : ℂ) : Polynomial ℂ :=
  Classical.epsilon (ExhibitsAt geo σ z)

theorem exhibitsAt_profileAt (σ : GalC) {z : ℂ} (hz : z ∈ periodRing) :
    ExhibitsAt geo σ z (profileAt geo σ z) :=
  Classical.epsilon_spec (exists_exhibitsAt σ hz)

theorem ExhibitsAt.profileAt_eq {σ : GalC} {z : ℂ} {P : Polynomial ℂ}
    (h : ExhibitsAt geo σ z P) : profileAt geo σ z = P :=
  ExhibitsAt.unique (Classical.epsilon_spec ⟨P, h⟩) h

/-- The `σ`-twisted profile is multiplicative. -/
theorem ExhibitsAt.mul {σ : GalC} {z w : ℂ} {P Q : Polynomial ℂ}
    (h : ExhibitsAt geo σ z P) (h' : ExhibitsAt geo σ w Q) :
    ExhibitsAt geo σ (z * w) (P * Q) := by
  obtain ⟨m, X, hX, p, e, h⟩ := h
  obtain ⟨n, Y, hY, q, e', h'⟩ := h'
  refine ⟨.of (m ⊕ n), _, Closed.sum hX hY, left p * right q, by simp [e, e'], fun t => ?_⟩
  rw [map_mul, nu_sum, read_left, read_right, h, h', Polynomial.eval_mul]

/-- The `σ`-twisted profile is additive. -/
theorem ExhibitsAt.add {σ : GalC} {z w : ℂ} {P Q : Polynomial ℂ}
    (h : ExhibitsAt geo σ z P) (h' : ExhibitsAt geo σ w Q) :
    ExhibitsAt geo σ (z + w) (P + Q) := by
  obtain ⟨m, X, hX, p, e, h⟩ := h
  obtain ⟨n, Y, hY, q, e', h'⟩ := h'
  refine ⟨.of (m ⊕ n), _, Closed.sum hX hY, left p + right q, by simp [e, e'], fun t => ?_⟩
  rw [map_add, nu_sum, read_left, read_right, h, h', Polynomial.eval_add]

/-- The value at `t = 1` of the `σ`-twisted profile is the number itself. -/
theorem ExhibitsAt.eval_one {σ : GalC} {z : ℂ} {P : Polynomial ℂ}
    (h : ExhibitsAt geo σ z P) : P.eval 1 = z := by
  obtain ⟨m, X, hX, p, rfl, h⟩ := h
  have e := h 1
  rw [nu_one (Comparison.at_sys hX).2.2 σ] at e
  simpa using e.symm

/-- `π` has `σ`-twisted profile `t ↦ t·π`, for every `σ`. -/
theorem exhibitsAtPi {T : HSys Unit} (hT : geo T) {a : qbar}
    (hTP : (a : ℂ) * (T.P⁻¹).val () () = (Real.pi : ℂ))
    (hTact : ∀ t : ℂˣ, (T.T (t, 1)).val () () = (t : ℂ)) (σ : GalC) :
    ExhibitsAt geo σ (Real.pi : ℂ) (Polynomial.X * Polynomial.C (Real.pi : ℂ)) := by
  refine ⟨.of Unit, T, hT, tatePoly a, by rw [read_tate hTP]; simp, fun t => ?_⟩
  rw [read_tate hTP, nu_unit_val hTact]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]

/-- **Orbit criterion, canonical form.**  If `z = π · x` with `x` a period, then every
`σ`-twisted profile of `z` vanishes at `t = 0`. -/
theorem profileAt_eval_zero {T : HSys Unit} (hT : geo T) {a : qbar}
    (hTP : (a : ℂ) * (T.P⁻¹).val () () = (Real.pi : ℂ))
    (hTact : ∀ t : ℂˣ, (T.T (t, 1)).val () () = (t : ℂ))
    (σ : GalC) {z x : ℂ} (hx : x ∈ periodRing) (hz : z = (Real.pi : ℂ) * x) :
    (profileAt geo σ z).eval 0 = 0 := by
  have h : ExhibitsAt geo σ z
      ((Polynomial.X * Polynomial.C (Real.pi : ℂ)) * profileAt geo σ x) := by
    rw [hz]
    exact (exhibitsAtPi hT hTP hTact σ).mul (exhibitsAt_profileAt σ hx)
  rw [h.profileAt_eq]
  simp

end Profile

/-- **Orbit criterion, canonical form, for `HGeometric`.** -/
theorem profileAt_eval_zero_hGeometric (σ : GalC) {z x : ℂ} (hx : x ∈ periodRing)
    (hz : z = (Real.pi : ℂ) * x) : (profileAt HGeometric σ z).eval 0 = 0 :=
  profileAt_eval_zero hTate_dual_geometric hTate_dual_period hTate_dual_act σ hx hz

/-- Conversely, a period whose `σ`-twisted profile is constant and nonzero is not in `π·𝒫`
unless it vanishes. -/
theorem not_mem_pi_periodRing_of_profileAt (σ : GalC) {z : ℂ}
    (hc : (profileAt HGeometric σ z).eval 0 ≠ 0) :
    ∀ y ∈ periodRing, z ≠ (Real.pi : ℂ) * y :=
  fun _ hy e => hc (profileAt_eval_zero_hGeometric σ hy e)

/-! ## The weight-one (Hodge degrees `0,1`) criterion

For a system whose Hodge filtration has only the two steps `F⁰ = ⊤`, `F² = ⊥` (for instance
an effective system pure of weight `1`: abelian varieties, curves), the deformation of a
`ℚ̄`-linear combination `z` of periods along any translate of any conjugate cocharacter is a
polynomial of degree `≤ 1`.  If moreover `z ∈ π·𝒫`, the orbit criterion forces its constant
term to vanish, so the deformation is exactly `t ↦ t · z_g` — the "weight-`0` part" of `z`
vanishes in **every** conjugate direction.

This is the unconditional half of Theorem 3 of `notes/question2_masses.md`; concluding
`z = 0` from it additionally requires the Reynolds/Galois averaging of that proof, which is
not formalised here. -/

/-- A `ℚ̄`-linear combination of entries of the comparison matrix has degree `≤ 1` when the
Hodge filtration has only the steps `F⁰ = ⊤`, `F² = ⊥`. -/
theorem bound_one_linearCombination {m : Type} [DecidableEq m] [Fintype m] {X : HSys m}
    (lo : X.F id 0 = ⊤) (hi : X.F id 2 = ⊥) (s : Finset (m × m)) (a : m × m → qbar) :
    Bound X 1 (∑ ij ∈ s, MvPolynomial.C (a ij) * MvPolynomial.X (false, ij.1, ij.2)) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using Bound.C X 1 (0 : qbar)
  | insert ij s hij ih =>
      rw [Finset.sum_insert hij]
      exact Bound.add (Bound.mul (Bound.C X 0 (a ij)) (Bound.entry lo hi ij.1 ij.2)) ih

/-- **Weight-one criterion (unconditional).**  If `z = read X 1 p` lies in `π·𝒫` and `p` has
degree `≤ 1` on `X`, then along every two-sided translate of every conjugate of the Hodge
cocharacter the deformation of `z` is exactly linear in `t` with zero constant term. -/
theorem weight_one_criterion {m : Type} [DecidableEq m] [Fintype m] {X : HSys m}
    (hX : HGeometric X) {p : Poly m} (hp : Bound X 1 p)
    {x : ℂ} (hx : x ∈ periodRing) (hz : Degree.read X 1 p = (Real.pi : ℂ) * x)
    {g h : GL m ℂ} (hg : g ∈ X.mt id) (hh : h ∈ X.mt id) (σ : GalC) (t : ℂˣ) :
    Degree.read X (g * nu X σ t * h) p = (t : ℂ) * Degree.read X (g * nu X σ 1 * h) p := by
  obtain ⟨q, hq, hdvd⟩ := orbit_criterion_hGeometric hX p hx hz hg hh σ
  obtain ⟨q', hq'deg, hq'⟩ := hp g hg h hh σ
  have hqq : q = q' := poly_ext' fun u => by rw [hq u, hq' u]
  subst hqq
  obtain ⟨r, rfl⟩ := hdvd
  rcases eq_or_ne r 0 with rfl | hr
  · simp at hq
    rw [← hq t, ← hq 1]
    simp
  · have hdeg : (Polynomial.X * r).natDegree = 1 + r.natDegree := by
      rw [Polynomial.natDegree_mul Polynomial.X_ne_zero hr, Polynomial.natDegree_X]
    have hr0 : r.natDegree = 0 := by omega
    obtain ⟨c, rfl⟩ := Polynomial.natDegree_eq_zero.mp hr0
    rw [← hq t, ← hq 1]
    simp
    ring

end SemialgMoments

end
end

#print axioms SemialgMoments.orbit_criterion
#print axioms SemialgMoments.orbit_criterion_hGeometric
#print axioms SemialgMoments.profileAt_eval_zero
#print axioms SemialgMoments.profileAt_eval_zero_hGeometric
#print axioms SemialgMoments.not_mem_pi_periodRing_of_profileAt
#print axioms SemialgMoments.bound_one_linearCombination
#print axioms SemialgMoments.weight_one_criterion
