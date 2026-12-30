module

public import SemialgMoments.Independence.Folner
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
public import Mathlib.Algebra.Polynomial.Lifts
public import Mathlib.Algebra.Order.Positive.Field
public import Mathlib.Algebra.Group.Subgroup.Pointwise
public import Mathlib.Analysis.Complex.Basic

/-!
# Algebraic independence of dilations: the algebraic steps of the dilation independence theorem

The proof that `(G(at))_{a>0}` is algebraically independent over `ℂ(t)` has an analytic
input (continuation of `G` off a finite set with infinitely many branches) and four formal steps.
This file proves the formal steps.

* `exists_smul_eq_of_normal_sup` (orbit generation): if `Γ = N·K` with `N` normal and `K` fixing
  `y`, then `N` already produces the whole `Γ`-orbit of `y`.
* `finite_orbit_sup_of_normal`, `finite_orbit_finset_sup_of_normal` (orbit product bound, used
  for powers `G(at^m)`): finitely many normal subgroups with finite orbits generate a subgroup
  with finite orbit.
* `transcendental_of_infinite_conjugates`: an element with infinitely many conjugates under
  homomorphisms fixing a subring is transcendental over that subring.
* `algebraicIndependent_of_infinite_conjugates`: hence a finite family, each member of which has
  infinitely many conjugates fixing all the others, is algebraically independent.  This is the
  case of pairwise disjoint singular sets.
* `algebraicIndependent_rescale_of_separated`: **removal of overlaps.**  For a power series `G`,
  if all finite families of dilates `G(at)`, `a > 0`, with pairwise ratios outside a fixed finite
  set are algebraically independent over `ℂ[t]`, then the whole family `(G(at))_{a>0}` is.

What is *not* proved here is the analytic input for moment series, so the proposition
itself remains a statement (`PositiveDilationsStatement`).
-/

@[expose] public section
noncomputable section

open Polynomial

namespace SemialgMoments.Independence

/-! ### Orbits -/

section Orbits

variable {Γ X : Type*} [Group Γ] [MulAction Γ X]

/-- **Orbit generation.**  If `Γ = N ⊔ K` with `N` normal and every element of `K` fixes `y`,
then every point of the `Γ`-orbit of `y` is reached by an element of `N`. -/
theorem exists_smul_eq_of_normal_sup (N K : Subgroup Γ) [N.Normal] (hNK : N ⊔ K = ⊤) (y : X)
    (hK : ∀ k ∈ K, k • y = y) (γ : Γ) : ∃ n ∈ N, γ • y = n • y := by
  have hγ : γ ∈ ((N ⊔ K : Subgroup Γ) : Set Γ) := by rw [hNK]; trivial
  rw [Subgroup.normal_mul] at hγ
  obtain ⟨n, hn, k, hk, rfl⟩ := Set.mem_mul.mp hγ
  exact ⟨n, hn, by rw [mul_smul, hK k hk]⟩

/-- The orbit of `y` under a subgroup, as a set. -/
def subOrbit (H : Subgroup Γ) (y : X) : Set X := {x | ∃ h ∈ H, x = h • y}

/-- **Orbit product bound**, two subgroups: if `H` is normal and `H`, `K` have finite orbits at
`y`, so has `H ⊔ K`. -/
theorem finite_orbit_sup_of_normal (H K : Subgroup Γ) [H.Normal] (y : X)
    (hH : (subOrbit H y).Finite) (hK : (subOrbit K y).Finite) :
    (subOrbit (H ⊔ K) y).Finite := by
  have hsub : subOrbit (H ⊔ K) y ⊆ ⋃ z ∈ subOrbit K y, subOrbit H z := by
    rintro x ⟨g, hg, rfl⟩
    have hg' : g ∈ ((H ⊔ K : Subgroup Γ) : Set Γ) := hg
    rw [Subgroup.normal_mul] at hg'
    obtain ⟨h, hh, k, hk, rfl⟩ := Set.mem_mul.mp hg'
    exact Set.mem_biUnion ⟨k, hk, rfl⟩ ⟨h, hh, mul_smul h k y⟩
  refine (hK.biUnion fun z hz => ?_).subset hsub
  obtain ⟨k, hk, rfl⟩ := hz
  refine (hH.image (k • ·)).subset ?_
  rintro x ⟨h, hh, rfl⟩
  refine ⟨(k⁻¹ * h * k) • y, ⟨k⁻¹ * h * k, ?_, rfl⟩, ?_⟩
  · have := Subgroup.Normal.conj_mem ‹H.Normal› h hh k⁻¹
    simpa using this
  · simp [mul_smul]

/-- **Orbit product bound**: finitely many normal subgroups with finite orbits at `y` generate a
subgroup with finite orbit at `y`. -/
theorem finite_orbit_finset_sup_of_normal {ι : Type*} (s : Finset ι) (H : ι → Subgroup Γ)
    (hn : ∀ i ∈ s, (H i).Normal) (y : X) (hfin : ∀ i ∈ s, (subOrbit (H i) y).Finite) :
    (subOrbit (s.sup H) y).Finite := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine (Set.finite_singleton y).subset ?_
    rintro x ⟨h, hh, rfl⟩
    rw [Finset.sup_empty, Subgroup.mem_bot] at hh
    simp [hh]
  | insert a s ha ih =>
    rw [Finset.sup_insert]
    have := hn a (Finset.mem_insert_self a s)
    exact finite_orbit_sup_of_normal (H a) (s.sup H) y (hfin a (Finset.mem_insert_self a s))
      (ih (fun i hi => hn i (Finset.mem_insert_of_mem hi))
        fun i hi => hfin i (Finset.mem_insert_of_mem hi))

/-- Conjugating a subgroup by an element fixing `y` translates its orbit at `y`. -/
theorem subOrbit_conj (M : Subgroup Γ) (T : Γ) (y : X) (hT : T • y = y)
    (hfin : (subOrbit M y).Finite) :
    {x | ∃ g ∈ M, x = (T * g * T⁻¹) • y}.Finite := by
  refine (hfin.image (T • ·)).subset ?_
  rintro x ⟨g, hg, rfl⟩
  refine ⟨g • y, ⟨g, hg, rfl⟩, ?_⟩
  have hT' : T⁻¹ • y = y := by rw [inv_smul_eq_iff, hT]
  simp [mul_smul, hT']

end Orbits

/-! ### Transcendence from infinitely many conjugates -/

section Conjugates

/-- **Infinitely many conjugates.**  Let `σ i : A →+* B` be homomorphisms into a domain which
all agree with one injective `j` on the image of `S`.  If `y` has infinitely many images, then
`y` is transcendental over `S`.

In the application `A` is a ring of analytic germs closed under continuation, `σ i` are
continuations along loops, and `S` is generated by `ℂ(t)` and the functions the loops fix. -/
theorem transcendental_of_infinite_conjugates {S A B ι : Type*} [CommRing S] [CommRing A]
    [CommRing B] [IsDomain B] [Algebra S A] (y : A) (σ : ι → A →+* B) (j : S →+* B)
    (hj : Function.Injective j) (hfix : ∀ i s, σ i (algebraMap S A s) = j s)
    (hinf : (Set.range fun i => σ i y).Infinite) : Transcendental S y := by
  rintro ⟨p, hp, hpy⟩
  have hp' : p.map j ≠ 0 := (Polynomial.map_ne_zero_iff hj).mpr hp
  refine hinf ((Polynomial.finite_setOfPred_isRoot hp').subset ?_)
  rintro _ ⟨i, rfl⟩
  have hcomp : (σ i).comp (algebraMap S A) = j := RingHom.ext (hfix i)
  have : σ i (Polynomial.aeval y p) = (p.map j).eval (σ i y) := by
    rw [Polynomial.aeval_def, Polynomial.hom_eval₂, hcomp, Polynomial.eval_map]
  rw [hpy, map_zero] at this
  exact this.symm

/-- **The separated case.**  Let `x : ι → A` be a finite family and `j : A →ₐ[R] B` an injective
homomorphism into a domain.  Suppose that for each `i` there are homomorphisms `A →ₐ[R] B` which
agree with `j` on every other `x l` and take infinitely many values at `x i`.  Then `x` is
algebraically independent over `R`. -/
theorem algebraicIndependent_of_infinite_conjugates {R A B ι : Type*} [CommRing R] [CommRing A]
    [CommRing B] [IsDomain B] [Algebra R A] [Algebra R B] [Finite ι] (x : ι → A)
    (j : A →ₐ[R] B) (hj : Function.Injective j) (hR : Function.Injective (algebraMap R B))
    (κ : ι → Type*) (σ : ∀ i, κ i → A →ₐ[R] B)
    (hfix : ∀ i k l, l ≠ i → σ i k (x l) = j (x l))
    (hinf : ∀ i, (Set.range fun k => σ i k (x i)).Infinite) : AlgebraicIndependent R x := by
  classical
  have hRA : Function.Injective (algebraMap R A) := by
    intro a b hab
    apply hR
    rw [← j.commutes a, ← j.commutes b, hab]
  have key : ∀ s : Finset ι, AlgebraicIndepOn R x (s : Set ι) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.coe_empty]
      exact (algebraicIndependent_empty_type_iff (R := R) (A := A)).mpr hRA
    | insert i s hi ih =>
      rw [Finset.coe_insert]
      refine ih.insert ?_
      refine transcendental_of_infinite_conjugates (S := Algebra.adjoin R (x '' (s : Set ι)))
        (x i) (fun k => ((σ i k : A →ₐ[R] B) : A →+* B))
        ((j : A →+* B).comp (Algebra.adjoin R (x '' (s : Set ι))).subtype)
        (hj.comp Subtype.val_injective) ?_ (hinf i)
      rintro k ⟨a, ha⟩
      have hEq : Set.EqOn (σ i k) j (x '' (s : Set ι)) := by
        rintro _ ⟨l, hl, rfl⟩
        exact hfix i k l fun h => hi (h ▸ hl)
      exact AlgHom.adjoin_le_equalizer _ _ hEq ha
  have := Fintype.ofFinite ι
  have h := key Finset.univ
  rw [Finset.coe_univ] at h
  exact (algebraicIndependent_equiv (Equiv.Set.univ ι) (f := x)).mp h

end Conjugates

/-! ### Removal of overlaps for dilations of a power series -/

section Rescale

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]

/-- Algebraicity over a subalgebra, phrased with polynomials over the ambient ring. -/
lemma isAlgebraic_subalgebra_iff (S : Subalgebra R A) (a : A) :
    IsAlgebraic S a ↔ ∃ p : A[X], p ≠ 0 ∧ (∀ n, p.coeff n ∈ S) ∧ p.eval a = 0 := by
  constructor
  · rintro ⟨q, hq, hqa⟩
    refine ⟨q.map (algebraMap S A),
      (Polynomial.map_ne_zero_iff Subtype.val_injective).mpr hq, fun n => ?_, ?_⟩
    · rw [Polynomial.coeff_map]; exact (q.coeff n).2
    · rw [Polynomial.eval_map, ← Polynomial.aeval_def]; exact hqa
  · rintro ⟨p, hp, hc, hpa⟩
    have : p ∈ Polynomial.lifts (algebraMap S A) :=
      (Polynomial.lifts_iff_coeff_lifts p).mpr fun n => ⟨⟨_, hc n⟩, rfl⟩
    obtain ⟨q, rfl⟩ := (Polynomial.mem_lifts p).mp this
    refine ⟨q, fun h => hp (by rw [h, Polynomial.map_zero]), ?_⟩
    rw [Polynomial.aeval_def, ← Polynomial.eval_map]; exact hpa

/-- An injective ring endomorphism preserving the image of `R` transports algebraicity over
`R[T]` to algebraicity over `R[τ T]`. -/
theorem isAlgebraic_adjoin_map (τ : A →+* A) (hτ : Function.Injective τ)
    (hR : ∀ r : R, τ (algebraMap R A r) ∈ Set.range (algebraMap R A)) {T : Set A} {a : A}
    (h : IsAlgebraic (Algebra.adjoin R T) a) :
    IsAlgebraic (Algebra.adjoin R (τ '' T)) (τ a) := by
  rw [isAlgebraic_subalgebra_iff] at h ⊢
  obtain ⟨p, hp, hc, hpa⟩ := h
  refine ⟨p.map τ, (Polynomial.map_ne_zero_iff hτ).mpr hp, fun n => ?_, ?_⟩
  · rw [Polynomial.coeff_map]
    have key : ∀ z ∈ Algebra.adjoin R T, τ z ∈ Algebra.adjoin R (τ '' T) := by
      intro z hz
      induction hz using Algebra.adjoin_induction with
      | mem z hz => exact Algebra.subset_adjoin ⟨z, hz, rfl⟩
      | algebraMap r =>
        obtain ⟨r', hr'⟩ := hR r
        rw [← hr']; exact Subalgebra.algebraMap_mem _ _
      | add z w _ _ hz hw => rw [map_add]; exact Subalgebra.add_mem _ hz hw
      | mul z w _ _ hz hw => rw [map_mul]; exact Subalgebra.mul_mem _ hz hw
    exact key _ (hc n)
  · rw [Polynomial.eval_map, Polynomial.eval₂_at_apply, hpa, map_zero]

open PowerSeries in
/-- Dilation by a nonzero constant is injective on power series. -/
lemma rescale_injective {g : ℂ} (hg : g ≠ 0) : Function.Injective (PowerSeries.rescale g) := by
  intro f f' h
  have := congrArg (PowerSeries.rescale g⁻¹) h
  rwa [PowerSeries.rescale_rescale, PowerSeries.rescale_rescale, mul_inv_cancel₀ hg,
    PowerSeries.rescale_one] at this

open PowerSeries in
/-- Dilation maps polynomials to polynomials. -/
lemma rescale_algebraMap_mem (g : ℂ) (p : ℂ[X]) :
    PowerSeries.rescale g (algebraMap ℂ[X] ℂ⟦X⟧ p) ∈ Set.range (algebraMap ℂ[X] ℂ⟦X⟧) := by
  refine ⟨p.comp (Polynomial.C g * Polynomial.X), ?_⟩
  ext n
  rw [PowerSeries.algebraMap_apply', PowerSeries.algebraMap_apply', PowerSeries.coeff_rescale]
  simp only [Algebra.algebraMap_self, PowerSeries.map_id, id_eq,
    Polynomial.coeff_coe, Polynomial.comp_C_mul_X_coeff]
  ring

open PowerSeries in
/-- **Removal of overlaps (the dilation independence theorem, second half).**

Let `G` be a complex power series and `C` a finite set of positive reals.  Suppose every finite
family of dilates `G(at)` whose scales have pairwise ratios outside `C` is algebraically
independent over `ℂ[t]`.  Then the whole family `(G(at))_{a > 0}` is algebraically independent
over `ℂ[t]`.

For a function with finite singular set `S ⊆ ℂˣ`, take `C` to be the positive ratios `p/q` with
`p, q ∈ S`: scales with ratio outside `C` have disjoint singular sets `S/a`. -/
theorem algebraicIndependent_rescale_of_separated (G : ℂ⟦X⟧) (C : Finset {a : ℝ // 0 < a})
    (h : ∀ W : Finset {a : ℝ // 0 < a}, (∀ w ∈ W, ∀ w' ∈ W, w ≠ w' → w / w' ∉ C) →
      AlgebraicIndependent ℂ[X]
        (fun w : W => PowerSeries.rescale (((w : {a : ℝ // 0 < a}) : ℝ) : ℂ) G)) :
    AlgebraicIndependent ℂ[X]
      (fun a : {a : ℝ // 0 < a} => PowerSeries.rescale ((a : ℝ) : ℂ) G) := by
  classical
  set x : {a : ℝ // 0 < a} → ℂ⟦X⟧ := fun a => PowerSeries.rescale ((a : ℝ) : ℂ) G with hx
  have hfaith : FaithfulSMul ℂ[X] ℂ⟦X⟧ :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr fun p q hpq => by
      rw [PowerSeries.algebraMap_apply', PowerSeries.algebraMap_apply'] at hpq
      simpa using hpq
  have hshift : ∀ (g v : {a : ℝ // 0 < a}) (S : Set {a : ℝ // 0 < a}),
      x v ∈ (AlgebraicIndependent.matroid ℂ[X] ℂ⟦X⟧).closure (x '' S) →
      x (g * v) ∈ (AlgebraicIndependent.matroid ℂ[X] ℂ⟦X⟧).closure (x '' ((g * ·) '' S)) := by
    intro g v S hv
    rw [AlgebraicIndependent.matroid_closure_eq, SetLike.mem_coe, Subalgebra.mem_algebraicClosure] at hv ⊢
    have hg : (((g : ℝ) : ℂ)) ≠ 0 := by exact_mod_cast g.2.ne'
    have h1 := isAlgebraic_adjoin_map (R := ℂ[X]) (PowerSeries.rescale ((g : ℝ) : ℂ))
      (rescale_injective hg) (rescale_algebraMap_mem _) hv
    have hτ : ∀ u : {a : ℝ // 0 < a}, PowerSeries.rescale ((g : ℝ) : ℂ) (x u) = x (g * u) := by
      intro u
      simp only [hx, PowerSeries.rescale_rescale, Positive.val_mul, Complex.ofReal_mul]
      rw [mul_comm]
    have himg : (PowerSeries.rescale ((g : ℝ) : ℂ)) '' (x '' S) = x '' ((g * ·) '' S) := by
      rw [Set.image_image, Set.image_image]
      exact Set.image_congr fun u _ => hτ u
    rwa [hτ, himg] at h1
  obtain ⟨hinj, hind⟩ := Matroid.indep_range_of_shift (AlgebraicIndependent.matroid ℂ[X] ℂ⟦X⟧)
    rfl x hshift C (fun W hW => by
      have hW' := h W hW
      refine ⟨fun a ha b hb hab => ?_, ?_⟩
      · have := hW'.injective (a₁ := ⟨a, ha⟩) (a₂ := ⟨b, hb⟩) hab
        exact congrArg Subtype.val this
      · have := hW'.to_subtype_range
        rw [AlgebraicIndependent.matroid_indep_iff]
        have hr : Set.range (fun w : W => PowerSeries.rescale
            (((w : {a : ℝ // 0 < a}) : ℝ) : ℂ) G) = x '' (W : Set {a : ℝ // 0 < a}) := by
          ext z; simp [hx]
        rw [hr] at this
        exact this)
  exact (algebraicIndependent_subtype_range hinj).mp hind

end Rescale

end SemialgMoments.Independence
