module

public import Mathlib.FieldTheory.IntermediateField.Algebraic
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.GroupTheory.Subgroup.Centralizer
public import Mathlib.Algebra.Polynomial.Lifts
public import Mathlib.FieldTheory.Minpoly.Field

/-!
# Finite orbits and algebraicity

Let a group `Γ` act on a field `F` by ring automorphisms, `H ≤ Γ` normal, and `y` algebraic over a
subfield fixed by `H`. Let `X ⊆ Γ` consist of elements that lie in `H` or fix `y`. Then the
monic polynomial whose roots are the `H`-orbit of `y` has coefficients fixed by `X`. So if the
elements fixed by `X` form a subfield `K₀`, then `y` is algebraic over `K₀` (`alg_of_orbit`).
-/

@[expose] public section
noncomputable section

open Polynomial

namespace SemialgMoments.Shifts

variable {Γ F : Type*} [Group Γ] [Field F] [MulSemiringAction Γ F]

/-- The orbit of an algebraic element under a group fixing the coefficients is finite. -/
theorem orbit_finite (L : Subfield F) (H : Subgroup Γ) (hHL : ∀ h ∈ H, ∀ x ∈ L, h • x = x)
    {y : F} (hy : IsAlgebraic L y) : {z | ∃ h ∈ H, h • y = z}.Finite := by
  classical
  obtain ⟨p, hp0, hpy⟩ := hy
  set q : F[X] := p.map (algebraMap L F)
  have hq0 : q ≠ 0 := Polynomial.map_ne_zero hp0
  refine (q.roots.toFinset.finite_toSet).subset ?_
  rintro _ ⟨h, hh, rfl⟩
  simp only [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hq0, IsRoot.def]
  have hev : q.eval y = 0 := by rw [eval_map_algebraMap]; exact hpy
  have : (q.map (MulSemiringAction.toRingHom Γ F h)).eval (h • y) = h • q.eval y := by
    rw [eval_map, ← MulSemiringAction.toRingHom_apply, eval₂_at_apply]; rfl
  have hqh : q.map (MulSemiringAction.toRingHom Γ F h) = q := by
    ext n
    simp only [coeff_map, q, MulSemiringAction.toRingHom_apply]
    exact hHL h hh _ (p.coeff n).2
  rw [hqh, hev, smul_zero] at this
  exact this

/-- **Finite orbits give algebraic elements.** -/
theorem alg_of_orbit (K₀ L : Subfield F) (H : Subgroup Γ) [H.Normal]
    (hHL : ∀ h ∈ H, ∀ x ∈ L, h • x = x) {y : F} (hy : IsAlgebraic L y) (Xs : Set Γ)
    (hX : ∀ ℓ ∈ Xs, ℓ ∈ H ∨ ℓ • y = y)
    (hfix : ∀ x : F, (∀ ℓ ∈ Xs, ℓ • x = x) → x ∈ K₀) : IsAlgebraic K₀ y := by
  classical
  set O : Set F := {z | ∃ h ∈ H, h • y = z}
  have hO : O.Finite := orbit_finite L H hHL hy
  set s : Finset F := hO.toFinset
  have hs : ∀ z, z ∈ s ↔ ∃ h ∈ H, h • y = z := fun z => by simp [s, O]
  set q : F[X] := ∏ z ∈ s, (X - C z)
  have hqm : q.Monic := monic_prod_of_monic _ _ fun z _ => monic_X_sub_C z
  have hys : y ∈ s := (hs y).2 ⟨1, H.one_mem, one_smul _ _⟩
  have hqy : q.eval y = 0 := by
    rw [eval_prod]
    exact Finset.prod_eq_zero hys (by simp)
  -- every `ℓ ∈ X` maps the orbit into itself
  have hmaps : ∀ ℓ ∈ Xs, ∀ z ∈ s, ℓ • z ∈ s := by
    intro ℓ hℓ z hz
    obtain ⟨h, hh, rfl⟩ := (hs z).1 hz
    rw [hs]
    rcases hX ℓ hℓ with h' | h'
    · exact ⟨ℓ * h, H.mul_mem h' hh, mul_smul _ _ _⟩
    · refine ⟨ℓ * h * ℓ⁻¹, ‹H.Normal›.conj_mem h hh ℓ, ?_⟩
      rw [mul_smul, mul_smul, inv_smul_eq_iff.2 h'.symm]
  -- hence fixes the coefficients
  have hcoef : ∀ ℓ ∈ Xs, ∀ n, ℓ • q.coeff n = q.coeff n := by
    intro ℓ hℓ n
    have hmap : q.map (MulSemiringAction.toRingHom Γ F ℓ) = q := by
      simp only [q, Polynomial.map_prod, Polynomial.map_sub, map_X, map_C,
        MulSemiringAction.toRingHom_apply]
      refine Finset.prod_nbij (fun z => ℓ • z) (fun z hz => hmaps ℓ hℓ z hz)
        (fun a _ b _ hab => smul_left_cancel ℓ hab) ?_ (fun _ _ => rfl)
      intro z hz
      -- surjectivity on the finite orbit
      have hinj : Set.InjOn (fun z => ℓ • z) (s : Set F) := fun a _ b _ hab => smul_left_cancel ℓ hab
      have hsurj := Finset.surj_on_of_inj_on_of_card_le (s := s) (t := s)
        (fun z hz => ℓ • z) (fun z hz => hmaps ℓ hℓ z hz)
        (fun a b ha hb hab => smul_left_cancel ℓ hab) le_rfl z hz
      obtain ⟨a, ha, rfl⟩ := hsurj
      exact ⟨a, ha, rfl⟩
    have := congrArg (fun r => r.coeff n) hmap
    simpa [coeff_map] using this
  -- `q` has coefficients in `K₀`
  have hlift : q ∈ Polynomial.lifts (algebraMap K₀ F) := by
    rw [lifts_iff_coeff_lifts]
    intro n
    exact ⟨⟨q.coeff n, hfix _ fun ℓ hℓ => hcoef ℓ hℓ n⟩, rfl⟩
  obtain ⟨p, hp, -, hpm⟩ := lifts_and_degree_eq_and_monic hlift hqm
  refine ⟨p, hpm.ne_zero, ?_⟩
  rw [aeval_def, eval₂_eq_eval_map, hp, hqy]

/-- Elements of the normal closure of a set fix a subfield fixed by the set and stable under
the group. -/
theorem normalClosure_fix (L : Subfield F) (hL : ∀ g : Γ, ∀ x ∈ L, g • x ∈ L) (X : Set Γ)
    (hX : ∀ ℓ ∈ X, ∀ x ∈ L, ℓ • x = x) : ∀ h ∈ Subgroup.normalClosure X, ∀ x ∈ L, h • x = x := by
  intro h hh
  induction hh using Subgroup.closure_induction with
  | mem g hg =>
    obtain ⟨ℓ, hℓ, hc⟩ := Group.mem_conjugatesOfSet_iff.1 hg
    obtain ⟨g', rfl⟩ := isConj_iff.1 hc
    intro x hx
    have h1 : g'⁻¹ • x ∈ L := hL _ x hx
    rw [mul_smul, mul_smul, hX ℓ hℓ _ h1, smul_inv_smul]
  | one => intro x _; exact one_smul _ _
  | mul a b _ _ ha hb =>
    intro x hx
    rw [mul_smul, hb x hx, ha x hx]
  | inv a _ ha =>
    intro x hx
    have := ha (a⁻¹ • x) (hL _ x hx)
    rw [smul_inv_smul] at this
    exact this.symm

end SemialgMoments.Shifts

end
