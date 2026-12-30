module

public import OAI.NumberTheory.Transcendence.MumfordTate.Laurent.Complex
public import OAI.NumberTheory.Transcendence.MumfordTate.Laurent.Puiseux
public import SemialgMoments.OAIExt.OAI.NumberTheory.Transcendence.MumfordTate.Laurent.ConvergentExtensions
import all SemialgMoments.OAIExt.OAI.NumberTheory.Transcendence.MumfordTate.Laurent.ConvergentExtensions
public import Mathlib.FieldTheory.Separable
public import Mathlib.FieldTheory.Minpoly.Field
public import Mathlib.Algebra.Polynomial.Splits

/-!
# Convergent Puiseux expansions

The Newton–Puiseux theorem of `OAI` (`Puiseux.splits`) is purely formal: a polynomial over
`ℂ⸨X⸩` splits after a substitution `X ↦ X ^ e`.  This file adds **convergence**.

* `converges_of_isAlgebraic`: the field of convergent Laurent series is algebraically closed
  in `ℂ⸨X⸩`.
* `splits_convergent`: a polynomial with convergent coefficients splits, after `X ↦ X ^ e`,
  into linear factors with *convergent* roots.
* `exists_puiseux_factorization`: the analytic statement.  For a polynomial `p(z, w)` and a
  local parameter `t ↦ γ t` at a puncture, there are `e`, a radius `r > 0` and `deg_w p` Laurent
  series, all convergent on `0 < ‖t‖ < r`, whose sums are exactly the roots of
  `p(γ (t ^ e), ·)`.
* `exists_puiseux_at`, `exists_puiseux_at_infty`: the two punctures that occur, a finite point
  `z = c + t ^ e` and the point at infinity `z = t ^ (-e)`.
-/

@[expose] public section
noncomputable section

open LaurentSeries Polynomial Filter Topology
open OAI.NumberTheory.Transcendence.MumfordTate
open OAI.NumberTheory.Transcendence.MumfordTate.Laurent

namespace SemialgMoments.Monodromy

/-- The field of convergent Laurent series is algebraically closed in the field of all formal
Laurent series. -/
theorem converges_of_isAlgebraic {x : ℂ⸨X⸩} (hx : IsAlgebraic convergentField x) :
    x.Converges := by
  have hint : IsIntegral convergentField x := hx.isIntegral
  have hirr := minpoly.irreducible hint
  have hsep : (minpoly convergentField x).Separable := hirr.separable
  obtain ⟨a, ha⟩ := exists_convergent_root_of_simple_formal_root (minpoly convergentField x) x
    (minpoly.aeval _ _) (hsep.aeval_derivative_ne_zero (minpoly.aeval _ _))
  have hdeg : (minpoly convergentField x).degree = 1 :=
    degree_eq_one_of_irreducible_of_root hirr ha
  obtain ⟨b, rfl⟩ := minpoly.mem_range_of_degree_eq_one _ _ hdeg
  exact b.2

/-- The substitution `X ↦ X ^ e` on convergent Laurent series. -/
def expandConv (e : ℕ+) : convergentField →+* convergentField :=
  ((LaurentSeries.expand e).toRingHom.comp convergentField.subtype).codRestrict convergentField
    fun a => (atZero_expand a.2.atZero e).converges

@[simp] lemma coe_expandConv (e : ℕ+) (a : convergentField) :
    (expandConv e a : ℂ⸨X⸩) = LaurentSeries.expand e (a : ℂ⸨X⸩) := rfl

/-- **Convergent Newton–Puiseux.**  A polynomial over the convergent Laurent series splits over
the convergent Laurent series after a substitution `X ↦ X ^ e`. -/
theorem splits_convergent (P : Polynomial convergentField) :
    ∃ e : ℕ+, (P.map (expandConv e)).Splits := by
  obtain ⟨e, he⟩ := Puiseux.splits (P.map convergentField.subtype)
  refine ⟨e, Splits.of_splits_map convergentField.subtype ?_ ?_⟩
  · rw [Polynomial.map_map] at he ⊢
    exact he
  · intro a ha
    have hne : (P.map (expandConv e)).map convergentField.subtype ≠ 0 := ne_zero_of_mem_roots ha
    have hne' : P.map (expandConv e) ≠ 0 := fun h => hne (by rw [h, Polynomial.map_zero])
    have : a.Converges := converges_of_isAlgebraic
      ⟨P.map (expandConv e), hne', by
        have := (mem_roots hne).mp ha
        rwa [IsRoot.def, eval_map] at this⟩
    exact ⟨⟨a, this⟩, rfl⟩

/-- **Formal splitting implies convergent splitting.**  Let `P` be a polynomial over `ℂ⸨X⸩` with
convergent coefficients and `e` any exponent for which `P(X ^ e, Y)` splits over `ℂ⸨X⸩`.  Then it
has `deg P` roots, they all converge, and `P(X ^ e, Y)` is the product of the corresponding
linear factors. -/
theorem convergent_factorization_of_splits (P : Polynomial ℂ⸨X⸩)
    (hP : ∀ n, (P.coeff n).Converges) (e : ℕ+)
    (he : (P.map (LaurentSeries.expand e).toRingHom).Splits) :
    (P.map (LaurentSeries.expand e).toRingHom).roots.card = P.natDegree ∧
      (∀ s ∈ (P.map (LaurentSeries.expand e).toRingHom).roots, s.Converges) ∧
      P.map (LaurentSeries.expand e).toRingHom =
        C (LaurentSeries.expand e P.leadingCoeff) *
          ((P.map (LaurentSeries.expand e).toRingHom).roots.map fun s => X - C s).prod := by
  have hinj : Function.Injective (LaurentSeries.expand (R := ℂ) e).toRingHom := expand_injective e
  refine ⟨?_, fun s hs => ?_, ?_⟩
  · rw [← he.natDegree_eq_card_roots, natDegree_map_eq_of_injective hinj]
  · have hne := ne_zero_of_mem_roots hs
    have hc : ∀ n, ((P.map (LaurentSeries.expand e).toRingHom).coeff n).Converges := fun n => by
      rw [coeff_map]; exact (atZero_expand (hP n).atZero e).converges
    obtain ⟨Q, hQ⟩ : ∃ Q : Polynomial convergentField,
        Q.map convergentField.subtype = P.map (LaurentSeries.expand e).toRingHom :=
      (lifts_iff_coeff_lifts _).mpr fun n => ⟨⟨_, hc n⟩, rfl⟩
    refine converges_of_isAlgebraic ⟨Q, fun h => hne (by rw [← hQ, h, Polynomial.map_zero]), ?_⟩
    have := (mem_roots hne).mp hs
    rwa [← hQ, IsRoot.def, eval_map] at this
  · conv_lhs => rw [he.eq_prod_roots]
    rw [leadingCoeff_map_of_injective hinj]
    rfl

/-- Formal factorisation with convergent roots, for a polynomial over `ℂ⸨X⸩` whose coefficients
converge: after `X ↦ X ^ e` it has `deg P` roots in `ℂ⸨X⸩`, all convergent. -/
theorem exists_convergent_factorization (P : Polynomial ℂ⸨X⸩) (hP : ∀ n, (P.coeff n).Converges) :
    ∃ e : ℕ+, (P.map (LaurentSeries.expand e).toRingHom).roots.card = P.natDegree ∧
      (∀ s ∈ (P.map (LaurentSeries.expand e).toRingHom).roots, s.Converges) ∧
      P.map (LaurentSeries.expand e).toRingHom =
        C (LaurentSeries.expand e P.leadingCoeff) *
          ((P.map (LaurentSeries.expand e).toRingHom).roots.map fun s => X - C s).prod := by
  obtain ⟨e, he⟩ := Puiseux.splits P
  exact ⟨e, convergent_factorization_of_splits P hP e he⟩

/-- The formal Puiseux roots of `p` at the puncture with local parameter `ι`, with ramification
index `e`: the roots in `ℂ⸨X⸩` of `p(z(X ^ e), w)`. -/
def puiseuxRoots (p : ℂ[X][X]) (ι : ℂ[X] →+* ℂ⸨X⸩) (e : ℕ+) : Multiset ℂ⸨X⸩ :=
  ((p.map ι).map (LaurentSeries.expand e).toRingHom).roots

/-- Finitely many convergent series converge on a common punctured disc. -/
lemma exists_represents_multiset (S : Multiset ℂ⸨X⸩) (h : ∀ s ∈ S, s.Converges) :
    ∃ r > 0, ∀ s ∈ S, Represents s r s.sumAt := by
  induction S using Multiset.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | cons a S ih =>
    obtain ⟨r, hr, hS⟩ := ih fun s hs => h s (Multiset.mem_cons_of_mem hs)
    obtain ⟨r', hr', ha⟩ := (h a (Multiset.mem_cons_self a S)).atZero.exists_represents
    refine ⟨min r r', lt_min hr hr', fun s hs => ?_⟩
    rcases Multiset.mem_cons.mp hs with rfl | hs
    · exact ha.mono (min_le_right _ _)
    · exact (hS s hs).mono (min_le_left _ _)

lemma hasSumAt_multiset_prod (S : Multiset ℂ⸨X⸩) {t : ℂ} (ht : t ≠ 0) (f : ℂ⸨X⸩ → ℂ⸨X⸩)
    (g : ℂ⸨X⸩ → ℂ) (h : ∀ s ∈ S, HasSumAt (f s) t (g s)) :
    HasSumAt (S.map f).prod t (S.map g).prod := by
  induction S using Multiset.induction_on with
  | empty => simpa using HasSumAt.one
  | cons a S ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons]
    exact (h a (Multiset.mem_cons_self a S)).mul
      (ih fun s hs => h s (Multiset.mem_cons_of_mem hs)) ht

/-- **Convergent Puiseux factorisation at a puncture.**

`p(z, w)` is a polynomial in `w` with coefficients polynomial in `z`.  A local parameter at the
puncture is given by a ring embedding `ι : ℂ[z] → ℂ⸨X⸩` together with the function `γ` it
expands, `z = γ t`.  Then there are a ramification index `e`, a radius `r > 0` and
`deg_w p` formal Laurent series (with multiplicity), each convergent on `0 < ‖t‖ < r`, such that
for every such `t` the specialised polynomial `p(γ (t ^ e), ·)` factors as
`lead(γ (t ^ e)) · ∏ (w - s(t))`.

In particular the sums `s(t)` are precisely the roots of `p(γ (t ^ e), ·)`: these are the
convergent Puiseux expansions of the branches of the algebraic function at the puncture. -/
theorem puiseux_factorization_of_splits (p : ℂ[X][X]) (ι : ℂ[X] →+* ℂ⸨X⸩)
    (hι : Function.Injective ι) (γ : ℂ → ℂ) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hγ : ∀ q : ℂ[X], Represents (ι q) r₀ (fun t => q.eval (γ t))) (e : ℕ+)
    (he : ((p.map ι).map (LaurentSeries.expand e).toRingHom).Splits) :
    ∃ r : ℝ, 0 < r ∧ (puiseuxRoots p ι e).card = p.natDegree ∧
      (∀ s ∈ puiseuxRoots p ι e, Represents s r s.sumAt) ∧
      ∀ t : ℂ, t ≠ 0 → ‖t‖ < r →
        p.map (evalRingHom (γ (t ^ (e : ℕ)))) =
          C (p.leadingCoeff.eval (γ (t ^ (e : ℕ)))) *
            ((puiseuxRoots p ι e).map fun s => X - C (s.sumAt t)).prod := by
  obtain ⟨hcard, hconv, hfac⟩ := convergent_factorization_of_splits (p.map ι)
    (fun n => by rw [coeff_map]; exact ((hγ _).atZero hr₀).converges) e he
  change (puiseuxRoots p ι e).card = _ at hcard
  change ∀ s ∈ puiseuxRoots p ι e, _ at hconv
  change _ = _ * ((puiseuxRoots p ι e).map _).prod at hfac
  generalize puiseuxRoots p ι e = S at hcard hconv hfac ⊢
  obtain ⟨r₁, hr₁, hS⟩ := exists_represents_multiset S hconv
  have hr : 0 < min r₁ (min 1 r₀) := lt_min hr₁ (lt_min one_pos hr₀)
  refine ⟨min r₁ (min 1 r₀), hr, by rw [hcard, natDegree_map_eq_of_injective hι],
    fun s hs => (hS s hs).mono (min_le_left _ _), fun t ht htr => ?_⟩
  have hte : t ^ (e : ℕ) ≠ 0 := pow_ne_zero _ ht
  have htr₀ : ‖t ^ (e : ℕ)‖ < r₀ := by
    rw [norm_pow]
    have h1 : ‖t‖ < 1 := htr.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have h2 : ‖t‖ < r₀ := htr.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    calc ‖t‖ ^ (e : ℕ) ≤ ‖t‖ ^ 1 :=
          pow_le_pow_of_le_one (norm_nonneg _) h1.le e.pos
      _ = ‖t‖ := pow_one _
      _ < r₀ := h2
  rw [leadingCoeff_map_of_injective hι] at hfac
  refine Polynomial.funext fun w => ?_
  -- evaluate the formal identity at the constant series `w`, then sum at `t`
  have hL : HasSumAt (((p.map ι).map (LaurentSeries.expand e).toRingHom).eval (HahnSeries.C w)) t
      ((p.map (evalRingHom (γ (t ^ (e : ℕ))))).eval w) := by
    rw [Polynomial.map_map, eval_map, eval_map, eval₂_eq_sum_range, eval₂_eq_sum_range]
    refine HasSumAt.sum _ fun n _ => ?_
    refine HasSumAt.mul ?_ ((HasSumAt.C w).pow ht n) ht
    exact (hasSumAt_expand e).mpr (hγ (p.coeff n) hte htr₀)
  have hR : HasSumAt ((C (LaurentSeries.expand e (ι p.leadingCoeff)) *
        (S.map fun s => X - C s).prod).eval (HahnSeries.C w)) t
      ((C (p.leadingCoeff.eval (γ (t ^ (e : ℕ)))) *
        (S.map fun s => X - C (s.sumAt t)).prod).eval w) := by
    rw [eval_mul, eval_mul, eval_C, eval_C, eval_multiset_prod, eval_multiset_prod,
      Multiset.map_map, Multiset.map_map]
    refine HasSumAt.mul ((hasSumAt_expand e).mpr (hγ _ hte htr₀)) ?_ ht
    refine hasSumAt_multiset_prod S ht _ _ fun s hs => ?_
    simp only [Function.comp_apply, eval_sub, eval_X, eval_C]
    exact (HasSumAt.C w).sub (hS s hs ht (htr.trans_le (min_le_left _ _)))
  rw [hfac] at hL
  exact hL.unique hR

/-- **Convergent Puiseux factorisation at a puncture**, existence of the ramification index:
see `puiseux_factorization_of_splits`. -/
theorem exists_puiseux_factorization (p : ℂ[X][X]) (ι : ℂ[X] →+* ℂ⸨X⸩)
    (hι : Function.Injective ι) (γ : ℂ → ℂ) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hγ : ∀ q : ℂ[X], Represents (ι q) r₀ (fun t => q.eval (γ t))) :
    ∃ (e : ℕ+) (r : ℝ), 0 < r ∧ (puiseuxRoots p ι e).card = p.natDegree ∧
      (∀ s ∈ puiseuxRoots p ι e, Represents s r s.sumAt) ∧
      ∀ t : ℂ, t ≠ 0 → ‖t‖ < r →
        p.map (evalRingHom (γ (t ^ (e : ℕ)))) =
          C (p.leadingCoeff.eval (γ (t ^ (e : ℕ)))) *
            ((puiseuxRoots p ι e).map fun s => X - C (s.sumAt t)).prod := by
  obtain ⟨e, he⟩ := Puiseux.splits (p.map ι)
  exact ⟨e, puiseux_factorization_of_splits p ι hι γ hr₀ hγ e he⟩

/-- The roots of the specialised polynomial are exactly the sums of the Puiseux series. -/
theorem roots_of_puiseux_factorization {q : ℂ[X]} {a : ℂ} (ha : a ≠ 0) {T : Multiset ℂ}
    (h : q = C a * (T.map fun s => X - C s).prod) : q.roots = T := by
  rw [h, roots_C_mul _ ha, roots_multiset_prod_X_sub_C]

/-! ### The two punctures -/

/-- Expansion of polynomials in the local parameter `z = c + t` at a finite point `c`. -/
def taylorHom (c : ℂ) : ℂ[X] →+* ℂ⸨X⸩ :=
  (HahnSeries.ofPowerSeries ℤ ℂ).comp
    ((Polynomial.coeToPowerSeries.ringHom).comp (Polynomial.taylorAlgHom (R := ℂ) c).toRingHom)

lemma taylorHom_injective (c : ℂ) : Function.Injective (taylorHom c) := by
  intro a b h
  have h1 := HahnSeries.ofPowerSeries_injective h
  have h2 := Polynomial.coe_injective ℂ h1
  exact Polynomial.taylor_injective c h2

lemma represents_taylorHom (c : ℂ) (r : ℝ) (q : ℂ[X]) :
    Represents (taylorHom c q) r (fun t => q.eval (c + t)) := by
  intro t _ _
  have := HasSumAt.polynomial (Polynomial.taylor c q) t
  rw [Polynomial.taylor_eval, add_comm] at this
  exact this

/-- **Convergent Puiseux expansions at a finite point `c`**, in the parameter `z = c + t ^ e`. -/
theorem exists_puiseux_at (p : ℂ[X][X]) (c : ℂ) :
    ∃ (e : ℕ+) (r : ℝ), 0 < r ∧ (puiseuxRoots p (taylorHom c) e).card = p.natDegree ∧
      (∀ s ∈ puiseuxRoots p (taylorHom c) e, Represents s r s.sumAt) ∧
      ∀ t : ℂ, t ≠ 0 → ‖t‖ < r →
        p.map (evalRingHom (c + t ^ (e : ℕ))) =
          C (p.leadingCoeff.eval (c + t ^ (e : ℕ))) *
            ((puiseuxRoots p (taylorHom c) e).map fun s => X - C (s.sumAt t)).prod :=
  exists_puiseux_factorization p (taylorHom c) (taylorHom_injective c) (fun t => c + t)
    one_pos (represents_taylorHom c 1)

/-- Expansion of polynomials in the local parameter `z = t⁻¹` at infinity. -/
def inftyHom : ℂ[X] →+* ℂ⸨X⸩ :=
  Polynomial.eval₂RingHom (HahnSeries.C (Γ := ℤ) (R := ℂ)) (HahnSeries.single (-1 : ℤ) (1 : ℂ))

lemma represents_inftyHom (r : ℝ) (q : ℂ[X]) :
    Represents (inftyHom q) r (fun t => q.eval t⁻¹) := by
  intro t ht _
  change HasSumAt (q.eval₂ _ _) t (q.eval t⁻¹)
  rw [eval₂_eq_sum_range, eval_eq_sum_range]
  refine HasSumAt.sum _ fun n _ => ?_
  have := (HasSumAt.C (z := t) (q.coeff n)).mul ((HasSumAt.single (z := t) (-1) 1).pow ht n) ht
  simpa using this

lemma inftyHom_injective : Function.Injective inftyHom := by
  rw [injective_iff_map_eq_zero]
  intro q hq
  refine Polynomial.eq_zero_of_infinite_isRoot q
    ((Set.finite_singleton (0 : ℂ)).infinite_compl.mono fun w hw => ?_)
  have hw0 : w⁻¹ ≠ 0 := inv_ne_zero hw
  have h := represents_inftyHom (‖w⁻¹‖ + 1) q hw0 (lt_add_one _)
  rw [hq] at h
  simpa using h.unique HasSumAt.zero

/-- **Convergent Puiseux expansions at infinity**, in the parameter `z = t ^ (-e)`. -/
theorem exists_puiseux_at_infty (p : ℂ[X][X]) :
    ∃ (e : ℕ+) (r : ℝ), 0 < r ∧ (puiseuxRoots p inftyHom e).card = p.natDegree ∧
      (∀ s ∈ puiseuxRoots p inftyHom e, Represents s r s.sumAt) ∧
      ∀ t : ℂ, t ≠ 0 → ‖t‖ < r →
        p.map (evalRingHom (t ^ (e : ℕ))⁻¹) =
          C (p.leadingCoeff.eval (t ^ (e : ℕ))⁻¹) *
            ((puiseuxRoots p inftyHom e).map fun s => X - C (s.sumAt t)).prod :=
  exists_puiseux_factorization p inftyHom inftyHom_injective (fun t => t⁻¹)
    one_pos (represents_inftyHom 1)

/-! ### Field of definition of the Puiseux coefficients -/

/-- **The Puiseux roots are defined over any algebraically closed field of definition.**  If the
polynomial `P` over `ℂ⸨X⸩` comes from a polynomial `P₀` over `K⸨X⸩`, with `K` algebraically closed
(for instance `K = ℚ̄`), then for a suitable `e` the polynomial `P(X ^ e, Y)` splits and every
root has all its coefficients in `K`.  Combined with `puiseux_factorization_of_splits` this says
the convergent Puiseux expansions of an algebraic function defined over `ℚ̄`, at a point of
`ℚ̄`, have coefficients in `ℚ̄`. -/
theorem exists_splits_roots_mem_range {K : Type} [Field K] [CharZero K] [IsAlgClosed K]
    (φ : K →+* ℂ) (P₀ : Polynomial K⸨X⸩) :
    ∃ e : ℕ+, ((P₀.map (mapHom φ)).map (LaurentSeries.expand e).toRingHom).Splits ∧
      ∀ s ∈ ((P₀.map (mapHom φ)).map (LaurentSeries.expand e).toRingHom).roots,
        ∃ s₀ : K⸨X⸩, mapHom φ s₀ = s := by
  obtain ⟨e, he⟩ := Puiseux.splits P₀
  have hcomm : (P₀.map (mapHom φ)).map (LaurentSeries.expand e).toRingHom =
      (P₀.map (LaurentSeries.expand e).toRingHom).map (mapHom φ) := by
    rw [Polynomial.map_map, Polynomial.map_map]
    congr 1
    refine RingHom.ext fun x => ?_
    exact (mapHom_expand e φ x).symm
  refine ⟨e, ?_, fun s hs => ?_⟩
  · rw [hcomm]; exact he.map _
  rw [hcomm, he.roots_map] at hs
  obtain ⟨s₀, -, rfl⟩ := Multiset.mem_map.mp hs
  exact ⟨s₀, rfl⟩

end SemialgMoments.Monodromy
