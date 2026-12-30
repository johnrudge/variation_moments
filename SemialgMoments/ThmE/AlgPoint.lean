module

public import SemialgMoments.ThmE.Concrete
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Algebraic points of varieties over `ℚ`

If finitely many polynomials over `ℚ` vanish at a point `p ∈ ℂ^σ`, then every neighbourhood of
`p` contains a common zero with algebraic coordinates. This replaces the Tarski–Seidenberg step in
the proof of Lemma `special`.

The proof: choose coordinates `p_s` forming a transcendence basis of `ℚ(p)`, a primitive element
`θ` of `ℚ(p)` over `K_0 = ℚ(p_s)`, and write the other coordinates as polynomials in `θ`. Moving
`p_s` to a nearby algebraic point `y` and `θ` to a nearby root of the specialised minimal
polynomial gives an algebraic point. Every polynomial vanishing at `p` vanishes there, because it
becomes, after clearing denominators, a multiple of the minimal polynomial.
-/

@[expose] public section
noncomputable section

namespace SemialgMoments.ThmE.AlgPoint

open Polynomial
open scoped Classical IntermediateField
set_option linter.unusedSectionVars false

section Setup

variable {σ : Type} [Fintype σ] (p : σ → ℂ) (s : Finset σ)

/-- Polynomials in the transcendence basis. -/
abbrev Pol := MvPolynomial s ℚ

/-- Evaluation at `p_s`. -/
def ι : MvPolynomial s ℚ →ₐ[ℚ] ℂ := MvPolynomial.aeval (fun i : s => p i)

/-- `K_0 = ℚ(p_s)`. -/
def K0 : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ (Set.range fun i : s => p i)

def ιK : MvPolynomial s ℚ →ₐ[ℚ] K0 p s :=
  MvPolynomial.aeval (fun i : s => (⟨p i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩ : K0 p s))

theorem val_ιK : (K0 p s).val.comp (ιK p s) = ι p s := by
  apply MvPolynomial.algHom_ext
  intro i
  simp [ιK, ι]

theorem val_ιK_apply (a : MvPolynomial s ℚ) : ((ιK p s a : K0 p s) : ℂ) = ι p s a := by
  rw [← val_ιK p s]; rfl

theorem K0_quot {x : ℂ} (hx : x ∈ K0 p s) :
    ∃ a b : MvPolynomial s ℚ, ι p s b ≠ 0 ∧ x = ι p s a / ι p s b := by
  have hx' : x ∈ (K0 p s).toSubfield := hx
  rw [K0, IntermediateField.adjoin_toSubfield] at hx'
  have hle : Subfield.closure (Set.range (algebraMap ℚ ℂ) ∪ Set.range fun i : s => p i) ≤
      Subfield.closure ((ι p s).range.toSubring : Set ℂ) := by
    apply Subfield.closure_le.2
    rintro _ (⟨q, rfl⟩ | ⟨i, rfl⟩)
    · exact Subfield.subset_closure ⟨MvPolynomial.C q, by simp [ι]⟩
    · exact Subfield.subset_closure ⟨MvPolynomial.X i, by simp [ι]⟩
  obtain ⟨a, ⟨a', rfl⟩, b, ⟨b', rfl⟩, hb, rfl⟩ := Concrete.mem_closure_quot _ (hle hx')
  exact ⟨a', b', hb, rfl⟩

/-- Clearing the denominators of a polynomial over `K_0`. -/
theorem lift_poly (g : (K0 p s)[X]) :
    ∃ d : MvPolynomial s ℚ, ι p s d ≠ 0 ∧ ∃ G : (MvPolynomial s ℚ)[X],
      G.map (ι p s : MvPolynomial s ℚ →+* ℂ) = C (ι p s d) * g.map (K0 p s).val.toRingHom := by
  obtain ⟨B, hB, hB0, hBx⟩ := Concrete.clear_denoms (ι p s).range.toSubring g.support
    (fun k => ((g.coeff k : K0 p s) : ℂ)) (fun k => by
      obtain ⟨a, b, hb, h⟩ := K0_quot p s (g.coeff k).2
      exact ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, hb, h⟩)
  obtain ⟨d, rfl⟩ := hB
  choose! a ha using fun k (hk : k ∈ g.support) => hBx k hk
  refine ⟨d, hB0, ∑ k ∈ g.support, monomial k (a k), ?_⟩
  rw [Polynomial.map_sum]
  conv_rhs => rw [g.as_sum_support, Polynomial.map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Polynomial.map_monomial, Polynomial.map_monomial, C_mul_monomial]
  congr 1
  exact ha k hk

/-- Clearing denominators of finitely many polynomials at once. -/
theorem lift_polys {κ : Type} (S : Finset κ) (g : κ → (K0 p s)[X]) :
    ∃ d : MvPolynomial s ℚ, ι p s d ≠ 0 ∧ ∀ j ∈ S, ∃ G : (MvPolynomial s ℚ)[X],
      G.map (ι p s : MvPolynomial s ℚ →+* ℂ) = C (ι p s d) * (g j).map (K0 p s).val.toRingHom := by
  induction S using Finset.induction_on with
  | empty => exact ⟨1, by simp, fun j hj => absurd hj (Finset.notMem_empty j)⟩
  | insert j S hj ih =>
    obtain ⟨d, hd, hS⟩ := ih
    obtain ⟨d', hd', G', hG'⟩ := lift_poly p s (g j)
    refine ⟨d * d', by rw [map_mul]; exact mul_ne_zero hd hd', fun i hi => ?_⟩
    rcases Finset.mem_insert.1 hi with rfl | hi
    · refine ⟨C d * G', ?_⟩
      rw [Polynomial.map_mul, hG', Polynomial.map_C, map_mul, C_mul]
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      ring
    · obtain ⟨G, hG⟩ := hS i hi
      refine ⟨C d' * G, ?_⟩
      rw [Polynomial.map_mul, hG, Polynomial.map_C, map_mul, C_mul]
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      ring

variable {p s}

/-- Polynomials vanishing at `θ` are multiples of the cleared minimal polynomial. -/
theorem factor (hs : AlgebraicIndependent ℚ (fun i : s => p i)) {θ : ℂ} (F : (MvPolynomial s ℚ)[X])
    (c : MvPolynomial s ℚ) (hc : ι p s c ≠ 0)
    (hF : F.map (ι p s : MvPolynomial s ℚ →+* ℂ) =
      C (ι p s c) * (minpoly (K0 p s) θ).map (K0 p s).val.toRingHom)
    (H : (MvPolynomial s ℚ)[X]) (hH : (H.map (ι p s : MvPolynomial s ℚ →+* ℂ)).eval θ = 0) :
    ∃ e : MvPolynomial s ℚ, ι p s e ≠ 0 ∧ ∃ Q, C e * H = F * Q := by
  set HK := H.map (ιK p s : MvPolynomial s ℚ →+* K0 p s)
  have hHK : HK.map (K0 p s).val.toRingHom = H.map (ι p s : MvPolynomial s ℚ →+* ℂ) := by
    rw [Polynomial.map_map]
    congr 1
    ext a
    · simp [val_ιK_apply]
    · simp [val_ιK_apply]
  have hroot : aeval θ HK = 0 := by
    rw [aeval_def, ← eval_map]
    exact (show HK.map (algebraMap (K0 p s) ℂ) = HK.map (K0 p s).val.toRingHom from rfl) ▸
      (hHK ▸ hH)
  obtain ⟨Q0, hQ0⟩ := minpoly.dvd (K0 p s) θ hroot
  obtain ⟨e, he, Q, hQ⟩ := lift_poly p s Q0
  refine ⟨c * e, by rw [map_mul]; exact mul_ne_zero hc he, Q, ?_⟩
  apply Polynomial.map_injective (ι p s : MvPolynomial s ℚ →+* ℂ) hs
  rw [Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C, hF, hQ, ← hHK, hQ0,
    Polynomial.map_mul]
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, C_mul]
  ring

/-- A primitive element. -/
theorem exists_primitive (halg : ∀ v, IsAlgebraic (K0 p s) (p v)) :
    ∃ θ : ℂ, IsIntegral (K0 p s) θ ∧ ∀ v, ∃ g : (K0 p s)[X], aeval θ g = p v := by
  set E := IntermediateField.adjoin (K0 p s) (Set.range p)
  have : Finite (Set.range p) := Set.finite_range p |>.to_subtype
  have : FiniteDimensional (K0 p s) E := IntermediateField.finiteDimensional_adjoin (by
    rintro _ ⟨v, rfl⟩; exact (halg v).isIntegral)
  obtain ⟨α, hα⟩ := Field.exists_primitive_element (K0 p s) E
  refine ⟨(α : ℂ), (IsIntegral.of_finite (K0 p s) α).map E.val, fun v => ?_⟩
  have hv : (⟨p v, IntermediateField.subset_adjoin _ _ ⟨v, rfl⟩⟩ : E) ∈ (K0 p s)⟮α⟯ := by
    rw [hα]; exact IntermediateField.mem_top
  have hv' : (⟨p v, IntermediateField.subset_adjoin _ _ ⟨v, rfl⟩⟩ : E) ∈
      ((K0 p s)⟮α⟯).toSubalgebra := hv
  rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
    (IsIntegral.of_finite (K0 p s) α).isAlgebraic,
    Algebra.adjoin_singleton_eq_range_aeval] at hv'
  obtain ⟨g, hg⟩ := hv'
  refine ⟨g, ?_⟩
  have := Polynomial.aeval_algHom_apply E.val α g
  rw [show (E.val α : ℂ) = α from rfl] at this
  rw [this, show (aeval α) g = _ from hg]
  rfl

end Setup

/-! ### Analytic lemmas -/

section Analytic

theorem pow_card_le_prod (m : Multiset ℝ) (a : ℝ) (ha : 0 ≤ a) (h : ∀ x ∈ m, a ≤ x) :
    a ^ Multiset.card m ≤ m.prod := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons x m ih =>
    rw [Multiset.card_cons, Multiset.prod_cons, pow_succ, mul_comm]
    exact mul_le_mul (h x (Multiset.mem_cons_self x m))
      (ih fun y hy => h y (Multiset.mem_cons_of_mem hy)) (pow_nonneg ha _)
      (le_trans ha (h x (Multiset.mem_cons_self x m)))

/-- A root of a complex polynomial close to a point where the polynomial is small. -/
theorem exists_root_near (f : ℂ[X]) (hf : 0 < f.natDegree) (z : ℂ) :
    ∃ r, f.IsRoot r ∧ ‖z - r‖ ^ f.natDegree ≤ ‖f.eval z‖ / ‖f.leadingCoeff‖ := by
  have hf0 : f ≠ 0 := ne_zero_of_natDegree_gt hf
  have hcard : Multiset.card f.roots = f.natDegree := splits_iff_card_roots.1 (IsAlgClosed.splits f)
  have hne : f.roots ≠ 0 := by
    intro h; rw [h, Multiset.card_zero] at hcard; omega
  obtain ⟨r, hr, hmin⟩ := Multiset.exists_min_image (fun r => ‖z - r‖) hne
  refine ⟨r, (mem_roots hf0).1 hr, ?_⟩
  have hlc : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hf0
  have heval : f.eval z = f.leadingCoeff * (f.roots.map (fun a => z - a)).prod := by
    conv_lhs => rw [← C_leadingCoeff_mul_prod_multiset_X_sub_C hcard]
    rw [eval_mul, eval_C, eval_multiset_prod, Multiset.map_map]
    congr 2
    refine Multiset.map_congr rfl fun a _ => ?_
    simp
  rw [le_div_iff₀ (norm_pos_iff.2 hlc), heval, norm_mul, mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  rw [show ‖(f.roots.map (fun a => z - a)).prod‖ = (f.roots.map (fun a => ‖z - a‖)).prod by
    have := map_multiset_prod (normHom : ℂ →*₀ ℝ) (f.roots.map (fun a => z - a))
    rw [Multiset.map_map] at this
    exact this]
  rw [← hcard, ← Multiset.card_map (fun a => ‖z - a‖)]
  apply pow_card_le_prod _ _ (norm_nonneg _)
  intro x hx
  obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hx
  exact hmin a ha

theorem isAlgebraic_I : IsAlgebraic ℚ Complex.I :=
  ⟨X ^ 2 + 1, by
    intro h
    have := congrArg (Polynomial.eval 0) h
    simp at this, by simp⟩

theorem isAlgebraic_ratCast (q : ℚ) : IsAlgebraic ℚ (q : ℂ) := by
  rw [← eq_ratCast (algebraMap ℚ ℂ)]
  exact isAlgebraic_algebraMap q

/-- Algebraic numbers are dense in `ℂ`. -/
theorem exists_alg_near (z : ℂ) {ε : ℝ} (hε : 0 < ε) : ∃ w, IsAlgebraic ℚ w ∧ dist w z < ε := by
  obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn (show z.re - ε / 2 < z.re by linarith)
  obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn (show z.im - ε / 2 < z.im by linarith)
  refine ⟨(a : ℂ) + (b : ℂ) * Complex.I,
    (isAlgebraic_ratCast a).add ((isAlgebraic_ratCast b).mul isAlgebraic_I), ?_⟩
  rw [dist_eq_norm]
  refine lt_of_le_of_lt (Complex.norm_le_abs_re_add_abs_im _) ?_
  have hre : ((a : ℂ) + (b : ℂ) * Complex.I - z).re = (a : ℝ) - z.re := by simp
  have him : ((a : ℂ) + (b : ℂ) * Complex.I - z).im = (b : ℝ) - z.im := by simp
  rw [hre, him]
  have h1 : |(a : ℝ) - z.re| < ε / 2 := by rw [abs_lt]; constructor <;> linarith
  have h2 : |(b : ℝ) - z.im| < ε / 2 := by rw [abs_lt]; constructor <;> linarith
  linarith

theorem cont_aeval {s : Type} (a : MvPolynomial s ℚ) :
    Continuous fun y : s → ℂ => MvPolynomial.aeval y a := by
  have : (fun y : s → ℂ => MvPolynomial.aeval y a) =
      fun y => MvPolynomial.eval y (MvPolynomial.map (algebraMap ℚ ℂ) a) := by
    funext y; rw [MvPolynomial.aeval_def, MvPolynomial.eval_map]
  rw [this]
  exact MvPolynomial.continuous_eval _

/-- Specialisation of the coefficients at `y`, then evaluation at `T`. -/
def ψ {s : Type} (y : s → ℂ) (T : ℂ) : (MvPolynomial s ℚ)[X] →ₐ[ℚ] ℂ :=
  (Polynomial.eval₂RingHom ((MvPolynomial.aeval y : MvPolynomial s ℚ →ₐ[ℚ] ℂ) :
    MvPolynomial s ℚ →+* ℂ) T).toRatAlgHom

theorem ψ_apply {s : Type} (y : s → ℂ) (T : ℂ) (Q : (MvPolynomial s ℚ)[X]) :
    ψ y T Q = (Q.map ((MvPolynomial.aeval y : MvPolynomial s ℚ →ₐ[ℚ] ℂ) :
      MvPolynomial s ℚ →+* ℂ)).eval T := by
  rw [eval_map]; rfl

theorem cont_ψ {s : Type} (Q : (MvPolynomial s ℚ)[X]) :
    Continuous fun z : (s → ℂ) × ℂ => ψ z.1 z.2 Q := by
  have : (fun z : (s → ℂ) × ℂ => ψ z.1 z.2 Q) = fun z => ∑ i ∈ Finset.range (Q.natDegree + 1),
      MvPolynomial.aeval z.1 (Q.coeff i) * z.2 ^ i := by
    funext z
    show eval₂ _ _ Q = _
    rw [eval₂_eq_sum_range]
    rfl
  rw [this]
  exact continuous_finsetSum _ fun i _ =>
    ((cont_aeval _).comp continuous_fst).mul (continuous_snd.pow i)

theorem aeval_mem_algClosure {s : Type} {y : s → ℂ} (hy : ∀ i, IsAlgebraic ℚ (y i))
    (a : MvPolynomial s ℚ) : MvPolynomial.aeval y a ∈ algebraicClosure ℚ ℂ := by
  have : MvPolynomial.aeval y a ∈ Algebra.adjoin ℚ (Set.range y) := by
    rw [← MvPolynomial.aeval_range]; exact ⟨a, rfl⟩
  refine (Algebra.adjoin_le ?_ : Algebra.adjoin ℚ (Set.range y) ≤
    (algebraicClosure ℚ ℂ).toSubalgebra) this
  rintro _ ⟨i, rfl⟩
  exact mem_algebraicClosure_iff.2 (hy i)

theorem ψ_mem_algClosure {s : Type} {y : s → ℂ} (hy : ∀ i, IsAlgebraic ℚ (y i)) {T : ℂ}
    (hT : IsAlgebraic ℚ T) (Q : (MvPolynomial s ℚ)[X]) : ψ y T Q ∈ algebraicClosure ℚ ℂ := by
  show eval₂ _ _ Q ∈ _
  rw [eval₂_eq_sum_range]
  exact sum_mem fun i _ => mul_mem (aeval_mem_algClosure hy _)
    (pow_mem (mem_algebraicClosure_iff.2 hT) _)

/-- A root of a nonzero polynomial with algebraic coefficients is algebraic. -/
theorem isAlgebraic_of_root {f : ℂ[X]} (hf : f ≠ 0)
    (hcoeff : ∀ n, f.coeff n ∈ algebraicClosure ℚ ℂ) {T : ℂ} (hT : f.IsRoot T) :
    IsAlgebraic ℚ T := by
  have hl : f ∈ lifts (algebraMap (algebraicClosure ℚ ℂ) ℂ) :=
    (lifts_iff_coeff_lifts f).2 fun n => ⟨⟨_, hcoeff n⟩, rfl⟩
  obtain ⟨g, hg⟩ := hl
  have hg' : g.map (algebraMap (algebraicClosure ℚ ℂ) ℂ) = f := hg
  have hg0 : g ≠ 0 := by rintro rfl; exact hf (by rw [← hg', Polynomial.map_zero])
  have : IsAlgebraic (algebraicClosure ℚ ℂ) T :=
    ⟨g, hg0, by rw [aeval_def, ← eval_map, hg']; exact hT⟩
  exact this.restrictScalars ℚ

end Analytic

/-! ### Homogenisation -/

section Hom

variable {σ : Type} [Fintype σ] (s : Finset σ)

/-- `δ^D G(w_s, w_J / δ)` written without division. -/
def hom {A : Type*} [CommRing A] [Algebra ℚ A] (G : MvPolynomial σ ℚ) (w : σ → A) (δ : A) : A :=
  ∑ μ ∈ G.support, algebraMap ℚ A (G.coeff μ) * (∏ v, w v ^ μ v) *
    δ ^ (G.totalDegree - ∑ v ∈ Finset.univ.filter (· ∉ s), μ v)

theorem hom_map {A B : Type*} [CommRing A] [Algebra ℚ A] [CommRing B] [Algebra ℚ B]
    (φ : A →ₐ[ℚ] B) (G : MvPolynomial σ ℚ) (w : σ → A) (δ : A) :
    φ (hom s G w δ) = hom s G (fun v => φ (w v)) (φ δ) := by
  simp [hom, map_sum, map_mul, map_prod, map_pow]

theorem hom_field {K : Type*} [Field K] [Algebra ℚ K] (G : MvPolynomial σ ℚ) (w : σ → K) {δ : K}
    (hδ : δ ≠ 0) :
    hom s G w δ = δ ^ G.totalDegree *
      MvPolynomial.aeval (fun v => if v ∈ s then w v else w v / δ) G := by
  rw [aeval_eq_sum_monos, Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ hμ => ?_
  set m := ∑ v ∈ Finset.univ.filter (· ∉ s), μ v
  have hm : m ≤ G.totalDegree := by
    refine le_trans ?_ (MvPolynomial.le_totalDegree hμ)
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
    exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  have hprod : monos (fun v => if v ∈ s then w v else w v / δ) μ =
      (∏ v, w v ^ μ v) * δ⁻¹ ^ m := by
    rw [monos, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    have : ∀ v, (if v ∈ s then w v else w v / δ) ^ μ v =
        w v ^ μ v * (if v ∉ s then δ⁻¹ ^ μ v else 1) := by
      intro v
      by_cases hv : v ∈ s
      · simp [hv]
      · simp [hv, div_eq_mul_inv, mul_pow]
    rw [Finset.prod_congr rfl (fun v _ => this v), Finset.prod_mul_distrib, ← Finset.prod_filter,
      Finset.prod_pow_eq_pow_sum]
  rw [hprod, Algebra.smul_def, pow_sub₀ _ hδ hm, inv_pow]
  ring

end Hom

/-! ### The main theorem -/

/-- **Algebraic points.** If finitely many polynomials over `ℚ` vanish at `p ∈ ℂ^σ`, every open
set containing `p` contains a common zero with algebraic coordinates. -/
theorem exists_algebraic_point {σ : Type} [Fintype σ] (Z : Finset (MvPolynomial σ ℚ)) (p : σ → ℂ)
    (hp : ∀ G ∈ Z, MvPolynomial.aeval p G = 0) (U : Set (σ → ℂ)) (hU : IsOpen U) (hpU : p ∈ U) :
    ∃ q ∈ U, (∀ G ∈ Z, MvPolynomial.aeval q G = 0) ∧ ∀ v, IsAlgebraic ℚ (q v) := by
  obtain ⟨s, hs, hsalg⟩ := exists_trBasis_finset (k := ℚ) p
  have hs' : AlgebraicIndependent ℚ (fun i : s => p i) := hs
  have hS0 : Algebra.adjoin ℚ (p '' (s : Set σ)) ≤ (K0 p s).toSubalgebra := by
    rw [Algebra.adjoin_le_iff]
    rintro _ ⟨v, hv, rfl⟩
    exact IntermediateField.subset_adjoin _ _ ⟨⟨v, hv⟩, rfl⟩
  have halg : ∀ v, IsAlgebraic (K0 p s) (p v) := by
    intro v
    have h := hsalg (p v) (IntermediateField.subset_adjoin _ _ ⟨v, rfl⟩)
    let _ : Algebra (Algebra.adjoin ℚ (p '' (s : Set σ))) (K0 p s) :=
      (Subalgebra.inclusion hS0).toRingHom.toAlgebra
    have : IsScalarTower (Algebra.adjoin ℚ (p '' (s : Set σ))) (K0 p s) ℂ :=
      IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    exact h.extendScalars (Subalgebra.inclusion_injective hS0)
  obtain ⟨θ, hθ, hg⟩ := exists_primitive halg
  choose g hg using hg
  obtain ⟨c, hc, F, hF⟩ := lift_poly p s (minpoly (K0 p s) θ)
  obtain ⟨d, hd, hPs⟩ := lift_polys p s Finset.univ g
  choose! P hP using hPs
  set ιr : MvPolynomial s ℚ →+* ℂ := (ι p s : MvPolynomial s ℚ →+* ℂ)
  set y0 : s → ℂ := fun i => p i
  have hι : ∀ a, MvPolynomial.aeval y0 a = ι p s a := fun a => rfl
  have hPθ : ∀ v, ψ y0 θ (P v) = ι p s d * p v := by
    intro v
    rw [ψ_apply, show ((MvPolynomial.aeval y0 : MvPolynomial s ℚ →ₐ[ℚ] ℂ) :
      MvPolynomial s ℚ →+* ℂ) = ιr from rfl, hP v (Finset.mem_univ _), eval_mul, eval_C,
      eval_map]
    exact congrArg _ (hg v)
  set w : σ → (MvPolynomial s ℚ)[X] := fun v =>
    if h : v ∈ s then C (MvPolynomial.X ⟨v, h⟩) else P v
  set x : (s → ℂ) → ℂ → σ → ℂ := fun y T v =>
    if h : v ∈ s then y ⟨v, h⟩ else ψ y T (P v) / MvPolynomial.aeval y d
  have hkey : ∀ y T, MvPolynomial.aeval y d ≠ 0 → ∀ G : MvPolynomial σ ℚ,
      ψ y T (hom s G w (C d)) = MvPolynomial.aeval y d ^ G.totalDegree *
        MvPolynomial.aeval (x y T) G := by
    intro y T hyd G
    rw [hom_map, show ψ y T (C d) = MvPolynomial.aeval y d by rw [ψ_apply, Polynomial.map_C, eval_C]; rfl, hom_field s G _ hyd]
    congr 1
    exact congrArg (fun f => MvPolynomial.aeval f G) (funext fun v => by
      by_cases hv : v ∈ s
      · simp [w, x, hv, ψ_apply]
      · simp [w, x, hv])
  have hx0 : x y0 θ = p := by
    funext v
    by_cases hv : v ∈ s
    · simp [x, hv, y0]
    · simp only [x, hv, dite_eq_right, not_false_eq_true]
      rw [hPθ v, hι, mul_div_cancel_left₀ _ hd]
  -- every polynomial of `Z` is a multiple of `F` after homogenisation
  have hfac : ∀ G ∈ Z, ∃ e : MvPolynomial s ℚ, ι p s e ≠ 0 ∧ ∃ Q, C e * hom s G w (C d) = F * Q := by
    intro G hG
    refine factor hs' F c hc hF _ ?_
    have := hkey y0 θ (by rw [hι]; exact hd) G
    rw [hx0, hp G hG, mul_zero, ψ_apply] at this
    exact this
  choose! e he Q hQ using hfac
  set E := ∏ G ∈ Z, e G
  have hE : ι p s E ≠ 0 := by
    rw [map_prod]; exact Finset.prod_ne_zero_iff.2 fun G hG => he G hG
  have hFι : F.map ιr ≠ 0 := by
    rw [hF]
    exact mul_ne_zero (by rwa [Ne, C_eq_zero]) ((minpoly.monic hθ).map _).ne_zero
  have hmr : eval₂ (K0 p s).val.toRingHom θ (minpoly (K0 p s) θ) = 0 := minpoly.aeval _ _
  have hlc : ι p s F.leadingCoeff ≠ 0 := by
    have h := leadingCoeff_map_of_injective (f := ιr) hs' F
    rw [show ι p s F.leadingCoeff = ιr F.leadingCoeff from rfl, ← h]
    exact leadingCoeff_ne_zero.2 hFι
  have hn : 0 < F.natDegree := by
    rw [← natDegree_map_eq_of_injective (f := ιr) hs' F]
    by_contra h0
    push Not at h0
    have hc0 := eq_C_of_natDegree_le_zero h0
    have hroot : (F.map ιr).eval θ = 0 := by
      rw [hF, eval_mul, eval_map, hmr, mul_zero]
    rw [hc0, eval_C] at hroot
    exact hFι (by rw [hc0, hroot, C_0])
  -- the good neighbourhood of `(y0, θ)`
  have hcontx : ContinuousAt (fun z : (s → ℂ) × ℂ => x z.1 z.2) (y0, θ) := by
    apply continuousAt_pi.2
    intro v
    by_cases hv : v ∈ s
    · simp only [x, hv, dite_eq_left]
      exact ((continuous_apply _).comp continuous_fst).continuousAt
    · simp only [x, hv, dite_eq_right, not_false_eq_true]
      exact (cont_ψ (P v)).continuousAt.div ((cont_aeval d).comp continuous_fst).continuousAt
        (by simpa [hι] using hd)
  have h1 : ∀ᶠ z in nhds (y0, θ), x z.1 z.2 ∈ U :=
    hcontx.preimage_mem_nhds (by rw [hx0]; exact hU.mem_nhds hpU)
  have hne : ∀ a : MvPolynomial s ℚ, ι p s a ≠ 0 →
      ∀ᶠ z in nhds (y0, θ), MvPolynomial.aeval (z : (s → ℂ) × ℂ).1 a ≠ 0 := fun a ha =>
    ((cont_aeval a).comp continuous_fst).continuousAt.eventually_ne (by simpa [hι] using ha)
  obtain ⟨ε, hε, hgood⟩ := Metric.eventually_nhds_iff.1
    (h1.and ((hne d hd).and (hne E hE)))
  -- the specialised minimal polynomial is small at `θ`
  have hcontb : ContinuousAt (fun y : s → ℂ => ‖ψ y θ F‖ / ‖MvPolynomial.aeval y F.leadingCoeff‖)
      y0 := by
    refine ContinuousAt.div ?_ ?_ (by simpa [hι] using hlc)
    · exact ((cont_ψ F).comp (Continuous.prodMk continuous_id continuous_const)).norm.continuousAt
    · exact (cont_aeval _).norm.continuousAt
  have hb0 : ‖ψ y0 θ F‖ / ‖MvPolynomial.aeval y0 F.leadingCoeff‖ = 0 := by
    have : ψ y0 θ F = 0 := by
      rw [ψ_apply]
      show (F.map ιr).eval θ = 0
      rw [hF, eval_mul, eval_map, hmr, mul_zero]
    rw [this, norm_zero, zero_div]
  have h2 : ∀ᶠ y in nhds y0, ‖ψ y θ F‖ / ‖MvPolynomial.aeval y F.leadingCoeff‖ < (ε / 2) ^ F.natDegree
      ∧ MvPolynomial.aeval y F.leadingCoeff ≠ 0 :=
    (hcontb.eventually (gt_mem_nhds (by
      show ‖ψ y0 θ F‖ / ‖MvPolynomial.aeval y0 F.leadingCoeff‖ < _
      rw [hb0]; positivity))).and
      ((cont_aeval _).continuousAt.eventually_ne (by simpa [hι] using hlc))
  obtain ⟨δ, hδ, hδgood⟩ := Metric.eventually_nhds_iff.1 h2
  -- an algebraic point `y` near `y0`
  have hy : ∃ y : s → ℂ, (∀ i, IsAlgebraic ℚ (y i)) ∧ dist y y0 < min ε δ := by
    have hm : 0 < min ε δ := lt_min hε hδ
    choose y hy hyd using fun i => exists_alg_near (y0 i) hm
    exact ⟨y, hy, (dist_pi_lt_iff hm).2 hyd⟩
  obtain ⟨y, hyalg, hyd⟩ := hy
  obtain ⟨hysmall, hylc⟩ := hδgood (lt_of_lt_of_le hyd (min_le_right _ _))
  set f := F.map ((MvPolynomial.aeval y : MvPolynomial s ℚ →ₐ[ℚ] ℂ) : MvPolynomial s ℚ →+* ℂ)
  have hfdeg : f.natDegree = F.natDegree := natDegree_map_of_leadingCoeff_ne_zero _ hylc
  have hflc : f.leadingCoeff = MvPolynomial.aeval y F.leadingCoeff :=
    leadingCoeff_map_of_leadingCoeff_ne_zero _ hylc
  obtain ⟨T, hT, hTθ⟩ := exists_root_near f (by rw [hfdeg]; exact hn) θ
  have hTθ' : dist T θ < ε := by
    rw [dist_comm, dist_eq_norm]
    have : ‖θ - T‖ ^ F.natDegree < (ε / 2) ^ F.natDegree := by
      rw [← hfdeg]
      refine lt_of_le_of_lt hTθ ?_
      rw [hflc, hfdeg, show f.eval θ = ψ y θ F from (ψ_apply y θ F).symm]
      exact hysmall
    have := (pow_lt_pow_iff_left₀ (norm_nonneg _) (by positivity) hn.ne').1 this
    linarith
  obtain ⟨hxU, hyd0, hyE⟩ := hgood (show dist (y, T) (y0, θ) < ε by
    rw [Prod.dist_eq]
    exact max_lt (lt_of_lt_of_le hyd (min_le_left _ _)) hTθ')
  simp only at hxU hyd0 hyE
  have hTalg : IsAlgebraic ℚ T := by
    refine isAlgebraic_of_root (f := f) (fun h0 => ?_) (fun n => ?_) hT
    · have := congrArg natDegree h0
      rw [hfdeg, natDegree_zero] at this
      omega
    · rw [coeff_map]
      exact aeval_mem_algClosure hyalg _
  refine ⟨x y T, hxU, fun G hG => ?_, fun v => ?_⟩
  · have h0 : ψ y T (C (e G) * hom s G w (C d)) = 0 := by
      rw [hQ G hG, map_mul, ψ_apply y T F]
      rw [show (F.map _).eval T = f.eval T from rfl, hT, zero_mul]
    rw [map_mul, show ψ y T (C (e G)) = MvPolynomial.aeval y (e G) by
      rw [ψ_apply, Polynomial.map_C, eval_C]; rfl,
      hkey y T hyd0 G] at h0
    have heG : MvPolynomial.aeval y (e G) ≠ 0 := by
      intro h
      apply hyE
      show MvPolynomial.aeval y (∏ G ∈ Z, e G) = 0
      rw [map_prod]
      exact Finset.prod_eq_zero hG h
    rcases mul_eq_zero.1 h0 with h | h
    · exact absurd h heG
    · exact (mul_eq_zero.1 h).resolve_left (pow_ne_zero _ hyd0)
  · by_cases hv : v ∈ s
    · simp only [x, hv, dite_eq_left]; exact hyalg _
    · simp only [x, hv, dite_eq_right, not_false_eq_true]
      exact mem_algebraicClosure_iff.1 (div_mem (ψ_mem_algClosure hyalg hTalg _)
        (aeval_mem_algClosure hyalg _))

end SemialgMoments.ThmE.AlgPoint
