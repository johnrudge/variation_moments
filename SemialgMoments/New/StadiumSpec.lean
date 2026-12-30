module

public import SemialgMoments.Disc
public import SemialgMoments.New.PathMinors

/-!
# The specialisation lemma of the stadium theorem (quadrature paper, Lemma `spec`)

For each `u` let `L_u` be the functional on `ℂ[X,y]` with `L_u(X^i y^j) = p_{ij}(u)`, `p_{ij} ∈ ℚ[u]`.
If at `u = 0` every nonconstant polynomial has a moment series transcendental over `ℂ(t)`, then
so it has at every `τ` transcendental over `ℚ` (`spec_transcendental`), for polynomials without
constant term.

The manuscript argues by elimination theory over the projective space of coefficients.  Here
the specialisation `τ ↦ 0` is made by a valuation ring of `ℂ` containing `ℚ̄[τ]` with `τ` in its
maximal ideal, as in `Disc.lean`: the polynomial and the relation are rescaled into the valuation
ring, reduced to the residue field, and the resulting solution of the (infinitely many)
polynomial equations over `ℚ̄` is descended to `ℚ̄` by `exists_point_descent`.
-/

open MvPolynomial Problem26

@[expose] public section
noncomputable section

namespace SemialgMoments.Stadium

open SemialgMoments.Path

/-! ### Moment series and relations over an arbitrary commutative ring -/

/-- The moment series `Σ_m L(g^m) t^m` of `g` for the table `μ`, over any commutative ring. -/
def gser {B : Type*} [CommRing B] (μ : (Fin 2 →₀ ℕ) → B) (g : MvPolynomial (Fin 2) B) :
    PowerSeries B :=
  PowerSeries.mk fun m => func μ (g ^ m)

/-- The relation `Σ_k c_k t^{k.1} G^{k.2}`. -/
def relSum {B : Type*} [CommRing B] {a b : ℕ} (c : Fin (a + 1) × Fin (b + 1) → B)
    (G : PowerSeries B) : PowerSeries B :=
  ∑ k, c k • ((PowerSeries.X : PowerSeries B) ^ (k.1 : ℕ) * G ^ (k.2 : ℕ))

theorem momSeries_eq_gser (μ : (Fin 2 →₀ ℕ) → ℂ) (g : MvPolynomial (Fin 2) ℂ) :
    momSeries μ g = gser μ g := rfl

theorem map_gser {B B' : Type*} [CommRing B] [CommRing B'] (φ : B →+* B')
    (μ : (Fin 2 →₀ ℕ) → B) (g : MvPolynomial (Fin 2) B) :
    PowerSeries.map φ (gser μ g) = gser (fun s => φ (μ s)) (map φ g) := by
  ext m
  rw [PowerSeries.coeff_map, gser, gser, PowerSeries.coeff_mk, PowerSeries.coeff_mk, ← map_pow,
    func_map]

theorem map_relSum {B B' : Type*} [CommRing B] [CommRing B'] (φ : B →+* B') {a b : ℕ}
    (c : Fin (a + 1) × Fin (b + 1) → B) (G : PowerSeries B) :
    PowerSeries.map φ (relSum c G) = relSum (fun k => φ (c k)) (PowerSeries.map φ G) := by
  simp only [relSum, map_sum, PowerSeries.smul_eq_C_mul, map_mul, map_pow, PowerSeries.map_X,
    PowerSeries.map_C]

theorem gser_C_mul {B : Type*} [CommRing B] (μ : (Fin 2 →₀ ℕ) → B) (l : B)
    (g : MvPolynomial (Fin 2) B) : gser μ (C l * g) = PowerSeries.rescale l (gser μ g) := by
  ext m
  rw [PowerSeries.coeff_rescale, gser, gser, PowerSeries.coeff_mk, PowerSeries.coeff_mk, mul_pow,
    ← C_pow, func_C_mul]

theorem rescale_relSum {B : Type*} [CommRing B] (l : B) {a b : ℕ}
    (c : Fin (a + 1) × Fin (b + 1) → B) (G : PowerSeries B) :
    PowerSeries.rescale l (relSum c G)
      = relSum (fun k => l ^ (k.1 : ℕ) * c k) (PowerSeries.rescale l G) := by
  have hC : ∀ x : B, PowerSeries.rescale l (PowerSeries.C x) = PowerSeries.C x := fun x => by
    ext n
    rw [PowerSeries.coeff_rescale, PowerSeries.coeff_C]
    split_ifs with h
    · subst h; simp
    · simp
  simp only [relSum, map_sum, PowerSeries.smul_eq_C_mul, map_mul, map_pow, PowerSeries.rescale_X,
    hC]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

theorem relSum_mul {B : Type*} [CommRing B] (d : B) {a b : ℕ}
    (c : Fin (a + 1) × Fin (b + 1) → B) (G : PowerSeries B) :
    relSum (fun k => d * c k) G = PowerSeries.C d * relSum c G := by
  simp only [relSum, PowerSeries.smul_eq_C_mul, Finset.mul_sum, map_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

/-! ### The valuation ring -/

/-- For `τ` transcendental there is a valuation ring of `ℂ` containing `ℚ̄[τ]` with `τ` in its
maximal ideal. -/
theorem exists_valuationSubring_of_transcendental {τ : ℂ} (hτ : Transcendental ℚ τ) :
    ∃ O : ValuationSubring ℂ,
      (∀ q : Polynomial KZ.Qbar, Polynomial.aeval τ q ∈ O) ∧ τ ∈ O.nonunits := by
  let ev : Polynomial KZ.Qbar →ₐ[KZ.Qbar] ℂ := Polynomial.aeval τ
  let A₀ : Subring ℂ := ev.toRingHom.range
  have hπ : τ ∈ A₀ := ⟨Polynomial.X, Polynomial.aeval_X _⟩
  let I : Ideal A₀ := Ideal.span {⟨τ, hπ⟩}
  have hI : I ≠ ⊤ := by
    intro htop
    rw [Ideal.eq_top_iff_one, Ideal.mem_span_singleton'] at htop
    obtain ⟨⟨-, ⟨q, rfl⟩⟩, hq⟩ := htop
    have hq' : ev q * τ = 1 := congrArg Subtype.val hq
    have h1 : ev (q * Polynomial.X - 1) = 0 := by
      rw [map_sub, map_mul, map_one]
      simp only [ev, Polynomial.aeval_X] at hq' ⊢
      rw [hq', sub_self]
    have h2 : q * Polynomial.X - 1 ≠ 0 := fun h => by
      have := congrArg (Polynomial.eval 0) h
      simp at this
    have h3 : IsAlgebraic KZ.Qbar τ := ⟨_, h2, h1⟩
    exact hτ (h3.restrictScalars ℚ)
  obtain ⟨O, hO, hO'⟩ := Ideal.image_subset_nonunits_valuationSubring I hI
  exact ⟨O, fun q => hO ⟨q, rfl⟩, hO' ⟨⟨_, hπ⟩, Ideal.subset_span rfl, rfl⟩⟩

/-! ### Nonconstancy -/

theorem totalDegree_pos_of_coeff {B : Type*} [CommRing B] {f : MvPolynomial (Fin 2) B}
    {β : Fin 2 →₀ ℕ} (hβ : β ≠ 0) (h : AddMonoidAlgebra.coeff f β ≠ 0) : 0 < f.totalDegree := by
  rcases Nat.eq_zero_or_pos f.totalDegree with h0 | h0
  · exfalso
    rw [totalDegree_eq_zero_iff_eq_C.1 h0, MvPolynomial.coeff_C, ite_eq_right (Ne.symm hβ)] at h
    exact h rfl
  · exact h0

/-! ### The lemma -/

/-- **Specialisation lemma.**  Let `p_s ∈ ℚ[u]` be the moments of a one-parameter family of
functionals.  If at `u = 0` every nonconstant polynomial has a transcendental moment series, then
at every `τ` transcendental over `ℚ` so does every nonzero polynomial without constant term. -/
theorem spec_transcendental (p : (Fin 2 →₀ ℕ) → Polynomial ℚ)
    (h0 : ∀ g : MvPolynomial (Fin 2) ℂ, 0 < g.totalDegree →
      ¬ IsAlgebraic (Polynomial ℂ) (momSeries (fun s => Polynomial.aeval (0 : ℂ) (p s)) g))
    {τ : ℂ} (hτ : Transcendental ℚ τ)
    (g : MvPolynomial (Fin 2) ℂ) (hg : g ≠ 0) (hg0 : MvPolynomial.coeff 0 g = 0) :
    ¬ IsAlgebraic (Polynomial ℂ) (momSeries (fun s => Polynomial.aeval τ (p s)) g) := by
  classical
  intro halg
  obtain ⟨a, b, c, hc, hrel⟩ := exists_hasRel_of_isAlgebraic halg
  change relSum c (gser _ g) = 0 at hrel
  change AddMonoidAlgebra.coeff g 0 = 0 at hg0
  -- the moments as polynomials over `ℚ̄`
  set P : (Fin 2 →₀ ℕ) → Polynomial KZ.Qbar := fun s => (p s).map (algebraMap ℚ KZ.Qbar) with hP
  have hPτ : ∀ s, Polynomial.aeval τ (p s) = Polynomial.aeval τ (P s) := fun s => by
    rw [hP, Polynomial.aeval_map_algebraMap]
  have hP0 : ∀ s, Polynomial.aeval (0 : ℂ) (p s) = algebraMap KZ.Qbar ℂ ((P s).eval 0) := by
    intro s
    show _ = algebraMap KZ.Qbar ℂ (Polynomial.eval 0 ((p s).map (algebraMap ℚ KZ.Qbar)))
    rw [← Polynomial.aeval_map_algebraMap KZ.Qbar,
      show (0 : ℂ) = algebraMap KZ.Qbar ℂ 0 from (map_zero _).symm,
      Polynomial.aeval_algebraMap_apply, Polynomial.coe_aeval_eq_eval]
  obtain ⟨O, hO, hτO⟩ := exists_valuationSubring_of_transcendental hτ
  -- rescale `g`
  obtain ⟨β, hβ, hmax⟩ := g.support.exists_max_image
    (fun s => O.valuation (AddMonoidAlgebra.coeff g s)) (support_nonempty.2 hg)
  set c₀ := AddMonoidAlgebra.coeff g β with hc₀
  have hc0 : c₀ ≠ 0 := mem_support_iff.1 hβ
  have hβ0 : β ≠ 0 := fun h => hc0 (by rw [hc₀, h]; exact hg0)
  have hint : ∀ s, c₀⁻¹ * AddMonoidAlgebra.coeff g s ∈ O := by
    intro s
    by_cases hs : s ∈ g.support
    · rw [← O.valuation_le_one_iff, map_mul, map_inv₀]
      have hv0 : O.valuation c₀ ≠ 0 := (Valuation.ne_zero_iff _).2 hc0
      rw [inv_mul_le_iff₀ (zero_lt_iff.2 hv0), mul_one]
      exact hmax s hs
    · rw [notMem_support_iff.1 hs, mul_zero]; exact O.zero_mem
  set c₁ : (Fin (a + 1) × Fin (b + 1)) → ℂ := fun k => c₀⁻¹ ^ (k.1 : ℕ) * c k with hc₁
  have hrel₁ : relSum c₁ (gser (fun s => Polynomial.aeval τ (p s)) (C c₀⁻¹ * g)) = 0 := by
    rw [gser_C_mul, ← rescale_relSum, hrel, map_zero]
  have hc₁0 : c₁ ≠ 0 := by
    intro h
    apply hc
    funext k
    have := congrFun h k
    simp only [hc₁, Pi.zero_apply, mul_eq_zero] at this
    rcases this with h' | h'
    · exact absurd (pow_eq_zero_iff'.1 h').1 (inv_ne_zero hc0)
    · exact h'
  -- rescale the relation
  obtain ⟨γ, -, hγmax⟩ := (Finset.univ : Finset (Fin (a + 1) × Fin (b + 1))).exists_max_image
    (fun k => O.valuation (c₁ k)) Finset.univ_nonempty
  have hγ0 : c₁ γ ≠ 0 := by
    intro h
    apply hc₁0
    funext k
    have := hγmax k (Finset.mem_univ _)
    rw [h, map_zero] at this
    exact (Valuation.zero_iff _).1 (le_antisymm this zero_le)
  have hcint : ∀ k, (c₁ γ)⁻¹ * c₁ k ∈ O := by
    intro k
    rw [← O.valuation_le_one_iff, map_mul, map_inv₀]
    have hv0 : O.valuation (c₁ γ) ≠ 0 := (Valuation.ne_zero_iff _).2 hγ0
    rw [inv_mul_le_iff₀ (zero_lt_iff.2 hv0), mul_one]
    exact hγmax k (Finset.mem_univ _)
  -- data in `O`
  let g₂ : MvPolynomial (Fin 2) O := ∑ s : g.support, monomial (s : Fin 2 →₀ ℕ) ⟨_, hint s⟩
  let c₂ : (Fin (a + 1) × Fin (b + 1)) → O := fun k => ⟨_, hcint k⟩
  let j : Polynomial KZ.Qbar →+* O :=
    (Polynomial.aeval τ : Polynomial KZ.Qbar →ₐ[KZ.Qbar] ℂ).toRingHom.codRestrict O hO
  let μO : (Fin 2 →₀ ℕ) → O := fun s => j (P s)
  have hg₂ : map O.subtype g₂ = C c₀⁻¹ * g := by
    conv_rhs => rw [g.as_sum, Finset.mul_sum]
    simp only [g₂, map_sum, map_monomial, C_mul_monomial]
    exact Finset.sum_coe_sort g.support (fun s => monomial s (c₀⁻¹ * AddMonoidAlgebra.coeff g s))
  have hrelO : relSum c₂ (gser μO g₂) = 0 := by
    apply PowerSeries.map_injective _ O.subtype_injective
    rw [map_relSum, map_gser, hg₂, map_zero]
    have h1 : (fun k => O.subtype (c₂ k)) = fun k => (c₁ γ)⁻¹ * c₁ k := rfl
    have h2 : (fun s => O.subtype (μO s)) = fun s => Polynomial.aeval τ (p s) := by
      funext s; rw [hPτ]; rfl
    rw [h1, h2, relSum_mul, hrel₁, mul_zero]
  -- reduce to the residue field
  let res := IsLocalRing.residue O
  have hres : res (j Polynomial.X) = 0 := by
    rw [IsLocalRing.residue_eq_zero_iff]
    rw [ValuationSubring.mem_nonunits_iff_exists_mem_maximalIdeal] at hτO
    obtain ⟨h1, h2⟩ := hτO
    have h3 : j Polynomial.X = ⟨τ, h1⟩ := Subtype.ext (Polynomial.aeval_X τ)
    rw [h3]; exact h2
  let ψ : KZ.Qbar →+* IsLocalRing.ResidueField O := (res.comp j).comp Polynomial.C
  have hresj : (res.comp j) = ψ.comp (Polynomial.evalRingHom 0) := by
    refine Polynomial.ringHom_ext (fun x => ?_) ?_
    · simp [ψ]
    · simp only [RingHom.comp_apply, Polynomial.coe_evalRingHom, Polynomial.eval_X, map_zero]
      exact hres
  have hrelk : relSum (fun k => res (c₂ k)) (gser (fun s => ψ ((P s).eval 0)) (map res g₂)) = 0 := by
    have h := congrArg (PowerSeries.map res) hrelO
    rw [map_relSum, map_gser, map_zero] at h
    rw [← h]
    congr 2
    funext s
    exact (RingHom.congr_fun hresj (P s)).symm
  -- the generic system over `ℚ̄`
  let cpt : g.support ⊕ (Fin (a + 1) × Fin (b + 1)) → IsLocalRing.ResidueField O :=
    Sum.elim (fun s => res ⟨_, hint s⟩) (fun k => res (c₂ k))
  let Ggen : MvPolynomial (Fin 2) (MvPolynomial (g.support ⊕ (Fin (a + 1) × Fin (b + 1))) KZ.Qbar) :=
    ∑ s : g.support, monomial (s : Fin 2 →₀ ℕ) (X (Sum.inl s))
  let μgen : (Fin 2 →₀ ℕ) → MvPolynomial (g.support ⊕ (Fin (a + 1) × Fin (b + 1))) KZ.Qbar := fun s => C ((P s).eval 0)
  let cgen : (Fin (a + 1) × Fin (b + 1)) → MvPolynomial (g.support ⊕ (Fin (a + 1) × Fin (b + 1))) KZ.Qbar := fun k => X (Sum.inr k)
  let E := relSum cgen (gser μgen Ggen)
  have hβS : β ∈ g.support := hβ
  let φ := eval₂Hom ψ cpt
  have hmapE : ∀ (T : Type) [CommRing T]
      (θ : MvPolynomial (g.support ⊕ (Fin (a + 1) × Fin (b + 1))) KZ.Qbar →+* T),
      PowerSeries.map θ E
        = relSum (fun k => θ (cgen k)) (gser (fun s => θ (μgen s)) (map θ Ggen)) := by
    intro T _ θ
    rw [map_relSum, map_gser]
  have hφ : PowerSeries.map φ E = 0 := by
    rw [hmapE]
    have e1 : map φ Ggen = map res g₂ := by
      simp only [Ggen, g₂, map_sum, map_monomial]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [show φ (X (Sum.inl s)) = cpt (Sum.inl s) from eval₂Hom_X' _ _ _]
      rfl
    have e2 : (fun s => φ (μgen s)) = fun s => ψ ((P s).eval 0) := by
      funext s; simp [φ, μgen]
    have e3 : (fun k => φ (cgen k)) = fun k => res (c₂ k) := by
      funext k; simp [φ, cgen, cpt]
    rw [e1, e2, e3, hrelk]
  have hN : eval₂Hom ψ cpt (X (Sum.inl ⟨β, hβS⟩) * X (Sum.inr γ)) ≠ 0 := by
    rw [map_mul, eval₂Hom_X', eval₂Hom_X']
    have e1 : (⟨c₀⁻¹ * AddMonoidAlgebra.coeff g β, hint β⟩ : O) = 1 := Subtype.ext (inv_mul_cancel₀ hc0)
    have e2 : c₂ γ = 1 := Subtype.ext (inv_mul_cancel₀ hγ0)
    simp only [cpt, Sum.elim_inl, Sum.elim_inr]
    rw [e1, e2, map_one, one_mul]
    exact one_ne_zero
  have : IsAlgClosed KZ.Qbar := IsAlgClosure.isAlgClosed ℚ
  have hE : ∀ n, eval₂Hom ψ cpt (PowerSeries.coeff n E) = 0 := fun n => by
    have h := congrArg (PowerSeries.coeff n) hφ
    rwa [PowerSeries.coeff_map, map_zero] at h
  have hdesc := exists_point_descent (K := KZ.Qbar) (k := IsLocalRing.ResidueField O)
    (σ := g.support ⊕ (Fin (a + 1) × Fin (b + 1))) (ι := ℕ) ψ
    (fun n : ℕ => PowerSeries.coeff n E) (X (Sum.inl ⟨β, hβS⟩) * X (Sum.inr γ)) cpt
  have hdesc' := hdesc hE hN
  obtain ⟨y, hy1, hy2⟩ := hdesc'
  -- back to `ℂ`
  let ι := algebraMap KZ.Qbar ℂ
  let θ : MvPolynomial (g.support ⊕ (Fin (a + 1) × Fin (b + 1))) KZ.Qbar →+* ℂ := ι.comp (eval y)
  have hθ : PowerSeries.map θ E = 0 := by
    ext n
    rw [PowerSeries.coeff_map, map_zero]
    change ι (eval y (PowerSeries.coeff n E)) = 0
    rw [hy1 n, map_zero]
  rw [hmapE] at hθ
  set gf := map θ Ggen with hgf
  have hcoef : AddMonoidAlgebra.coeff gf β = ι (y (Sum.inl ⟨β, hβS⟩)) := by
    simp only [hgf, Ggen, map_sum, map_monomial, coeff_sum, coeff_monomial]
    rw [Finset.sum_eq_single ⟨β, hβS⟩]
    · rw [ite_eq_left rfl]; simp [θ]
    · intro s _ hs; rw [ite_eq_right]; exact fun h => hs (Subtype.ext h)
    · simp
  rw [map_mul, eval_X, eval_X] at hy2
  have hyβ : y (Sum.inl ⟨β, hβS⟩) ≠ 0 := left_ne_zero_of_mul hy2
  have hyγ : y (Sum.inr γ) ≠ 0 := right_ne_zero_of_mul hy2
  have hgf0 : 0 < gf.totalDegree := totalDegree_pos_of_coeff hβ0 (by
    rw [hcoef]; exact (map_ne_zero_iff ι ι.injective).2 hyβ)
  refine h0 gf hgf0 (HasRel.isAlgebraic (a := a) (b := b) ⟨fun k => θ (cgen k), ?_, ?_⟩)
  · intro h
    have := congrFun h γ
    simp only [θ, cgen, RingHom.comp_apply, eval_X, Pi.zero_apply] at this
    exact hyγ ((map_eq_zero_iff ι ι.injective).1 this)
  · have e2 : (fun s => θ (μgen s)) = fun s => Polynomial.aeval (0 : ℂ) (p s) := by
      funext s; simp only [θ, μgen, RingHom.comp_apply, eval_C]; rw [hP0]
    rw [e2] at hθ
    exact hθ

end SemialgMoments.Stadium

end
