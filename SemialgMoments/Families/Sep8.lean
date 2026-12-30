module

public import SemialgMoments.MainNew

/-!
# Section 8 of `variation.tex`: the statements in the manuscript's form

* `invariants_two`: Lemma invariants(2) as stated: a `Γ`-stable subspace of `F^r` is spanned by
  its vectors with coordinates in the fixed field.
* `complexDataHyp`, `specialHyp`: Lemmas complexdata and special, unconditionally.
-/

@[expose] public section
noncomputable section

namespace SemialgMoments.ThmE.Analytic

variable {F : Type*} [Field F] {Γ : Type*} [Group Γ] [MulSemiringAction Γ F]

/-- **Lemma invariants(2).** -/
theorem invariants_two (K : Subfield F) (hK : ∀ x : F, (∀ γ : Γ, γ • x = x) ↔ x ∈ K)
    {r : ℕ} (M : Submodule F (Fin r → F)) (hM : ∀ γ : Γ, ∀ a ∈ M, (fun i => γ • a i) ∈ M) :
    Submodule.span F {a | a ∈ M ∧ ∀ i, a i ∈ K} = M := by
  classical
  set N := Submodule.span F {a | a ∈ M ∧ ∀ i, a i ∈ K} with hN
  refine le_antisymm (Submodule.span_le.2 fun a ha => ha.1) ?_
  suffices h : ∀ n, ∀ a ∈ M, suppCard a ≤ n → a ∈ N from fun a ha => h _ a ha le_rfl
  intro n
  induction n with
  | zero =>
    intro a _ ha
    have : a = 0 := by
      funext i
      by_contra hi
      have : 0 < suppCard a :=
        Finset.card_pos.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩⟩
      omega
    rw [this]; exact N.zero_mem
  | succ n ih =>
    intro a ha hsa
    by_cases ha0 : a = 0
    · rw [ha0]; exact N.zero_mem
    -- the subspace of vectors of `M` supported in the support of `a`
    let Z : Submodule F (Fin r → F) :=
      { carrier := {b | ∀ j, a j = 0 → b j = 0}
        add_mem' := fun {b c} hb hc j hj => by simp [hb j hj, hc j hj]
        zero_mem' := fun j _ => rfl
        smul_mem' := fun s b hb j hj => by simp [hb j hj] }
    have hZ : ∀ γ : Γ, ∀ b ∈ M ⊓ Z, (fun i => γ • b i) ∈ M ⊓ Z := fun γ b hb =>
      ⟨hM γ b hb.1, fun j hj => by simp [hb.2 j hj]⟩
    have hne : M ⊓ Z ≠ ⊥ := fun h => ha0 (by
      have : a ∈ M ⊓ Z := ⟨ha, fun j hj => hj⟩
      rw [h] at this; exact (Submodule.mem_bot F).1 this)
    obtain ⟨c, hcMZ, hc0, hcK⟩ := exists_fixed_vector (Γ := Γ) K hK (M ⊓ Z) hZ hne
    obtain ⟨i, hi⟩ : ∃ i, c i ≠ 0 := by
      by_contra h; push Not at h; exact hc0 (funext h)
    have hai : a i ≠ 0 := fun h => hi (hcMZ.2 i h)
    set d := a - (a i / c i) • c with hd
    have hdM : d ∈ M := M.sub_mem ha (M.smul_mem _ hcMZ.1)
    have hsub : (Finset.univ.filter fun j => d j ≠ 0) ⊂ (Finset.univ.filter fun j => a j ≠ 0) := by
      refine Finset.ssubset_iff_of_subset ?_ |>.2 ⟨i, ?_, ?_⟩
      · intro j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hd, Pi.sub_apply,
          Pi.smul_apply, smul_eq_mul]
        intro hj haj
        apply hj
        rw [haj, hcMZ.2 j haj]; ring
      · simp [hai]
      · simp [hd, div_mul_cancel₀ _ hi]
    have hdN : d ∈ N := ih d hdM (by
      have := Finset.card_lt_card hsub
      unfold suppCard at hsa ⊢
      omega)
    have hcN : c ∈ N := Submodule.subset_span ⟨hcMZ.1, hcK⟩
    have : a = d + (a i / c i) • c := by rw [hd]; abel
    rw [this]
    exact N.add_mem hdN (N.smul_mem _ hcN)

end SemialgMoments.ThmE.Analytic

namespace SemialgMoments.ThmE.Sep8

open SemialgMoments.ThmE SemialgMoments.ThmE.Analytic SemialgMoments.ThmE.Concrete
  SemialgMoments.ThmE.Mom1 SemialgMoments.ThmE.Furst

/-- **Lemma complexdata**, unconditionally (in the form `ComplexDataHyp`). -/
theorem complexDataHyp : ComplexDataHyp :=
  complexData_of_atoms (atomHyp_of_atomHyp₁ (atomHyp₁_of_atomHyp₂ furstenbergHyp
    (atomHyp₂_of_atomHyp₃ atomHyp₃)))

/-- **Lemma special**, unconditionally. -/
theorem specialHyp {Ω : Type} [Field Ω] [CharZero Ω] [Algebra ℂ Ω]
    (emb : PowerSeries ℂ →ₐ[ℂ] Ω) (hemb : Function.Injective emb) : SpecialHyp emb :=
  specialHyp_of_stability emb (stability_of_cert emb (certStability_of_indep emb
    (certIndep_of_complexData emb complexDataHyp hemb)))

end SemialgMoments.ThmE.Sep8

namespace SemialgMoments.ThmE

open Polynomial

/-- Laurent series with algebraic coefficients, `𝔸((t))`. -/
def algL : Subring (LaurentSeries ℂ) where
  carrier := {x | ∀ n, IsAlgebraic ℚ (x.coeff n)}
  mul_mem' := fun {x y} hx hy n => by
    rw [HahnSeries.coeff_mul]
    exact (Subalgebra.sum_mem (integralClosure ℚ ℂ) fun ij _ =>
      Subalgebra.mul_mem _ (hx ij.1).isIntegral (hy ij.2).isIntegral).isAlgebraic
  one_mem' := fun n => by
    rw [HahnSeries.coeff_one]; split_ifs
    exacts [isAlgebraic_one, isAlgebraic_zero]
  add_mem' := fun {x y} hx hy n => by
    rw [HahnSeries.coeff_add]; exact (hx n).add (hy n)
  zero_mem' := fun n => by simp [isAlgebraic_zero]
  neg_mem' := fun {x} hx n => by
    rw [HahnSeries.coeff_neg]; exact (hx n).neg

theorem polyL_mem_algL {p : ℂ[X]} (hp : ∀ m, IsAlgebraic ℚ (p.coeff m)) : polyL p ∈ algL := by
  intro n
  rw [show polyL p = polyL p * 1 by rw [mul_one],
    coeff_polyL_mul p 1 n p.support subset_rfl]
  refine (Subalgebra.sum_mem (integralClosure ℚ ℂ) fun m _ =>
    Subalgebra.mul_mem _ (hp m).isIntegral ?_).isAlgebraic
  rw [HahnSeries.coeff_one]; split_ifs
  exacts [isIntegral_one, isIntegral_zero]

theorem eval_mem_algL {c : ℕ} {y : Fin c → LaurentSeries ℂ} (hy : ∀ i, y i ∈ algL)
    {P : MvPolynomial (Fin c) ℂ[X]} (hP : ∀ d, ∀ m, IsAlgebraic ℚ ((P.coeff d).coeff m)) :
    MvPolynomial.eval₂ polyL y P ∈ algL := by
  rw [MvPolynomial.eval₂_eq]
  refine Subring.sum_mem _ fun d _ => Subring.mul_mem _ (polyL_mem_algL (hP d)) ?_
  exact Subring.prod_mem _ fun i _ => Subring.pow_mem _ (hy i) _

/-- **Lemma constants**, first sentence. Let `y_i ∈ 𝔸((t))` and `P = Σ θ_k P_k` with
`P_k ∈ 𝔸[t][X]` and `θ_k ∈ ℂ` linearly independent over `𝔸`. If `P(y) = 0` then `P_k(y) = 0`
for all `k`. -/
theorem constants_first {c s : ℕ} {y : Fin c → LaurentSeries ℂ} (hy : ∀ i n,
    IsAlgebraic ℚ ((y i).coeff n)) (θ : Fin s → ℂ) (hθ : LinearIndependent 𝔸 θ)
    (Pk : Fin s → MvPolynomial (Fin c) ℂ[X])
    (hPk : ∀ k d m, IsAlgebraic ℚ (((Pk k).coeff d).coeff m))
    (hP : MvPolynomial.eval₂ polyL y (∑ k, MvPolynomial.C (Polynomial.C (θ k)) * Pk k) = 0) :
    ∀ k, MvPolynomial.eval₂ polyL y (Pk k) = 0 := by
  have hz : ∀ k, MvPolynomial.eval₂ polyL y (Pk k) ∈ algL := fun k => eval_mem_algL hy (hPk k)
  have hC : ∀ (θ : ℂ) (z : LaurentSeries ℂ) (n : ℤ),
      (polyL (Polynomial.C θ) * z).coeff n = θ * z.coeff n := by
    intro θ z n
    rw [coeff_polyL_mul _ z n {0} (by
      intro m hm; simp only [Finset.mem_singleton]
      by_contra h; exact (Polynomial.mem_support_iff.1 hm) (by simp [Polynomial.coeff_C, h]))]
    simp
  intro k
  ext n
  rw [MvPolynomial.eval₂_sum] at hP
  simp only [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C] at hP
  have h1 := congrArg (fun z : LaurentSeries ℂ => z.coeff n) hP
  simp only [HahnSeries.coeff_sum, hC, HahnSeries.coeff_zero] at h1
  let g : Fin s → 𝔸 := fun k =>
    ⟨(MvPolynomial.eval₂ polyL y (Pk k)).coeff n, mem_algebraicClosure_iff.2 (hz k n)⟩
  have hg := (Fintype.linearIndependent_iff.1 hθ) g (by
    rw [← h1]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_comm]; rfl)
  have := congrArg Subtype.val (hg k)
  simpa [g] using this

end SemialgMoments.ThmE


namespace SemialgMoments.ThmE

open MvPolynomial Matrix TrivSqZeroExt
open scoped Classical

variable {F : Type*} [Field F] [CharZero F]
variable {Γ : Type*} [Group Γ] [MulSemiringAction Γ F]
variable {ι : Type*} [Fintype ι]

/-- **Lemma liealg**, formula: for a rational `ξ ∈ 𝔟`, `y_i(ξ) = Σ q_γ (γ y_i - y_i)`. -/
theorem liealg_formula (y : ι → F) [FiniteDimensional ℚ (orbSpan Γ y)]
    {ξ} (hξ : ξ ∈ Tset (repr Γ y).range onePt) :
    ∃ q : Γ →₀ ℚ, ∀ i, linQ (formY Γ y i) (mat ξ) =
      q.sum fun γ c => (c : F) * (γ • y i - y i) := by
  set ρ := repr Γ y
  set Y := formY Γ y
  obtain ⟨q, hq⟩ : ∃ q : Γ →₀ ℚ, (q.sum fun γ c => c • ((ρ γ : Matrix _ _ ℚ) - 1)) = mat ξ :=
    Finsupp.mem_span_range_iff_exists_finsupp.1 (liealg ρ hξ)
  refine ⟨q, ?_⟩
  intro i
  rw [← hq]
  have hlin : ∀ (c : ℚ) (g : Matrix _ _ ℚ), linQ (Y i) (c • g) = (c : F) * linQ (Y i) g := by
    intro c g
    simp only [linQ, Matrix.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
    rw [eq_ratCast]; ring
  have hadd : ∀ g h : Matrix _ _ ℚ, linQ (Y i) (g + h) = linQ (Y i) g + linQ (Y i) h := by
    intro g h; simp [linQ, mul_add, Finset.sum_add_distrib]
  have hzero : linQ (Y i) 0 = 0 := by simp [linQ]
  have hsub : ∀ γ : Γ, linQ (Y i) ((ρ γ : Matrix _ _ ℚ) - 1) = γ • y i - y i := by
    intro γ
    have h1 := hadd ((ρ γ : Matrix _ _ ℚ) - 1) 1
    rw [sub_add_cancel] at h1
    have h2 : linQ (Y i) ((ρ γ : Matrix _ _ ℚ)) = γ • y i := by
      have := formY_equivariant Γ y γ 1 i
      rwa [mul_one, formY_one] at this
    rw [h2, formY_one] at h1
    rw [h1]; ring
  simp only [Finsupp.sum]
  induction q.support using Finset.induction_on with
  | empty => simp [hzero]
  | insert γ s hγ ih => rw [Finset.sum_insert hγ, Finset.sum_insert hγ, hadd, ih, hlin, hsub]

/-- **Lemma vanish**, for the rational elements `ξ` of `𝔟` (which span `𝔟`): if `P(γ y) = 0` for
all `γ`, then `Σ_i ∂P/∂X_i(y) · y_i(ξ) = 0`. -/
theorem vanish (y : ι → F) [FiniteDimensional ℚ (orbSpan Γ y)]
    {ξ} (hξ : ξ ∈ Tset (repr Γ y).range onePt) (P : MvPolynomial ι F)
    (hP : ∀ γ : Γ, aeval (fun i => γ • y i) P = 0) :
    ∑ i, aeval y (pderiv i P) * linQ (formY Γ y i) (mat ξ) = 0 := by
  set ρ := repr Γ y
  set Y := formY Γ y
-- Lemma vanish: the polynomial `v ↦ P(y(v))` vanishes on `H`
  set A := MvPolynomial (Sig _) F
  set Pv : A := aeval (fun i => lin (Y i) (X : Sig _ → A)) P
  have hPv : ∀ z : Sig (Fin (Module.finrank ℚ (orbSpan Γ y))) → F,
      eval z Pv = aeval (fun i => lin (Y i) z) P := by
    intro z
    rw [eval_eq_aeval_F, comp_aeval_apply]
    congr 2; funext i
    rw [lin_algHom]; congr 1; funext s; simp
  have hvan : ∀ h ∈ Hset ρ.range, eval (ratPt h) Pv = 0 := by
    rintro _ ⟨g, ⟨γ, rfl⟩, rfl⟩
    rw [hPv]
    have hfun : (fun i => lin (Y i) (ratPt (ofPair
        (ρ γ : Matrix (Fin (Module.finrank ℚ (orbSpan Γ y))) (Fin (Module.finrank ℚ (orbSpan Γ y))) ℚ)
        (det (ρ γ : Matrix (Fin (Module.finrank ℚ (orbSpan Γ y)))
          (Fin (Module.finrank ℚ (orbSpan Γ y))) ℚ))⁻¹) : Sig _ → F)) = fun i => γ • y i := by
      funext i
      rw [lin_ratPt, mat_ofPair]
      have := formY_equivariant Γ y γ 1 i
      rwa [mul_one, formY_one] at this
    rw [hfun]; exact hP γ
  -- the dual point `1 + ε ξ_j`
  set z : Sig _ → TrivSqZeroExt F F :=
    fun s => inl ((onePt : Sig _ → F) s) + inr ((ratPt ξ : Sig _ → F) s)
  have hz : z ∈ Apts (Hset ρ.range) (TrivSqZeroExt F F) := by
    have h1 := algHom_mem ρ.range (dualMap (F := F)).toRatAlgHom hξ
    convert h1 using 1
    funext s
    simp only [Function.comp_apply, RingHom.toRatAlgHom_apply, dualMap, RingHom.coe_mk,
      MonoidHom.coe_mk, OneHom.coe_mk, dualPt, fst_add, fst_inl, fst_inr, add_zero, snd_add,
      snd_inl, snd_inr, zero_add, z, ratPt]
    congr 2
    have := congrFun (comp_onePt (n := Fin (Module.finrank ℚ (orbSpan Γ y)))
      (algebraMap ℚ F)) s
    exact this.symm
  have h0 := vanish_of_vanish_H_alg (L := TrivSqZeroExt F F) Pv hvan z hz
  have hz' : (fun i => lin (Y i) z) =
      fun i => (inl (y i) + inr (linQ (Y i) (mat ξ)) : TrivSqZeroExt F F) := by
    funext i
    simp only [lin, z, mul_add, Finset.sum_add_distrib, algebraMap_eq_inl', ← inl_mul,
      inl_mul_inr, smul_eq_mul]
    congr 1
    · rw [← formY_one Γ y i]
      simp only [← inl_sum]
      congr 1
      simp [linQ, onePt, ofPair, Matrix.one_apply]
      rfl
    · simp only [← inr_sum]
      try congr 1
      try simp [linQ, ratPt, mat, mul_comm]
  have h1 : aeval z Pv = aeval (fun i => lin (Y i) z) P := by
    rw [comp_aeval_apply]
    congr 2; funext i
    rw [lin_algHom]; congr 1; funext s; simp
  rw [h1, hz', aeval_dualPt_gen] at h0
  have h2 := congrArg TrivSqZeroExt.snd h0
  simp only [snd_add, snd_inl, snd_inr, zero_add, snd_zero] at h2
  exact h2

end SemialgMoments.ThmE


namespace SemialgMoments.HankelCongr

open Problem26 SemialgMoments.RatRec

/-- **Lemma kronecker.** Let `y_m ∈ 𝔸` and `q_m ∈ 𝒫` for `m ≥ m₀`. If `Σ_{m ≥ m₀} (y_m + π q_m) t^m`
is the Laurent expansion of a rational function, so is `Σ_{m ≥ m₀} y_m t^m`. (The Laurent series
is `t^{m₀}` times the power series `Σ_n r_{m₀+n} t^n`, and `t^{m₀}` is rational, so rationality is
stated for the power series.) -/
theorem kronecker (m₀ : ℤ) {y q : ℤ → ℂ} (hy : ∀ m, m₀ ≤ m → y m ∈ KZ.Qbar)
    (hq : ∀ m, m₀ ≤ m → q m ∈ KZ.periodRing)
    (h : ∃ A B : Polynomial ℂ, B ≠ 0 ∧ (B : PowerSeries ℂ) *
      PowerSeries.mk (fun n : ℕ => y (m₀ + n) + (Real.pi : ℂ) * q (m₀ + n)) = A) :
    ∃ A B : Polynomial ℂ, B ≠ 0 ∧ (B : PowerSeries ℂ) * PowerSeries.mk (fun n : ℕ => y (m₀ + n)) = A := by
  obtain ⟨A, B, hB, hAB⟩ := h
  have hr := RatRec.eventualLinRec_of_mul_eq hB hAB
  have h1 : EventualLinRec fun n : ℕ => y (m₀ + n) := by
    refine eventualLinRec_of_congr (r := fun n : ℕ =>
      PowerSeries.coeff n (PowerSeries.mk (fun n : ℕ => y (m₀ + n) + (Real.pi : ℂ) * q (m₀ + n))))
      (fun n => hy _ (by simp)) hr fun n => ⟨q (m₀ + n), hq _ (by simp), ?_⟩
    simp
  obtain ⟨A', B', hB', h'⟩ := rational_of_eventualLinRec h1
  exact ⟨A', B', hB', h'⟩

end SemialgMoments.HankelCongr


namespace SemialgMoments.ThmE.Analytic

open Filter Topology Set Metric Complex
open scoped Classical PowerSeries
open SemialgMoments.Monodromy SemialgMoments.ArithVar SemialgMoments.PSEval
  SemialgMoments.ThmE.Concrete

variable {S : Set ℂ} (hS : S.Finite) {τ : ℝ}

local notation "ιN" => algebraMap (NR (τ : ℂ) hS) (FN (t₀ := (τ : ℂ)) hS)

variable (hray : RayFree S τ) (hτ : 0 < τ) (h0S : (0 : ℂ) ∈ S)

theorem pi_pow_inv_mul_mem_BV {d : ℕ} {a : ℂ} (ha : a ∈ saSpan d) :
    ((Real.pi : ℂ) ^ d)⁻¹ * a ∈ BV := by
  refine ⟨d, ?_⟩
  have hπ : (Real.pi : ℂ) ^ d ≠ 0 := pow_ne_zero _ (by exact_mod_cast Real.pi_ne_zero)
  rw [show ((Real.pi : ℂ) ^ d)⁻¹ * a * (Real.pi : ℂ) ^ d = a by field_simp]
  exact ha

/-- **Lemma twocoeff(3)** for the class `𝖣₀`: if `π^d D` is the generating function of a
presentation of dimension at most `d` (so `D = π^{-d} Σ M_m t^m`), every continuation of `∂^e D`
along the ray has an expansion with coefficients in `𝔅 = ⋃ π^{-k} 𝒮_k`. -/
theorem two3_D0 {d : ℕ} {M : ℕ → ℂ} (hM : HasPres d M) {ρ : ℝ} {hρ : ‖(τ : ℂ)‖ < ρ}
    (hMk : PowerSeries.mk M ∈ CR (τ : ℂ) hS ρ hρ) (e : ℕ) {ρ' : ℝ} {hρ' : ‖(τ : ℂ)‖ < ρ'}
    (hF : dt e (((Polynomial.C ((Real.pi : ℂ) ^ d)⁻¹ : Polynomial ℂ) : ℂ⟦X⟧) *
      PowerSeries.mk M) ∈ CR (τ : ℂ) hS ρ' hρ')
    (g : Γ S (τ : ℂ)) :
    g • ιN (sumN hS hρ' ⟨_, hF⟩) ∈ (periodRingsE hS hray hτ h0S).VB := by
  set κ : ℂ := ((Real.pi : ℂ) ^ d)⁻¹ with hκ
  have hC := poly_mem_CR' hS hρ (Polynomial.C κ)
  have hD := mul_mem hC hMk
  set x₀ := sumN hS hρ ⟨_, hMk⟩ with hx₀
  have h1 := sumN_dt hS hD e hF
  have h2 : sumN hS hρ ⟨_, hD⟩ = polyN hS (Polynomial.C κ) * x₀ := by
    rw [show (⟨_, hD⟩ : CR (τ : ℂ) hS ρ hρ) = ⟨_, hC⟩ * ⟨_, hMk⟩ from rfl, map_mul,
      sumN_poly']
  have h3 : (derivN hS)^[e] (polyN hS (Polynomial.C κ) * x₀) =
      polyN hS (Polynomial.C κ) * (derivN hS)^[e] x₀ := dN_const_mul hS e κ x₀
  rw [h1, h2, h3, map_mul, smul_mul', smul_polyN hS]
  show expFN hS hray hτ h0S _ ∈ coefAdd BV
  intro i
  rw [map_mul, expFN_algebraMap, expNR_polyC, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul,
    smul_eq_mul]
  refine pi_pow_inv_mul_mem_BV ?_
  have hτρ : τ < ρ := by rwa [norm_real, Real.norm_of_nonneg hτ.le] at hρ
  exact two3_core hS hray hτ h0S hM (Gf := eval (PowerSeries.mk M))
    (fun t ht => by simpa only [PowerSeries.coeff_mk] using hasSum_eval hMk.1 ht.le) hτρ x₀
    (sumN_spec hS hρ ⟨_, hMk⟩) e g i

end SemialgMoments.ThmE.Analytic


namespace SemialgMoments.ThmE.Analytic

open Set Filter Topology Metric
open scoped Classical PowerSeries
open SemialgMoments.Monodromy SemialgMoments.PSEval SemialgMoments.ThmE.Concrete

/-- A variable of a polynomial family lies over a finite set `A` of undifferentiated series `G_i`:
it is a parameter, `t`, or a derivative of some `G_i`. -/
def OverA {Param : Type} (A : Finset (MSym Param ⊕ DSym Param)) : Var Param → Prop
  | Sum.inl _ => True
  | Sum.inr none => True
  | Sum.inr (some (Sum.inl s)) => Sum.inl { s with e := 0 } ∈ A
  | Sum.inr (some (Sum.inr s)) => Sum.inr { s with e := 0 } ∈ A

/-- **Lemma complexdata**, as stated: for series `G_1, …, G_l` of the form `G_{f,h}` or `D_R` with
complex coefficients there are one finite set `Σ` and one `τ > 0` such that, for every
`t₀ ∈ (0, τ)`, every polynomial in the `G_i` and their derivatives with coefficients in `ℂ[t]`
lies in `O_Σ` and its continuations span a finite-dimensional space. -/
theorem complexdata_uniform {Param : Type} (c : Param → ℂ) (A : Finset (MSym Param ⊕ DSym Param)) :
    ∃ (Sg : Set ℂ) (hSg : Sg.Finite) (τ : ℝ), 0 < τ ∧ (∀ s : ℝ, 0 < s → s < τ → (s : ℂ) ∉ Sg) ∧
      ∀ W : Fam Param, (∀ v ∈ W.vars, OverA A v) → ∀ t₀ : ℝ, 0 < t₀ → t₀ < τ →
        ∃ (ρ : ℝ) (hρ : ‖(t₀ : ℂ)‖ < ρ) (hW : fval c W ∈ CR (t₀ : ℂ) hSg ρ hρ) (m : ℕ)
          (v : Fin m → NR (t₀ : ℂ) hSg),
          sumN hSg hρ ⟨_, hW⟩ ∈ cSpan hSg v ∧
          ∀ (g : Γ Sg t₀) (x : NR (t₀ : ℂ) hSg), x ∈ cSpan hSg v → ∃ y ∈ cSpan hSg v,
            g • algebraMap (NR (t₀ : ℂ) hSg) (FN (t₀ := (t₀ : ℂ)) hSg) x =
              algebraMap (NR (t₀ : ℂ) hSg) (FN (t₀ := (t₀ : ℂ)) hSg) y := by
  have hA : AtomHyp := by
    open SemialgMoments.ThmE.Mom1 SemialgMoments.ThmE.Furst in
    exact atomHyp_of_atomHyp₁ (atomHyp₁_of_atomHyp₂ furstenbergHyp
      (atomHyp₂_of_atomHyp₃ atomHyp₃))
  have hatom : ∀ a : A, AtomData (match (a : MSym Param ⊕ DSym Param) with
      | Sum.inl s => s.series c
      | Sum.inr s => s.series c) := by
    rintro ⟨a, -⟩
    rcases a with s | s
    · exact ((hA Param c).1 { s with e := 0 } rfl).dt s.e
    · exact ((hA Param c).2 { s with e := 0 } rfl).dt s.e
  choose Sg hSg τ hτ hray H using hatom
  set Sg₀ : Set ℂ := ⋃ a, Sg a
  have hSg₀ : Sg₀.Finite := finite_iUnion hSg
  obtain ⟨τ₀, hτ₀, hτle⟩ : ∃ τ₀ > 0, ∀ a : A, τ₀ ≤ τ a := by
    by_cases hne : Nonempty A
    · exact exists_pos_le τ hτ
    · exact ⟨1, one_pos, fun a => absurd ⟨a⟩ hne⟩
  have hray' : ∀ s : ℝ, 0 < s → s < τ₀ → (s : ℂ) ∉ Sg₀ := fun s h0 h1 hs => by
    obtain ⟨a, ha⟩ := mem_iUnion.1 hs
    exact hray a s h0 (h1.trans_le (hτle a)) ha
  refine ⟨Sg₀, hSg₀, τ₀, hτ₀, hray', fun W hW t₀ h0 h1 => ?_⟩
  -- each variable is good
  have hgood : ∀ v ∈ W.vars, Good (t₀ : ℂ) hSg₀ (varVal c v) := by
    intro v hv
    have hov := hW v hv
    rcases v with p | _ | s | s
    · have := Good.poly (t₀ := (t₀ : ℂ)) (hS := hSg₀) (Polynomial.C (c p))
      rwa [Polynomial.coe_C] at this
    · have := Good.poly (t₀ := (t₀ : ℂ)) (hS := hSg₀) (Polynomial.X : Polynomial ℂ)
      rwa [Polynomial.coe_X] at this
    · let a : A := ⟨_, hov⟩
      have h := (H a t₀ h0 (h1.trans_le (hτle a))).dt (hSg a) s.e
      have h' := h.mono (hSg a) hSg₀ (subset_iUnion Sg a)
      exact h'
    · let a : A := ⟨_, hov⟩
      have h := (H a t₀ h0 (h1.trans_le (hτle a))).dt (hSg a) s.e
      have h' := h.mono (hSg a) hSg₀ (subset_iUnion Sg a)
      exact h'
  have hG : Good (t₀ : ℂ) hSg₀ (fval c W) := good_fval c W hSg₀ hgood
  obtain ⟨ρ, hρ, hf, m, v, hx, hv⟩ := hG
  have ht₀ : ((t₀ : ℝ) : ℂ) ∉ Sg₀ := hray' t₀ h0 h1
  refine ⟨ρ, hρ, hf, m, v, hx, fun g x hxv => ?_⟩
  obtain ⟨δ, hδ⟩ := exists_loop hSg₀ ht₀ g
  exact ⟨_, stable_cSpan hSg₀ hv δ hxv, hδ x⟩

end SemialgMoments.ThmE.Analytic

end
