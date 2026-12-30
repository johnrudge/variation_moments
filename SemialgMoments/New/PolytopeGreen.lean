module

public import SemialgMoments.New.PolytopeGreenFiber

/-!
# Green reduction of polytope pairs to one variable, in all dimensions

Let `Ω ⊆ ℝⁿ` be bounded and polyhedral over the real algebraic numbers (`IsPolyhedral`), let
`φ = F ∘ ℓ` with `F ∈ ℚ̄[X]` and `ℓ` a complex affine form with coefficients in `ℚ̄`, and let
`G ∈ ℚ̄[x₁, …, xₙ]`.  Then `m ↦ ∫_Ω φ^m G` is the moment sequence of a semialgebraic pair in
dimensions `≤ 1` (`rep_all`, `polytopeTerm_rep`).

Induction on `n`.  For `n ≥ 2`: if `ℓ = c + ∑ α_j x_j`, the vector field
`D = α_j ∂_i − α_i ∂_j` kills `φ`, every monomial is `D` of a polynomial modulo monomials of
lower `x_j`-degree, and `∫_Ω ∂_i (φ^m G)` is a signed sum of integrals of `φ^m G` restricted to
graphs `x_i = a(x')` of real algebraic affine forms over bounded polyhedral subsets of `ℝⁿ⁻¹`
(`integral_pderiv_polyhedral`), which are of the same type in dimension `n - 1`.
-/

open MeasureTheory Set Filter Topology Polynomial
open OAI.NumberTheory.Transcendence

@[expose] public section
noncomputable section

namespace SemialgMoments.Polytope

open Problem26 Planar

/-! ## Polynomials with algebraic coefficients -/

theorem qbarCoeffs_iff_mem_range {n : ℕ} {P : MvPolynomial (Fin n) ℂ} :
    QbarCoeffs P ↔ P ∈ (MvPolynomial.map (algebraMap KZ.Qbar ℂ) :
      MvPolynomial (Fin n) KZ.Qbar →+* MvPolynomial (Fin n) ℂ).range := by
  constructor
  · intro h
    refine RingHom.mem_range.2 (MvPolynomial.mem_range_map_iff_coeffs_subset.2 ?_)
    intro c hc
    obtain ⟨u, -, rfl⟩ := MvPolynomial.mem_coeffs_iff.1 hc
    exact ⟨⟨_, h u⟩, rfl⟩
  · rintro ⟨Q, rfl⟩ u
    rw [MvPolynomial.coeff_map]
    exact (MvPolynomial.coeff u Q).2

theorem qbarCoeffs_C {n : ℕ} {c : ℂ} (hc : c ∈ KZ.Qbar) :
    QbarCoeffs (MvPolynomial.C c : MvPolynomial (Fin n) ℂ) :=
  qbarCoeffs_iff_mem_range.2 ⟨MvPolynomial.C ⟨c, hc⟩, by simp⟩

theorem qbarCoeffs_X {n : ℕ} (j : Fin n) :
    QbarCoeffs (MvPolynomial.X j : MvPolynomial (Fin n) ℂ) :=
  qbarCoeffs_iff_mem_range.2 ⟨MvPolynomial.X j, by simp⟩

theorem qbarCoeffs_monomial {n : ℕ} (u : Fin n →₀ ℕ) :
    QbarCoeffs (MvPolynomial.monomial u (1 : ℂ)) :=
  qbarCoeffs_iff_mem_range.2 ⟨MvPolynomial.monomial u 1, by simp⟩

/-- Restriction of a polynomial over `ℚ̄` to the graph `x_i = a(x')` of a real algebraic affine
form. -/
theorem exists_restrict {n : ℕ} {G : MvPolynomial (Fin (n + 1)) ℂ} (hG : QbarCoeffs G)
    (i : Fin (n + 1)) {a : (Fin n → ℝ) → ℝ} (ha : RAff a) :
    ∃ G' : MvPolynomial (Fin n) ℂ, QbarCoeffs G' ∧ ∀ x : Fin n → ℝ,
      MvPolynomial.eval (fun j => (x j : ℂ)) G' =
        MvPolynomial.eval (fun j => ((i.insertNth (a x) x : Fin (n + 1) → ℝ) j : ℂ)) G := by
  obtain ⟨c, l, hc, hl, hal⟩ := ha
  set A : MvPolynomial (Fin n) ℂ :=
    MvPolynomial.C (c : ℂ) + ∑ j, MvPolynomial.C (l j : ℂ) * MvPolynomial.X j with hA
  set B : Fin (n + 1) → MvPolynomial (Fin n) ℂ :=
    fun j => (i.insertNth A (fun j' => MvPolynomial.X j') : Fin (n + 1) → _) j with hB
  set R := (MvPolynomial.map (algebraMap KZ.Qbar ℂ) :
      MvPolynomial (Fin n) KZ.Qbar →+* MvPolynomial (Fin n) ℂ).range with hR
  have hAR : A ∈ R := add_mem (qbarCoeffs_iff_mem_range.1 (qbarCoeffs_C hc))
    (sum_mem fun j _ => mul_mem (qbarCoeffs_iff_mem_range.1 (qbarCoeffs_C (hl j)))
      (qbarCoeffs_iff_mem_range.1 (qbarCoeffs_X j)))
  have hBR : ∀ j, B j ∈ R := by
    intro j
    induction j using Fin.succAboveCases i with
    | x => simp only [hB, Fin.insertNth_apply_same]; exact hAR
    | p j =>
      simp only [hB, Fin.insertNth_apply_succAbove]
      exact qbarCoeffs_iff_mem_range.1 (qbarCoeffs_X j)
  have hBe : ∀ (x : Fin n → ℝ) j, MvPolynomial.eval (fun j => (x j : ℂ)) (B j) =
      ((i.insertNth (a x) x : Fin (n + 1) → ℝ) j : ℂ) := by
    intro x j
    induction j using Fin.succAboveCases i with
    | x => simp [hB, hA, hal]
    | p j => simp [hB]
  refine ⟨∑ u ∈ G.support, MvPolynomial.C (MvPolynomial.coeff u G) * ∏ j, B j ^ u j,
    qbarCoeffs_iff_mem_range.2 (sum_mem fun u _ =>
      mul_mem (qbarCoeffs_iff_mem_range.1 (qbarCoeffs_C (hG u)))
        (prod_mem fun j _ => pow_mem (hBR j) _)), fun x => ?_⟩
  rw [MvPolynomial.eval_eq' _ G, map_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  simp only [map_mul, map_prod, map_pow, MvPolynomial.eval_C, hBe]

theorem continuous_evalC {n : ℕ} (G : MvPolynomial (Fin n) ℂ) :
    Continuous fun x : Fin n → ℝ => MvPolynomial.eval (fun j => (x j : ℂ)) G := by
  simp only [MvPolynomial.eval_eq']
  fun_prop

theorem sa_evalC {n : ℕ} {G : MvPolynomial (Fin n) ℂ} (hG : QbarCoeffs G) :
    Geo.SA ∅ fun x : Fin n → ℝ => MvPolynomial.eval (fun j => (x j : ℂ)) G := by
  obtain ⟨co, hco⟩ : ∃ co : (Fin n →₀ ℕ) → ℂ, co = fun u => MvPolynomial.coeff u G := ⟨_, rfl⟩
  have h3 : ∀ u, Geo.SA ∅ (fun _ : Fin n → ℝ => co u) := fun u => by
    rw [hco]; exact sa_qbar (hG u)
  have e : (fun x : Fin n → ℝ => MvPolynomial.eval (fun j => (x j : ℂ)) G) =
      fun x => ∑ u ∈ G.support, co u * ∏ j, (x j : ℂ) ^ u j := by
    funext x; rw [MvPolynomial.eval_eq', hco]
  rw [e]
  sadef

theorem hasDerivAt_eval_insertNth {n : ℕ} (i : Fin (n + 1)) (x : Fin n → ℝ)
    (G : MvPolynomial (Fin (n + 1)) ℂ) (t : ℝ) :
    HasDerivAt (fun t : ℝ => MvPolynomial.eval (fun j => ((i.insertNth t x : Fin (n + 1) → ℝ) j : ℂ)) G)
      (MvPolynomial.eval (fun j => ((i.insertNth t x : Fin (n + 1) → ℝ) j : ℂ)) (MvPolynomial.pderiv i G)) t := by
  classical
  induction G using MvPolynomial.induction_on with
  | C c => simpa using hasDerivAt_const t c
  | add p q hp hq =>
    simp only [map_add]
    exact hp.fun_add hq
  | mul_X p j hp =>
    have hj : HasDerivAt (fun t : ℝ => ((i.insertNth t x : Fin (n + 1) → ℝ) j : ℂ))
        (if j = i then 1 else 0) t := by
      by_cases h : j = i
      · subst h; simpa using hasDerivAt_ofReal t
      · obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq h
        simpa [h] using hasDerivAt_const t ((x j' : ℝ) : ℂ)
    have := hp.mul hj
    simp only [map_mul, MvPolynomial.eval_X, Derivation.leibniz, MvPolynomial.pderiv_X,
      smul_eq_mul, map_add]
    convert this using 1
    by_cases h : j = i
    · subst h; simp; ring
    · simp [h, mul_comm]

/-! ## The induction -/

/-- The statement in dimension `n`. -/
def Rep (n : ℕ) : Prop :=
  ∀ (Ω : Set (Fin n → ℝ)) (F : ℂ[X]) (ℓ : (Fin n → ℝ) → ℂ) (G : MvPolynomial (Fin n) ℂ),
    IsPolyhedral Ω → Bornology.IsBounded Ω → (∀ j, F.coeff j ∈ KZ.Qbar) → QAff ℓ →
    QbarCoeffs G →
    OneVarRep (fun m => ∫ x in Ω, F.eval (ℓ x) ^ m * MvPolynomial.eval (fun j => (x j : ℂ)) G)

theorem sa_obsAff {n : ℕ} {F : ℂ[X]} (hF : ∀ j, F.coeff j ∈ KZ.Qbar) {ℓ : (Fin n → ℝ) → ℂ}
    (hℓ : QAff ℓ) : Geo.SA ∅ fun x => F.eval (ℓ x) := by
  have h1 := hℓ.sa
  have h3 : ∀ j, Geo.SA ∅ (fun _ : Fin n → ℝ => F.coeff j) := fun j => sa_qbar (hF j)
  simp only [Polynomial.eval_eq_sum_range]
  sadef

theorem continuous_obsAff {n : ℕ} (F : ℂ[X]) {ℓ : (Fin n → ℝ) → ℂ} (hℓ : QAff ℓ) :
    Continuous fun x => F.eval (ℓ x) := F.continuous.comp hℓ.continuous

/-- Dimensions `≤ 1`: the term is itself a term of a one-variable pair. -/
theorem rep_base {n : ℕ} (hn : n ≤ 1) : Rep n := by
  classical
  intro Ω F ℓ G hΩ hb hF hℓ hG
  have hcm : ∀ m : ℕ, Continuous fun x : Fin n → ℝ =>
      F.eval (ℓ x) ^ m * MvPolynomial.eval (fun j => (x j : ℂ)) G := fun m => by
    have := continuous_evalC G
    have := continuous_obsAff F hℓ
    fun_prop
  have e : ∀ (m : ℕ) (x : Fin n → ℝ), F.eval (ℓ x) ^ m *
      (if x ∈ Ω then MvPolynomial.eval (fun j => (x j : ℂ)) G else 0) =
      Ω.indicator (fun x => F.eval (ℓ x) ^ m * MvPolynomial.eval (fun j => (x j : ℂ)) G) x := by
    intro m x
    by_cases hx : x ∈ Ω
    · rw [Set.indicator_of_mem hx, ite_eq_left hx]
    · rw [Set.indicator_of_notMem hx, ite_eq_right hx, mul_zero]
  refine (OneVarRep.of_term ⟨n, fun x => F.eval (ℓ x),
    fun x => if x ∈ Ω then MvPolynomial.eval (fun j => (x j : ℂ)) G else 0, hn,
    semialgFun_iff.2 (sa_obsAff hF hℓ), semialgFun_iff.2 ?_, fun m => ?_⟩).congr fun m => ?_
  · have h1 := hΩ.sa
    have h2 := sa_evalC hG
    sadef
  · have := (integrable_indicator_iff hΩ.measurableSet).2 (integrableOn_of_bounded hb (hcm m))
    exact this.congr (Eventually.of_forall fun x => (e m x).symm)
  · simp only [Term.moment]
    rw [← integral_indicator hΩ.measurableSet]
    exact integral_congr_ae (Eventually.of_forall fun x => e m x)

/-- **The fibre step**: `m ↦ ∫_Ω ∂_i (φ^m G)` is a one-variable moment sequence, given the
statement in one dimension less. -/
theorem rep_pderiv {n : ℕ} (IH : Rep n) {Ω : Set (Fin (n + 1) → ℝ)} (hΩ : IsPolyhedral Ω)
    (hb : Bornology.IsBounded Ω) {F : ℂ[X]} (hF : ∀ j, F.coeff j ∈ KZ.Qbar)
    {ℓ : (Fin (n + 1) → ℝ) → ℂ} (hℓ : QAff ℓ) (i : Fin (n + 1)) {α : ℂ}
    {ℓ₀ : (Fin n → ℝ) → ℂ} (hℓ₀ : QAff ℓ₀) (hα : α ∈ KZ.Qbar)
    (hsplit : ∀ (t : ℝ) (x : Fin n → ℝ), ℓ (i.insertNth t x) = ℓ₀ x + α * (t : ℂ))
    {G : MvPolynomial (Fin (n + 1)) ℂ} (hG : QbarCoeffs G) :
    OneVarRep (fun m => ∫ y in Ω,
      ((m : ℂ) * F.eval (ℓ y) ^ (m - 1) * ((derivative F).eval (ℓ y) * α)) *
        MvPolynomial.eval (fun j => (y j : ℂ)) G +
      F.eval (ℓ y) ^ m * MvPolynomial.eval (fun j => (y j : ℂ)) (MvPolynomial.pderiv i G)) := by
  obtain ⟨K, a, AL, AR, ha, hAL, hAR, hint⟩ := integral_pderiv_polyhedral hΩ hb i
  have hℓk : ∀ k, QAff fun x => ℓ (i.insertNth (a k x) x) := fun k =>
    (hℓ₀.add ((ha k).toQAff.const_mul hα)).congr fun x => hsplit _ _
  choose G' hG' hGe using fun k => exists_restrict hG i (ha k)
  have hφc := continuous_obsAff F hℓ
  have hGc := continuous_evalC G
  have hdGc := continuous_evalC (MvPolynomial.pderiv i G)
  have hdφc : Continuous fun y => (derivative F).eval (ℓ y) :=
    (derivative F).continuous.comp hℓ.continuous
  refine (OneVarRep.sum Finset.univ fun k _ =>
    (IH (AL k) F _ (G' k) (hAL k).1 (hAL k).2 hF (hℓk k) (hG' k)).sub
      (IH (AR k) F _ (G' k) (hAR k).1 (hAR k).2 hF (hℓk k) (hG' k))).congr fun m => ?_
  rw [hint (fun y => F.eval (ℓ y) ^ m * MvPolynomial.eval (fun j => (y j : ℂ)) G) _
    (by fun_prop) (by fun_prop) ?_]
  · simp only [hGe]
  · intro x t
    have hz : HasDerivAt (fun t : ℝ => ℓ (i.insertNth t x)) α t := by
      simp only [hsplit]
      simpa using ((hasDerivAt_ofReal t).const_mul α).const_add (ℓ₀ x)
    have hφ : HasDerivAt (fun t : ℝ => F.eval (ℓ (i.insertNth t x)))
        ((derivative F).eval (ℓ (i.insertNth t x)) * α) t := by
      have := (F.hasDerivAt (ℓ (i.insertNth t x))).scomp t hz
      simpa [Function.comp_def, mul_comm] using this
    have := (hφ.fun_pow m).fun_mul (hasDerivAt_eval_insertNth i x G t)
    simpa using this

theorem aff_split {n : ℕ} (c : ℂ) (α : Fin (n + 1) → ℂ) (i : Fin (n + 1)) (t : ℝ)
    (x : Fin n → ℝ) :
    c + ∑ j, α j * (((i.insertNth t x : Fin (n + 1) → ℝ) j : ℝ) : ℂ) =
      (c + ∑ j, α (i.succAbove j) * (x j : ℂ)) + α i * (t : ℂ) := by
  rw [Fin.sum_univ_succAbove _ i]
  simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
  ring

theorem pderiv_mon_same {n : ℕ} (u : Fin n →₀ ℕ) (i : Fin n) :
    MvPolynomial.pderiv i (MvPolynomial.monomial (u + Finsupp.single i 1) (1 : ℂ)) =
      MvPolynomial.C ((u i : ℂ) + 1) * MvPolynomial.monomial u 1 := by
  rw [MvPolynomial.pderiv_monomial, MvPolynomial.C_mul_monomial]
  simp

theorem pderiv_mon_ne {n : ℕ} (u : Fin n →₀ ℕ) {i j : Fin n} (h : i ≠ j) :
    MvPolynomial.pderiv j (MvPolynomial.monomial (u + Finsupp.single i 1) (1 : ℂ)) =
      MvPolynomial.C (u j : ℂ) *
        MvPolynomial.monomial (u + Finsupp.single i 1 - Finsupp.single j 1) 1 := by
  rw [MvPolynomial.pderiv_monomial, MvPolynomial.C_mul_monomial]
  simp [h]

/-- **The induction step**: from dimension `n + 1` to dimension `n + 2`. -/
theorem rep_step {n : ℕ} (IH : Rep (n + 1)) : Rep (n + 2) := by
  intro Ω F ℓ G hΩ hb hF hℓ hG
  obtain ⟨c, α, hc, hα, hℓe⟩ := id hℓ
  have hφc := continuous_obsAff F hℓ
  have hdφc : Continuous fun y => (derivative F).eval (ℓ y) :=
    (derivative F).continuous.comp hℓ.continuous
  have hPc := fun P : MvPolynomial (Fin (n + 2)) ℂ => continuous_evalC P
  have I : ∀ {h : (Fin (n + 2) → ℝ) → ℂ}, Continuous h → IntegrableOn h Ω :=
    fun hh => integrableOn_of_bounded hb hh
  have natQ : ∀ k : ℕ, ((k : ℂ)) ∈ KZ.Qbar := fun k => natCast_mem _ k
  have RF : ∀ (i : Fin (n + 2)) (P : MvPolynomial (Fin (n + 2)) ℂ), QbarCoeffs P →
      OneVarRep (fun m => ∫ y in Ω,
        ((m : ℂ) * F.eval (ℓ y) ^ (m - 1) * ((derivative F).eval (ℓ y) * α i)) *
          MvPolynomial.eval (fun j => (y j : ℂ)) P +
        F.eval (ℓ y) ^ m *
          MvPolynomial.eval (fun j => (y j : ℂ)) (MvPolynomial.pderiv i P)) := fun i P hP =>
    rep_pderiv IH hΩ hb hF hℓ i (ℓ₀ := fun x => c + ∑ j, α (i.succAbove j) * (x j : ℂ))
      ⟨c, _, hc, fun j => hα _, fun x => rfl⟩ (hα i)
      (fun t x => by rw [hℓe]; exact aff_split c α i t x) hP
  have hRc : ∀ (i : Fin (n + 2)) (P : MvPolynomial (Fin (n + 2)) ℂ) (m : ℕ),
      Continuous fun y : Fin (n + 2) → ℝ =>
        ((m : ℂ) * F.eval (ℓ y) ^ (m - 1) * ((derivative F).eval (ℓ y) * α i)) *
          MvPolynomial.eval (fun j => (y j : ℂ)) P +
        F.eval (ℓ y) ^ m *
          MvPolynomial.eval (fun j => (y j : ℂ)) (MvPolynomial.pderiv i P) := fun i P m => by
    have h1 := hPc P
    have h2 := hPc (MvPolynomial.pderiv i P)
    fun_prop
  have hMc : ∀ (u : Fin (n + 2) →₀ ℕ) (m : ℕ), Continuous fun y : Fin (n + 2) → ℝ =>
      F.eval (ℓ y) ^ m *
        MvPolynomial.eval (fun j => (y j : ℂ)) (MvPolynomial.monomial u (1 : ℂ)) := fun u m => by
    have h1 := hPc (MvPolynomial.monomial u (1 : ℂ))
    fun_prop
  have mon : ∀ u : Fin (n + 2) →₀ ℕ, OneVarRep (fun m => ∫ y in Ω, F.eval (ℓ y) ^ m *
      MvPolynomial.eval (fun j => (y j : ℂ)) (MvPolynomial.monomial u (1 : ℂ))) := by
    by_cases h0 : ∃ j, α j = 0
    · -- `φ` does not depend on `x_j`
      obtain ⟨j, hj⟩ := h0
      intro u
      have hne : (u j : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (u j)
      have hcst : ((u j : ℂ) + 1)⁻¹ ∈ KZ.Qbar := inv_mem (add_mem (natQ _) (one_mem _))
      refine ((RF j _ (qbarCoeffs_monomial (u + Finsupp.single j 1))).const_mul hcst).congr
        fun m => ?_
      rw [← integral_const_mul]
      refine setIntegral_congr_fun hΩ.measurableSet fun y _ => ?_
      simp only [hj, mul_zero, zero_mul, zero_add, pderiv_mon_same, map_mul, MvPolynomial.eval_C]
      field_simp
    · push Not at h0
      have hij : (0 : Fin (n + 2)) ≠ 1 := by simp
      have step : ∀ u : Fin (n + 2) →₀ ℕ,
          OneVarRep (fun m => (u 1 : ℂ) * ∫ y in Ω, F.eval (ℓ y) ^ m *
            MvPolynomial.eval (fun j => (y j : ℂ))
              (MvPolynomial.monomial (u + Finsupp.single 0 1 - Finsupp.single 1 1) (1 : ℂ))) →
          OneVarRep (fun m => ∫ y in Ω, F.eval (ℓ y) ^ m *
            MvPolynomial.eval (fun j => (y j : ℂ)) (MvPolynomial.monomial u (1 : ℂ))) := by
        intro u ih
        have hne : (u 0 : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (u 0)
        have hα1 := h0 1
        have hcst : (α 1 * ((u 0 : ℂ) + 1))⁻¹ ∈ KZ.Qbar :=
          inv_mem (mul_mem (hα 1) (add_mem (natQ _) (one_mem _)))
        have hQ := qbarCoeffs_monomial (u + Finsupp.single (0 : Fin (n + 2)) 1)
        refine (((((RF 0 _ hQ).const_mul (hα 1)).sub ((RF 1 _ hQ).const_mul (hα 0))).add
          (ih.const_mul (hα 0))).const_mul hcst).congr fun m => ?_
        have c1 := (I (hRc 0 (MvPolynomial.monomial (u + Finsupp.single 0 1) 1) m)).const_mul (α 1)
        have c2 := (I (hRc 1 (MvPolynomial.monomial (u + Finsupp.single 0 1) 1) m)).const_mul (α 0)
        have hm := hMc (u + Finsupp.single 0 1 - Finsupp.single 1 1) m
        have c3 : IntegrableOn (fun y : Fin (n + 2) → ℝ => α 0 * ((u 1 : ℂ) * (F.eval (ℓ y) ^ m *
            MvPolynomial.eval (fun j => (y j : ℂ))
              (MvPolynomial.monomial (u + Finsupp.single 0 1 - Finsupp.single 1 1) (1 : ℂ))))) Ω :=
          I (by fun_prop)
        have e1 := integral_sub c1 c2
        have e2 := integral_add (c1.sub c2) c3
        simp only [Pi.sub_apply, integral_const_mul] at e1 e2
        rw [← e1, ← e2, ← integral_const_mul]
        refine setIntegral_congr_fun hΩ.measurableSet fun y _ => ?_
        simp only [pderiv_mon_same, pderiv_mon_ne u hij, map_mul, MvPolynomial.eval_C]
        field_simp
        ring
      have main : ∀ (b : ℕ) (u : Fin (n + 2) →₀ ℕ), u 1 = b →
          OneVarRep (fun m => ∫ y in Ω, F.eval (ℓ y) ^ m *
            MvPolynomial.eval (fun j => (y j : ℂ)) (MvPolynomial.monomial u (1 : ℂ))) := by
        intro b
        induction b with
        | zero =>
          intro u hu
          exact step u (OneVarRep.zero.congr fun m => by simp [hu])
        | succ b ih =>
          intro u hu
          refine step u ((ih (u + Finsupp.single 0 1 - Finsupp.single 1 1) ?_).const_mul
            (natQ (u 1)))
          simp [hu]
      exact fun u => main _ u rfl
  refine (OneVarRep.sum G.support fun u _ => (mon u).const_mul (hG u)).congr fun m => ?_
  simp only [← integral_const_mul]
  rw [← integral_finsetSum]
  · refine setIntegral_congr_fun hΩ.measurableSet fun y _ => ?_
    have hGe : MvPolynomial.eval (fun j => (y j : ℂ)) G = ∑ u ∈ G.support,
        MvPolynomial.coeff u G *
          MvPolynomial.eval (fun j => (y j : ℂ)) (MvPolynomial.monomial u (1 : ℂ)) := by
      conv_lhs => rw [← MvPolynomial.support_sum_monomial_coeff G]
      rw [map_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [MvPolynomial.eval_monomial, MvPolynomial.eval_monomial, one_mul]
    rw [hGe, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    ring
  · intro u _
    exact (I (hMc u m)).const_mul _

/-- **Bounded polyhedral sets in every dimension**: the moments `∫_Ω F(ℓ)^m G` are the moments
of a semialgebraic pair in dimensions `≤ 1`. -/
theorem rep_all : ∀ n : ℕ, Rep n
  | 0 => rep_base (by omega)
  | 1 => rep_base le_rfl
  | n + 2 => rep_step (rep_all (n + 1))

/-- A **polytope term** (any dimension `n`): density a polynomial over `ℚ̄` times the indicator
of a bounded polyhedral set `Ω` over the real algebraic numbers, observable
`F(c + ∑ α_j x_j)` on `Ω` with `F ∈ ℚ̄[X]`, `c, α_j ∈ ℚ̄`. -/
def PolytopeTerm {n : ℕ} (f g : (Fin n → ℝ) → ℂ) : Prop :=
  ∃ (Ω : Set (Fin n → ℝ)) (F : ℂ[X]) (c : ℂ) (α : Fin n → ℂ) (P : MvPolynomial (Fin n) ℂ),
    IsPolyhedral Ω ∧ Bornology.IsBounded Ω ∧ (∀ j, F.coeff j ∈ KZ.Qbar) ∧ c ∈ KZ.Qbar ∧
    (∀ j, α j ∈ KZ.Qbar) ∧ QbarCoeffs P ∧
    (∀ v ∈ Ω, f v = F.eval (c + ∑ j, α j * (v j : ℂ))) ∧
    (∀ v ∈ Ω, g v = MvPolynomial.eval (fun j => (v j : ℂ)) P) ∧ ∀ v, v ∉ Ω → g v = 0

/-- **Green reduction of a polytope term.** -/
theorem polytopeTerm_rep {n : ℕ} {f g : (Fin n → ℝ) → ℂ} (h : PolytopeTerm f g) :
    OneVarRep (fun m => ∫ v, f v ^ m * g v) := by
  obtain ⟨Ω, F, c, α, P, hΩ, hb, hF, hc, hα, hP, hf, hg, hg0⟩ := h
  refine (rep_all n Ω F (fun v => c + ∑ j, α j * (v j : ℂ)) P hΩ hb hF
    ⟨c, α, hc, hα, fun _ => rfl⟩ hP).congr fun m => ?_
  rw [← integral_indicator hΩ.measurableSet]
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  by_cases hv : v ∈ Ω
  · simp only [Set.indicator_of_mem hv]
    rw [hf v hv, hg v hv]
  · simp only [Set.indicator_of_notMem hv]
    rw [hg0 v hv, mul_zero]

/-- **Reduction to one variable.**  A semialgebraic pair each of whose terms is of dimension
`≤ 1`, a planar term (`Planar.PlanarTerm`) or a polytope term has the moments of a pair in
dimensions `≤ 1`. -/
theorem exists_oneVar_of_polytope (P : SemialgPair)
    (h : ∀ i, P.N i ≤ 1 ∨ PlanarTerm (P.f i) (P.g i) ∨ PolytopeTerm (P.f i) (P.g i)) :
    ∃ P₁ : SemialgPair, (∀ i, P₁.N i ≤ 1) ∧ P₁.moment = P.moment := by
  refine (OneVarRep.sum Finset.univ fun i _ => ?_).congr fun m => rfl
  rcases h i with h | h | h
  · exact OneVarRep.of_pair P i h
  · exact planarTerm_rep h
  · exact polytopeTerm_rep h

end SemialgMoments.Polytope

end
end
