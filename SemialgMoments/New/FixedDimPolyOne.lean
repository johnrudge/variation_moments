module

public import SemialgMoments.New.BridgeTwo
public import SemialgMoments.New.ConseqBase
public import SemialgMoments.New.AlgGen3

/-!
# The fixed-dimension claim, second row: the cases that are proved

The second row of the table in the fixed-dimension claim concerns bounded semialgebraic domains with
polynomial densities and polynomial observables, and asserts `M*_m ∈ π𝒮_{n-2}`; for
`n = 1` this means `M*_m = 0`.

* `algebraic_momentStar`: if `H` is algebraic then so is `H_*` (for every pair).
* `momentStar_eq_sum_of_dichotomy`: `M*_m` when every observable is constant or has null fibres.
* `momentStar_eq_zero_of_polytopeData`: **the second row for polytope domains, in every
  dimension**, in the strong form `M*_m = 0`.  No arithmetic hypothesis on the coefficients.
* `exists_polytope_ae_eq_of_semialg_one`: a bounded semialgebraic subset of the line is, up to a
  null set, a finite union of segments.
* `fixedDimensionPoly_one`: **the case `n = 1` of `FixedDimensionPolyStatement`**, unconditionally.
* `fixedDimensionPolyStatement_iff`: hence the second row is equivalent to its cases `n ≥ 2`.

The proofs do not cut the data at a level of the observable: they reduce to Theorem 1.10 (ii)
(`alg_ii_family`), which is why they give `0` and not only `π𝒮_{n-2}`.
-/

@[expose] public section
noncomputable section

namespace SemialgMoments

open MeasureTheory Problem26 Set

theorem ite_pos' {α : Sort*} {p : Prop} [Decidable p] (h : p) {a b : α} :
    (if p then a else b) = a := by simp [h]

theorem ite_neg' {α : Sort*} {p : Prop} [Decidable p] (h : ¬ p) {a b : α} :
    (if p then a else b) = b := by simp [h]

/-! ## `H` algebraic implies `H_*` algebraic -/

theorem momentStar_eq_sub_sum (P : SemialgPair) (m : ℕ) :
    P.momentStar m
      = P.moment m - ∑ a ∈ (mass_support_finite P).toFinset, P.mass {a} * a ^ m := by
  rw [SemialgPair.momentStar, finsum_eq_sum_of_support_subset]
  intro a ha
  simp only [Function.mem_support] at ha
  simp only [Set.Finite.coe_toFinset, Set.mem_ofPred_eq]
  exact fun h0 => ha (by rw [h0, zero_mul])

/-- **If `H` is algebraic then so is `H_*`**: removing the finitely many point masses changes the
generating function by a rational function. -/
theorem algebraic_momentStar (P : SemialgPair) (h : P.AlgebraicGerm) :
    IsAlgebraic (Polynomial ℂ) (PowerSeries.mk P.momentStar) := by
  have h1 := alg_sub_atomic (mass_support_finite P).toFinset (fun a => P.mass {a}) h
  have h2 : P.momentStar = fun m => P.moment m
      - ∑ a ∈ (mass_support_finite P).toFinset, P.mass {a} * a ^ m :=
    funext fun m => momentStar_eq_sub_sum P m
  rw [h2]
  exact h1

/-! ## Observables which are constant or have null fibres -/

/-- If each observable is either constant or has null fibres, then `M*_m` is the sum of the
moments of the terms with a non-constant observable. -/
theorem momentStar_eq_sum_of_dichotomy (P : SemialgPair) (cst : Fin P.r → Prop)
    [DecidablePred cst] (c : Fin P.r → ℂ) (hc : ∀ i, cst i → ∀ x, P.f i x = c i)
    (hn : ∀ i, ¬ cst i → ∀ a, volume (P.f i ⁻¹' {a}) = 0) (m : ℕ) :
    P.momentStar m = ∑ i, if cst i then 0 else ∫ x, P.f i x ^ m * P.g i x := by
  classical
  have hmass : ∀ a, P.mass {a} = ∑ i, if cst i ∧ c i = a then ∫ x, P.g i x else 0 := by
    intro a
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : cst i
    · by_cases ha : c i = a
      · have : P.f i ⁻¹' {a} = univ := by
          ext x; simp [hc i hi x, ha]
        rw [ite_pos' ⟨hi, ha⟩, this, Measure.restrict_univ]
      · have : P.f i ⁻¹' {a} = ∅ := by
          ext x; simp [hc i hi x, ha]
        rw [ite_neg' (fun h => ha h.2), this, Measure.restrict_empty, integral_zero_measure]
    · rw [ite_neg' (fun h => hi h.1)]
      exact setIntegral_measure_zero _ (hn i hi a)
  have hfin : ∑ᶠ a : ℂ, P.mass {a} * a ^ m
      = ∑ i, if cst i then (∫ x, P.g i x) * c i ^ m else 0 := by
    have hterm : ∀ a : ℂ, P.mass {a} * a ^ m
        = ∑ i, if cst i ∧ c i = a then (∫ x, P.g i x) * c i ^ m else 0 := by
      intro a
      rw [hmass a, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases h : cst i ∧ c i = a
      · rw [ite_pos' h, ite_pos' h, h.2]
      · rw [ite_neg' h, ite_neg' h, zero_mul]
    rw [finsum_eq_sum_of_support_subset (s := Finset.univ.image c)]
    · simp_rw [hterm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : cst i
      · simp only [hi, true_and, ite_true]
        rw [Finset.sum_ite_eq]
        simp
      · simp [hi]
    · intro a ha
      simp only [Function.mem_support] at ha
      by_contra hna
      refine ha ?_
      rw [hterm a]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [ite_neg']
      rintro ⟨-, rfl⟩
      exact hna (by simp)
  rw [SemialgPair.momentStar, hfin, SemialgPair.moment, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : cst i
  · rw [ite_pos' hi, ite_pos' hi]
    have : (fun x => P.f i x ^ m * P.g i x) = fun x => c i ^ m * P.g i x := by
      funext x; rw [hc i hi x]
    rw [this, integral_const_mul]
    ring
  · rw [ite_neg' hi, ite_neg' hi, sub_zero]

/-! ## Polytope domains -/

/-- Polynomial data on polytopes: each term is a polynomial density on a finite union of
polytopes (or on a null set), with a polynomial observable.  The density is only required to
agree almost everywhere with the polynomial on the domain.  Nothing is assumed about the
coefficients. -/
def SemialgPair.IsPolytopeData (P : SemialgPair) : Prop :=
  ∀ i, ∃ (A : Set (Fin (P.N i) → ℝ)) (f h : MvPolynomial (Fin (P.N i)) ℂ),
    (IsPolytopeUnion A ∨ volume A = 0) ∧ P.f i = evR f ∧
      P.g i =ᵐ[volume] A.indicator (evR h)

theorem evR_C {n : ℕ} (c : ℂ) (x : Fin n → ℝ) : evR (MvPolynomial.C c) x = c := by
  simp [evR]

theorem volume_evR_fibre {n : ℕ} {f : MvPolynomial (Fin n) ℂ}
    (hf : ∀ c, f ≠ MvPolynomial.C c) (a : ℂ) : volume (evR f ⁻¹' {a}) = 0 := by
  have h4 := ae_evR_ne_zero (f := f - MvPolynomial.C a) (sub_ne_zero.2 (hf a))
  rw [ae_iff] at h4
  refine measure_mono_null (fun x hx => ?_) h4
  have hx : evR f x = a := hx
  simp only [mem_ofPred_eq, not_not]
  simp only [evR, map_sub, MvPolynomial.eval_C] at hx ⊢
  rw [hx, sub_self]

/-- **The fixed-dimension claim, second row, for polytope domains: `M*_m = 0` in every dimension.**
If the transform of polynomial data on polytopes is algebraic, then every moment, after removal of
the point masses (which come from the terms with a constant observable), vanishes.  This is
Theorem 1.10 (ii) for sums over polytopes, combined with the removal of the atoms. -/
theorem momentStar_eq_zero_of_polytopeData (P : SemialgPair) (hP : P.IsPolytopeData)
    (halg : P.AlgebraicGerm) (m : ℕ) : P.momentStar m = 0 := by
  classical
  choose A F H hA hf hg using hP
  let cst : Fin P.r → Prop := fun i => ∃ c, F i = MvPolynomial.C c
  let c : Fin P.r → ℂ := fun i => if h : cst i then h.choose else 0
  have hc : ∀ i, cst i → ∀ x, P.f i x = c i := by
    intro i hi x
    have h1 : F i = MvPolynomial.C (c i) := by
      have := hi.choose_spec
      simpa [c, hi] using this
    rw [hf i, h1, evR_C]
  have hn : ∀ i, ¬ cst i → ∀ a, volume (P.f i ⁻¹' {a}) = 0 := by
    intro i hi a
    rw [hf i]
    exact volume_evR_fibre (fun c hc => hi ⟨c, hc⟩) a
  have hI : ∀ i (k : ℕ), ∫ x, P.f i x ^ k * P.g i x
      = if IsPolytopeUnion (A i) then ∫ x in A i, evR (F i) x ^ k * evR (H i) x else 0 := by
    intro i k
    have h1 : (fun x => P.f i x ^ k * P.g i x)
        =ᵐ[volume] fun x => evR (F i) x ^ k * (A i).indicator (evR (H i)) x :=
      (hg i).mono fun x hx => by simp only [hf i, hx]
    rw [integral_congr_ae h1]
    by_cases hp : IsPolytopeUnion (A i)
    · rw [ite_pos' hp, ← integral_indicator hp.isCompact.isClosed.measurableSet]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      exact (Set.indicator_mul_right (A i) (fun x => evR (F i) x ^ k) (evR (H i))).symm
    · rw [ite_neg' hp]
      have hv : volume (A i) = 0 := (hA i).resolve_left hp
      have h2 : (fun x => evR (F i) x ^ k * (A i).indicator (evR (H i)) x) =ᵐ[volume] 0 := by
        filter_upwards [measure_eq_zero_iff_ae_notMem.1 hv] with x hx
        rw [Set.indicator_of_notMem hx, mul_zero]
        rfl
      rw [integral_congr_ae h2]
      simp
  have hstar : ∀ k, P.momentStar k = ∑ i, if ¬ cst i ∧ IsPolytopeUnion (A i) then
      ∫ x in A i, evR (F i) x ^ k * evR (H i) x else 0 := by
    intro k
    rw [momentStar_eq_sum_of_dichotomy P cst c hc hn k]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : cst i
    · simp [hi]
    · rw [ite_neg' hi, hI i k]
      by_cases hp : IsPolytopeUnion (A i)
      · rw [ite_pos' hp, ite_pos' ⟨hi, hp⟩]
      · rw [ite_neg' hp, ite_neg' (fun h => hp h.2)]
  by_contra hne
  let K : Finset (Fin P.r) := Finset.univ.filter fun i => ¬ cst i ∧ IsPolytopeUnion (A i)
  have hK : ∀ i : K, ¬ cst i.1 ∧ IsPolytopeUnion (A i.1) := fun i =>
    (Finset.mem_filter.1 i.2).2
  let e : K ≃ Fin K.card := K.equivFin
  have hsum : ∀ k, P.momentStar k = ∑ j : Fin K.card,
      ∫ x in A (e.symm j).1, evR (F (e.symm j).1) x ^ k * evR (H (e.symm j).1) x := by
    intro k
    rw [hstar k, e.symm.sum_comp (fun i : K => ∫ x in A i.1, evR (F i.1) x ^ k * evR (H i.1) x),
      Finset.sum_coe_sort K (fun i => ∫ x in A i, evR (F i) x ^ k * evR (H i) x),
      Finset.sum_filter]
  have hnot := alg_ii_family (r := K.card) (n := fun j => P.N (e.symm j).1)
    (A := fun j => A (e.symm j).1) (fun j => (hK (e.symm j)).2)
    (fun j => F (e.symm j).1) (fun j => H (e.symm j).1)
    (fun j c hc => (hK (e.symm j)).1 ⟨c, hc⟩) ⟨m, by rw [← hsum m]; exact hne⟩
  refine hnot ?_
  have h2 : (fun k => ∑ j : Fin K.card,
      ∫ x in A (e.symm j).1, evR (F (e.symm j).1) x ^ k * evR (H (e.symm j).1) x)
      = P.momentStar := funext fun k => (hsum k).symm
  rw [h2]
  exact algebraic_momentStar P halg

/-! ## Bounded tame subsets of the line -/

theorem uIcc_sub_Ioo {a b x y s : ℝ} (hx : x ∈ Ioo a b) (hy : y ∈ Ioo a b)
    (hs : s ∈ uIcc x y) : s ∈ Ioo a b := by
  rcases mem_uIcc.1 hs with h | h
  · exact ⟨hx.1.trans_le h.1, h.2.trans_lt hy.2⟩
  · exact ⟨hy.1.trans_le h.1, h.2.trans_lt hx.2⟩

/-- A bounded subset of `ℝ` whose membership is constant on every interval that avoids a finite
set `S` is, away from `S`, a finite union of open intervals with end points in `S`. -/
theorem tame_line {B : Set ℝ} (hb : Bornology.IsBounded B) (S : Finset ℝ)
    (hS : ∀ x y, x ≤ y → (∀ s ∈ S, s ∉ Icc x y) → (x ∈ B ↔ y ∈ B)) :
    ∃ J : Finset (ℝ × ℝ), (∀ p ∈ J, p.1 < p.2 ∧ p.1 ∈ S ∧ p.2 ∈ S) ∧
      B \ (S : Set ℝ) = ⋃ p ∈ J, Ioo p.1 p.2 := by
  classical
  have key : ∀ x y, (∀ s ∈ S, s ∉ uIcc x y) → (x ∈ B ↔ y ∈ B) := by
    intro x y h
    rcases le_total x y with hxy | hxy
    · rw [uIcc_of_le hxy] at h
      exact hS x y hxy h
    · rw [uIcc_of_ge hxy] at h
      exact (hS y x hxy h).symm
  let J : Finset (ℝ × ℝ) := (S ×ˢ S).filter fun p =>
    p.1 < p.2 ∧ (∀ s ∈ S, s ∉ Ioo p.1 p.2) ∧ (p.1 + p.2) / 2 ∈ B
  have hJ : ∀ p, p ∈ J ↔ (p.1 ∈ S ∧ p.2 ∈ S) ∧
      p.1 < p.2 ∧ (∀ s ∈ S, s ∉ Ioo p.1 p.2) ∧ (p.1 + p.2) / 2 ∈ B := by
    intro p
    simp only [J, Finset.mem_filter, Finset.mem_product]
  refine ⟨J, fun p hp => ⟨((hJ p).1 hp).2.1, ((hJ p).1 hp).1.1, ((hJ p).1 hp).1.2⟩, ?_⟩
  ext x
  simp only [mem_sdiff, Finset.mem_coe, mem_iUnion, exists_prop]
  constructor
  · rintro ⟨hxB, hxS⟩
    have hbb := hb.bddBelow
    have hba := hb.bddAbove
    have hL : (S.filter (· < x)).Nonempty := by
      by_contra hL
      rw [Finset.not_nonempty_iff_eq_empty] at hL
      obtain ⟨l, hl⟩ := hbb
      have hy : min l x - 1 ∈ B := by
        refine (hS (min l x - 1) x (by linarith [min_le_right l x]) fun s hs hmem => ?_).2 hxB
        rcases lt_or_eq_of_le hmem.2 with h | h
        · have : s ∈ S.filter (· < x) := Finset.mem_filter.2 ⟨hs, h⟩
          rw [hL] at this
          simp at this
        · exact hxS (h ▸ hs)
      have := hl hy
      linarith [min_le_left l x]
    have hU : (S.filter (x < ·)).Nonempty := by
      by_contra hU
      rw [Finset.not_nonempty_iff_eq_empty] at hU
      obtain ⟨u, hu⟩ := hba
      have hy : max u x + 1 ∈ B := by
        refine (hS x (max u x + 1) (by linarith [le_max_right u x]) fun s hs hmem => ?_).1 hxB
        rcases lt_or_eq_of_le hmem.1 with h | h
        · have : s ∈ S.filter (x < ·) := Finset.mem_filter.2 ⟨hs, h⟩
          rw [hU] at this
          simp at this
        · exact hxS (h ▸ hs)
      have := hu hy
      linarith [le_max_left u x]
    set s₁ := (S.filter (· < x)).max' hL with hs₁
    set s₂ := (S.filter (x < ·)).min' hU with hs₂
    have h1 := Finset.mem_filter.1 ((S.filter (· < x)).max'_mem hL)
    have h2 := Finset.mem_filter.1 ((S.filter (x < ·)).min'_mem hU)
    have hno : ∀ s ∈ S, s ∉ Ioo s₁ s₂ := by
      intro s hs hmem
      rcases lt_trichotomy s x with h | h | h
      · have := (S.filter (· < x)).le_max' s (Finset.mem_filter.2 ⟨hs, h⟩)
        exact absurd hmem.1 (not_lt.2 this)
      · exact hxS (h ▸ hs)
      · have := (S.filter (x < ·)).min'_le s (Finset.mem_filter.2 ⟨hs, h⟩)
        exact absurd hmem.2 (not_lt.2 this)
    have hx12 : x ∈ Ioo s₁ s₂ := ⟨h1.2, h2.2⟩
    have hmid : (s₁ + s₂) / 2 ∈ Ioo s₁ s₂ := by
      have : s₁ < s₂ := h1.2.trans h2.2
      constructor <;> linarith
    refine ⟨(s₁, s₂), (hJ _).2 ⟨⟨h1.1, h2.1⟩, h1.2.trans h2.2, hno, ?_⟩, hx12⟩
    refine (key x ((s₁ + s₂) / 2) fun s hs hmem => hno s hs ?_).1 hxB
    exact uIcc_sub_Ioo hx12 hmid hmem
  · rintro ⟨p, hp, hx⟩
    obtain ⟨⟨hp1, hp2⟩, hlt, hno, hmid⟩ := (hJ p).1 hp
    have hmid' : (p.1 + p.2) / 2 ∈ Ioo p.1 p.2 := by
      constructor <;> linarith
    refine ⟨?_, fun hxS => hno x hxS hx⟩
    refine (key x ((p.1 + p.2) / 2) fun s hs hmem => hno s hs ?_).2 hmid
    exact uIcc_sub_Ioo hx hmid' hmem

/-- The restriction of a polynomial in one variable to the line, as a univariate polynomial. -/
def linePoly (p : MvPolynomial (Fin 1) KZ.RealAlg) : Polynomial ℝ :=
  MvPolynomial.aeval (fun _ => (Polynomial.X : Polynomial ℝ))
    (MvPolynomial.map (algebraMap KZ.RealAlg ℝ) p)

theorem eval_aeval_X (q : MvPolynomial (Fin 1) ℝ) (t : ℝ) :
    Polynomial.eval t (MvPolynomial.aeval (fun _ => (Polynomial.X : Polynomial ℝ)) q)
      = MvPolynomial.eval (fun _ => t) q := by
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

theorem ev_const (p : MvPolynomial (Fin 1) KZ.RealAlg) (t : ℝ) :
    KZ.ev p (fun _ => t) = (linePoly p).eval t := by
  rw [linePoly, eval_aeval_X, KZ.ev]

/-- A real polynomial without zeros on `[x, y]` has constant sign there. -/
theorem pos_iff_of_no_root (q : Polynomial ℝ) {x y : ℝ} (hxy : x ≤ y)
    (h : ∀ s ∈ Icc x y, q.eval s ≠ 0) : 0 < q.eval x ↔ 0 < q.eval y := by
  have hc : ContinuousOn (fun s => q.eval s) (Icc x y) := q.continuous.continuousOn
  constructor
  · intro hx
    by_contra hy
    have hy' : q.eval y ≤ 0 := not_lt.1 hy
    obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc' hxy hc ⟨hy', hx.le⟩
    exact h s hs hs0
  · intro hy
    by_contra hx
    have hx' : q.eval x ≤ 0 := not_lt.1 hx
    obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc hxy hc ⟨hx', hy.le⟩
    exact h s hs hs0

theorem fin_one_eq_const (x : Fin 1 → ℝ) : x = fun _ => x 0 := by
  funext i
  rw [Subsingleton.elim i 0]

/-- **A bounded semialgebraic subset of the line is, up to a null set, a finite union of
segments.**  (Either a polytope union in the sense of `IsPolytopeUnion`, or a null set.) -/
theorem exists_polytope_ae_eq_of_semialg_one {A : Set (Fin 1 → ℝ)} (hA : SemialgSet A)
    (hb : Bornology.IsBounded A) :
    ∃ A' : Set (Fin 1 → ℝ), (IsPolytopeUnion A' ∨ volume A' = 0) ∧ A =ᵐ[volume] A' := by
  classical
  obtain ⟨region, rfl⟩ := hA
  set A := KZ.Domain region with hAdef
  let B : Set ℝ := {t | (fun _ => t) ∈ A}
  have hAB : ∀ x : Fin 1 → ℝ, x ∈ A ↔ x 0 ∈ B := by
    intro x
    show x ∈ A ↔ (fun _ => x 0) ∈ A
    rw [← fin_one_eq_const x]
  -- the finite set of roots
  let S : Finset ℝ := region.flatten.toFinset.biUnion fun t => (linePoly t.1).roots.toFinset
  have hsign : ∀ x y, x ≤ y → (∀ s ∈ S, s ∉ Icc x y) →
      ∀ t ∈ region.flatten, (KZ.SignCond (fun _ => x) t ↔ KZ.SignCond (fun _ => y) t) := by
    intro x y hxy hno t ht
    have hpos : 0 < (linePoly t.1).eval x ↔ 0 < (linePoly t.1).eval y := by
      by_cases hq : linePoly t.1 = 0
      · rw [hq]; simp
      · refine pos_iff_of_no_root _ hxy fun s hs h0 => hno s ?_ hs
        refine Finset.mem_biUnion.2 ⟨t, List.mem_toFinset.2 ht, ?_⟩
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hq]
        exact h0
    unfold KZ.SignCond
    rw [ev_const, ev_const]
    by_cases hb : t.2
    · simp only [hb, ite_true]
      exact hpos
    · simp only [hb]
      rw [← not_lt, ← not_lt, hpos]
  have hS : ∀ x y, x ≤ y → (∀ s ∈ S, s ∉ Icc x y) → (x ∈ B ↔ y ∈ B) := by
    intro x y hxy hno
    show (fun _ => x) ∈ KZ.Domain region ↔ (fun _ => y) ∈ KZ.Domain region
    simp only [KZ.Domain, mem_iUnion, mem_ofPred_eq, exists_prop]
    refine exists_congr fun clause => and_congr_right fun hcl => ?_
    refine forall_congr' fun t => forall_congr' fun ht => ?_
    exact hsign x y hxy hno t (List.mem_flatten.2 ⟨clause, hcl, ht⟩)
  have hBb : Bornology.IsBounded B := by
    obtain ⟨R, hR⟩ := hb.exists_norm_le
    refine (Metric.isBounded_closedBall (x := (0 : ℝ)) (r := R)).subset fun t ht => ?_
    have := hR _ ht
    rw [pi_norm_const] at this
    simpa using this
  obtain ⟨J, hJ, hBS⟩ := tame_line hBb S hS
  let seg : ℝ × ℝ → Set (Fin 1 → ℝ) := fun p => {x | x 0 ∈ Icc p.1 p.2}
  let A' : Set (Fin 1 → ℝ) := ⋃ p ∈ J, seg p
  let Z : Set (Fin 1 → ℝ) := {x | x 0 ∈ (S : Set ℝ)}
  have hZ : volume Z = 0 := by
    have : Z = ⋃ s ∈ S, {x : Fin 1 → ℝ | x 0 = s} := by
      ext x; simp [Z]
    rw [this]
    refine (measure_biUnion_null_iff S.countable_toSet).2 fun s _ => ?_
    rw [volume_pi]
    exact Measure.pi_hyperplane (fun _ : Fin 1 => (volume : Measure ℝ)) 0 s
  have hunion : A ∪ Z = A' ∪ Z := by
    ext x
    simp only [mem_union]
    by_cases hxS : x 0 ∈ (S : Set ℝ)
    · exact ⟨fun _ => Or.inr hxS, fun _ => Or.inr hxS⟩
    · have hxZ : x ∉ Z := hxS
      constructor
      · rintro (hx | hx)
        · left
          have h1 : x 0 ∈ B \ (S : Set ℝ) := ⟨(hAB x).1 hx, hxS⟩
          rw [hBS] at h1
          simp only [mem_iUnion, exists_prop] at h1
          obtain ⟨p, hp, hx⟩ := h1
          exact mem_iUnion₂.2 ⟨p, hp, Ioo_subset_Icc_self hx⟩
        · exact absurd hx hxZ
      · rintro (hx | hx)
        · left
          obtain ⟨p, hp, hx⟩ := mem_iUnion₂.1 hx
          have hx' : x 0 ∈ Icc p.1 p.2 := hx
          have h1 : x 0 ∈ B \ (S : Set ℝ) := by
            rw [hBS]
            refine mem_iUnion₂.2 ⟨p, hp, lt_of_le_of_ne hx'.1 ?_, lt_of_le_of_ne hx'.2 ?_⟩
            · intro h; exact hxS (h ▸ (hJ p hp).2.1)
            · intro h; exact hxS (h.symm ▸ (hJ p hp).2.2)
          exact (hAB x).2 h1.1
        · exact absurd hx hxZ
  have hZe : Z =ᵐ[volume] (∅ : Set (Fin 1 → ℝ)) := ae_eq_empty.2 hZ
  have hae : A =ᵐ[volume] A' :=
    (union_ae_eq_left_of_ae_eq_empty hZe).symm.trans
      (hunion ▸ union_ae_eq_left_of_ae_eq_empty hZe)
  refine ⟨A', ?_, hae⟩
  by_cases hJe : J = ∅
  · right
    have : A' = ∅ := by simp [A', hJe]
    rw [this, measure_empty]
  · left
    obtain ⟨p₀, hp₀⟩ := Finset.nonempty_iff_ne_empty.2 hJe
    have hsegment : ∀ p : ℝ × ℝ, p.1 < p.2 →
        convexHull ℝ ((({fun _ => p.1, fun _ => p.2} : Finset (Fin 1 → ℝ)) : Set (Fin 1 → ℝ)))
          = seg p := by
      intro p hp
      rw [Finset.coe_pair, convexHull_pair]
      ext x
      constructor
      · rintro ⟨α, β, hα, hβ, hαβ, rfl⟩
        show α * p.1 + β * p.2 ∈ Icc p.1 p.2
        obtain rfl : α = 1 - β := by linarith
        have h1 := mul_nonneg hβ (sub_nonneg.2 hp.le)
        have h2 := mul_nonneg hα (sub_nonneg.2 hp.le)
        constructor <;> nlinarith
      · intro hx
        have hx' : x 0 ∈ Icc p.1 p.2 := hx
        have hd : 0 < p.2 - p.1 := by linarith
        refine ⟨(p.2 - x 0) / (p.2 - p.1), (x 0 - p.1) / (p.2 - p.1),
          div_nonneg (by linarith [hx'.2]) hd.le, div_nonneg (by linarith [hx'.1]) hd.le, ?_, ?_⟩
        · field_simp; ring
        · funext i
          rw [Subsingleton.elim i 0]
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          field_simp
          ring
    let e : J ≃ Fin J.card := J.equivFin
    refine ⟨⟨fun _ => (p₀.1 + p₀.2) / 2, mem_iUnion₂.2 ⟨p₀, hp₀, ?_⟩⟩, J.card,
      fun j => {fun _ => (e.symm j).1.1, fun _ => (e.symm j).1.2}, fun j => ?_, ?_⟩
    · have := (hJ p₀ hp₀).1
      show (p₀.1 + p₀.2) / 2 ∈ Icc p₀.1 p₀.2
      constructor <;> linarith
    · have hlt := (hJ _ (e.symm j).2).1
      rw [hsegment _ hlt]
      refine ⟨fun _ => ((e.symm j).1.1 + (e.symm j).1.2) / 2, ?_⟩
      have hopen : IsOpen {x : Fin 1 → ℝ | x 0 ∈ Ioo (e.symm j).1.1 (e.symm j).1.2} :=
        isOpen_Ioo.preimage (continuous_apply 0)
      have hsub : {x : Fin 1 → ℝ | x 0 ∈ Ioo (e.symm j).1.1 (e.symm j).1.2}
          ⊆ seg (e.symm j).1 := fun x hx => Ioo_subset_Icc_self hx
      refine interior_maximal hsub hopen ?_
      show ((e.symm j).1.1 + (e.symm j).1.2) / 2 ∈ Ioo (e.symm j).1.1 (e.symm j).1.2
      constructor <;> linarith
    · ext x
      simp only [A', mem_iUnion, exists_prop]
      constructor
      · rintro ⟨p, hp, hx⟩
        refine ⟨e ⟨p, hp⟩, ?_⟩
        rw [hsegment _ (by simpa using (hJ p hp).1)]
        simpa using hx
      · rintro ⟨j, hx⟩
        rw [hsegment _ (hJ _ (e.symm j).2).1] at hx
        exact ⟨(e.symm j).1, (e.symm j).2, hx⟩

/-- The same in at most one variable. -/
theorem exists_polytope_ae_eq_of_semialg {n : ℕ} (hn : n ≤ 1) {A : Set (Fin n → ℝ)}
    (hA : SemialgSet A) (hb : Bornology.IsBounded A) :
    ∃ A' : Set (Fin n → ℝ), (IsPolytopeUnion A' ∨ volume A' = 0) ∧ A =ᵐ[volume] A' := by
  classical
  interval_cases n
  · refine ⟨A, ?_, Filter.EventuallyEq.rfl⟩
    by_cases hne : A.Nonempty
    · left
      have hAu : A = univ := by
        obtain ⟨a, ha⟩ := hne
        exact eq_univ_of_forall fun x => (Subsingleton.elim a x) ▸ ha
      refine ⟨hne, 1, fun _ => {0}, fun _ => ?_, ?_⟩
      · rw [Finset.coe_singleton, convexHull_singleton,
          show ({0} : Set (Fin 0 → ℝ)) = univ from
            eq_univ_of_forall fun x => Subsingleton.elim 0 x ▸ rfl, interior_univ]
        exact univ_nonempty
      · rw [hAu]
        symm
        refine eq_univ_of_forall fun x => mem_iUnion.2 ⟨0, ?_⟩
        rw [Finset.coe_singleton, convexHull_singleton]
        exact Subsingleton.elim _ _
    · right
      rw [not_nonempty_iff_eq_empty.1 hne, measure_empty]
  · exact exists_polytope_ae_eq_of_semialg_one hA hb

/-! ## The fixed-dimension claim, second row, in one variable -/

theorem isPolytopeData_of_isPolyData (P : SemialgPair) (hN : ∀ i, P.N i ≤ 1)
    (hP : P.IsPolyData) : P.IsPolytopeData := by
  intro i
  obtain ⟨A, f, h, hA, hb, -, -, hf, hg⟩ := hP i
  obtain ⟨A', hA', hae⟩ := exists_polytope_ae_eq_of_semialg (hN i) hA hb
  refine ⟨A', f, h, hA', hf, ?_⟩
  rw [hg]
  exact indicator_ae_eq_of_ae_eq_set hae

/-- **The fixed-dimension claim, second row, `n = 1`: unconditional.**  For polynomial data on
bounded semialgebraic subsets of the line (and point masses), if `H` is algebraic then `M*_m = 0`
for every `m`.  This is the case `n = 1` of `FixedDimensionPolyStatement`. -/
theorem fixedDimensionPoly_one (P : SemialgPair) (hN : ∀ i, P.N i ≤ 1) (hP : P.IsPolyData)
    (halg : P.AlgebraicGerm) (m : ℕ) : P.momentStar m = 0 :=
  momentStar_eq_zero_of_polytopeData P (isPolytopeData_of_isPolyData P hN hP) halg m

/-- **The second row of the fixed-dimension claim is equivalent to its cases `n ≥ 2`.** -/
theorem fixedDimensionPolyStatement_iff :
    FixedDimensionPolyStatement ↔
      ∀ (n : ℕ) (P : SemialgPair), 2 ≤ n → (∀ i, P.N i ≤ n) → P.IsPolyData →
        P.AlgebraicGerm → ∀ m : ℕ, ∃ y ∈ saSpan (n - 2), P.momentStar m = (Real.pi : ℂ) * y := by
  constructor
  · intro h n P hn hN hP halg m
    exact (h n P (by omega) hN hP halg m).2 hn
  · intro h n P hn hN hP halg m
    refine ⟨fun h1 => ?_, fun h2 => h n P h2 hN hP halg m⟩
    subst h1
    exact fixedDimensionPoly_one P hN hP halg m

/-! ## The point masses must be removed here too -/

/-- The unit point mass is polynomial data (in zero variables). -/
theorem unitPoint_isPolyData : unitPoint.IsPolyData := by
  intro i
  refine ⟨univ, 0, 1, semialgSet_iff.2 ?_, ?_, fun d => ?_, fun d => ?_, ?_, ?_⟩
  · simp only [mem_univ]
    sadef
  · exact (Metric.isBounded_closedBall (x := (0 : Fin 0 → ℝ)) (r := 0)).subset
      fun x _ => by rw [Subsingleton.elim x 0]; simp
  · show AddMonoidAlgebra.coeff (0 : MvPolynomial (Fin (unitPoint.N i)) ℂ) d ∈ KZ.Qbar
    rw [AddMonoidAlgebra.coeff_zero]
    exact zero_mem _
  · show AddMonoidAlgebra.coeff (MvPolynomial.C 1 : MvPolynomial (Fin (unitPoint.N i)) ℂ) d
      ∈ KZ.Qbar
    rw [MvPolynomial.coeff_C]
    split_ifs
    · exact one_mem _
    · exact zero_mem _
  · funext x
    show (0 : ℂ) = evR 0 x
    simp [evR]
  · funext x
    show (1 : ℂ) = (univ : Set (Fin 0 → ℝ)).indicator (evR 1) x
    simp [evR]

/-- **The case `n = 1` of the second row is false with `M_m` in place of `M*_m`**: the unit
point mass is polynomial data with `H = 1/s` and `M_0 = 1`.  Compare `fixedDimensionPoly_one`,
which gives `M*_0 = 0`. -/
theorem not_fixedDimensionPoly_one_naive :
    ¬ ∀ P : SemialgPair, (∀ i, P.N i ≤ 1) → P.IsPolyData → P.AlgebraicGerm →
      ∀ m, P.moment m = 0 := by
  intro h
  have := h unitPoint (fun _ => Nat.zero_le 1) unitPoint_isPolyData unitPoint_algebraicGerm 0
  rw [unitPoint_moment] at this
  simp at this

theorem unitPoint_momentStar (m : ℕ) : unitPoint.momentStar m = 0 :=
  fixedDimensionPoly_one unitPoint (fun _ => Nat.zero_le 1) unitPoint_isPolyData
    unitPoint_algebraicGerm m

end SemialgMoments

end
end
