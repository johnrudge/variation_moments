module

public import SemialgMoments.ThmE.DerivExt
public import Mathlib.Algebra.GroupWithZero.Submonoid.CancelMulZero
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.FieldTheory.LinearDisjoint
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.RingTheory.Polynomial.IsIntegral

/-!
# Theorem E: regular extensions (Lang, Algebra, VIII Theorem 4.12, characteristic zero)

Let `k ⊆ E` and `k ⊆ L` be intermediate fields of `Ω/k`, `char k = 0`, with `k` algebraically
closed in `E`. If a transcendence basis of `L/k` stays algebraically independent over `E`, then
`E` and `L` are linearly disjoint over `k`.

The proof first treats algebraic coefficients by a primitive element and its minimal polynomial
(`eq_zero_of_algebraic_rel`), and then reduces to that case with derivations.
-/

@[expose] public section
noncomputable section

namespace SemialgMoments.ThmE

open Polynomial IntermediateField

variable {k Ω : Type*} [Field k] [CharZero k] [Field Ω] [Algebra k Ω]

/-- `k` is algebraically closed in `E`. -/
def AlgClosedIn (E : IntermediateField k Ω) : Prop :=
  ∀ e ∈ E, IsAlgebraic k e → e ∈ (⊥ : IntermediateField k Ω)

/-- The algebraic case: a relation `∑ ℓ_i x_i = 0` with `ℓ_i` algebraic over `k` and `x_i ∈ E`
linearly independent over `k` is trivial, if `k` is algebraically closed in `E`. -/
theorem eq_zero_of_algebraic_rel (E : IntermediateField k Ω) (hE : AlgClosedIn E)
    {ι : Type*} [Fintype ι] (x : ι → Ω) (hxE : ∀ i, x i ∈ E) (hx : LinearIndependent k x)
    (ℓ : ι → Ω) (hℓ : ∀ i, IsAlgebraic k (ℓ i)) (hrel : ∑ i, ℓ i * x i = 0) :
    ∀ i, ℓ i = 0 := by
  classical
  set A := IntermediateField.adjoin k (Set.range ℓ) with hA
  have hfin : FiniteDimensional k A :=
    IntermediateField.finiteDimensional_adjoin fun _ ⟨i, hi⟩ => hi ▸ (hℓ i).isIntegral
  have : Algebra.IsAlgebraic k A := Algebra.IsAlgebraic.of_finite k A
  have : Algebra.IsSeparable k A := Algebra.IsAlgebraic.isSeparable_of_perfectField
  set pb := Field.powerBasisOfFiniteOfSeparable k A
  set θ : Ω := (pb.gen : Ω) with hθ
  set d := pb.dim
  have hℓA : ∀ i, ℓ i ∈ A := fun i => IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩
  set c : ι → Fin d → k := fun i j => pb.basis.repr ⟨ℓ i, hℓA i⟩ j with hc
  have hℓexp : ∀ i, ℓ i = ∑ j, algebraMap k Ω (c i j) * θ ^ (j : ℕ) := by
    intro i
    have := pb.basis.sum_repr ⟨ℓ i, hℓA i⟩
    have h2 := congrArg (fun z : A => (z : Ω)) this
    simp only [PowerBasis.coe_basis, IntermediateField.coe_sum, IntermediateField.coe_smul,
      IntermediateField.coe_pow] at h2
    rw [← h2]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Algebra.smul_def]
  -- the minimal polynomial of `θ` over `E` has the same degree
  have hθint : IsIntegral k θ := by
    have := (Algebra.IsIntegral.isIntegral (R := k) pb.gen)
    exact this.map (IsScalarTower.toAlgHom k A Ω)
  have hmink : minpoly k θ = minpoly k pb.gen :=
    minpoly.algHom_eq (IsScalarTower.toAlgHom k A Ω) (FaithfulSMul.algebraMap_injective A Ω) _
  have hθE : IsIntegral E θ := hθint.tower_top
  have hdvd : minpoly E θ ∣ (minpoly k θ).map (algebraMap k E) :=
    minpoly.dvd_map_of_isScalarTower k E θ
  have hcoeff : ∀ m, ∃ a : k, algebraMap k E a = (minpoly E θ).coeff m := by
    intro m
    have hi := isIntegral_coeff_of_dvd (minpoly k θ) (minpoly E θ) (minpoly.monic hθint)
      (minpoly.monic hθE) hdvd m
    obtain ⟨a, ha⟩ := IntermediateField.mem_bot.1
      (hE _ ((minpoly E θ).coeff m).2 (hi.map (IsScalarTower.toAlgHom k E Ω)).isAlgebraic)
    exact ⟨a, Subtype.ext ha⟩
  have natDeg_le : ∀ {K : Type _} [Field K] [Algebra K Ω] {p : K[X]}, p ≠ 0 → aeval θ p = 0 →
      (minpoly K θ).natDegree ≤ p.natDegree := by
    intro K _ _ p hp hp0
    exact natDegree_le_natDegree (minpoly.degree_le_of_ne_zero K θ hp hp0)
  have hdeg : d ≤ (minpoly E θ).natDegree := by
    obtain ⟨f, hfmap⟩ := (lifts_iff_coeff_lifts (f := algebraMap k E) (minpoly E θ)).2 hcoeff
    rw [coe_mapRingHom] at hfmap
    have hf0 : aeval θ f = 0 := by
      have := minpoly.aeval E θ
      rw [← hfmap, aeval_map_algebraMap] at this
      exact this
    have hfne : f ≠ 0 := by
      intro h; rw [h, Polynomial.map_zero] at hfmap
      exact minpoly.ne_zero hθE hfmap.symm
    have h1 := natDeg_le hfne hf0
    have h2 : f.natDegree = (minpoly E θ).natDegree := by
      rw [← hfmap, natDegree_map]
    rw [hmink] at h1
    have h3 := pb.natDegree_minpoly
    omega
  -- comparing coefficients of powers of `θ`
  have hrel' : ∑ j : Fin d, (∑ i, algebraMap k Ω (c i j) * x i) * θ ^ (j : ℕ) = 0 := by
    rw [← hrel]
    simp only [hℓexp, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  have hzero : ∀ j : Fin d, ∑ i, algebraMap k Ω (c i j) * x i = 0 := by
    have hmem : ∀ j : Fin d, ∑ i, algebraMap k Ω (c i j) * x i ∈ E := fun j =>
      E.sum_mem fun i _ => E.mul_mem (E.algebraMap_mem _) (hxE i)
    set e : Fin d → E := fun j => ⟨_, hmem j⟩
    set p : E[X] := ∑ j : Fin d, monomial (j : ℕ) (e j)
    have hp0 : aeval θ p = 0 := by
      rw [← hrel']
      simp only [p, map_sum, aeval_monomial]
      refine Finset.sum_congr rfl fun j _ => ?_
      rfl
    by_contra hne
    push Not at hne
    obtain ⟨j0, hj0⟩ := hne
    have hpne : p ≠ 0 := by
      intro h
      have := congrArg (fun q => q.coeff (j0 : ℕ)) h
      simp only [p, finsetSum_coeff, coeff_monomial, coeff_zero] at this
      rw [Finset.sum_eq_single j0] at this
      · rw [ite_eq_left rfl] at this
        exact hj0 (congrArg Subtype.val this)
      · intro b _ hb; rw [ite_eq_right (fun h => hb (Fin.ext h))]
      · intro h; exact absurd (Finset.mem_univ _) h
    have h1 := natDegree_le_natDegree (minpoly.degree_le_of_ne_zero E θ hpne hp0)
    have h2 : p.natDegree < d := by
      rw [Polynomial.natDegree_lt_iff_degree_lt hpne, degree_lt_iff_coeff_zero]
      intro m hm
      simp only [p, finsetSum_coeff, coeff_monomial]
      refine Finset.sum_eq_zero fun j _ => ite_eq_right ?_
      have := j.2; omega
    omega
  intro i
  rw [hℓexp i]
  have hcz : ∀ j : Fin d, c i j = 0 := by
    intro j
    have := hzero j
    rw [linearIndependent_iff'] at hx
    have h := hx Finset.univ (fun i => c i j) (by
      rw [← this]; refine Finset.sum_congr rfl fun i _ => ?_; rw [Algebra.smul_def]) i
      (Finset.mem_univ _)
    exact h
  simp [hcz]

section Deriv

variable (S : Subalgebra k Ω)

/-- The derivative of a polynomial expression under a derivation. -/
theorem deriv_aeval (D : Derivation k Ω Ω) (p : S[X]) (ℓ : Ω) :
    D (aeval ℓ p) = p.sum (fun i c => D (c : Ω) * ℓ ^ i) + aeval ℓ (derivative p) * D ℓ := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, map_add, hp, hq, derivative_add, map_add,
      Polynomial.sum_add_index _ _ _ (fun i => by simp) (fun i a b => by simp [add_mul])]
    ring
  | monomial n a =>
    rw [aeval_monomial, derivative_monomial, aeval_monomial,
      Polynomial.sum_monomial_index _ _ (by simp)]
    rw [Derivation.leibniz, Derivation.leibniz_pow]
    simp only [smul_eq_mul, nsmul_eq_mul, Subalgebra.algebraMap_eq, Algebra.algebraMap_self,
      RingHom.id_apply, map_mul, map_natCast, Subalgebra.coe_algebraMap]
    rcases n with _ | n
    · simp
    · simp [pow_succ]; ring

/-- A polynomial over `S` annihilating `ℓ` whose derivative does not vanish at `ℓ`. -/
theorem exists_poly_deriv_ne {ℓ : Ω} (hℓ : IsAlgebraic S ℓ) :
    ∃ p : S[X], aeval ℓ p = 0 ∧ aeval ℓ (derivative p) ≠ 0 := by
  classical
  have hex : ∃ n, ∃ p : S[X], p ≠ 0 ∧ aeval ℓ p = 0 ∧ p.natDegree = n := by
    obtain ⟨p, hp, hp0⟩ := hℓ; exact ⟨_, p, hp, hp0, rfl⟩
  obtain ⟨p, hp, hp0, hpn⟩ := Nat.find_spec hex
  refine ⟨p, hp0, fun hd => ?_⟩
  have : CharZero S := charZero_of_injective_algebraMap (algebraMap k S).injective
  by_cases hdeg : p.natDegree = 0
  · rw [natDegree_eq_zero] at hdeg
    obtain ⟨c, rfl⟩ := hdeg
    have hc : c ≠ 0 := by rintro rfl; exact hp (by simp)
    rw [aeval_C] at hp0
    exact hc (Subtype.ext (by simpa using hp0))
  · have hne : derivative p ≠ 0 := derivative_ne_zero.2 hdeg
    have hlt := natDegree_derivative_lt hdeg
    have := Nat.find_min hex (hpn ▸ hlt)
    exact this ⟨derivative p, hne, hd, rfl⟩

/-- A derivation vanishing on `S` vanishes at every element algebraic over `S`. -/
theorem deriv_eq_zero_of_isAlgebraic (D : Derivation k Ω Ω) (hD : ∀ s ∈ S, D s = 0)
    {ℓ : Ω} (hℓ : IsAlgebraic S ℓ) : D ℓ = 0 := by
  obtain ⟨p, hp0, hd⟩ := exists_poly_deriv_ne S hℓ
  have h := deriv_aeval S D p ℓ
  rw [hp0, map_zero] at h
  have hsum : p.sum (fun i c => D (c : Ω) * ℓ ^ i) = 0 :=
    Finset.sum_eq_zero fun i _ => by
      show D ((p.coeff i : S) : Ω) * ℓ ^ i = 0
      rw [hD _ (p.coeff i).2, zero_mul]
  rw [hsum, zero_add] at h
  exact (mul_eq_zero.1 h.symm).resolve_left hd

/-- A derivation mapping `S` into a field `L ⊇ S` maps elements of `L` algebraic over `S`
into `L`. -/
theorem deriv_mem_of_isAlgebraic (L : IntermediateField k Ω) (hSL : ∀ s ∈ S, s ∈ L)
    (D : Derivation k Ω Ω) (hD : ∀ s ∈ S, D s ∈ L) {ℓ : Ω} (hℓL : ℓ ∈ L)
    (hℓ : IsAlgebraic S ℓ) : D ℓ ∈ L := by
  obtain ⟨p, hp0, hd⟩ := exists_poly_deriv_ne S hℓ
  have h := deriv_aeval S D p ℓ
  rw [hp0, map_zero] at h
  have hpow : ∀ q : S[X], aeval ℓ q ∈ L := by
    intro q
    rw [aeval_eq_sum_range]
    exact L.sum_mem fun i _ => by
      rw [Algebra.smul_def]
      exact L.mul_mem (hSL _ (q.coeff i).2) (pow_mem hℓL _)
  have hsum : p.sum (fun i c => D (c : Ω) * ℓ ^ i) ∈ L :=
    L.sum_mem fun i _ => L.mul_mem (hD _ (p.coeff i).2) (pow_mem hℓL _)
  have hDℓ : D ℓ = -(p.sum (fun i c => D (c : Ω) * ℓ ^ i)) / aeval ℓ (derivative p) := by
    rw [eq_div_iff hd]
    linear_combination -h
  rw [hDℓ]
  exact L.div_mem (L.neg_mem hsum) (hpow _)

end Deriv

/-- An element algebraic over `k[t]` is algebraic over `k[t_F]` for a finite set `F`. -/
theorem exists_finset_isAlgebraic {ι : Type*} (t : ι → Ω) {ℓ : Ω}
    (h : IsAlgebraic (Algebra.adjoin k (Set.range t)) ℓ) :
    ∃ F : Finset ι, IsAlgebraic (Algebra.adjoin k (t '' (F : Set ι))) ℓ := by
  classical
  obtain ⟨p, hp, hp0⟩ := h
  have hdir : Directed (· ≤ ·) (fun F : Finset ι => Algebra.adjoin k (t '' (F : Set ι))) :=
    fun F G => ⟨F ∪ G, Algebra.adjoin_mono (Set.image_mono (by simp)),
      Algebra.adjoin_mono (Set.image_mono (by simp))⟩
  have hU : Algebra.adjoin k (Set.range t) = ⨆ F : Finset ι, Algebra.adjoin k (t '' (F : Set ι)) := by
    rw [← Algebra.adjoin_iUnion]
    congr 1
    ext y
    simp only [Set.mem_range, Set.mem_iUnion, Set.mem_image, Finset.mem_coe]
    constructor
    · rintro ⟨i, rfl⟩; exact ⟨{i}, i, by simp, rfl⟩
    · rintro ⟨_, i, -, rfl⟩; exact ⟨i, rfl⟩
  have hmem : ∀ m, ∃ F : Finset ι, ((p.coeff m : Algebra.adjoin k (Set.range t)) : Ω) ∈
      Algebra.adjoin k (t '' (F : Set ι)) := by
    intro m
    have : ((p.coeff m : Algebra.adjoin k (Set.range t)) : Ω) ∈
        ⨆ F : Finset ι, Algebra.adjoin k (t '' (F : Set ι)) := by
      rw [← hU]; exact (p.coeff m).2
    have h2 : ((p.coeff m : Algebra.adjoin k (Set.range t)) : Ω) ∈
        ((⨆ F : Finset ι, Algebra.adjoin k (t '' (F : Set ι)) : Subalgebra k Ω) : Set Ω) := this
    rw [Subalgebra.coe_iSup_of_directed hdir, Set.mem_iUnion] at h2
    obtain ⟨F, hF⟩ := h2
    exact ⟨F, hF⟩
  choose Fm hFm using hmem
  set F := p.support.biUnion Fm
  set SF := Algebra.adjoin k (t '' (F : Set ι))
  have hle : SF ≤ Algebra.adjoin k (Set.range t) :=
    Algebra.adjoin_mono (Set.image_subset_range _ _)
  set ι' : SF →ₐ[k] Algebra.adjoin k (Set.range t) := Subalgebra.inclusion hle
  have hlift : p ∈ Polynomial.lifts (ι' : SF →+* Algebra.adjoin k (Set.range t)) := by
    rw [lifts_iff_coeff_lifts]
    intro m
    by_cases hm : m ∈ p.support
    · have h1 : ((p.coeff m : Algebra.adjoin k (Set.range t)) : Ω) ∈ SF :=
        Algebra.adjoin_mono (Set.image_mono (by
          intro i hi; exact Finset.mem_biUnion.2 ⟨m, hm, hi⟩)) (hFm m)
      exact ⟨⟨_, h1⟩, rfl⟩
    · rw [Polynomial.notMem_support_iff] at hm
      exact ⟨0, by rw [hm, map_zero]⟩
  obtain ⟨q, hq⟩ := hlift
  rw [coe_mapRingHom] at hq
  refine ⟨F, q, ?_, ?_⟩
  · rintro rfl; rw [Polynomial.map_zero] at hq; exact hp hq.symm
  · rw [← hq] at hp0
    rw [aeval_def, eval₂_map] at hp0
    exact hp0

/-- **Lang, VIII Theorem 4.12** (characteristic zero), elementwise form. Let `k` be
algebraically closed in `E`, let `E` be algebraic over `k[s]` and every element of `L` algebraic
over `k[t]`, with `t` in `L` and `(s, t)` algebraically independent over `k`. Then every family in
`E` which is linearly independent over `k` stays linearly independent over `L`. -/
theorem lang_linearIndependent (E L : IntermediateField k Ω) (hE : AlgClosedIn E) {κ ι : Type*}
    (s : κ → Ω) (hsE : ∀ e ∈ E, IsAlgebraic (Algebra.adjoin k (Set.range s)) e)
    (t : ι → Ω) (htL : ∀ i, t i ∈ L) (hind : AlgebraicIndependent k (Sum.elim s t))
    (halg : ∀ ℓ ∈ L, IsAlgebraic (Algebra.adjoin k (Set.range t)) ℓ)
    {ι' : Type*} [Fintype ι'] (x : ι' → Ω) (hxE : ∀ i, x i ∈ E) (hx : LinearIndependent k x) :
    LinearIndependent L x := by
  classical
  -- derivations of `Ω` over `k`, dual to `t` and vanishing on `s`
  have hs : AlgebraicIndepOn k id (Set.range (Sum.elim s t)) := by
    simpa [AlgebraicIndepOn] using hind.to_subtype_range
  obtain ⟨T, hsub, hT⟩ := exists_isTranscendenceBasis_superset hs
  have hinj := hind.injective
  have hD0 := fun j : ι => exists_derivation_of_isTranscendenceBasis hT
    (fun y : T => if (y : Ω) = t j then (1 : Ω) else 0)
  choose Δ hΔ0 using hD0
  have hΔt : ∀ j l, Δ j (t l) = if l = j then 1 else 0 := by
    intro j l
    have := hΔ0 j ⟨t l, hsub ⟨Sum.inr l, rfl⟩⟩
    simp only at this
    rw [this]
    by_cases h : l = j
    · simp [h]
    · rw [ite_eq_right (fun h' => h (Sum.inr_injective (hinj (by simpa using h')))), ite_eq_right h]
  have hΔs : ∀ j m, Δ j (s m) = 0 := by
    intro j m
    have := hΔ0 j ⟨s m, hsub ⟨Sum.inl m, rfl⟩⟩
    simp only at this
    rw [this, ite_eq_right]
    intro h'
    exact Sum.inl_ne_inr (hinj (by simpa using h'))
  have hΔE : ∀ j, ∀ e ∈ E, Δ j e = 0 := by
    intro j e he
    refine deriv_eq_zero_of_isAlgebraic _ (Δ j) (fun a ha => ?_) (hsE e he)
    induction ha using Algebra.adjoin_induction with
    | mem y hy => obtain ⟨m, rfl⟩ := hy; exact hΔs j m
    | algebraMap c => exact (Δ j).map_algebraMap c
    | add a b _ _ ha hb => rw [map_add, ha, hb, add_zero]
    | mul a b _ _ ha hb => rw [Derivation.leibniz, ha, hb, smul_zero, smul_zero, add_zero]
  set S := Algebra.adjoin k (Set.range t)
  have hSL : ∀ s ∈ S, s ∈ L := by
    intro s hs
    have : S ≤ L.toSubalgebra := Algebra.adjoin_le (by rintro _ ⟨i, rfl⟩; exact htL i)
    exact this hs
  have hΔS : ∀ j, ∀ s ∈ S, Δ j s ∈ S := by
    intro j s hs
    induction hs using Algebra.adjoin_induction with
    | mem y hy =>
      obtain ⟨l, rfl⟩ := hy
      rw [hΔt]; split_ifs
      · exact S.one_mem
      · exact S.zero_mem
    | algebraMap c => rw [Derivation.map_algebraMap]; exact S.zero_mem
    | add a b _ _ ha hb => rw [map_add]; exact S.add_mem ha hb
    | mul a b ha' hb' ha hb =>
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      exact S.add_mem (S.mul_mem ha' hb) (S.mul_mem hb' ha)
  have hΔL : ∀ j, ∀ ℓ ∈ L, Δ j ℓ ∈ L := fun j ℓ hℓ =>
    deriv_mem_of_isAlgebraic S L hSL (Δ j) (fun s hs => hSL _ (hΔS j s hs)) hℓ (halg ℓ hℓ)
  -- elements of `L` killed by all `Δ j` are algebraic over `k`
  have hconst : ∀ ℓ ∈ L, (∀ j, Δ j ℓ = 0) → IsAlgebraic k ℓ := by
    intro ℓ hℓ hkill
    by_contra htr
    obtain ⟨F, hF⟩ := exists_finset_isAlgebraic t (halg ℓ hℓ)
    have hti : AlgebraicIndependent k (fun _ : Unit => ℓ) :=
      (algebraicIndependent_unique_type_iff).2 htr
    obtain ⟨D, hD⟩ := exists_derivations_dual hti
    set D'' : Derivation k Ω Ω := D () - ∑ j ∈ F, D () (t j) • Δ j
    have hsumapp' : ∀ (G : Finset ι) (a : Ω),
        (∑ j ∈ G, D () (t j) • Δ j) a = ∑ j ∈ G, D () (t j) * Δ j a := by
      intro G a
      induction G using Finset.induction_on with
      | empty => simp
      | insert b F hb ih =>
        rw [Finset.sum_insert hb, Finset.sum_insert hb, Derivation.add_apply, ih,
          Derivation.smul_apply, smul_eq_mul]
    have hsumapp := hsumapp' F
    have hD''t : ∀ j ∈ F, D'' (t j) = 0 := by
      intro j hj
      simp only [D'', Derivation.sub_apply, hsumapp, hΔt]
      rw [Finset.sum_eq_single j]
      · simp
      · intro b _ hb; simp [Ne.symm hb]
      · intro h; exact absurd hj h
    have hD''S : ∀ s ∈ Algebra.adjoin k (t '' (F : Set ι)), D'' s = 0 := by
      intro s hs
      induction hs using Algebra.adjoin_induction with
      | mem y hy => obtain ⟨j, hj, rfl⟩ := hy; exact hD''t j hj
      | algebraMap c => exact D''.map_algebraMap c
      | add a b _ _ ha hb => rw [map_add, ha, hb, add_zero]
      | mul a b _ _ ha hb => rw [Derivation.leibniz, ha, hb, smul_zero, smul_zero, add_zero]
    have h1 := deriv_eq_zero_of_isAlgebraic _ D'' hD''S hF
    have h2 : D'' ℓ = D () ℓ := by
      simp only [D'', Derivation.sub_apply, hsumapp, hkill, mul_zero,
        Finset.sum_const_zero, sub_zero]
    have h3 := hD () ()
    simp only [ite_eq_left rfl] at h3
    rw [h2, h3] at h1
    exact one_ne_zero h1
  -- the minimal-support argument
  have key : ∀ m, ∀ ℓ : ι' → Ω, (∀ i, ℓ i ∈ L) →
      (Finset.univ.filter fun i => ℓ i ≠ 0).card = m → ∑ i, ℓ i * x i = 0 → ℓ = 0 := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m IH =>
    intro ℓ hℓL hcard hrel
    by_contra hne
    obtain ⟨i0, hi0⟩ : ∃ i, ℓ i ≠ 0 := by
      by_contra h; push Not at h; exact hne (funext h)
    set ℓ' : ι' → Ω := fun i => (ℓ i0)⁻¹ * ℓ i with hℓ'
    have hℓ'L : ∀ i, ℓ' i ∈ L := fun i => L.mul_mem (L.inv_mem (hℓL i0)) (hℓL i)
    have hℓ'1 : ℓ' i0 = 1 := inv_mul_cancel₀ hi0
    have hrel' : ∑ i, ℓ' i * x i = 0 := by
      simp only [hℓ', mul_assoc, ← Finset.mul_sum, hrel, mul_zero]
    have hsupp : (Finset.univ.filter fun i => ℓ' i ≠ 0) =
        (Finset.univ.filter fun i => ℓ i ≠ 0) := by
      ext i; simp [hℓ', hi0]
    -- all `Δ j` kill all `ℓ' i`
    have hkill : ∀ j i, Δ j (ℓ' i) = 0 := by
      intro j
      have hμ := IH ((Finset.univ.filter fun i => Δ j (ℓ' i) ≠ 0).card) (by
        rw [← hcard, ← hsupp]
        apply Finset.card_lt_card
        refine ⟨fun i hi => ?_, fun h => ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          intro h0; exact hi (by rw [h0, map_zero])
        · have := h (show i0 ∈ _ by simp [hℓ'1])
          simp [hℓ'1] at this)
        (fun i => Δ j (ℓ' i)) (fun i => hΔL j _ (hℓ'L i)) rfl (by
          have := congrArg (Δ j) hrel'
          rw [map_sum, map_zero] at this
          rw [← this]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [Derivation.leibniz, hΔE j _ (hxE i), smul_zero, zero_add, smul_eq_mul]
          ring)
      intro i
      exact congrFun hμ i
    have halgℓ : ∀ i, IsAlgebraic k (ℓ' i) := fun i => hconst _ (hℓ'L i) fun j => hkill j i
    have := eq_zero_of_algebraic_rel E hE x hxE hx ℓ' halgℓ hrel' i0
    rw [hℓ'1] at this
    exact one_ne_zero this
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have := key _ (fun i => (g i : Ω)) (fun i => (g i).2) rfl (by
    rw [← hg]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Algebra.smul_def]; rfl)
  intro i
  exact Subtype.ext (congrFun this i)

/-- **Lang, VIII Theorem 4.12** (characteristic zero). -/
theorem lang_linearDisjoint (E L : IntermediateField k Ω) (hE : AlgClosedIn E) {κ ι : Type*}
    (s : κ → Ω) (hsE : ∀ e ∈ E, IsAlgebraic (Algebra.adjoin k (Set.range s)) e)
    (t : ι → Ω) (htL : ∀ i, t i ∈ L) (hind : AlgebraicIndependent k (Sum.elim s t))
    (halg : ∀ ℓ ∈ L, IsAlgebraic (Algebra.adjoin k (Set.range t)) ℓ) :
    E.LinearDisjoint L := by
  classical
  let b := Module.Free.chooseBasis k E
  apply IntermediateField.LinearDisjoint.of_basis_left b
  rw [linearIndependent_iff']
  intro u g hg i hi
  have hli : LinearIndependent k (fun j : u => ((b j : E) : Ω)) := by
    have h1 := b.linearIndependent.comp (fun j : u => (j : _)) Subtype.val_injective
    exact h1.map' E.val.toLinearMap (LinearMap.ker_eq_bot.2 Subtype.val_injective)
  have := lang_linearIndependent E L hE s hsE t htL hind halg (fun j : u => ((b j : E) : Ω))
    (fun j => (b j).2) hli
  rw [Fintype.linearIndependent_iff] at this
  have h2 := this (fun j => g j) (by
    rw [← hg, ← Finset.sum_coe_sort u]
    rfl)
  exact h2 ⟨i, hi⟩

end SemialgMoments.ThmE
