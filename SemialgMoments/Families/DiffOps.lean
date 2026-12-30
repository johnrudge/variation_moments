module

public import SemialgMoments.Families.DiffWr

/-!
# The ring of differential operators `K[∂]`

`K` is a field with a derivation `δ_K`, embedded by `ι` into the differential field `F` of
`DiffWr`. An operator `∑ a_i ∂^i` is a polynomial `P ∈ K[X]`; it acts on `F` by `opApp`.

* `opApp_comp`: `comp P Q` acts as the composite of `P` and `Q`.
* `comp_natDegree`, `comp_leadingCoeff`: degrees add, for monic `Q`.
* `divR`: right division with remainder by a monic operator.
* `op_card_le`: the fact (F) for any nonzero operator.
* `finrank_ker_factor`: if `L = Q R` with `L, R` monic and `ker L` of dimension `ord L`, then
  `ker R` has dimension `ord R` (the dimension count of Lemma operators (3)).
-/

@[expose] public section
noncomputable section

open Polynomial Finset
open scoped Classical

namespace SemialgMoments.DiffWr

/-- A field with an additive Leibniz map. -/
structure DK (K : Type*) [Field K] where
  δ : K →+ K
  leib : ∀ x y, δ (x * y) = δ x * y + x * δ y

variable {k K F : Type*} [Field k] [Field K] [Field F] [Algebra k F]
variable (D : DF k F) (E : DK K) (ι : K →+* F)

/-- The action of `∑ a_i ∂^i` on `F`. -/
def opApp (P : K[X]) (y : F) : F := P.sum fun i a => ι a * D.δ^[i] y

theorem opApp_add_left (P Q : K[X]) (y : F) :
    opApp D ι (P + Q) y = opApp D ι P y + opApp D ι Q y := by
  unfold opApp
  exact sum_add_index _ _ _ (fun i => by simp) (fun i a b => by simp [add_mul])

theorem opApp_monomial (n : ℕ) (a : K) (y : F) :
    opApp D ι (monomial n a) y = ι a * D.δ^[n] y := by
  unfold opApp
  exact sum_monomial_index _ _ (by simp)

theorem opApp_zero_left (y : F) : opApp D ι (0 : K[X]) y = 0 := by simp [opApp]

theorem opApp_add (P : K[X]) (x y : F) : opApp D ι P (x + y) = opApp D ι P x + opApp D ι P y := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [opApp_add_left, opApp_add_left, opApp_add_left, hp, hq]; ring
  | monomial n a => rw [opApp_monomial, opApp_monomial, opApp_monomial, D.iter_add, mul_add]

theorem opApp_smul (P : K[X]) (c : k) (y : F) :
    opApp D ι P (algebraMap k F c * y) = algebraMap k F c * opApp D ι P y := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [opApp_add_left, opApp_add_left, hp, hq]; ring
  | monomial n a => rw [opApp_monomial, opApp_monomial, D.iter_smul]; ring

theorem opApp_zero (P : K[X]) : opApp D ι P 0 = 0 := by
  have h := opApp_add D ι P 0 0
  rw [add_zero] at h
  exact left_eq_add.1 h

theorem opApp_C_mul (a : K) (P : K[X]) (y : F) :
    opApp D ι (C a * P) y = ι a * opApp D ι P y := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [mul_add, opApp_add_left, opApp_add_left, hp, hq]; ring
  | monomial n b => rw [C_mul_monomial, opApp_monomial, opApp_monomial, map_mul]; ring

/-- The kernel of an operator. -/
def kerOp (P : K[X]) : Submodule k F where
  carrier := {y | opApp D ι P y = 0}
  add_mem' {x y} hx hy := by simp only [Set.mem_ofPred_eq] at *; rw [opApp_add, hx, hy, add_zero]
  zero_mem' := opApp_zero D ι P
  smul_mem' a y hy := by
    simp only [Set.mem_ofPred_eq] at *; rw [Algebra.smul_def, opApp_smul, hy, mul_zero]

/-! ### Composition -/

/-- Coefficientwise derivative. -/
def mapδ (Q : K[X]) : K[X] := Q.sum fun i a => monomial i (E.δ a)

theorem mapδ_add (P Q : K[X]) : mapδ E (P + Q) = mapδ E P + mapδ E Q := by
  unfold mapδ
  exact sum_add_index _ _ _ (fun i => by simp) (fun i a b => by simp)

theorem mapδ_monomial (n : ℕ) (a : K) : mapδ E (monomial n a) = monomial n (E.δ a) := by
  unfold mapδ
  exact sum_monomial_index _ _ (by simp)

theorem coeff_mapδ (Q : K[X]) (n : ℕ) : (mapδ E Q).coeff n = E.δ (Q.coeff n) := by
  induction Q using Polynomial.induction_on' with
  | add p q hp hq => rw [mapδ_add, coeff_add, coeff_add, hp, hq, map_add]
  | monomial m a =>
    rw [mapδ_monomial, coeff_monomial, coeff_monomial]
    split_ifs <;> simp

theorem natDegree_mapδ_le (Q : K[X]) : (mapδ E Q).natDegree ≤ Q.natDegree := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro n hn
  rw [coeff_mapδ, coeff_eq_zero_of_natDegree_lt (by exact_mod_cast hn), map_zero]

/-- `∂ ∘ Q`. -/
def Dop (Q : K[X]) : K[X] := mapδ E Q + X * Q

variable {D E ι}

theorem opApp_X_mul (Q : K[X]) (y : F) : opApp D ι (X * Q) y = opApp D ι Q (D.δ y) := by
  induction Q using Polynomial.induction_on' with
  | add p q hp hq => rw [mul_add, opApp_add_left, opApp_add_left, hp, hq]
  | monomial n b =>
    rw [X_mul_monomial, opApp_monomial, opApp_monomial, Function.iterate_succ_apply]

theorem opApp_Dop (hι : ∀ a, ι (E.δ a) = D.δ (ι a)) (Q : K[X]) (y : F) :
    opApp D ι (Dop E Q) y = D.δ (opApp D ι Q y) := by
  unfold Dop
  rw [opApp_add_left]
  induction Q using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [mapδ_add, mul_add, opApp_add_left, opApp_add_left, opApp_add_left, map_add, ← hp, ← hq]
    ring
  | monomial n b =>
    rw [mapδ_monomial, opApp_monomial, X_mul_monomial, opApp_monomial, opApp_monomial, D.leib, hι,
      Function.iterate_succ_apply']

variable (E) in
/-- The composite `P ∘ Q`. -/
def comp (P Q : K[X]) : K[X] := P.sum fun i a => C a * (Dop E)^[i] Q

theorem comp_add_left (P₁ P₂ Q : K[X]) : comp E (P₁ + P₂) Q = comp E P₁ Q + comp E P₂ Q := by
  unfold comp
  exact sum_add_index _ _ _ (fun i => by simp) (fun i a b => by simp [add_mul])

theorem comp_monomial (n : ℕ) (a : K) (Q : K[X]) : comp E (monomial n a) Q = C a * (Dop E)^[n] Q := by
  unfold comp
  exact sum_monomial_index _ _ (by simp)

theorem comp_zero_left (Q : K[X]) : comp E 0 Q = 0 := by simp [comp]

theorem opApp_comp (hι : ∀ a, ι (E.δ a) = D.δ (ι a)) (P Q : K[X]) (y : F) :
    opApp D ι (comp E P Q) y = opApp D ι P (opApp D ι Q y) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [comp_add_left, opApp_add_left, opApp_add_left, hp, hq]
  | monomial n a =>
    rw [comp_monomial, opApp_C_mul, opApp_monomial]
    congr 1
    induction n with
    | zero => simp only [Function.iterate_zero, id]
    | succ n ih => rw [Function.iterate_succ_apply', opApp_Dop hι, ih, Function.iterate_succ_apply']

/-! ### Degrees -/

theorem natDegree_Dop_le (Q : K[X]) : (Dop E Q).natDegree ≤ Q.natDegree + 1 := by
  unfold Dop
  refine (natDegree_add_le _ _).trans (max_le ((natDegree_mapδ_le E Q).trans (Nat.le_succ _)) ?_)
  refine (natDegree_mul_le).trans ?_
  rw [natDegree_X, add_comm]

theorem Dop_monic {Q : K[X]} (hQ : Q.Monic) : (Dop E Q).Monic ∧ (Dop E Q).natDegree = Q.natDegree + 1 := by
  have hXQ : (X * Q).Monic := monic_X.mul hQ
  have hdeg : (X * Q).natDegree = Q.natDegree + 1 := by
    rw [natDegree_mul (X_ne_zero) hQ.ne_zero, natDegree_X, add_comm]
  have hlt : (mapδ E Q).degree < (X * Q).degree := by
    rw [degree_eq_natDegree hXQ.ne_zero, hdeg]
    exact lt_of_le_of_lt (degree_le_natDegree) (by exact_mod_cast Nat.lt_succ_of_le (natDegree_mapδ_le E Q))
  unfold Dop
  rw [add_comm]
  exact ⟨hXQ.add_of_left hlt, by rw [natDegree_add_eq_left_of_degree_lt hlt, hdeg]⟩

theorem Dop_iter_monic {Q : K[X]} (hQ : Q.Monic) (n : ℕ) :
    ((Dop E)^[n] Q).Monic ∧ ((Dop E)^[n] Q).natDegree = Q.natDegree + n := by
  induction n with
  | zero => exact ⟨hQ, rfl⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    obtain ⟨h1, h2⟩ := Dop_monic (E := E) ih.1
    exact ⟨h1, by rw [h2, ih.2]; ring⟩

theorem natDegree_Dop_iter_le (Q : K[X]) (n : ℕ) : ((Dop E)^[n] Q).natDegree ≤ Q.natDegree + n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (natDegree_Dop_le _).trans (by omega)

theorem natDegree_comp_le (P Q : K[X]) : (comp E P Q).natDegree ≤ P.natDegree + Q.natDegree := by
  unfold comp
  rw [sum_def]
  refine natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
  refine (natDegree_C_mul_le _ _).trans ((natDegree_Dop_iter_le Q i).trans ?_)
  have := le_natDegree_of_mem_supp i hi
  omega

theorem comp_monic_deg {P Q : K[X]} (hQ : Q.Monic) (hP : P ≠ 0) :
    (comp E P Q).natDegree = P.natDegree + Q.natDegree ∧
      (comp E P Q).leadingCoeff = P.leadingCoeff := by
  have hsplit := eraseLead_add_monomial_natDegree_leadingCoeff P
  have hc : comp E P Q = comp E P.eraseLead Q + C P.leadingCoeff * (Dop E)^[P.natDegree] Q := by
    conv_lhs => rw [← hsplit]
    rw [comp_add_left, comp_monomial]
  obtain ⟨hm, hd⟩ := Dop_iter_monic (E := E) hQ P.natDegree
  have hlc : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hP
  have htop : (C P.leadingCoeff * (Dop E)^[P.natDegree] Q).natDegree = P.natDegree + Q.natDegree := by
    rw [natDegree_C_mul hlc, hd, add_comm]
  have htop0 : C P.leadingCoeff * (Dop E)^[P.natDegree] Q ≠ 0 :=
    mul_ne_zero (C_ne_zero.2 hlc) hm.ne_zero
  have hlt : (comp E P.eraseLead Q).degree < (C P.leadingCoeff * (Dop E)^[P.natDegree] Q).degree := by
    rw [degree_eq_natDegree htop0, htop]
    rcases eraseLead_natDegree_lt_or_eraseLead_eq_zero P with h | h
    · refine lt_of_le_of_lt degree_le_natDegree ?_
      have := natDegree_comp_le (E := E) P.eraseLead Q
      exact_mod_cast (by omega : (comp E P.eraseLead Q).natDegree < P.natDegree + Q.natDegree)
    · rw [h, comp_zero_left, degree_zero]; exact WithBot.bot_lt_coe _
  rw [hc, add_comm]
  refine ⟨by rw [natDegree_add_eq_left_of_degree_lt hlt, htop], ?_⟩
  rw [leadingCoeff_add_of_degree_lt' hlt, leadingCoeff_mul, leadingCoeff_C, hm.leadingCoeff, mul_one]

/-- **Right division** by a monic operator. -/
theorem divR {R : K[X]} (hR : R.Monic) (L : K[X]) :
    ∃ Q L' : K[X], L = comp E Q R + L' ∧ L'.degree < R.degree := by
  induction h : L.natDegree using Nat.strong_induction_on generalizing L with
  | _ n ih =>
  by_cases hlt : L.degree < R.degree
  · exact ⟨0, L, by rw [comp_zero_left, zero_add], hlt⟩
  push Not at hlt
  have hL0 : L ≠ 0 := by
    rintro rfl; rw [degree_zero] at hlt
    exact absurd hlt (not_le.2 (by rw [degree_eq_natDegree hR.ne_zero]; exact WithBot.bot_lt_coe _))
  have hle : R.natDegree ≤ L.natDegree := natDegree_le_natDegree hlt
  set T : K[X] := monomial (L.natDegree - R.natDegree) L.leadingCoeff with hT
  have hlc : L.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hL0
  have hT0 : T ≠ 0 := by rw [hT, Ne, monomial_eq_zero_iff]; exact hlc
  obtain ⟨hd, hl⟩ := comp_monic_deg (E := E) hR hT0
  have hTd : T.natDegree = L.natDegree - R.natDegree := natDegree_monomial_eq _ hlc
  have hTl : T.leadingCoeff = L.leadingCoeff := by rw [hT, leadingCoeff_monomial]
  rw [hTd] at hd; rw [hTl] at hl
  have hdeg_eq : (comp E T R).degree = L.degree := by
    have h0 : comp E T R ≠ 0 := by
      intro h0; rw [h0, leadingCoeff_zero] at hl; exact hlc hl.symm
    rw [degree_eq_natDegree h0, degree_eq_natDegree hL0, hd]
    congr 1; omega
  set L₁ := L - comp E T R with hL₁
  have hdec : L₁.degree < L.degree := by
    rw [hL₁]
    exact degree_sub_lt_left hdeg_eq.symm hL0 hl.symm
  by_cases hL₁0 : L₁ = 0
  · refine ⟨T, 0, ?_, ?_⟩
    · rw [add_zero]; exact (sub_eq_zero.1 hL₁0)
    · rw [degree_zero]; exact lt_of_le_of_lt bot_le (by
        rw [degree_eq_natDegree hR.ne_zero]; exact WithBot.bot_lt_coe _)
  have hnd : L₁.natDegree < n := by
    rw [← h]; exact natDegree_lt_natDegree hL₁0 hdec
  obtain ⟨Q₁, L', hQ₁, hL'⟩ := ih _ hnd L₁ rfl
  refine ⟨T + Q₁, L', ?_, hL'⟩
  rw [comp_add_left, add_assoc, ← hQ₁, hL₁]; ring

/-! ### The fact (F) for operators -/

theorem opApp_eq_range (P : K[X]) (y : F) :
    opApp D ι P y = ∑ a ∈ range (P.natDegree + 1), ι (P.coeff a) * D.δ^[a] y :=
  sum_over_range P (fun n => by simp)

/-- A monic operator as a monic coefficient vector. -/
theorem app_eq_opApp {P : K[X]} (hP : P.Monic) (y : F) :
    app D (fun i : Fin P.natDegree => ι (P.coeff i)) y = opApp D ι P y := by
  rw [opApp_eq_range, sum_range_succ, app, Fin.sum_univ_eq_sum_range
    (fun a => ι (P.coeff a) * D.δ^[a] y), coeff_natDegree, hP.leadingCoeff, map_one, one_mul,
    add_comm]

theorem kerOp_eq_ker {P : K[X]} (hP : P.Monic) :
    kerOp D ι P = ker D (fun i : Fin P.natDegree => ι (P.coeff i)) := by
  ext y
  show opApp D ι P y = 0 ↔ app D _ y = 0
  rw [app_eq_opApp hP]

/-- **(F)** for a nonzero operator. -/
theorem op_card_le {P : K[X]} (hP : P ≠ 0) {ι' : Type*} [Fintype ι'] (y : ι' → F)
    (hy : LinearIndependent k y) (hsol : ∀ j, opApp D ι P (y j) = 0) :
    Fintype.card ι' ≤ P.natDegree := by
  set m := P.natDegree
  have hlc : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hP
  have hιlc : ι P.leadingCoeff ≠ 0 := (map_ne_zero ι).2 hlc
  set c : Fin m → F := fun i => ι (P.coeff i / P.leadingCoeff)
  have happ : ∀ z, app D c z = (ι P.leadingCoeff)⁻¹ * opApp D ι P z := by
    intro z
    rw [opApp_eq_range, sum_range_succ, app, Fin.sum_univ_eq_sum_range
      (fun a => ι (P.coeff a / P.leadingCoeff) * D.δ^[a] z), coeff_natDegree, mul_add, mul_sum]
    rw [← mul_assoc, inv_mul_cancel₀ hιlc, one_mul, add_comm]
    congr 1
    refine sum_congr rfl fun a _ => ?_
    rw [map_div₀]; field_simp
  exact sol_card_le D c y hy fun j => by rw [happ, hsol, mul_zero]

theorem finrank_le_of_le_kerOp {P : K[X]} (hP : P ≠ 0) (W : Submodule k F) [FiniteDimensional k W]
    (hW : W ≤ kerOp D ι P) : Module.finrank k W ≤ P.natDegree := by
  set b := Module.finBasis k W
  have hli : LinearIndependent k (fun i => (b i : F)) :=
    b.linearIndependent.map' W.subtype (Submodule.ker_subtype W)
  have := op_card_le (D := D) (ι := ι) hP (fun i => (b i : F)) hli (fun i => hW (b i).2)
  simpa using this

theorem kerOp_comp_le (hι : ∀ a, ι (E.δ a) = D.δ (ι a)) (Q R : K[X]) :
    kerOp D ι R ≤ kerOp D ι (comp E Q R) := by
  intro y hy
  show opApp D ι (comp E Q R) y = 0
  rw [opApp_comp hι]
  have : opApp D ι R y = 0 := hy
  rw [this, opApp_zero]

/-- **The dimension count of Lemma operators (3).** -/
theorem finrank_ker_factor (hι : ∀ a, ι (E.δ a) = D.δ (ι a)) {L R Q : K[X]} (hL : L.Monic)
    (hR : R.Monic) (hQR : L = comp E Q R) [FiniteDimensional k (kerOp D ι L)]
    (hdim : Module.finrank k (kerOp D ι L) = L.natDegree) :
    Module.finrank k (kerOp D ι R) = R.natDegree := by
  have hsub : kerOp D ι R ≤ kerOp D ι L := hQR ▸ kerOp_comp_le hι Q R
  have : FiniteDimensional k (kerOp D ι R) := Submodule.finiteDimensional_of_le hsub
  have hQ0 : Q ≠ 0 := by
    rintro rfl; rw [comp_zero_left] at hQR; exact hL.ne_zero hQR
  obtain ⟨hdeg, -⟩ := comp_monic_deg (E := E) hR hQ0
  rw [← hQR] at hdeg
  -- the map `y ↦ R y` on `ker L`
  let φ : kerOp D ι L →ₗ[k] F :=
    { toFun := fun y => opApp D ι R y
      map_add' := fun x y => opApp_add D ι R x y
      map_smul' := fun a x => by
        simp only [RingHom.id_apply, Submodule.coe_smul, Algebra.smul_def]
        exact opApp_smul D ι R a x }
  have hrange : LinearMap.range φ ≤ kerOp D ι Q := by
    rintro _ ⟨y, rfl⟩
    show opApp D ι Q (opApp D ι R y) = 0
    rw [← opApp_comp hι, ← hQR]; exact y.2
  have h1 := finrank_le_of_le_kerOp (D := D) (ι := ι) hQ0 _ hrange
  have h2 := LinearMap.finrank_range_add_finrank_ker φ
  have h3 : Module.finrank k (LinearMap.ker φ) ≤ Module.finrank k (kerOp D ι R) := by
    have hinj : Function.Injective ((kerOp D ι L).subtype.comp (LinearMap.ker φ).subtype) :=
      (Submodule.injective_subtype _).comp (Submodule.injective_subtype _)
    have e := LinearMap.finrank_range_of_inj hinj
    rw [← e]
    apply Submodule.finrank_mono
    rintro _ ⟨y, rfl⟩
    exact y.2
  have h4 := finrank_le_of_le_kerOp (D := D) (ι := ι) hR.ne_zero (kerOp D ι R) le_rfl
  omega

/-! ### Automorphisms of the coefficients -/

variable (E) in
/-- `τ` commutes with the derivation of `K`. -/
def Commutes (τ : K ≃+* K) : Prop := ∀ a, τ (E.δ a) = E.δ (τ a)

variable {τ : K ≃+* K}

theorem map_mapδ (hτ : Commutes E τ) (Q : K[X]) :
    (mapδ E Q).map (τ : K →+* K) = mapδ E (Q.map (τ : K →+* K)) := by
  ext n
  rw [coeff_map, coeff_mapδ, coeff_mapδ, coeff_map]
  exact hτ _

theorem map_Dop (hτ : Commutes E τ) (Q : K[X]) :
    (Dop E Q).map (τ : K →+* K) = Dop E (Q.map (τ : K →+* K)) := by
  unfold Dop
  rw [Polynomial.map_add, Polynomial.map_mul, map_X, map_mapδ hτ]

theorem map_Dop_iter (hτ : Commutes E τ) (Q : K[X]) (n : ℕ) :
    ((Dop E)^[n] Q).map (τ : K →+* K) = (Dop E)^[n] (Q.map (τ : K →+* K)) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', map_Dop hτ, ih]

theorem map_comp (hτ : Commutes E τ) (P Q : K[X]) :
    (comp E P Q).map (τ : K →+* K) = comp E (P.map (τ : K →+* K)) (Q.map (τ : K →+* K)) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [comp_add_left, Polynomial.map_add, hp, hq, Polynomial.map_add, comp_add_left]
  | monomial n a =>
    rw [comp_monomial, Polynomial.map_mul, map_C, map_Dop_iter hτ, map_monomial, comp_monomial]

end SemialgMoments.DiffWr
