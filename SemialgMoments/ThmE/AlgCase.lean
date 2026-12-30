module

public import SemialgMoments.ThmE.Rep
public import SemialgMoments.ThmE.Regular

/-!
# Theorem E: Proposition algcase, abstractly

The field `F` stands for `𝔽_Σ`, with the monodromy group `Γ`. The data record the analytic facts
used in the proof of Proposition algcase:

* `K ⊇ K0` (for `ℂ(t) ⊇ 𝔸(t)`), the fixed field of `Γ` lies in `K` (Lemma invariants(1));
* `A0` (convergent Laurent series with algebraic coefficients), with `K ∩ A0 = K0`, and elements
  of `A0` algebraically independent over `K0` stay independent over `K` (Lemma constants);
* rings `Pz ⊆ Pp` (expansions with algebraic, respectively period, coefficients), where `Pz`
  contains `A0` and every element algebraic over `K0`;
* `Vpi` (expansions with coefficients in `πℙ`), a `Pp`-module inside `Pp`, and `VB` (expansions
  with coefficients in `𝔹`), a `Pz`-module, with `Vpi ∩ VB = 0` (Lemma twocoeff(1) and the
  uniqueness of expansions) and `Vpi ∩ Pz = 0` (the hypothesis (invpi)).

A tuple `y = (y', y'')` is admissible if its entries lie in `A0`, the orbits of its entries span
finite dimensional rational spaces (Lemma lattice), `γ y'_i - y'_i ∈ Vpi` (Lemma twocoeff(2))
and `γ y''_i ∈ VB` (Lemma twocoeff(3)).
-/

@[expose] public section
noncomputable section

namespace SemialgMoments.ThmE

open MvPolynomial
open scoped Classical
set_option linter.unusedSectionVars false

/-- The analytic data of Proposition algcase. -/
structure AlgCaseData (F : Type*) [Field F] (Γ : Type*) [Group Γ] [MulSemiringAction Γ F] where
  K0 : Subfield F
  K : Subfield F
  K0_le_K : K0 ≤ K
  fixK : ∀ γ : Γ, ∀ x ∈ K, γ • x = x
  fixed : ∀ x : F, (∀ γ : Γ, γ • x = x) → x ∈ K
  A0 : Subfield F
  K0_le_A0 : K0 ≤ A0
  constants : ∀ x ∈ K, x ∈ A0 → x ∈ K0
  constants_alg : ∀ {r : ℕ} (w : Fin r → F), (∀ a, w a ∈ A0) →
    AlgebraicIndependent K0 w → AlgebraicIndependent K w
  Pz : Subring F
  A0_le_Pz : ∀ x ∈ A0, x ∈ Pz
  alg_mem_Pz : ∀ x : F, IsAlgebraic K0 x → x ∈ Pz
  Pp : Subring F
  Pz_le_Pp : ∀ x ∈ Pz, x ∈ Pp
  Vpi : AddSubgroup F
  Vpi_le_Pp : ∀ x ∈ Vpi, x ∈ Pp
  Vpi_mul : ∀ a ∈ Pp, ∀ v ∈ Vpi, a * v ∈ Vpi
  VB : AddSubgroup F
  VB_mul : ∀ a ∈ Pz, ∀ v ∈ VB, a * v ∈ VB
  pi_B : ∀ x ∈ Vpi, x ∈ VB → x = 0
  pi_Pz : ∀ x ∈ Vpi, x ∈ Pz → x = 0

variable {F : Type*} [Field F] [CharZero F]
variable {Γ : Type*} [Group Γ] [MulSemiringAction Γ F]
variable (D : AlgCaseData F Γ)

/-- An admissible pair of tuples: `y'` on the moment side, `y''` on the diagonal side. -/
structure Admissible {ι' ι'' : Type*} (y' : ι' → F) (y'' : ι'' → F) : Prop where
  mem' : ∀ i, y' i ∈ D.A0
  mem'' : ∀ i, y'' i ∈ D.A0
  fin' : ∀ i, FiniteDimensional ℚ (Submodule.span ℚ (Set.range fun γ : Γ => γ • y' i))
  fin'' : ∀ i, FiniteDimensional ℚ (Submodule.span ℚ (Set.range fun γ : Γ => γ • y'' i))
  two2 : ∀ i (γ : Γ), γ • y' i - y' i ∈ D.Vpi
  two3 : ∀ i (γ : Γ), γ • y'' i ∈ D.VB

/-- In characteristic zero a family is algebraically independent if the partial derivatives of
every relation are relations as well. -/
theorem algebraicIndependent_of_pderiv {k : Type*} [Field k] [CharZero k] [Algebra k F]
    {σ : Type*} (w : σ → F)
    (h : ∀ Q : MvPolynomial σ k, aeval w Q = 0 → ∀ b, aeval w (pderiv b Q) = 0) :
    AlgebraicIndependent k w := by
  rw [algebraicIndependent_iff]
  by_contra hcon
  push Not at hcon
  have hex : ∃ n, ∃ Q : MvPolynomial σ k, aeval w Q = 0 ∧ Q ≠ 0 ∧ Q.totalDegree = n := by
    obtain ⟨Q, h1, h2⟩ := hcon; exact ⟨_, Q, h1, h2, rfl⟩
  obtain ⟨Q, hQ0, hQ, hQn⟩ := Nat.find_spec hex
  by_cases hdeg : Q.totalDegree = 0
  · rw [totalDegree_eq_zero_iff_eq_C] at hdeg
    rw [hdeg, aeval_C] at hQ0
    have : Q.coeff 0 = 0 := (algebraMap k F).injective (by rw [hQ0, map_zero])
    exact hQ (by rw [hdeg, this, map_zero])
  · -- a variable occurring in a monomial of `Q`
    obtain ⟨m, hm, hmdeg⟩ : ∃ m ∈ Q.support, m ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hdeg
      rw [totalDegree_eq_zero_iff_eq_C]
      ext m'
      by_cases hm' : m' ∈ Q.support
      · rw [hall m' hm', coeff_C, ite_eq_left rfl]
      · rw [notMem_support_iff] at hm'
        rw [hm', coeff_C]
        split_ifs with h0
        · rw [h0]; exact hm'.symm
        · rfl
    obtain ⟨b, hb⟩ : ∃ b, m b ≠ 0 := by
      by_contra hall; push Not at hall; exact hmdeg (Finsupp.ext hall)
    have hne : pderiv b Q ≠ 0 := by
      intro h0
      have := congrArg (fun P => P.coeff (m - Finsupp.single b 1)) h0
      simp only [coeff_pderiv, AddMonoidAlgebra.coeff_zero] at this
      have hm' : m - Finsupp.single b 1 + Finsupp.single b 1 = m := by
        ext c; by_cases hc : c = b
        · subst hc; simp; omega
        · simp [Finsupp.single_apply, Ne.symm hc]
      rw [hm'] at this
      rcases mul_eq_zero.1 this with h1 | h1
      · exact (mem_support_iff.1 hm) h1
      · have : (((m - Finsupp.single b 1 : σ →₀ ℕ) b : ℕ) : k) + 1 = (m b : k) := by
          have e : (m - Finsupp.single b 1 : σ →₀ ℕ) b = m b - 1 := by simp
          rw [e, Nat.cast_sub (Nat.one_le_iff_ne_zero.2 hb)]; ring
        rw [this] at h1
        exact hb (by exact_mod_cast h1)
    have hlt : (pderiv b Q).totalDegree < Q.totalDegree := by
      have hpos : 0 < Q.totalDegree := Nat.pos_of_ne_zero hdeg
      suffices (pderiv b Q).totalDegree ≤ Q.totalDegree - 1 by omega
      apply Finset.sup_le
      intro m' hm'
      rw [mem_support_iff, coeff_pderiv] at hm'
      have h1 : m' + Finsupp.single b 1 ∈ Q.support :=
        mem_support_iff.2 (left_ne_zero_of_mul hm')
      have h2 := le_totalDegree h1
      have h3 : (m' + Finsupp.single b 1).sum (fun _ e => e) = m'.sum (fun _ e => e) + 1 := by
        rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]
      show (m'.sum fun _ e => e) ≤ Q.totalDegree - 1
      omega
    exact Nat.find_min hex (hQn ▸ hlt) ⟨pderiv b Q, h Q hQ0 b, hne, rfl⟩

namespace AlgCaseData

instance : CharZero D.K0 := RingHom.charZero (algebraMap D.K0 F)

theorem ratCast_mem_Pp (q : ℚ) : (q : F) ∈ D.Pp :=
  D.Pz_le_Pp _ (D.A0_le_Pz _ (D.K0_le_A0 (SubfieldClass.ratCast_mem D.K0 q)))

theorem aeval_mem {σ : Type*} (S : Subring F) (hS : ∀ c ∈ D.K0, c ∈ S) (z : σ → F)
    (hz : ∀ s, z s ∈ S) (p : MvPolynomial σ D.K0) : aeval z p ∈ S := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [aeval_C]; exact hS _ a.2
  | add p q hp hq => rw [map_add]; exact S.add_mem hp hq
  | mul_X p i hp => rw [map_mul, aeval_X]; exact S.mul_mem hp (hz i)

theorem smul_aeval {σ : Type*} (γ : Γ) (z : σ → F) (p : MvPolynomial σ D.K0) :
    γ • aeval z p = aeval (fun s => γ • z s) p := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [aeval_C, aeval_C]; exact D.fixK γ _ (D.K0_le_K a.2)
  | add p q hp hq => rw [map_add, smul_add, hp, hq, map_add]
  | mul_X p i hp => rw [map_mul, smul_mul', hp, aeval_X, map_mul, aeval_X]

/-- `γ` as a `K0`-algebra automorphism. -/
def gammaAlgHom (γ : Γ) : F →ₐ[D.K0] F :=
  { MulSemiringAction.toRingHom Γ F γ with
    commutes' := fun a => D.fixK γ _ (D.K0_le_K a.2) }

/-- **Proposition algcase(1).** `K0` is algebraically closed in `K0(y')`. -/
theorem algcase1 {ι' ι'' : Type*} {y' : ι' → F} {y'' : ι'' → F} (hy : Admissible D y' y'') :
    AlgClosedIn (IntermediateField.adjoin D.K0 (Set.range y')) := by
  intro R hR halg
  obtain ⟨p, q, rfl⟩ := (IntermediateField.mem_adjoin_range_iff (F := D.K0) y' R).1 hR
  have hA0 : ∀ s, y' s ∈ D.A0 := hy.mem'
  have hPp : ∀ s, y' s ∈ D.Pp := fun s => D.Pz_le_Pp _ (D.A0_le_Pz _ (hA0 s))
  have hK0Pp : ∀ c ∈ D.K0, c ∈ D.Pp := fun c hc => D.Pz_le_Pp _ (D.A0_le_Pz _ (D.K0_le_A0 hc))
  -- the differences `P(γ y') - P(y')` lie in `Vpi`
  have hdiff : ∀ (γ : Γ) (P : MvPolynomial ι' D.K0),
      aeval (fun s => γ • y' s) P - aeval y' P ∈ D.Vpi := by
    intro γ P
    induction P using MvPolynomial.induction_on with
    | C a => rw [aeval_C, aeval_C, sub_self]; exact D.Vpi.zero_mem
    | add p q hp hq =>
      rw [map_add, map_add, add_sub_add_comm]; exact D.Vpi.add_mem hp hq
    | mul_X P i hP =>
      rw [map_mul, map_mul, aeval_X, aeval_X]
      have e : aeval (fun s => γ • y' s) P * γ • y' i - aeval y' P * y' i =
          (γ • y' i) * (aeval (fun s => γ • y' s) P - aeval y' P)
            + aeval y' P * (γ • y' i - y' i) := by ring
      rw [e]
      refine D.Vpi.add_mem (D.Vpi_mul _ ?_ _ hP) (D.Vpi_mul _ ?_ _ (hy.two2 i γ))
      · have := D.Vpi.add_mem (hy.two2 i γ) (D.Vpi.zero_mem)
        rw [add_zero] at this
        have h2 := D.Pp.add_mem (D.Vpi_le_Pp _ (hy.two2 i γ)) (hPp i)
        rwa [sub_add_cancel] at h2
      · exact D.aeval_mem D.Pp hK0Pp _ hPp P
  set Pv := aeval y' p
  set Qv := aeval y' q
  by_cases hQ : Qv = 0
  · rw [hQ, div_zero]; exact IntermediateField.zero_mem _
  set R := Pv / Qv with hRdef
  have hRA0 : R ∈ D.A0 := D.A0.div_mem (D.aeval_mem D.A0.toSubring (fun c hc => D.K0_le_A0 hc)
    _ hA0 p) (D.aeval_mem D.A0.toSubring (fun c hc => D.K0_le_A0 hc) _ hA0 q)
  have hfix : ∀ γ : Γ, γ • R = R := by
    intro γ
    have hRQ : R * Qv = Pv := div_mul_cancel₀ _ hQ
    have hγ : (γ • R) * aeval (fun s => γ • y' s) q = aeval (fun s => γ • y' s) p := by
      rw [← D.smul_aeval, ← D.smul_aeval, ← smul_mul', hRQ]
    have e : (γ • R - R) * Qv = (aeval (fun s => γ • y' s) p - Pv)
        - (γ • R) * (aeval (fun s => γ • y' s) q - Qv) := by
      rw [mul_sub, hγ, ← hRQ]; ring
    have hlhs : (γ • R - R) * Qv ∈ D.Pz := by
      have hγR : γ • R ∈ D.Pz := D.alg_mem_Pz _ (IsAlgebraic.algHom (D.gammaAlgHom γ) halg)
      have hR : R ∈ D.Pz := D.alg_mem_Pz _ halg
      exact D.Pz.mul_mem (D.Pz.sub_mem hγR hR)
        (D.A0_le_Pz _ (D.aeval_mem D.A0.toSubring (fun c hc => D.K0_le_A0 hc) _ hA0 q))
    have hrhs : (γ • R - R) * Qv ∈ D.Vpi := by
      rw [e]
      refine D.Vpi.sub_mem (hdiff γ p) (D.Vpi_mul _ ?_ _ (hdiff γ q))
      exact D.Pz_le_Pp _ (D.alg_mem_Pz _ (IsAlgebraic.algHom (D.gammaAlgHom γ) halg))
    have h0 := D.pi_Pz _ hrhs hlhs
    rcases mul_eq_zero.1 h0 with h | h
    · exact sub_eq_zero.1 h
    · exact absurd h hQ
  have hRK0 : R ∈ D.K0 := D.constants _ (D.fixed _ hfix) hRA0
  exact IntermediateField.mem_bot.2 ⟨⟨R, hRK0⟩, rfl⟩

theorem sum_reindex {ι κ M : Type*} [Fintype ι] [Fintype κ] [AddCommMonoid M] (J : κ → ι)
    (hJ : Function.Injective J) (g : ι → M) (hg : ∀ i, i ∉ Set.range J → g i = 0) :
    ∑ i, g i = ∑ a, g (J a) := by
  classical
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image J)) (fun i _ hi => hg i (by
    rintro ⟨a, rfl⟩; exact hi (Finset.mem_image_of_mem _ (Finset.mem_univ a))))]
  rw [Finset.sum_image (fun a _ b _ h => hJ h)]

/-- **Proposition algcase(2)**, in the form used for linear disjointness: independent subfamilies
of `y'` and of `y''` together are independent over `K0`. -/
theorem algcase2 {ι' ι'' : Type*} [Fintype ι'] [Fintype ι''] {y' : ι' → F} {y'' : ι'' → F}
    (hy : Admissible D y' y'') {r' r'' : ℕ} (J' : Fin r' → ι') (J'' : Fin r'' → ι'')
    (h' : AlgebraicIndependent D.K0 (y' ∘ J')) (h'' : AlgebraicIndependent D.K0 (y'' ∘ J'')) :
    AlgebraicIndependent D.K0 (Sum.elim (y' ∘ J') (y'' ∘ J'')) := by
  set y : ι' ⊕ ι'' → F := Sum.elim y' y'' with hydef
  have hyA0 : ∀ i, y i ∈ D.A0 := by rintro (i | i); exacts [hy.mem' i, hy.mem'' i]
  have hfin : ∀ i, FiniteDimensional ℚ (Submodule.span ℚ (Set.range fun γ : Γ => γ • y i)) := by
    rintro (i | i); exacts [hy.fin' i, hy.fin'' i]
  obtain ⟨q', hdet', hvan'⟩ := rank_q D.K D.fixed y hfin (Sum.inl ∘ J')
    (D.constants_alg (y' ∘ J') (fun a => hy.mem' _) h')
  obtain ⟨q'', hdet'', hvan''⟩ := rank_q D.K D.fixed y hfin (Sum.inr ∘ J'')
    (D.constants_alg (y'' ∘ J'') (fun a => hy.mem'' _) h'')
  have hK0Pp : ∀ c ∈ D.K0, c ∈ D.Pp := fun c hc => D.Pz_le_Pp _ (D.A0_le_Pz _ (D.K0_le_A0 hc))
  set idx : Fin r' ⊕ Fin r'' → ι' ⊕ ι'' := Sum.map J' J''
  have hJ' : Function.Injective J' := h'.injective.of_comp
  have hJ'' : Function.Injective J'' := h''.injective.of_comp
  have hinj : Function.Injective idx := Sum.map_injective.2 ⟨hJ', hJ''⟩
  have hw : Sum.elim (y' ∘ J') (y'' ∘ J'') = y ∘ idx := by funext c; rcases c with c | c <;> rfl
  apply algebraicIndependent_of_pderiv
  intro Q hQ b
  set P : MvPolynomial (ι' ⊕ ι'') F := MvPolynomial.map (algebraMap D.K0 F) (rename idx Q)
  have hPγ : ∀ γ : Γ, aeval (fun i => γ • y i) P = 0 := by
    intro γ
    rw [MvPolynomial.aeval_map_algebraMap, ← D.smul_aeval, aeval_rename, ← hw, hQ, smul_zero]
  have hd : ∀ i, aeval y (pderiv i P) = aeval y (pderiv i (rename idx Q)) := by
    intro i; rw [pderiv_map, MvPolynomial.aeval_map_algebraMap]
  have hd_in : ∀ c, aeval y (pderiv (idx c) (rename idx Q)) = aeval (y ∘ idx) (pderiv c Q) := by
    intro c; rw [pderiv_rename hinj, aeval_rename]
  have hd_out : ∀ i, i ∉ Set.range idx → pderiv i (rename idx Q) = 0 := by
    intro i hi
    apply pderiv_eq_zero_of_notMem_vars
    intro hv
    obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 (vars_rename idx Q hv)
    exact hi ⟨c, rfl⟩
  have hdA0 : ∀ i, aeval y (pderiv i P) ∈ D.A0 := by
    intro i; rw [hd]
    exact D.aeval_mem D.A0.toSubring (fun c hc => D.K0_le_A0 hc) _ hyA0 _
  set Z : (Γ →₀ ℚ) → ι' ⊕ ι'' → F := fun q i => q.sum fun γ c => (c : F) * (γ • y i - y i)
  -- the split `U + U' = 0` gives `U = 0` and `U' = 0`
  have hsplit : ∀ q : Γ →₀ ℚ, ∑ i, aeval y (pderiv i P) * Z q i = 0 →
      (∑ i : ι', aeval y (pderiv (Sum.inl i) P) * Z q (Sum.inl i) = 0) ∧
      (∑ i : ι'', aeval y (pderiv (Sum.inr i) P) * Z q (Sum.inr i) = 0) := by
    intro q hq
    rw [Fintype.sum_sum_type] at hq
    set U := ∑ i : ι', aeval y (pderiv (Sum.inl i) P) * Z q (Sum.inl i)
    set U' := ∑ i : ι'', aeval y (pderiv (Sum.inr i) P) * Z q (Sum.inr i)
    have hU : U ∈ D.Vpi := by
      refine D.Vpi.sum_mem fun i _ => D.Vpi_mul _ (D.Pz_le_Pp _ (D.A0_le_Pz _ (hdA0 _))) _ ?_
      exact D.Vpi.sum_mem fun γ _ => D.Vpi_mul _ (D.ratCast_mem_Pp _) _ (hy.two2 i γ)
    have hU' : U' ∈ D.VB := by
      refine D.VB.sum_mem fun i _ => D.VB_mul _ (D.A0_le_Pz _ (hdA0 _)) _ ?_
      refine D.VB.sum_mem fun γ _ => D.VB_mul _ (D.A0_le_Pz _ (D.K0_le_A0
        (SubfieldClass.ratCast_mem D.K0 _))) _ ?_
      have h1 := hy.two3 i (1 : Γ)
      rw [one_smul] at h1
      exact D.VB.sub_mem (hy.two3 i γ) h1
    have hUB : U ∈ D.VB := by
      have : U = -U' := eq_neg_of_add_eq_zero_left hq
      rw [this]; exact D.VB.neg_mem hU'
    have hU0 := D.pi_B _ hU hUB
    exact ⟨hU0, by rw [hU0, zero_add] at hq; exact hq⟩
  -- a determinant argument on each side
  have hside' : ∀ a : Fin r', aeval (y ∘ idx) (pderiv (Sum.inl a) Q) = 0 := by
    have hM : (Matrix.of fun j a => (q' j).sum fun γ c => (c : F) *
        (γ • y ((Sum.inl ∘ J') a) - y ((Sum.inl ∘ J') a))).mulVec
        (fun a => aeval (y ∘ idx) (pderiv (Sum.inl a) Q)) = 0 := by
      funext j
      have h1 := (hsplit (q' j) (hvan' j P hPγ)).1
      rw [sum_reindex J' hJ' (fun i => aeval y (pderiv (Sum.inl i) P) * Z (q' j) (Sum.inl i))
        (fun i hi => by
        show aeval y (pderiv (Sum.inl i) P) * Z (q' j) (Sum.inl i) = 0
        rw [hd, hd_out _ (by rintro ⟨c, hc⟩; rcases c with c | c
                             · exact hi ⟨c, Sum.inl_injective hc⟩
                             · exact Sum.inr_ne_inl hc), map_zero, zero_mul])] at h1
      rw [Pi.zero_apply, ← h1]
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [hd, show (Sum.inl (J' a) : ι' ⊕ ι'') = idx (Sum.inl a) from rfl, hd_in, mul_comm]; rfl
    intro a
    exact congrFun (Matrix.eq_zero_of_mulVec_eq_zero hdet' hM) a
  have hside'' : ∀ a : Fin r'', aeval (y ∘ idx) (pderiv (Sum.inr a) Q) = 0 := by
    have hM : (Matrix.of fun j a => (q'' j).sum fun γ c => (c : F) *
        (γ • y ((Sum.inr ∘ J'') a) - y ((Sum.inr ∘ J'') a))).mulVec
        (fun a => aeval (y ∘ idx) (pderiv (Sum.inr a) Q)) = 0 := by
      funext j
      have h1 := (hsplit (q'' j) (hvan'' j P hPγ)).2
      rw [sum_reindex J'' hJ'' (fun i => aeval y (pderiv (Sum.inr i) P) * Z (q'' j) (Sum.inr i))
        (fun i hi => by
        show aeval y (pderiv (Sum.inr i) P) * Z (q'' j) (Sum.inr i) = 0
        rw [hd, hd_out _ (by rintro ⟨c, hc⟩; rcases c with c | c
                             · exact Sum.inl_ne_inr hc
                             · exact hi ⟨c, Sum.inr_injective hc⟩), map_zero, zero_mul])] at h1
      rw [Pi.zero_apply, ← h1]
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [hd, show (Sum.inr (J'' a) : ι' ⊕ ι'') = idx (Sum.inr a) from rfl, hd_in, mul_comm]; rfl
    intro a
    exact congrFun (Matrix.eq_zero_of_mulVec_eq_zero hdet'' hM) a
  rw [hw]
  rcases b with a | a
  · exact hside' a
  · exact hside'' a

end AlgCaseData

/-- A finite family has a subfamily which is a transcendence basis of the field it generates. -/
theorem exists_trBasis_finset {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω] {ι : Type*}
    [Fintype ι] (y : ι → Ω) :
    ∃ s : Finset ι, AlgebraicIndepOn k y (s : Set ι) ∧
      ∀ ℓ ∈ IntermediateField.adjoin k (Set.range y),
        IsAlgebraic (Algebra.adjoin k (y '' (s : Set ι))) ℓ := by
  classical
  set P := Finset.univ.powerset.filter fun s : Finset ι => AlgebraicIndepOn k y (s : Set ι)
  have hne : P.Nonempty := ⟨∅, by
    simp only [P, Finset.mem_filter, Finset.mem_powerset, Finset.empty_subset, true_and,
      Finset.coe_empty]
    exact algebraicIndependent_empty_type⟩
  obtain ⟨s, hsP, hmax⟩ := Finset.exists_max_image P Finset.card hne
  have hs : AlgebraicIndepOn k y (s : Set ι) := (Finset.mem_filter.1 hsP).2
  set S := Algebra.adjoin k (y '' (s : Set ι))
  have hy : ∀ i, IsAlgebraic S (y i) := by
    intro i
    by_cases hi : i ∈ s
    · have : y i ∈ S := Algebra.subset_adjoin ⟨i, hi, rfl⟩
      exact isAlgebraic_algebraMap (⟨y i, this⟩ : S)
    · by_contra htr
      have hins : AlgebraicIndepOn k y (insert i (s : Set ι)) :=
        (AlgebraicIndepOn.insert_iff (Finset.mem_coe.not.2 hi)).2 ⟨hs, htr⟩
      have hmem : insert i s ∈ P := by
        simp only [P, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and,
          Finset.coe_insert]
        exact hins
      have := hmax _ hmem
      rw [Finset.card_insert_of_notMem hi] at this
      omega
  have hpoly : ∀ p : MvPolynomial ι k, IsAlgebraic S (aeval y p) := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a =>
      rw [aeval_C]
      exact isAlgebraic_algebraMap (algebraMap k S a)
    | add p q hp hq => rw [map_add]; exact hp.add hq
    | mul_X p i hp => rw [map_mul, aeval_X]; exact hp.mul (hy i)
  refine ⟨s, hs, fun ℓ hℓ => ?_⟩
  obtain ⟨p, q, rfl⟩ := (IntermediateField.mem_adjoin_range_iff (F := k) y ℓ).1 hℓ
  rw [div_eq_mul_inv]
  exact (hpoly p).mul (IsAlgebraic.inv_iff.2 (hpoly q))

namespace AlgCaseData

/-- **Proposition algcase(3).** `K0(y')` and `K0(y'')` are linearly disjoint over `K0`. -/
theorem algcase3 {ι' ι'' : Type*} [Fintype ι'] [Fintype ι''] {y' : ι' → F} {y'' : ι'' → F}
    (hy : Admissible D y' y'') :
    (IntermediateField.adjoin D.K0 (Set.range y')).LinearDisjoint
      (IntermediateField.adjoin D.K0 (Set.range y'')) := by
  classical
  obtain ⟨s', hs'ind, hs'alg⟩ := exists_trBasis_finset (k := D.K0) y'
  obtain ⟨s'', hs''ind, hs''alg⟩ := exists_trBasis_finset (k := D.K0) y''
  set J' : Fin s'.card → ι' := fun a => (s'.equivFin.symm a : ι')
  set J'' : Fin s''.card → ι'' := fun a => (s''.equivFin.symm a : ι'')
  have hJ'r : Set.range (y' ∘ J') = y' '' (s' : Set ι') := by
    ext z; constructor
    · rintro ⟨a, rfl⟩; exact ⟨_, (s'.equivFin.symm a).2, rfl⟩
    · rintro ⟨i, hi, rfl⟩; exact ⟨s'.equivFin ⟨i, hi⟩, by simp [J']⟩
  have hJ''r : Set.range (y'' ∘ J'') = y'' '' (s'' : Set ι'') := by
    ext z; constructor
    · rintro ⟨a, rfl⟩; exact ⟨_, (s''.equivFin.symm a).2, rfl⟩
    · rintro ⟨i, hi, rfl⟩; exact ⟨s''.equivFin ⟨i, hi⟩, by simp [J'']⟩
  have h' : AlgebraicIndependent D.K0 (y' ∘ J') :=
    hs'ind.comp _ s'.equivFin.symm.injective
  have h'' : AlgebraicIndependent D.K0 (y'' ∘ J'') :=
    hs''ind.comp _ s''.equivFin.symm.injective
  have hboth := D.algcase2 hy J' J'' h' h''
  refine lang_linearDisjoint _ _ (D.algcase1 hy) (y' ∘ J') (fun e he => ?_) (y'' ∘ J'')
    (fun a => IntermediateField.subset_adjoin _ _ ⟨J'' a, rfl⟩) hboth (fun ℓ hℓ => ?_)
  · rw [hJ'r]; exact hs'alg e he
  · rw [hJ''r]; exact hs''alg ℓ hℓ

end AlgCaseData

end SemialgMoments.ThmE
