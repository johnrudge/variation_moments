module

public import SemialgMoments.Families.Eventual

/-!
# Uniform finiteness

**`uniform_finite`**: in a semialgebraic family of subsets of `ℝ` parametrised by `ℝⁿ`, the finite
members have uniformly bounded cardinality. Via quantifier elimination, the frontier of every member
lies in the root set of the specialisations of the finitely many polynomials of one
quantifier-free formula. The roots of a nonzero specialisation number at most its total degree.
-/

@[expose] public section
noncomputable section

open Set Topology

namespace SemialgMoments.Families.OMin

open OAI.NumberTheory.Transcendence.Geo

local notation "U" => (Set.univ : Set ℝ)

/-- The point of `ℝ^{Option (Fin n)}` with `none ↦ t` and `some i ↦ x i`. -/
def ext {n : ℕ} (x : Fin n → ℝ) (t : ℝ) : Option (Fin n) → ℝ := fun o => o.elim t x

/-- The specialisation of a polynomial at `x`, as a polynomial in `t`. -/
def spec {R : Type*} [CommRing R] (e : R →+* ℝ) {n : ℕ} (x : Fin n → ℝ)
    (f : MvPolynomial (Option (Fin n)) R) : Polynomial ℝ :=
  MvPolynomial.eval₂ (Polynomial.C.comp e)
    (fun o => o.elim Polynomial.X fun i => Polynomial.C (x i)) f

theorem eval_spec {R : Type*} [CommRing R] (e : R →+* ℝ) {n : ℕ} (x : Fin n → ℝ)
    (f : MvPolynomial (Option (Fin n)) R) (t : ℝ) :
    (spec e x f).eval t = MvPolynomial.eval₂ e (ext x t) f := by
  rw [spec, ← Polynomial.coe_evalRingHom, MvPolynomial.eval₂_comp_left]
  congr 1
  · ext r; simp
  · funext o; cases o <;> simp [ext]

theorem natDegree_spec_le {R : Type*} [CommRing R] (e : R →+* ℝ) {n : ℕ} (x : Fin n → ℝ)
    (f : MvPolynomial (Option (Fin n)) R) : (spec e x f).natDegree ≤ f.totalDegree := by
  rw [spec, MvPolynomial.eval₂_eq]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun d hd => ?_
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  refine le_trans ?_ (MvPolynomial.le_totalDegree hd)
  rw [Finsupp.sum]
  refine Finset.sum_le_sum fun o _ => (Polynomial.natDegree_pow_le).trans ?_
  have : (Option.elim o Polynomial.X fun i => Polynomial.C (x i)).natDegree ≤ 1 := by
    cases o
    · simp
    · simp
  calc d o * _ ≤ d o * 1 := Nat.mul_le_mul_left _ this
    _ = d o := mul_one _

theorem frontier_spec_pos {R : Type*} [CommRing R] (e : R →+* ℝ) {n : ℕ}
    (f : MvPolynomial (Option (Fin n)) R) (x : Fin n → ℝ) :
    ∃ T : Finset ℝ, T.card ≤ f.totalDegree ∧
      frontier {t : ℝ | 0 < MvPolynomial.eval₂ e (ext x t) f} ⊆ T := by
  simp_rw [← eval_spec]
  by_cases hg : spec e x f = 0
  · exact ⟨∅, by simp, by simp [hg]⟩
  · refine ⟨(spec e x f).roots.toFinset, ?_, ?_⟩
    · exact (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans
        (natDegree_spec_le e x f))
    · refine (frontier_lt_subset_eq continuous_const (spec e x f).continuous).trans ?_
      intro t ht
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hg]
      exact ht.symm

theorem QF.frontier_uniform {R : Type*} [CommRing R] {e : R →+* ℝ} {n : ℕ}
    {p : (Option (Fin n) → ℝ) → Prop} (hp : SA.QF e p) :
    ∃ D : ℕ, ∀ x : Fin n → ℝ, ∃ T : Finset ℝ, T.card ≤ D ∧
      frontier {t : ℝ | p (ext x t)} ⊆ T := by
  induction hp with
  | pos f => exact ⟨f.totalDegree, frontier_spec_pos e f⟩
  | and _ _ ih ij =>
    obtain ⟨D₁, h₁⟩ := ih
    obtain ⟨D₂, h₂⟩ := ij
    refine ⟨D₁ + D₂, fun x => ?_⟩
    obtain ⟨T₁, hc₁, hs₁⟩ := h₁ x
    obtain ⟨T₂, hc₂, hs₂⟩ := h₂ x
    classical
    refine ⟨T₁ ∪ T₂, (Finset.card_union_le _ _).trans (Nat.add_le_add hc₁ hc₂), ?_⟩
    refine (frontier_inter_subset _ _).trans ?_
    rw [Finset.coe_union]
    exact union_subset_union (inter_subset_left.trans hs₁) (inter_subset_right.trans hs₂)
  | not _ ih =>
    obtain ⟨D, h⟩ := ih
    refine ⟨D, fun x => ?_⟩
    obtain ⟨T, hc, hs⟩ := h x
    refine ⟨T, hc, ?_⟩
    rename_i q _
    have : {t : ℝ | ¬ q (ext x t)} = {t : ℝ | q (ext x t)}ᶜ := rfl
    rw [this, frontier_compl]; exact hs

/-- A finite subset of `ℝ` lies in its frontier. -/
theorem subset_frontier_of_finite {S : Set ℝ} (hS : S.Finite) : S ⊆ frontier S := by
  intro x hx
  refine ⟨subset_closure hx, fun hint => ?_⟩
  obtain ⟨c, d, hxcd, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.1 (mem_interior_iff_mem_nhds.1 hint)
  exact Ioo_infinite (hxcd.1.trans hxcd.2) (hS.subset hsub)

/-- **Uniform finiteness.** -/
theorem uniform_finite {n : ℕ} {P : (Fin n → ℝ) → ℝ → Prop}
    (hP : SA U fun p : (Fin n → ℝ) × ℝ => P p.1 p.2) :
    ∃ N : ℕ, ∀ x, {t | P x t}.Finite → {t | P x t}.ncard ≤ N := by
  have hqe : SA.QE := SA.QE.assembled
  have hP' : SA U fun v : Option (Fin n) → ℝ => P (fun i => v (some i)) (v none) := by sadef
  obtain ⟨D, hD⟩ := QF.frontier_uniform hP'.qf
  refine ⟨D, fun x hfin => ?_⟩
  obtain ⟨T, hc, hs⟩ := hD x
  have : {t | P x t} ⊆ T := (subset_frontier_of_finite hfin).trans (by
    have he : {t : ℝ | P (fun i => ext x t (some i)) (ext x t none)} = {t | P x t} := rfl
    rw [← he]; exact hs)
  calc {t | P x t}.ncard ≤ (T : Set ℝ).ncard := ncard_le_ncard this T.finite_toSet
    _ = T.card := ncard_coe_finset T
    _ ≤ D := hc

end SemialgMoments.Families.OMin
