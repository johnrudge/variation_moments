module

public import SemialgMoments.ThmE.Analytic.Stability
public import SemialgMoments.ThmE.Analytic.ModelC
public import SemialgMoments.ThmE.Analytic.SpecialPF
public import SemialgMoments.ThmE.Analytic.FamBound

/-!
# Auxiliary facts for the proof of Lemma special

The hypothesis `ComplexDataHyp` (Lemma complexdata), the operator of a single family at the
point (`exists_series_op`), and small lemmas on polynomials and radii.
-/

@[expose] public section
noncomputable section

open Filter Topology Set Metric Complex
open scoped Classical PowerSeries

namespace SemialgMoments.ThmE.Analytic

open SemialgMoments.Monodromy SemialgMoments.PSEval SemialgMoments.ThmE.Concrete

/-- **Lemma complexdata**, for the value of one polynomial family at a complex point: there are a
finite set `Σ` and `τ > 0` with `(0, τ) ∩ Σ = ∅` such that, for every `t₀ ∈ (0, τ)`, the series
converges beyond `t₀`, its sum is a Nilsson germ at `t₀` continuable off `Σ`, and its
continuations lie in a finite-dimensional monodromy-stable space. -/
def ComplexDataHyp : Prop :=
  ∀ (Param : Type) (c : Param → ℂ) (W : Fam Param),
    ∃ (Sg : Set ℂ) (hSg : Sg.Finite) (τ : ℝ), 0 < τ ∧ (∀ s : ℝ, 0 < s → s < τ → (s : ℂ) ∉ Sg) ∧
      ∀ t₀ : ℝ, 0 < t₀ → t₀ < τ →
        ∃ (ρ : ℝ) (hρ : ‖(t₀ : ℂ)‖ < ρ) (hW : fval c W ∈ CR (t₀ : ℂ) hSg ρ hρ) (m : ℕ)
          (v : Fin m → NR (t₀ : ℂ) hSg),
          sumN hSg hρ ⟨_, hW⟩ ∈ cSpan hSg v ∧
          ∀ (g : Γ Sg t₀) (x : NR (t₀ : ℂ) hSg), x ∈ cSpan hSg v → ∃ y ∈ cSpan hSg v,
            g • algebraMap (NR (t₀ : ℂ) hSg) (FN (t₀ := (t₀ : ℂ)) hSg) x =
              algebraMap (NR (t₀ : ℂ) hSg) (FN (t₀ := (t₀ : ℂ)) hSg) y

/-! ### Small lemmas -/

theorem polyOf_coeff_eq {d : ℕ} {P : Polynomial ℂ} (hP : P.natDegree ≤ d) :
    polyOf (fun j : Fin (d + 1) => P.coeff j) = P := by
  ext j
  by_cases hj : j < d + 1
  · exact polyOf_coeff _ ⟨j, hj⟩
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (p := P) (by omega)]
    simp only [polyOf, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [ite_eq_right]; intro h; have := k.2; omega

theorem coe_polyOf {d : ℕ} (v : Fin (d + 1) → ℂ) :
    ((polyOf v : Polynomial ℂ) : ℂ⟦X⟧) = ∑ j, PowerSeries.C (v j) * PowerSeries.X ^ (j : ℕ) := by
  ext n
  rw [Polynomial.coeff_coe, map_sum]
  simp only [polyOf, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow,
    PowerSeries.coeff_C_mul_X_pow]

/-- Removing vanishing top coefficients of a relation. -/
theorem exists_trim {m : ℕ} (P : Fin (m + 1) → Polynomial ℂ) (hP : ∃ k, P k ≠ 0) (f : ℂ⟦X⟧)
    (hrel : ∑ k, (P k : ℂ⟦X⟧) * dt k f = 0) :
    ∃ (ℓ : ℕ) (P' : Fin (ℓ + 1) → Polynomial ℂ), P' (Fin.last ℓ) ≠ 0 ∧
      ∑ k, (P' k : ℂ⟦X⟧) * dt k f = 0 := by
  set Pn : ℕ → Polynomial ℂ := fun k => if h : k < m + 1 then P ⟨k, h⟩ else 0
  have hs : (Finset.univ.filter fun k : Fin (m + 1) => P k ≠ 0).Nonempty := by
    obtain ⟨k, hk⟩ := hP; exact ⟨k, by simp [hk]⟩
  set ℓ := ((Finset.univ.filter fun k : Fin (m + 1) => P k ≠ 0).max' hs : ℕ)
  have hℓm : ℓ < m + 1 := ((Finset.univ.filter fun k : Fin (m + 1) => P k ≠ 0).max' hs).2
  have hℓ : P ⟨ℓ, hℓm⟩ ≠ 0 := by
    have := Finset.max'_mem _ hs
    simp only [Finset.mem_filter] at this
    exact this.2
  have hzero : ∀ k, ℓ < k → Pn k = 0 := by
    intro k hk
    simp only [Pn]
    split_ifs with h
    · by_contra hne
      have hmem : (⟨k, h⟩ : Fin (m + 1)) ∈ Finset.univ.filter fun k : Fin (m + 1) => P k ≠ 0 := by
        rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, hne⟩
      have := Finset.le_max' _ _ hmem
      exact absurd hk (not_lt.2 (by exact_mod_cast this))
    · rfl
  refine ⟨ℓ, fun k => Pn k, ?_, ?_⟩
  · simp only [Fin.val_last, Pn, dite_eq_left hℓm]; exact hℓ
  · have h1 : ∑ k, (P k : ℂ⟦X⟧) * dt k f = ∑ k ∈ Finset.range (m + 1), (Pn k : ℂ⟦X⟧) * dt k f := by
      rw [← Fin.sum_univ_eq_sum_range (fun k => (Pn k : ℂ⟦X⟧) * dt k f)]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [Pn, dite_eq_left k.2, Fin.eta]
    have h2 : ∑ k ∈ Finset.range (m + 1), (Pn k : ℂ⟦X⟧) * dt k f =
        ∑ k ∈ Finset.range (ℓ + 1), (Pn k : ℂ⟦X⟧) * dt k f := by
      symm
      refine Finset.sum_subset (Finset.range_subset_range.2 (by omega)) fun k _ hk => ?_
      rw [hzero k (by simp at hk; omega), Polynomial.coe_zero, zero_mul]
    rw [Fin.sum_univ_eq_sum_range (fun k => (Pn k : ℂ⟦X⟧) * dt k f) (ℓ + 1), ← h2, ← h1, hrel]

theorem exists_real_avoid {F : Set ℂ} (hF : F.Finite) {ε : ℝ} (hε : 0 < ε) :
    ∃ t : ℝ, 0 < t ∧ t < ε ∧ (t : ℂ) ∉ F := by
  have hinf : (Ioo (0 : ℝ) ε).Infinite := Ioo_infinite hε
  have hpre : ((fun t : ℝ => (t : ℂ)) ⁻¹' F).Finite :=
    hF.preimage (Complex.ofReal_injective.injOn)
  obtain ⟨t, ht, htF⟩ := (hinf.sdiff hpre).nonempty
  exact ⟨t, ht.1, ht.2, htF⟩

theorem AbsConv.mono_radius {f : ℂ⟦X⟧} {ρ ρ' : ℝ} (hf : AbsConv f ρ) (h0 : 0 ≤ ρ') (h : ρ' ≤ ρ) :
    AbsConv f ρ' :=
  Summable.of_nonneg_of_le (fun n => by positivity)
    (fun n => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 h n) (norm_nonneg _)) hf

theorem CR_anti {S : Set ℂ} (hS : S.Finite) {t₀ : ℂ} {ρ ρ' : ℝ} (hρ : ‖t₀‖ < ρ) (hρ' : ‖t₀‖ < ρ')
    (h : ρ' ≤ ρ) : CR t₀ hS ρ hρ ≤ CR t₀ hS ρ' hρ' := by
  rintro f ⟨hf, hφ⟩
  exact ⟨AbsConv.mono_radius hf ((norm_nonneg _).trans hρ'.le) h, hφ⟩

/-- The germ of `∑ P_k ∂^k x`. -/
theorem rep_poly_rel {S : Set ℂ} (hS : S.Finite) {τ : ℝ} {m : ℕ} (P : Fin (m + 1) → Polynomial ℂ)
    (x : NR (τ : ℂ) hS) {g : ℂ → ℂ} (hx : rep (x : O S τ) =ᶠ[𝓝 (τ : ℂ)] g) :
    rep ((∑ k, polyN hS (P k) * dN hS k x : NR (τ : ℂ) hS) : O S τ) =ᶠ[𝓝 (τ : ℂ)]
      fun t => ∑ k, (P k).eval t * iteratedDeriv k g t := by
  apply Germ.coe_eq.1
  rw [rep_coe]
  have e1 : (((∑ k, polyN hS (P k) * dN hS k x : NR (τ : ℂ) hS) : O S τ) : Germ (𝓝 (τ : ℂ)) ℂ) =
      ∑ k, (((polyN hS (P k) : NR (τ : ℂ) hS) : O S τ) : Germ (𝓝 (τ : ℂ)) ℂ) *
        (((dN hS k x : NR (τ : ℂ) hS) : O S τ) : Germ (𝓝 (τ : ℂ)) ℂ) := by
    simp only [AddSubmonoidClass.coe_finsetSum, MulMemClass.coe_mul]
  rw [e1]
  have e2 : ∀ k : Fin (m + 1), (((polyN hS (P k) : NR (τ : ℂ) hS) : O S τ) : Germ (𝓝 (τ : ℂ)) ℂ) =
      ((fun t => (P k).eval t : ℂ → ℂ) : Germ (𝓝 (τ : ℂ)) ℂ) := fun k => rfl
  have e3 : ∀ k : Fin (m + 1), (((dN hS k x : NR (τ : ℂ) hS) : O S τ) : Germ (𝓝 (τ : ℂ)) ℂ) =
      ((iteratedDeriv k g : ℂ → ℂ) : Germ (𝓝 (τ : ℂ)) ℂ) := fun k => by
    rw [← rep_coe]; exact Germ.coe_eq.2 (rep_dN hS k x hx)
  simp only [e2, e3]
  have := map_sum (Germ.coeRingHom (R := ℂ) (𝓝 (τ : ℂ)))
    (fun k : Fin (m + 1) => (fun t => (P k).eval t) * iteratedDeriv k g) Finset.univ
  convert this.symm using 1
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul]; rfl
  show ((fun t => ∑ k, (P k).eval t * iteratedDeriv k g t : ℂ → ℂ) : Germ (𝓝 (τ : ℂ)) ℂ) =
    ((∑ x : Fin (m + 1), (fun t => (P x).eval t) * iteratedDeriv x g : ℂ → ℂ) : Germ _ ℂ)
  congr 1; funext t; simp [Finset.sum_apply]

/-- **The operator of one family at the point.** -/
theorem exists_series_op (hC : ComplexDataHyp) {Param : Type} (c : Param → ℂ) (W : Fam Param)
    (hW : fval c W ≠ 0) :
    ∃ (ℓ : ℕ) (P : Fin (ℓ + 1) → Polynomial ℂ), 0 < ℓ ∧ P (Fin.last ℓ) ≠ 0 ∧
      ∑ k, (P k : ℂ⟦X⟧) * dt k (fval c W) = 0 := by
  obtain ⟨Sg, hSg, τ, hτ, hray, H⟩ := hC Param c W
  obtain ⟨ρ, hρ, hW', m, v, hx, hV⟩ := H (τ / 2) (by positivity) (by linarith)
  have ht₀ : ((τ / 2 : ℝ) : ℂ) ∉ Sg := hray _ (by positivity) (by linarith)
  obtain ⟨P, hP0, hPrel⟩ := exists_poly_rel hSg (τ := τ / 2) ht₀ v hV _ hx
  have hrel1 := rep_poly_rel hSg P _ (sumN_spec hSg hρ ⟨_, hW'⟩)
  rw [hPrel] at hrel1
  have hrel2 : (fun t => ∑ k, (P k).eval t * iteratedDeriv k (eval (fval c W)) t) =ᶠ[𝓝 _] 0 :=
    hrel1.symm.trans (Germ.coe_eq.1 (rep_coe 0))
  have hρ0 : 0 < ρ := lt_of_le_of_lt (norm_nonneg _) hρ
  have hser := series_rel hρ0 hW'.1 P hρ hrel2
  obtain ⟨ℓ, P', hlast, hrel'⟩ := exists_trim P hP0 _ hser
  refine ⟨ℓ, P', Nat.pos_of_ne_zero fun h0 => ?_, hlast, hrel'⟩
  subst h0
  rw [Fin.sum_univ_one] at hrel'
  have : (P' 0 : ℂ⟦X⟧) ≠ 0 := by
    rw [Ne, Polynomial.coe_eq_zero_iff]; exact hlast
  exact hW (by simpa [dt, this] using hrel')

end SemialgMoments.ThmE.Analytic
