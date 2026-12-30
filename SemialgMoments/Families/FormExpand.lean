module

public import Problem26.S4.Defs

/-!
# Expansion of a real alternating form in the determinant basis

**`factorial_mul_apply`**: for a real alternating `q`-form `f` on `ℝ^n` with complex values,
`q! · f(v) = Σ_{c : Fin q → Fin n} f(e_{c 0}, …, e_{c (q-1)}) · det(v_j(c i))`.
-/

@[expose] public section
noncomputable section

open Finset

namespace SemialgMoments.ArithVar.VarN

namespace FormExpand

variable {q n : ℕ}

theorem apply_expand (f : (Fin n → ℝ) [⋀^Fin q]→L[ℝ] ℂ) (v : Fin q → Fin n → ℝ) :
    f v = ∑ c : Fin q → Fin n, (∏ j, v j (c j) : ℝ) • f fun j => Pi.single (c j) 1 := by
  classical
  have hv : v = fun j => ∑ i : Fin n, v j i • (Pi.single i 1 : Fin n → ℝ) := by
    funext j k
    simp [Finset.sum_apply, Pi.single_apply]
  have h := (f.toContinuousMultilinearMap.toMultilinearMap).map_sum
    (fun j i => v j i • (Pi.single i 1 : Fin n → ℝ))
  calc f v = f.toContinuousMultilinearMap.toMultilinearMap
        (fun j => ∑ i, v j i • (Pi.single i 1 : Fin n → ℝ)) := by rw [← hv]; rfl
    _ = _ := by
      rw [h]
      exact Finset.sum_congr rfl fun r _ =>
        (f.toContinuousMultilinearMap.toMultilinearMap).map_smul_univ _ _

theorem detForm_apply_sum (c : Fin q → Fin n) (v : Fin q → Fin n → ℝ) :
    Problem26.S4.detForm c v =
      ∑ σ : Equiv.Perm (Fin q), (Equiv.Perm.sign σ : ℝ) * ∏ i, v (σ i) (c i) := by
  change Matrix.det (Matrix.of fun j i => v j (c i)) = _
  rw [Matrix.det_apply]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Units.smul_def]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]

/-- **Expansion in the determinant basis.** -/
theorem factorial_mul_apply (f : (Fin n → ℝ) [⋀^Fin q]→L[ℝ] ℂ) (v : Fin q → Fin n → ℝ) :
    (q.factorial : ℂ) * f v =
      ∑ c : Fin q → Fin n, f (fun j => Pi.single (c j) 1) * (Problem26.S4.detForm c v : ℂ) := by
  classical
  set e : (Fin q → Fin n) → ℂ := fun c => f fun j => Pi.single (c j) 1 with he
  -- `e (c ∘ σ) = sign σ * e c`
  have hperm : ∀ (c : Fin q → Fin n) (σ : Equiv.Perm (Fin q)),
      e (c ∘ σ) = (Equiv.Perm.sign σ : ℂ) * e c := by
    intro c σ
    have := f.map_perm (fun j => (Pi.single (c j) (1 : ℝ) : Fin n → ℝ)) σ
    simp only [he]
    change f.toAlternatingMap ((fun j => (Pi.single (c j) (1 : ℝ) : Fin n → ℝ)) ∘ σ) = _
    rw [this, Units.smul_def]
    change _ = _ * f.toAlternatingMap _
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  -- expand the determinants
  have h1 : ∑ c : Fin q → Fin n, e c * (Problem26.S4.detForm c v : ℂ) =
      ∑ σ : Equiv.Perm (Fin q), ∑ c : Fin q → Fin n,
        (Equiv.Perm.sign σ : ℂ) * e c * ∏ i, (v (σ i) (c i) : ℂ) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [detForm_apply_sum, Complex.ofReal_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    push_cast
    ring
  -- reindex each `σ`-sum by `c ↦ c ∘ σ⁻¹`
  have h2 : ∀ σ : Equiv.Perm (Fin q), ∑ c : Fin q → Fin n,
      (Equiv.Perm.sign σ : ℂ) * e c * ∏ i, (v (σ i) (c i) : ℂ) =
        ∑ c : Fin q → Fin n, e c * ∏ j, (v j (c j) : ℂ) := by
    intro σ
    refine Fintype.sum_equiv (Equiv.arrowCongr σ (Equiv.refl _)) _ _ fun c => ?_
    have hc : c = (Equiv.arrowCongr σ (Equiv.refl _) c) ∘ σ := by
      funext i; simp [Equiv.arrowCongr_apply]
    have hprod : ∏ i, (v (σ i) (c i) : ℂ) =
        ∏ j, (v j ((Equiv.arrowCongr σ (Equiv.refl _) c) j) : ℂ) := by
      rw [← Equiv.prod_comp σ (fun j => (v j ((Equiv.arrowCongr σ (Equiv.refl _) c) j) : ℂ))]
      refine Finset.prod_congr rfl fun i _ => ?_
      simp [Equiv.arrowCongr_apply]
    have hec := hperm (Equiv.arrowCongr σ (Equiv.refl _) c) σ
    rw [← hc] at hec
    rw [hprod, hec]
    have hs : (Equiv.Perm.sign σ : ℂ) * (Equiv.Perm.sign σ : ℂ) = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    linear_combination (e (Equiv.arrowCongr σ (Equiv.refl _) c) *
      ∏ j, (v j ((Equiv.arrowCongr σ (Equiv.refl _) c) j) : ℂ)) * hs
  rw [h1, Finset.sum_congr rfl fun σ _ => h2 σ, Finset.sum_const, Finset.card_univ,
    Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul, apply_expand f v]
  congr 1
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Complex.real_smul]
  push_cast
  ring

end FormExpand

end SemialgMoments.ArithVar.VarN
