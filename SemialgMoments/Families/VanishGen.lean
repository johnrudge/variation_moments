module

public import SemialgMoments.Families.Sep8

/-!
# Lemma vanish for all of `𝔟`

`vanish_F`: for every `F_Σ`-point `ξ` of the tangent space `𝔟` at `1` (so in particular for the
image of every complex point, `vanish_k`), `Σ_i ∂P/∂X_i(y) y_i(ξ) = 0`, where `y_i(ξ)` is the
linear form `lin (formY Γ y i)` extended to `F`-points.
-/

@[expose] public section
noncomputable section

namespace SemialgMoments.ThmE

open MvPolynomial Matrix TrivSqZeroExt
open scoped Classical

variable {F : Type*} [Field F] [CharZero F]
variable {Γ : Type*} [Group Γ] [MulSemiringAction Γ F]
variable {ι : Type*} [Fintype ι]

/-- **Lemma vanish**, for every `F`-point `ξ` of `𝔟`. -/
theorem vanish_F (y : ι → F) [FiniteDimensional ℚ (orbSpan Γ y)]
    {ξ : Sig (Fin (Module.finrank ℚ (orbSpan Γ y))) → F}
    (hξ : ξ ∈ Tset (repr Γ y).range onePt) (P : MvPolynomial ι F)
    (hP : ∀ γ : Γ, aeval (fun i => γ • y i) P = 0) :
    ∑ i, aeval y (pderiv i P) * lin (formY Γ y i) ξ = 0 := by
  set ρ := repr Γ y
  set Y := formY Γ y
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
  set z : Sig _ → TrivSqZeroExt F F :=
    fun s => inl ((onePt : Sig _ → F) s) + inr (ξ s)
  have hz : z ∈ Apts (Hset ρ.range) (TrivSqZeroExt F F) := hξ
  have h0 := vanish_of_vanish_H_alg (L := TrivSqZeroExt F F) Pv hvan z hz
  have hz' : (fun i => lin (Y i) z) =
      fun i => (inl (y i) + inr (lin (Y i) ξ) : TrivSqZeroExt F F) := by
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
      try simp [Algebra.algebraMap_self]
  have h1 : aeval z Pv = aeval (fun i => lin (Y i) z) P := by
    rw [comp_aeval_apply]
    congr 2; funext i
    rw [lin_algHom]; congr 1; funext s; simp
  rw [h1, hz', aeval_dualPt_gen] at h0
  have h2 := congrArg TrivSqZeroExt.snd h0
  simp only [snd_add, snd_inl, snd_inr, zero_add, snd_zero] at h2
  exact h2

/-- The dual-number map `k[ε] → F[ε]`. -/
def dualMapK (k : Type*) [Field k] [Algebra k F] : TrivSqZeroExt k k →+* TrivSqZeroExt F F where
  toFun x := inl (algebraMap k F x.fst) + inr (algebraMap k F x.snd)
  map_one' := by ext <;> simp
  map_mul' x y := by ext <;> simp [snd_mul, mul_comm, add_comm, Algebra.smul_def]
  map_zero' := by ext <;> simp
  map_add' x y := by ext <;> simp [add_comm, add_left_comm, Algebra.smul_def]

/-- **Lemma vanish**, for every `k`-point of `𝔟` (e.g. `k = ℂ ⊆ F_Σ`), mapped into `F`. -/
theorem vanish_k (k : Type*) [Field k] [CharZero k] [Algebra k F] (y : ι → F)
    [FiniteDimensional ℚ (orbSpan Γ y)]
    {ξ : Sig (Fin (Module.finrank ℚ (orbSpan Γ y))) → k}
    (hξ : ξ ∈ Tset (repr Γ y).range onePt) (P : MvPolynomial ι F)
    (hP : ∀ γ : Γ, aeval (fun i => γ • y i) P = 0) :
    ∑ i, aeval y (pderiv i P) * lin (formY Γ y i) (algebraMap k F ∘ ξ) = 0 := by
  refine vanish_F y ?_ P hP
  have h1 := algHom_mem (repr Γ y).range (dualMapK (F := F) k).toRatAlgHom hξ
  show dualPt (onePt : Sig _ → F) (algebraMap k F ∘ ξ) ∈
    Apts (Hset (repr Γ y).range) (TrivSqZeroExt F F)
  convert h1 using 1
  funext s
  simp only [Function.comp_apply, RingHom.toRatAlgHom_apply, dualMapK, RingHom.coe_mk,
    MonoidHom.coe_mk, OneHom.coe_mk, dualPt, fst_add, fst_inl, fst_inr, add_zero, snd_add,
    snd_inl, snd_inr, zero_add]
  congr 2
  have := congrFun (comp_onePt (n := Fin (Module.finrank ℚ (orbSpan Γ y)))
    (algebraMap k F)) s
  exact this.symm

end SemialgMoments.ThmE

end
