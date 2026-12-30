module

public import SemialgMoments.New.InvariantCycle

/-!
# The factor theorem for binary forms

`orbit.tex` states the conclusion of its Theorem `disc` as `g_d(1,i) g_d(1,-i) = 0`, and adds
"equivalently `x + iy` or `x - iy` divides `g_d`".  `New/InvariantCycle.lean` proves the easy
direction (`topIso_I_eq_zero_of_dvd`) and leaves the converse open.  Here is the converse.

The proof is the shear.  Let `σ_ε` be the algebra automorphism `X₀ ↦ X₀`, `X₁ ↦ X₁ + ε X₀`, with
inverse `σ_{-ε}`.  Then `σ_ε g` is again homogeneous of degree `d`, so its only coefficient at an
exponent not involving `X₁` sits at `X₀^d`; and evaluating at `(1, 0)` picks that coefficient
out, while `eval (1,0) ∘ σ_ε = eval (1, ε)`.  So the hypothesis `g(1, ε) = 0` says exactly that
`X₁ ∣ σ_ε g`, and applying `σ_{-ε}` gives `X₁ - ε X₀ ∣ g`.
-/

@[expose] public section
noncomputable section

namespace SemialgMoments.BinaryFactor

open MvPolynomial

/-! ### Two general lemmas -/

/-- `X i ∣ p` as soon as every coefficient of `p` at an exponent not involving `i` vanishes. -/
theorem X_dvd_of_coeff {σ R : Type*} [CommSemiring R] {i : σ} {p : MvPolynomial σ R}
    (h : ∀ s : σ →₀ ℕ, s i = 0 → AddMonoidAlgebra.coeff p s = 0) : MvPolynomial.X i ∣ p := by
  classical
  rw [MvPolynomial.X_dvd_iff_modMonomial_eq_zero]
  refine MvPolynomial.ext _ _ fun s => ?_
  rw [AddMonoidAlgebra.coeff_zero]
  by_cases hle : Finsupp.single i 1 ≤ s
  · exact MvPolynomial.coeff_modMonomial_of_le _ hle
  · rw [MvPolynomial.coeff_modMonomial_of_not_le _ hle]
    refine h s ?_
    by_contra hs
    exact hle (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hs))

/-- The exponents occurring in a binary form of degree `d` have `s 0 + s 1 = d`. -/
theorem add_eq_of_isHomogeneous {p : MvPolynomial (Fin 2) ℂ} {d : ℕ}
    (hp : p.IsHomogeneous d) {s : Fin 2 →₀ ℕ} (hs : AddMonoidAlgebra.coeff p s ≠ 0) :
    s 0 + s 1 = d := by
  have h := hp hs
  rw [Finsupp.weight_apply] at h
  simp only [Pi.one_apply, smul_eq_mul, mul_one] at h
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at h
  exact h

/-! ### The shear -/

/-- The shear `X₀ ↦ X₀`, `X₁ ↦ X₁ + ε X₀`. -/
def shear (ε : ℂ) : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] MvPolynomial (Fin 2) ℂ :=
  MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1 + MvPolynomial.C ε * MvPolynomial.X 0]

@[simp] theorem shear_X_zero (ε : ℂ) : shear ε (MvPolynomial.X 0) = MvPolynomial.X 0 := by
  simp [shear]

@[simp] theorem shear_X_one (ε : ℂ) :
    shear ε (MvPolynomial.X 1)
      = MvPolynomial.X 1 + MvPolynomial.C ε * MvPolynomial.X 0 := by
  simp [shear]

theorem shear_shear (ε : ℂ) (p : MvPolynomial (Fin 2) ℂ) :
    shear (-ε) (shear ε p) = p := by
  have h : (shear (-ε)).comp (shear ε) = AlgHom.id ℂ (MvPolynomial (Fin 2) ℂ) := by
    refine MvPolynomial.algHom_ext fun i => ?_
    fin_cases i <;> simp
  exact congrArg (fun f => f p) h

theorem isHomogeneous_shear {p : MvPolynomial (Fin 2) ℂ} {d : ℕ} (hp : p.IsHomogeneous d)
    (ε : ℂ) : (shear ε p).IsHomogeneous d := by
  have h : ∀ i : Fin 2,
      (![MvPolynomial.X 0, MvPolynomial.X 1 + MvPolynomial.C ε * MvPolynomial.X 0] i :
        MvPolynomial (Fin 2) ℂ).IsHomogeneous 1 := by
    intro i
    fin_cases i
    · exact MvPolynomial.isHomogeneous_X ℂ 0
    · have hC : (MvPolynomial.C ε * MvPolynomial.X 0 :
          MvPolynomial (Fin 2) ℂ).IsHomogeneous 1 := by
        simpa using (MvPolynomial.isHomogeneous_X ℂ (0 : Fin 2)).C_mul ε
      exact (MvPolynomial.isHomogeneous_X ℂ 1).add hC
  simpa [shear] using hp.aeval _ h

/-- Evaluating the shear at `(1, 0)` is evaluating at `(1, ε)`. -/
theorem eval_shear (ε : ℂ) (p : MvPolynomial (Fin 2) ℂ) :
    MvPolynomial.eval ![1, 0] (shear ε p) = MvPolynomial.eval ![1, ε] p := by
  have h : (MvPolynomial.aeval ![(1 : ℂ), 0]).comp (shear ε) = MvPolynomial.aeval ![1, ε] := by
    refine MvPolynomial.algHom_ext fun i => ?_
    fin_cases i <;> simp
  have h2 := congrArg (fun f => f p) h
  simp only [AlgHom.coe_comp, Function.comp_apply] at h2
  rw [show (MvPolynomial.eval ![(1 : ℂ), 0]) = (MvPolynomial.aeval ![(1 : ℂ), 0]).toRingHom from
    by rfl, show (MvPolynomial.eval ![(1 : ℂ), ε]) = (MvPolynomial.aeval ![(1 : ℂ), ε]).toRingHom
    from by rfl]
  exact h2


/-! ### The factor theorem -/

/-- A binary form vanishing at `(1, 0)` is divisible by `X₁`. -/
theorem X_one_dvd_of_eval {h : MvPolynomial (Fin 2) ℂ} {d : ℕ} (hh : h.IsHomogeneous d)
    (h0 : MvPolynomial.eval ![1, 0] h = 0) : MvPolynomial.X 1 ∣ h := by
  classical
  refine X_dvd_of_coeff fun s hs => ?_
  by_contra hc
  have hmem : s ∈ h.support := MvPolynomial.mem_support_iff.2 hc
  have hsd : s 0 + s 1 = d := add_eq_of_isHomogeneous hh hc
  rw [MvPolynomial.eval_eq'] at h0
  rw [Finset.sum_eq_single_of_mem s hmem ?_] at h0
  · rw [Fin.prod_univ_two] at h0
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_pow,
      hs, pow_zero, mul_one] at h0
    exact hc h0
  · intro s' hs' hne
    by_cases h1 : s' 1 = 0
    · exfalso
      refine hne ?_
      have hs'd : s' 0 + s' 1 = d :=
        add_eq_of_isHomogeneous hh (MvPolynomial.mem_support_iff.1 hs')
      refine Finsupp.ext fun i => ?_
      fin_cases i
      · show s' 0 = s 0
        omega
      · show s' 1 = s 1
        omega
    · rw [Fin.prod_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, one_mul]
      rw [zero_pow h1, mul_zero]

/-- **The factor theorem for binary forms.**  A homogeneous `g ∈ ℂ[X₀, X₁]` with `g(1, ε) = 0`
is divisible by `X₁ - ε X₀`. -/
theorem dvd_of_eval_eq_zero {g : MvPolynomial (Fin 2) ℂ} {d : ℕ} (hg : g.IsHomogeneous d)
    {ε : ℂ} (h : MvPolynomial.eval ![1, ε] g = 0) :
    (MvPolynomial.X 1 - MvPolynomial.C ε * MvPolynomial.X 0) ∣ g := by
  obtain ⟨q, hq⟩ : MvPolynomial.X 1 ∣ shear ε g :=
    X_one_dvd_of_eval (isHomogeneous_shear hg ε) (by rw [eval_shear]; exact h)
  refine ⟨shear (-ε) q, ?_⟩
  have hc := congrArg (shear (-ε)) hq
  rw [shear_shear, map_mul, shear_X_one, map_neg] at hc
  rw [hc]
  ring

/-- `x + iy` divides a binary form vanishing at the circular direction `(1, i)`. -/
theorem Zpoly_dvd_of_eval {g : MvPolynomial (Fin 2) ℂ} {d : ℕ} (hg : g.IsHomogeneous d)
    (h : MvPolynomial.eval ![1, Complex.I] g = 0) : SemialgMoments.Zpoly ∣ g := by
  obtain ⟨q, hq⟩ := dvd_of_eval_eq_zero hg h
  refine ⟨MvPolynomial.C (-Complex.I) * q, ?_⟩
  rw [hq, SemialgMoments.Zpoly]
  have hII : (-Complex.I) * Complex.I = 1 := by simp [Complex.I_mul_I]
  have h2 : (MvPolynomial.C (-Complex.I) * MvPolynomial.C Complex.I
      : MvPolynomial (Fin 2) ℂ) = 1 := by
    rw [← MvPolynomial.C_mul, hII, MvPolynomial.C_1]
  have hkey : (MvPolynomial.X 1 - MvPolynomial.C Complex.I * MvPolynomial.X 0
      : MvPolynomial (Fin 2) ℂ)
      = MvPolynomial.C (-Complex.I)
        * (MvPolynomial.X 0 + MvPolynomial.C Complex.I * MvPolynomial.X 1) := by
    rw [mul_add, ← mul_assoc, h2, map_neg]
    ring
  rw [hkey]
  ring

/-- `x - iy` divides a binary form vanishing at the other circular direction `(1, -i)`. -/
theorem Zbar_dvd_of_eval {g : MvPolynomial (Fin 2) ℂ} {d : ℕ} (hg : g.IsHomogeneous d)
    (h : MvPolynomial.eval ![1, -Complex.I] g = 0) : SemialgMoments.Zbar ∣ g := by
  obtain ⟨q, hq⟩ := dvd_of_eval_eq_zero hg h
  refine ⟨MvPolynomial.C Complex.I * q, ?_⟩
  rw [hq, SemialgMoments.Zbar]
  have h2 : (MvPolynomial.C Complex.I * MvPolynomial.C Complex.I
      : MvPolynomial (Fin 2) ℂ) = -1 := by
    rw [← MvPolynomial.C_mul, Complex.I_mul_I, map_neg, MvPolynomial.C_1]
  have hkey : (MvPolynomial.X 1 - MvPolynomial.C (-Complex.I) * MvPolynomial.X 0
      : MvPolynomial (Fin 2) ℂ)
      = MvPolynomial.C Complex.I
        * (MvPolynomial.X 0 - MvPolynomial.C Complex.I * MvPolynomial.X 1) := by
    rw [mul_sub, ← mul_assoc, h2, map_neg]
    ring
  rw [hkey]
  ring

/-- **The conclusion of `orbit.tex`'s Theorem `disc` in its stated form.**  The hypothesis
`DiscIsotropicObstruction` of `New/InvariantCycle.lean` concludes `g_d(1,i) = 0` or
`g_d(1,-i) = 0`; by the factor theorem that is the same as "`x + iy` or `x - iy` divides
`g_d`", which is how `orbit.tex` states it.  With `topIso_I_eq_zero_of_dvd` and
`topIso_negI_eq_zero_of_dvd` the two forms are now equivalent. -/
theorem dvd_of_not_isoNondeg {g : MvPolynomial (Fin 2) ℂ}
    (h : SemialgMoments.topIso Complex.I g = 0 ∨ SemialgMoments.topIso (-Complex.I) g = 0) :
    SemialgMoments.Zpoly ∣ MvPolynomial.homogeneousComponent g.totalDegree g ∨
      SemialgMoments.Zbar ∣ MvPolynomial.homogeneousComponent g.totalDegree g := by
  have hhom := MvPolynomial.homogeneousComponent_isHomogeneous (R := ℂ) (σ := Fin 2)
    g.totalDegree g
  rcases h with h | h
  · exact Or.inl (Zpoly_dvd_of_eval hhom h)
  · exact Or.inr (Zbar_dvd_of_eval hhom h)



/-- **`DiscIsotropicObstruction` in the form `orbit.tex` states it.**  The hypothesis is assumed
in the weaker form `g_d(1,i) g_d(1,-i) = 0`; the factor theorem upgrades its conclusion to
"`x + iy` or `x - iy` divides `g_d`" with no extra input. -/
theorem dvd_of_discIsotropicObstruction (H : SemialgMoments.DiscIsotropicObstruction)
    (g h : MvPolynomial (Fin 2) ℂ) (hdeg : 0 < g.totalDegree)
    (hmass : SemialgMoments.discMass h ≠ 0)
    (hrat : SemialgMoments.RationalAtInfty
      (SemialgMoments.cauchyDen (Metric.ball (0 : ℂ) 1) h g)) :
    SemialgMoments.Zpoly ∣ MvPolynomial.homogeneousComponent g.totalDegree g ∨
      SemialgMoments.Zbar ∣ MvPolynomial.homogeneousComponent g.totalDegree g :=
  dvd_of_not_isoNondeg (H g h hdeg hmass hrat)

/-! ### Cross-checks -/

/-- **The two forms of the conclusion are equivalent.**  Combining the factor theorem with the
easy direction already proved in `New/InvariantCycle.lean`. -/
theorem topIso_I_eq_zero_iff {g : MvPolynomial (Fin 2) ℂ} :
    SemialgMoments.topIso Complex.I g = 0
      ↔ SemialgMoments.Zpoly ∣ MvPolynomial.homogeneousComponent g.totalDegree g :=
  ⟨fun h => Zpoly_dvd_of_eval
      (MvPolynomial.homogeneousComponent_isHomogeneous (R := ℂ) (σ := Fin 2) g.totalDegree g) h,
    SemialgMoments.topIso_I_eq_zero_of_dvd⟩

theorem topIso_negI_eq_zero_iff {g : MvPolynomial (Fin 2) ℂ} :
    SemialgMoments.topIso (-Complex.I) g = 0
      ↔ SemialgMoments.Zbar ∣ MvPolynomial.homogeneousComponent g.totalDegree g :=
  ⟨fun h => Zbar_dvd_of_eval
      (MvPolynomial.homogeneousComponent_isHomogeneous (R := ℂ) (σ := Fin 2) g.totalDegree g) h,
    SemialgMoments.topIso_negI_eq_zero_of_dvd⟩

/-- A worked instance: `x + iy` divides `x² + y²`, obtained from the factor theorem and not by
exhibiting the quotient. -/
theorem Zpoly_dvd_sum_sq :
    SemialgMoments.Zpoly ∣ (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2
      : MvPolynomial (Fin 2) ℂ) := by
  refine Zpoly_dvd_of_eval (d := 2) ?_ ?_
  · exact (MvPolynomial.isHomogeneous_X_pow (R := ℂ) (0 : Fin 2) 2).add
      (MvPolynomial.isHomogeneous_X_pow (R := ℂ) (1 : Fin 2) 2)
  · simp

end SemialgMoments.BinaryFactor

end
end
