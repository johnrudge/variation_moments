module

public import SemialgMoments.New.PlanarGreenSA

/-!
# Green's theorem reduction of planar pairs to one variable

Let `S ⊆ ℝ²` be bounded and semialgebraic, `φ(x, y) = F(α x + β y)` with `F ∈ ℚ̄[X]`,
`α, β ∈ ℚ̄`, and `P ∈ ℚ̄[x, y]`.  Then `m ↦ ∫_S φ^m P` is the moment sequence of a
semialgebraic pair in dimensions `≤ 1` (`rep_poly`, `planarTerm_rep`).

The vector field `D = β ∂_x − α ∂_y` kills `φ`, so `φ^m D Q = D (φ^m Q)`; the integrals of
`∂_x (φ^m Q)` and `∂_y (φ^m Q)` over `S` are one-variable moment sequences by the fibre lemma
(`oneVarRep_fiber`, `oneVarRep_fiber_swap`: this is Green's theorem in divergence form, with
the boundary parametrised by the break points of the fibres), and `D` is onto the polynomials
(induction on monomials).  For `α = 1`, `β = i` this is `∂_z̄` and `φ = F(x + i y)`.
-/

open MeasureTheory Set Filter Topology Polynomial
open OAI.NumberTheory.Transcendence

@[expose] public section
noncomputable section

namespace SemialgMoments.Planar

open Problem26

section Mon

variable (F : ℂ[X]) (α β : ℂ)

/-- the observable `F(α x + β y)`. -/
def obs (p : ℝ × ℝ) : ℂ := F.eval (α * (p.1 : ℂ) + β * (p.2 : ℂ))

/-- `F'(α x + β y)`. -/
def dobs (p : ℝ × ℝ) : ℂ := (derivative F).eval (α * (p.1 : ℂ) + β * (p.2 : ℂ))

/-- the monomial `x^a y^b`. -/
def mon (a b : ℕ) (p : ℝ × ℝ) : ℂ := (p.1 : ℂ) ^ a * (p.2 : ℂ) ^ b

/-- `∂_y (φ^m x^a y^b)`. -/
def Gy (m a b : ℕ) (p : ℝ × ℝ) : ℂ :=
  (m * obs F α β p ^ (m - 1) * (dobs F α β p * β)) * mon a b p +
    obs F α β p ^ m * ((p.1 : ℂ) ^ a * (b * (p.2 : ℂ) ^ (b - 1)))

/-- `∂_x (φ^m x^a y^b)`. -/
def Gx (m a b : ℕ) (p : ℝ × ℝ) : ℂ :=
  (m * obs F α β p ^ (m - 1) * (dobs F α β p * α)) * mon a b p +
    obs F α β p ^ m * ((a * (p.1 : ℂ) ^ (a - 1)) * (p.2 : ℂ) ^ b)

theorem continuous_obs : Continuous (obs F α β) := by
  unfold obs
  exact F.continuous.comp (by fun_prop)

theorem continuous_dobs : Continuous (dobs F α β) := by
  unfold dobs
  exact (derivative F).continuous.comp (by fun_prop)

theorem continuous_mon (a b : ℕ) : Continuous (mon a b) := by
  unfold mon; fun_prop

theorem continuous_Gy (m a b : ℕ) : Continuous (Gy F α β m a b) := by
  have h1 := continuous_obs F α β
  have h2 := continuous_dobs F α β
  have h3 := continuous_mon a b
  unfold Gy; fun_prop

theorem continuous_Gx (m a b : ℕ) : Continuous (Gx F α β m a b) := by
  have h1 := continuous_obs F α β
  have h2 := continuous_dobs F α β
  have h3 := continuous_mon a b
  unfold Gx; fun_prop

theorem hasDerivAt_ofReal (t : ℝ) : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 t := by
  simpa using (hasDerivAt_id t).ofReal_comp

theorem hasDerivAt_Gy (m a b : ℕ) (x t : ℝ) :
    HasDerivAt (fun t : ℝ => obs F α β (x, t) ^ m * mon a b (x, t)) (Gy F α β m a b (x, t)) t := by
  have hz : HasDerivAt (fun t : ℝ => α * (x : ℂ) + β * (t : ℂ)) β t := by
    simpa using ((hasDerivAt_ofReal t).const_mul β).const_add (α * (x : ℂ))
  have hφ : HasDerivAt (fun t : ℝ => obs F α β (x, t)) (dobs F α β (x, t) * β) t := by
    have := (F.hasDerivAt (α * (x : ℂ) + β * (t : ℂ))).scomp t hz
    simpa [obs, dobs, Function.comp_def, mul_comm] using this
  have hp : HasDerivAt (fun t : ℝ => (t : ℂ) ^ b) (b * (t : ℂ) ^ (b - 1)) t := by
    simpa using (hasDerivAt_ofReal t).fun_pow b
  have hm : HasDerivAt (fun t : ℝ => mon a b (x, t)) ((x : ℂ) ^ a * (b * (t : ℂ) ^ (b - 1))) t := by
    simpa [mon] using hp.const_mul ((x : ℂ) ^ a)
  have := (hφ.fun_pow m).fun_mul hm
  simpa [Gy] using this

theorem hasDerivAt_Gx (m a b : ℕ) (x t : ℝ) :
    HasDerivAt (fun x : ℝ => obs F α β (x, t) ^ m * mon a b (x, t)) (Gx F α β m a b (x, t)) x := by
  have hz : HasDerivAt (fun x : ℝ => α * (x : ℂ) + β * (t : ℂ)) α x := by
    simpa using ((hasDerivAt_ofReal x).const_mul α).add_const (β * (t : ℂ))
  have hφ : HasDerivAt (fun x : ℝ => obs F α β (x, t)) (dobs F α β (x, t) * α) x := by
    have := (F.hasDerivAt (α * (x : ℂ) + β * (t : ℂ))).scomp x hz
    simpa [obs, dobs, Function.comp_def, mul_comm] using this
  have hp : HasDerivAt (fun x : ℝ => (x : ℂ) ^ a) (a * (x : ℂ) ^ (a - 1)) x := by
    simpa using (hasDerivAt_ofReal x).fun_pow a
  have hm : HasDerivAt (fun x : ℝ => mon a b (x, t)) ((a * (x : ℂ) ^ (a - 1)) * (t : ℂ) ^ b) x := by
    simpa [mon] using hp.mul_const ((t : ℂ) ^ b)
  have := (hφ.fun_pow m).fun_mul hm
  simpa [Gx] using this

variable {F α β}

theorem sa_obs (hF : ∀ j, F.coeff j ∈ KZ.Qbar) (hα : α ∈ KZ.Qbar) (hβ : β ∈ KZ.Qbar) :
    Geo.SA ∅ (obs F α β) := by
  have h1 : Geo.SA ∅ (fun _ : ℝ × ℝ => α) := sa_qbar hα
  have h2 : Geo.SA ∅ (fun _ : ℝ × ℝ => β) := sa_qbar hβ
  have h3 : ∀ j, Geo.SA ∅ (fun _ : ℝ × ℝ => F.coeff j) := fun j => sa_qbar (hF j)
  have h4 : obs F α β = fun p : ℝ × ℝ => ∑ j ∈ Finset.range (F.natDegree + 1),
      F.coeff j * (α * (p.1 : ℂ) + β * (p.2 : ℂ)) ^ j := by
    funext p; rw [obs, Polynomial.eval_eq_sum_range]
  rw [h4]
  sadef

theorem sa_mon (a b : ℕ) : Geo.SA ∅ (mon a b) := by
  unfold mon; sadef

variable {S : Set (ℝ × ℝ)} {R : ℝ}

theorem integrableOn_of_continuous
    (hR : ∀ x t, (x, t) ∈ S → |x| ≤ R ∧ |t| ≤ R) {h : ℝ × ℝ → ℂ} (hh : Continuous h) :
    IntegrableOn h S := by
  have hball : S ⊆ Metric.closedBall (0 : ℝ × ℝ) R := by
    rintro ⟨x, t⟩ h
    rw [mem_closedBall_zero_iff, Prod.norm_def]
    exact max_le (hR x t h).1 (hR x t h).2
  exact (hh.continuousOn.integrableOn_compact (isCompact_closedBall 0 R)).mono_set hball

/-- **Monomial densities.** -/
theorem rep_mon (hS : Geo.SA ∅ (fun p : ℝ × ℝ => p ∈ S))
    (hR : ∀ x t, (x, t) ∈ S → |x| ≤ R ∧ |t| ≤ R)
    (hF : ∀ j, F.coeff j ∈ KZ.Qbar) (hα : α ∈ KZ.Qbar) (hβ : β ∈ KZ.Qbar) :
    ∀ b a : ℕ, OneVarRep (fun m => ∫ p in S, obs F α β p ^ m * mon a b p) := by
  have hφ := sa_obs hF hα hβ
  have hφc := continuous_obs F α β
  have I : ∀ {h : ℝ × ℝ → ℂ}, Continuous h → IntegrableOn h S :=
    fun hh => integrableOn_of_continuous hR hh
  have RY : ∀ a b, OneVarRep (fun m => ∫ p in S, Gy F α β m a b p) := fun a b =>
    oneVarRep_fiber hS hR hφ (sa_mon a b) hφc (continuous_mon a b)
      (fun m => continuous_Gy F α β m a b) (fun m x t => hasDerivAt_Gy F α β m a b x t)
  have RX : ∀ a b, OneVarRep (fun m => ∫ p in S, Gx F α β m a b p) := fun a b =>
    oneVarRep_fiber_swap hS hR hφ (sa_mon a b) hφc (continuous_mon a b)
      (fun m => continuous_Gx F α β m a b) (fun m x t => hasDerivAt_Gx F α β m a b x t)
  have natQ : ∀ n : ℕ, ((n : ℂ)) ∈ KZ.Qbar := fun n => natCast_mem _ n
  by_cases hβ0 : β = 0
  · -- `φ` does not depend on `y`
    intro b a
    have hc : ((b + 1 : ℕ) : ℂ)⁻¹ ∈ KZ.Qbar := inv_mem (natQ _)
    refine ((RY a (b + 1)).const_mul hc).congr fun m => ?_
    rw [← integral_const_mul]
    refine setIntegral_congr_fun (measurableSet_of_sa hS) fun p _ => ?_
    have hne : ((b + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero b)
    simp only [Gy, hβ0, mul_zero, zero_mul, zero_add, Nat.add_sub_cancel, mon]
    field_simp
  · have step : ∀ a b : ℕ,
        OneVarRep (fun m => (b : ℂ) * ∫ p in S, obs F α β p ^ m * mon (a + 1) (b - 1) p) →
        OneVarRep (fun m => ∫ p in S, obs F α β p ^ m * mon a b p) := by
      intro a b ih
      have hc : (β * ((a + 1 : ℕ) : ℂ))⁻¹ ∈ KZ.Qbar := inv_mem (mul_mem hβ (natQ _))
      have hne : ((a + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero a)
      refine (((((RX (a + 1) b).const_mul hβ).sub ((RY (a + 1) b).const_mul hα)).add
        (ih.const_mul hα)).const_mul hc).congr fun m => ?_
      have c1 := (I (continuous_Gx F α β m (a + 1) b)).const_mul β
      have c2 := (I (continuous_Gy F α β m (a + 1) b)).const_mul α
      have hm := continuous_mon (a + 1) (b - 1)
      have c3 : IntegrableOn (fun p => α * ((b : ℂ) * (obs F α β p ^ m * mon (a + 1) (b - 1) p))) S :=
        I (by fun_prop)
      have e1 := integral_sub c1 c2
      have e2 := integral_add (c1.sub c2) c3
      simp only [Pi.sub_apply, integral_const_mul] at e1 e2
      rw [← e1, ← e2, ← integral_const_mul]
      refine setIntegral_congr_fun (measurableSet_of_sa hS) fun p _ => ?_
      simp only [Gx, Gy, mon, Nat.add_sub_cancel]
      rcases b with _ | b
      · simp only [Nat.cast_zero, zero_mul, mul_zero, pow_zero, mul_one, add_zero, zero_tsub]
        field_simp
        ring
      · simp only [Nat.add_sub_cancel, pow_succ]
        field_simp
        ring
    intro b
    induction b with
    | zero => exact fun a => step a 0 (OneVarRep.zero.congr fun m => by simp)
    | succ b ih => exact fun a => step a (b + 1) (((ih (a + 1)).const_mul (natQ (b + 1))).congr
        fun m => by simp only [Nat.add_sub_cancel])

end Mon

/-! ## Polynomial densities -/

/-- **Polynomial densities on a bounded semialgebraic subset of `ℝ × ℝ`.** -/
theorem rep_poly {S : Set (ℝ × ℝ)} {R : ℝ} (hS : Geo.SA ∅ (fun p : ℝ × ℝ => p ∈ S))
    (hR : ∀ x t, (x, t) ∈ S → |x| ≤ R ∧ |t| ≤ R) {F : ℂ[X]} {α β : ℂ}
    (hF : ∀ j, F.coeff j ∈ KZ.Qbar) (hα : α ∈ KZ.Qbar) (hβ : β ∈ KZ.Qbar)
    {P : MvPolynomial (Fin 2) ℂ} (hP : QbarCoeffs P) :
    OneVarRep (fun m => ∫ p in S, obs F α β p ^ m *
      MvPolynomial.eval (fun j => ((![p.1, p.2] j : ℝ) : ℂ)) P) := by
  refine (OneVarRep.sum P.support fun u _ =>
    (rep_mon hS hR hF hα hβ (u 1) (u 0)).const_mul (hP u)).congr fun m => ?_
  have hφc := continuous_obs F α β
  simp only [← integral_const_mul]
  rw [← integral_finsetSum]
  · refine setIntegral_congr_fun (measurableSet_of_sa hS) fun p _ => ?_
    simp only [MvPolynomial.eval_eq', Fin.prod_univ_two, Finset.mul_sum, mon]
    refine Finset.sum_congr rfl fun u _ => ?_
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  · intro u _
    have hm := continuous_mon (u 0) (u 1)
    exact (integrableOn_of_continuous hR (h := fun p => obs F α β p ^ m * mon (u 0) (u 1) p)
      (by fun_prop)).const_mul _

/-- A **planar holomorphic-polynomial term**: dimension `2`, density a polynomial over `ℚ̄`
times the indicator of a bounded semialgebraic set `Ω`, observable `F(α x + β y)` on `Ω` with
`F ∈ ℚ̄[X]`, `α, β ∈ ℚ̄` (for `α = 1`, `β = i`: a holomorphic polynomial `F(x + i y)`). -/
def PlanarTerm {n : ℕ} (f g : (Fin n → ℝ) → ℂ) : Prop :=
  ∃ (hn : n = 2) (Ω : Set (Fin n → ℝ)) (F : ℂ[X]) (α β : ℂ) (P : MvPolynomial (Fin n) ℂ),
    SemialgSet Ω ∧ Bornology.IsBounded Ω ∧ (∀ j, F.coeff j ∈ KZ.Qbar) ∧ α ∈ KZ.Qbar ∧
    β ∈ KZ.Qbar ∧ QbarCoeffs P ∧
    (∀ v ∈ Ω, f v = F.eval (α * (v ⟨0, by omega⟩ : ℝ) + β * (v ⟨1, by omega⟩ : ℝ))) ∧
    (∀ v ∈ Ω, g v = MvPolynomial.eval (fun j => (v j : ℂ)) P) ∧ ∀ v, v ∉ Ω → g v = 0

/-- **Green reduction of a planar term.** -/
theorem planarTerm_rep {n : ℕ} {f g : (Fin n → ℝ) → ℂ} (h : PlanarTerm f g) :
    OneVarRep (fun m => ∫ v, f v ^ m * g v) := by
  obtain ⟨hn, Ω, F, α, β, P, hΩ, hb, hF, hα, hβ, hP, hf, hg, hg0⟩ := h
  subst hn
  have hΩ' := semialgSet_iff.1 hΩ
  have hΩm : MeasurableSet Ω := hΩ'.qf.measurableSet
  obtain ⟨R, hR⟩ := hb.subset_closedBall (0 : Fin 2 → ℝ)
  set e := MeasurableEquiv.finTwoArrow (α := ℝ) with he
  have mp := volume_preserving_finTwoArrow ℝ
  set S : Set (ℝ × ℝ) := e.symm ⁻¹' Ω with hSdef
  have hes : ∀ p : ℝ × ℝ, e.symm p = ![p.1, p.2] := fun p => rfl
  have hS : Geo.SA ∅ (fun p : ℝ × ℝ => p ∈ S) := by
    have hT : Geo.SA ∅ (fun p : ℝ × ℝ => (![p.1, p.2] : Fin 2 → ℝ)) := by
      refine Geo.SA.pi fun i => ?_
      fin_cases i
      · simp; sadef
      · simp; sadef
    exact hΩ'.comp hT
  have hSR : ∀ x t, (x, t) ∈ S → |x| ≤ R ∧ |t| ≤ R := by
    intro x t hxt
    have h1 : ‖(![x, t] : Fin 2 → ℝ)‖ ≤ R := mem_closedBall_zero_iff.1 (hR hxt)
    have h2 := (norm_le_pi_norm (![x, t] : Fin 2 → ℝ) 0).trans h1
    have h3 := (norm_le_pi_norm (![x, t] : Fin 2 → ℝ) 1).trans h1
    exact ⟨by simpa using h2, by simpa using h3⟩
  refine (rep_poly hS hSR hF hα hβ hP).congr fun m => ?_
  have e1 : ∫ v, f v ^ m * g v = ∫ v in Ω, F.eval (α * (v 0 : ℝ) + β * (v 1 : ℝ)) ^ m *
      MvPolynomial.eval (fun j => (v j : ℂ)) P := by
    rw [← integral_indicator hΩm]
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    by_cases hv : v ∈ Ω
    · simp only [Set.indicator_of_mem hv]
      rw [hf v hv, hg v hv]
      rfl
    · simp only [Set.indicator_of_notMem hv]
      rw [hg0 v hv, mul_zero]
  rw [e1, ← mp.symm.setIntegral_preimage_emb e.symm.measurableEmbedding]
  rfl

/-- **Reduction to one variable.**  A semialgebraic pair each of whose terms is of dimension
`≤ 1` or a planar holomorphic-polynomial term has the moments of a pair in dimensions `≤ 1`. -/
theorem exists_oneVar_of_planar (P : SemialgPair)
    (h : ∀ i, P.N i ≤ 1 ∨ PlanarTerm (P.f i) (P.g i)) :
    ∃ P₁ : SemialgPair, (∀ i, P₁.N i ≤ 1) ∧ P₁.moment = P.moment := by
  refine (OneVarRep.sum Finset.univ fun i _ => ?_).congr fun m => rfl
  rcases h i with h | h
  · exact OneVarRep.of_pair P i h
  · exact planarTerm_rep h

end SemialgMoments.Planar

end
end
