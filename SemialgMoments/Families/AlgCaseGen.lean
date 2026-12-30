module

public import SemialgMoments.Families.Sep8
public import SemialgMoments.Families.DiagGen
public import SemialgMoments.Families.CHApprox

/-!
# Proposition algcase for the classes `𝖬₀` and `𝖣₀`

`algcase_general`: let `y'_i` be derivatives of elements of `𝖬₀` (generating functions of
presentations with algebraic moments) and `y''_j` derivatives of elements of `𝖣₀`. There is a
finite set `Σ ∋ 0` of algebraic numbers and a base point `τ > 0` such that all the series lie in
the Nilsson ring at `τ`, and, in the Nilsson field `F_Σ`, with `K₀ = 𝔸(t)`:
(1) `K₀` is algebraically closed in `K₀(y')`; (2) transcendence bases of `y'` and `y''` over `K₀`
together are algebraically independent; (3) `K₀(y')` and `K₀(y'')` are linearly disjoint over
`K₀`.
-/

@[expose] public section
noncomputable section

open Filter Topology Set Metric Complex
open scoped Classical PowerSeries

namespace SemialgMoments.ThmE.Analytic

open SemialgMoments.Monodromy SemialgMoments.ArithVar SemialgMoments.PSEval
  SemialgMoments.ThmE.Concrete SemialgMoments.MG

/-- The data of the algebraic case on the Nilsson field at `τ`. -/
def algD {S : Set ℂ} (hS : S.Finite) {τ : ℝ} (hray : ∀ s : ℝ, 0 < s → s ≤ τ → (s : ℂ) ∉ S)
    (hτ : 0 < τ) (h0S : (0 : ℂ) ∈ S) : AlgCaseData (FN (t₀ := (τ : ℂ)) hS) (Γ S (τ : ℂ)) :=
  (algCaseDataN hS hray hτ (hray τ hτ le_rfl) (periodRingsE hS hray hτ h0S)).toData₀.toData

theorem alg_dt {f : ℂ⟦X⟧} (hf : ∀ m, IsAlgebraic ℚ (PowerSeries.coeff m f)) (e : ℕ) :
    ∀ m, IsAlgebraic ℚ (PowerSeries.coeff m (dt e f)) := by
  induction e with
  | zero => exact hf
  | succ e ih =>
    intro m
    rw [dt, Function.iterate_succ_apply', ← dt, PowerSeries.coeff_derivative]
    exact (ih (m + 1)).mul (by exact_mod_cast isAlgebraic_algebraMap (R := ℚ) (A := ℂ) ((m : ℚ) + 1))

theorem mk_D0 {a : ℕ → ℂ} (d : ℕ) :
    PowerSeries.mk a = ((Polynomial.C ((Real.pi : ℂ) ^ d)⁻¹ : Polynomial ℂ) : ℂ⟦X⟧) *
      PowerSeries.mk (fun m => (Real.pi : ℂ) ^ d * a m) := by
  ext m
  have hπ : (Real.pi : ℂ) ^ d ≠ 0 := pow_ne_zero _ (by exact_mod_cast Real.pi_ne_zero)
  rw [Polynomial.coe_C, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
    ← mul_assoc, inv_mul_cancel₀ hπ, one_mul]

/-- **Proposition algcase** for derivatives of elements of `𝖬₀` and `𝖣₀`. -/
theorem algcase_general {ι' ι'' : Type} [Fintype ι'] [Fintype ι'']
    (n' : ι' → ℕ) (M' : ι' → ℕ → ℂ) (hM' : ∀ i, HasPres (n' i) (M' i))
    (hMa : ∀ i m, IsAlgebraic ℚ (M' i m)) (e' : ι' → ℕ)
    (a'' : ι'' → ℕ → ℂ) (ha'' : ∀ j, DiagPres.InD0 (a'' j)) (e'' : ι'' → ℕ) :
    ∃ (S : Set ℂ) (hS : S.Finite) (τ : ℝ) (hτ : 0 < τ)
      (hray : ∀ s : ℝ, 0 < s → s ≤ τ → (s : ℂ) ∉ S) (h0S : (0 : ℂ) ∈ S) (ρ : ℝ)
      (hρ : ‖(τ : ℂ)‖ < ρ)
      (hser' : ∀ i, dt (e' i) (PowerSeries.mk (M' i)) ∈ CR (τ : ℂ) hS ρ hρ)
      (hser'' : ∀ j, dt (e'' j) (PowerSeries.mk (a'' j)) ∈ CR (τ : ℂ) hS ρ hρ),
      (∀ p ∈ S, IsAlgebraic ℚ p) ∧
      Admissible (algD hS hray hτ h0S)
        (fun i => algebraMap (NR (τ : ℂ) hS) (FN (t₀ := (τ : ℂ)) hS) (sumN hS hρ ⟨_, hser' i⟩))
        (fun j => algebraMap (NR (τ : ℂ) hS) (FN (t₀ := (τ : ℂ)) hS) (sumN hS hρ ⟨_, hser'' j⟩)) ∧
      AlgClosedIn (IntermediateField.adjoin (algD hS hray hτ h0S).K0 (Set.range fun i =>
        algebraMap (NR (τ : ℂ) hS) (FN (t₀ := (τ : ℂ)) hS) (sumN hS hρ ⟨_, hser' i⟩))) ∧
      (∀ {r' r'' : ℕ} (J' : Fin r' → ι') (J'' : Fin r'' → ι''),
        AlgebraicIndependent (algD hS hray hτ h0S).K0 ((fun i =>
          algebraMap (NR (τ : ℂ) hS) (FN (t₀ := (τ : ℂ)) hS) (sumN hS hρ ⟨_, hser' i⟩)) ∘ J') →
        AlgebraicIndependent (algD hS hray hτ h0S).K0 ((fun j =>
          algebraMap (NR (τ : ℂ) hS) (FN (t₀ := (τ : ℂ)) hS) (sumN hS hρ ⟨_, hser'' j⟩)) ∘ J'') →
        AlgebraicIndependent (algD hS hray hτ h0S).K0 (Sum.elim ((fun i =>
          algebraMap (NR (τ : ℂ) hS) (FN (t₀ := (τ : ℂ)) hS) (sumN hS hρ ⟨_, hser' i⟩)) ∘ J')
          ((fun j =>
          algebraMap (NR (τ : ℂ) hS) (FN (t₀ := (τ : ℂ)) hS) (sumN hS hρ ⟨_, hser'' j⟩)) ∘ J''))) ∧
      (IntermediateField.adjoin (algD hS hray hτ h0S).K0 (Set.range fun i =>
          algebraMap (NR (τ : ℂ) hS) (FN (t₀ := (τ : ℂ)) hS) (sumN hS hρ ⟨_, hser' i⟩))).LinearDisjoint
        (IntermediateField.adjoin (algD hS hray hτ h0S).K0 (Set.range fun j =>
          algebraMap (NR (τ : ℂ) hS) (FN (t₀ := (τ : ℂ)) hS) (sumN hS hρ ⟨_, hser'' j⟩))) := by
  choose d'' hd'' using fun j => (ha'' j).2
  set M'' : ι'' → ℕ → ℂ := fun j m => (Real.pi : ℂ) ^ d'' j * a'' j m with hM''def
  have hsplit : ∀ j, dt (e'' j) (PowerSeries.mk (a'' j)) =
      dt (e'' j) (((Polynomial.C ((Real.pi : ℂ) ^ d'' j)⁻¹ : Polynomial ℂ) : ℂ⟦X⟧) *
        PowerSeries.mk (M'' j)) := fun j => by rw [← mk_D0]
  let F : ι' ⊕ ι'' ⊕ ι' ⊕ ι'' → ℂ⟦X⟧ := fun k => match k with
    | Sum.inl i => dt (e' i) (PowerSeries.mk (M' i))
    | Sum.inr (Sum.inl j) => dt (e'' j) (PowerSeries.mk (a'' j))
    | Sum.inr (Sum.inr (Sum.inl i)) => PowerSeries.mk (M' i)
    | Sum.inr (Sum.inr (Sum.inr j)) => PowerSeries.mk (M'' j)
  have hF : ∀ k, MgGood (F k) := by
    rintro (i | j | i | j)
    · have h := mgGood_split (hM' i) 1 (e' i)
      simpa using h
    · show MgGood (dt (e'' j) (PowerSeries.mk (a'' j)))
      rw [hsplit j]; exact mgGood_split (hd'' j) _ _
    · exact mk_mem_CR (hM' i)
    · exact mk_mem_CR (hd'' j)
  obtain ⟨S, hS, τ, hτ, hray, h0S, hSa, ρ, hρ, hall⟩ := common_CR F hF
  have hτρ : τ < ρ := by rwa [norm_real, Real.norm_of_nonneg hτ.le] at hρ
  have ser' : ∀ i, dt (e' i) (PowerSeries.mk (M' i)) ∈ CR (τ : ℂ) hS ρ hρ :=
    fun i => hall (Sum.inl i)
  have ser'' : ∀ j, dt (e'' j) (PowerSeries.mk (a'' j)) ∈ CR (τ : ℂ) hS ρ hρ :=
    fun j => hall (Sum.inr (Sum.inl j))
  have mk' : ∀ i, PowerSeries.mk (M' i) ∈ CR (τ : ℂ) hS ρ hρ :=
    fun i => hall (Sum.inr (Sum.inr (Sum.inl i)))
  have mk'' : ∀ j, PowerSeries.mk (M'' j) ∈ CR (τ : ℂ) hS ρ hρ :=
    fun j => hall (Sum.inr (Sum.inr (Sum.inr j)))
  have e1 : ∀ i, sumN hS hρ ⟨_, ser' i⟩ =
      polyN hS (Polynomial.C 1) * (derivN hS)^[e' i] (sumN hS hρ ⟨_, mk' i⟩) := by
    intro i
    rw [show polyN hS (Polynomial.C (1 : ℂ)) = 1 from polyN_one' hS ▸ by simp, one_mul]
    exact sumN_dt hS (mk' i) (e' i) (ser' i)
  have e2 : ∀ j, ∃ hF' : dt (e'' j) (((Polynomial.C ((Real.pi : ℂ) ^ d'' j)⁻¹ :
      Polynomial ℂ) : ℂ⟦X⟧) * PowerSeries.mk (M'' j)) ∈ CR (τ : ℂ) hS ρ hρ,
      sumN hS hρ ⟨_, ser'' j⟩ = sumN hS hρ ⟨_, hF'⟩ := by
    intro j
    have h := ser'' j
    rw [hsplit j] at h
    exact ⟨h, congrArg _ (Subtype.ext (hsplit j))⟩
  have hadm : Admissible (algD hS hray hτ h0S)
      (fun i => algebraMap (NR (τ : ℂ) hS) (FN (t₀ := (τ : ℂ)) hS) (sumN hS hρ ⟨_, ser' i⟩))
      (fun j => algebraMap (NR (τ : ℂ) hS) (FN (t₀ := (τ : ℂ)) hS) (sumN hS hρ ⟨_, ser'' j⟩)) :=
    { mem' := fun i => sumN_mem_A0N hS hray hτ hρ ⟨_, ser' i⟩
        (alg_dt (fun m => by rw [PowerSeries.coeff_mk]; exact hMa i m) _)
      mem'' := fun j => sumN_mem_A0N hS hray hτ hρ ⟨_, ser'' j⟩
        (alg_dt (fun m => by rw [PowerSeries.coeff_mk]; exact (ha'' j).1 m) _)
      fin' := fun i => by
        show FiniteDimensional ℚ _
        rw [e1 i]
        exact fin_of_fin hS 1 _ _
          (ArithVar.VarN.RayTop.latticeHyp S hS τ hτ hray h0S hSa _ _ (hM' i) ρ hρ (mk' i))
      fin'' := fun j => by
        show FiniteDimensional ℚ _
        obtain ⟨hF', h⟩ := e2 j
        rw [h, sumN_dt hS (mul_mem (poly_mem_CR' hS hρ _) (mk'' j)) _ hF']
        have hsplitN : sumN hS hρ ⟨_, mul_mem (poly_mem_CR' hS hρ
            (Polynomial.C ((Real.pi : ℂ) ^ d'' j)⁻¹)) (mk'' j)⟩ =
            polyN hS (Polynomial.C ((Real.pi : ℂ) ^ d'' j)⁻¹) * sumN hS hρ ⟨_, mk'' j⟩ := by
          rw [show (⟨_, mul_mem (poly_mem_CR' hS hρ _) (mk'' j)⟩ : CR (τ : ℂ) hS ρ hρ) =
            ⟨_, poly_mem_CR' hS hρ _⟩ * ⟨_, mk'' j⟩ from rfl, map_mul, sumN_poly']
        rw [hsplitN, show (derivN hS)^[e'' j] _ = _ from dN_const_mul hS _ _ _]
        exact fin_of_fin hS ((Real.pi : ℂ) ^ d'' j)⁻¹ (e'' j) _
          (ArithVar.VarN.RayTop.latticeHyp S hS τ hτ hray h0S hSa _ _ (hd'' j) ρ hρ (mk'' j))
      two2 := fun i γ => by
        show _ ∈ (periodRingsE hS hray hτ h0S).Vpi
        rw [e1 i, show polyN hS (Polynomial.C (1 : ℂ)) = 1 from polyN_one' hS ▸ by simp, one_mul]
        exact two2_core hS hray hτ h0S (hM' i) (Gf := eval (PowerSeries.mk _))
          (fun t ht => by simpa only [PowerSeries.coeff_mk] using hasSum_eval (mk' i).1 ht.le) hτρ _
          (sumN_spec hS hρ ⟨_, mk' i⟩) _ γ
      two3 := fun j γ => by
        show _ ∈ (periodRingsE hS hray hτ h0S).VB
        obtain ⟨hF', h⟩ := e2 j
        rw [h]
        exact two3_D0 hS hray hτ h0S (hd'' j) (mk'' j) _ hF' γ }
  exact ⟨S, hS, τ, hτ, hray, h0S, ρ, hρ, ser', ser'', hSa, hadm, (algD hS hray hτ h0S).algcase1 hadm,
    fun J' J'' h' h'' => (algD hS hray hτ h0S).algcase2 hadm J' J'' h' h'',
    (algD hS hray hτ h0S).algcase3 hadm⟩

end SemialgMoments.ThmE.Analytic

end
