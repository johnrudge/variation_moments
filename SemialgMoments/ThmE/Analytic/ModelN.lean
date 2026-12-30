module

public import SemialgMoments.ThmE.Analytic.ModelD
public import SemialgMoments.ThmE.Analytic.SeriesExp
public import SemialgMoments.ThmE.Analytic.AlgOrbit
public import SemialgMoments.ThmE.Coeff

/-!
# The concrete model

Fix an algebraic point `c` and finitely many moment and diagonal series `s'`, `s''`. Given
* a finite set `S`, a base point `τ > 0` with `(0, τ]` and `τ` off `S`, and `ρ > τ`;
* that the series converge on the closed disc of radius `ρ` with sums in the Nilsson ring (`ser'`,
  `ser''`; Lemma mg(1)) — their coefficients are algebraic (`alg_msym`, `alg_dsym`, proved);
* the period rings (`PeriodRings`; Lemma invpi, Theorem B) and the lattice/coefficient properties
  of the sums (`fin'`, `fin''`, `two2`, `two3`),

we build a `Model₁` (`modelN`). Everything else — the Nilsson field, its monodromy, `ℂ(t)` as the
fixed field, `𝔸(t)`, the expansion `χ` at `0`, the field `A₀`, and the field homomorphism from
`domE` — is constructed and proved here.
-/

@[expose] public section
noncomputable section

open Filter Topology Set Complex LaurentSeries
open scoped Classical PowerSeries
open SemialgMoments.PSEval SemialgMoments.ThmE.Concrete

namespace SemialgMoments.ThmE.Analytic

open SemialgMoments.Monodromy

variable {Ω : Type} [Field Ω] [CharZero Ω] [Algebra ℂ Ω] (emb : ℂ⟦X⟧ →ₐ[ℂ] Ω)

/-- `emb` of a polynomial with algebraic coefficients is in `𝔸(t)`. -/
theorem emb_poly_mem {P : Polynomial ℂ} (hP : ∀ m, IsAlgebraic ℚ (P.coeff m)) :
    emb (P : ℂ⟦X⟧) ∈ K0Ω emb := by
  rw [← Polynomial.eval₂_C_X_eq_coe, Polynomial.eval₂_eq_sum_range, map_sum]
  refine sum_mem fun m _ => ?_
  rw [map_mul, map_pow]
  have hX : emb PowerSeries.X ∈ K0Ω emb := Subfield.subset_closure (Or.inr rfl)
  have hC : emb (PowerSeries.C (P.coeff m)) ∈ K0Ω emb :=
    Subfield.subset_closure (Or.inl ⟨P.coeff m, hP m, by rw [← emb.commutes]; rfl⟩)
  exact mul_mem hC (pow_mem hX _)

variable {Param : Type} (c : Param → ℂ) {ι' ι'' : Type} (s' : ι' → MSym Param)
  (s'' : ι'' → DSym Param)

/-- The generating series: algebraic polynomials and the given series. -/
def gens : Set ℂ⟦X⟧ :=
  {f | ∃ P : Polynomial ℂ, (∀ m, IsAlgebraic ℚ (P.coeff m)) ∧ f = P} ∪
    range (fun i => (s' i).series c) ∪ range (fun i => (s'' i).series c)

theorem domE_eq : domE emb c s' s'' = LE emb (gens c s' s'') := by
  apply le_antisymm
  · refine Subfield.closure_le.2 ?_
    rintro x ((hx | ⟨i, rfl⟩) | ⟨i, rfl⟩)
    · refine (Subfield.closure_le.2 ?_ : K0Ω emb ≤ LE emb (gens c s' s'')) hx
      rintro y (⟨z, hz, rfl⟩ | rfl)
      · refine Subfield.subset_closure ⟨_, Or.inl (Or.inl ⟨Polynomial.C z, fun m => ?_, rfl⟩), ?_⟩
        · rw [Polynomial.coeff_C]; split_ifs
          · exact hz
          · exact isAlgebraic_zero
        · rw [Polynomial.coe_C, ← emb.commutes]; rfl
      · refine Subfield.subset_closure ⟨_, Or.inl (Or.inl ⟨Polynomial.X, fun m => ?_, rfl⟩), ?_⟩
        · rw [Polynomial.coeff_X]; split_ifs
          · exact isAlgebraic_one
          · exact isAlgebraic_zero
        · rw [Polynomial.coe_X]
    · exact Subfield.subset_closure ⟨_, Or.inl (Or.inr ⟨i, rfl⟩), rfl⟩
    · exact Subfield.subset_closure ⟨_, Or.inr ⟨i, rfl⟩, rfl⟩
  · refine Subfield.closure_le.2 ?_
    rintro _ ⟨f, ((⟨P, hP, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩), rfl⟩
    · exact Subfield.subset_closure (Or.inl (Or.inl (emb_poly_mem emb hP)))
    · exact Subfield.subset_closure (Or.inl (Or.inr ⟨i, rfl⟩))
    · exact Subfield.subset_closure (Or.inr ⟨i, rfl⟩)

/-- Values of `ℚ`-polynomials at algebraic points are algebraic. -/
theorem isAlgebraic_aeval {Param : Type} {c : Param → ℂ} (hc : ∀ p, IsAlgebraic ℚ (c p))
    (p : MvPolynomial Param ℚ) : IsAlgebraic ℚ (MvPolynomial.aeval c p) := by
  have : MvPolynomial.aeval c p ∈ (algebraicClosure ℚ ℂ).toSubalgebra := by
    induction p using MvPolynomial.induction_on with
    | C a => simpa using (algebraicClosure ℚ ℂ).toSubalgebra.algebraMap_mem a
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | mul_X p i hp =>
      rw [map_mul, MvPolynomial.aeval_X]
      exact mul_mem hp (mem_algebraicClosure_iff.2 (hc i))
  exact mem_algebraicClosure_iff.1 this

theorem alg_of_PF {Param : Type} {S : Set Param} {F : (Param → ℂ) → ℂ⟦X⟧} (hF : PF S F)
    {c : Param → ℂ} (hc : ∀ p, IsAlgebraic ℚ (c p)) (n : ℕ) :
    IsAlgebraic ℚ (PowerSeries.coeff n (F c)) := by
  obtain ⟨p, -, h⟩ := hF n
  rw [h]; exact isAlgebraic_aeval hc p

/-- **The coefficients of the moment series are algebraic** at algebraic points. -/
theorem alg_msym {Param : Type} {c : Param → ℂ} (hc : ∀ p, IsAlgebraic ℚ (c p))
    (s : MSym Param) (n : ℕ) : IsAlgebraic ℚ (PowerSeries.coeff n (s.series c)) :=
  alg_of_PF (S := Set.univ) (F := fun c => s.series c)
    ((PF.moment ((TS.paramsT _).mono (Set.subset_univ _))
      ((TS.paramsT _).mono (Set.subset_univ _))).deriv s.e) hc n

/-- **The coefficients of the diagonals are algebraic** at algebraic points. -/
theorem alg_dsym {Param : Type} {c : Param → ℂ} (hc : ∀ p, IsAlgebraic ℚ (c p))
    (s : DSym Param) (n : ℕ) : IsAlgebraic ℚ (PowerSeries.coeff n (s.series c)) :=
  alg_of_PF (S := Set.univ) (F := fun c => s.series c)
    ((PF.diag ((TS.paramsT _).mono (Set.subset_univ _))
      ((TS.paramsT _).mono (Set.subset_univ _)) s.hQ).deriv s.e) hc n

/-- The analytic input at the point `c`. -/
structure ModelInput where
  S : Set ℂ
  hS : S.Finite
  τ : ℝ
  hτ : 0 < τ
  hray : ∀ s : ℝ, 0 < s → s ≤ τ → (s : ℂ) ∉ S
  ρ : ℝ
  hρ : ‖(τ : ℂ)‖ < ρ
  /-- Lemma mg(1): the series converge on the disc with Nilsson sums. -/
  ser' : ∀ i, (s' i).series c ∈ CR (τ : ℂ) hS ρ hρ
  ser'' : ∀ i, (s'' i).series c ∈ CR (τ : ℂ) hS ρ hρ
  /-- Lemma invpi and Theorem B: the period rings. -/
  P : PeriodRings hS (K0N hS (τ := τ)) (A0N hS hray hτ)
  /-- Lemma lattice. -/
  fin' : ∀ i, FiniteDimensional ℚ (Submodule.span ℚ (range fun γ : Γ S (τ : ℂ) =>
    γ • algebraMap (NR (τ : ℂ) hS) (FN (t₀ := (τ : ℂ)) hS) (sumN hS hρ ⟨_, ser' i⟩)))
  fin'' : ∀ i, FiniteDimensional ℚ (Submodule.span ℚ (range fun γ : Γ S (τ : ℂ) =>
    γ • algebraMap (NR (τ : ℂ) hS) (FN (t₀ := (τ : ℂ)) hS) (sumN hS hρ ⟨_, ser'' i⟩)))
  /-- Lemma twocoeff / Theorem B. -/
  two2 : ∀ i (γ : Γ S (τ : ℂ)),
    γ • algebraMap (NR (τ : ℂ) hS) (FN (t₀ := (τ : ℂ)) hS) (sumN hS hρ ⟨_, ser' i⟩) -
      algebraMap (NR (τ : ℂ) hS) (FN (t₀ := (τ : ℂ)) hS) (sumN hS hρ ⟨_, ser' i⟩) ∈ P.Vpi
  two3 : ∀ i (γ : Γ S (τ : ℂ)),
    γ • algebraMap (NR (τ : ℂ) hS) (FN (t₀ := (τ : ℂ)) hS) (sumN hS hρ ⟨_, ser'' i⟩) ∈ P.VB

variable {c s' s''} (M : ModelInput c s' s'')

theorem gens_le : gens c s' s'' ⊆ CR (M.τ : ℂ) M.hS M.ρ M.hρ := by
  rintro f ((⟨P, -, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩)
  · exact poly_mem_CR M.hS M.hρ P
  · exact M.ser' i
  · exact M.ser'' i

/-- The sums of the series. -/
def yN' (i : ι') : FN (t₀ := (M.τ : ℂ)) M.hS :=
  algebraMap (NR (M.τ : ℂ) M.hS) _ (sumN M.hS M.hρ ⟨_, M.ser' i⟩)

def yN'' (i : ι'') : FN (t₀ := (M.τ : ℂ)) M.hS :=
  algebraMap (NR (M.τ : ℂ) M.hS) _ (sumN M.hS M.hρ ⟨_, M.ser'' i⟩)

variable {emb}

/-- `domE ⊆ LE`. -/
def inclE (emb : ℂ⟦X⟧ →ₐ[ℂ] Ω) (c : Param → ℂ) (s' : ι' → MSym Param) (s'' : ι'' → DSym Param) :
    domE emb c s' s'' →+* LE emb (gens c s' s'') where
  toFun x := ⟨x.1, (domE_eq emb c s' s'').le x.2⟩
  map_one' := Subtype.ext (by simp only [OneMemClass.coe_one])
  map_mul' _ _ := Subtype.ext (by simp only [MulMemClass.coe_mul])
  map_zero' := Subtype.ext (by simp only [ZeroMemClass.coe_zero])
  map_add' _ _ := Subtype.ext (by simp only [AddMemClass.coe_add])

theorem inclE_coe (x : domE emb c s' s'') : (inclE emb c s' s'' x : Ω) = x := by
  unfold inclE
  rw [RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]

theorem embR_coe {G : Set ℂ⟦X⟧} (f : R₀ G) : (embR emb (G := G) f : Ω) = emb f := rfl

/-- **The field homomorphism `domE → FN`.** -/
def φN (hemb : Function.Injective emb) : domE emb c s' s'' →+* FN (t₀ := (M.τ : ℂ)) M.hS :=
  (liftE M.hS M.hρ (gens_le M) hemb).comp (inclE emb c s' s'')

theorem φN_emb (hemb : Function.Injective emb) (x : domE emb c s' s'') {f : ℂ⟦X⟧}
    (hf : f ∈ gens c s' s'') (hx : (x : Ω) = emb f) :
    φN M hemb x = algebraMap (NR (M.τ : ℂ) M.hS) _
      (sumN M.hS M.hρ ⟨f, gens_le M hf⟩) := by
  have e : inclE emb c s' s'' x =
      embR emb (G := gens c s' s'') ⟨f, Subring.subset_closure hf⟩ :=
    Subtype.ext ((inclE_coe x).trans (hx.trans (embR_coe (emb := emb) (G := gens c s' s'') ⟨f, Subring.subset_closure hf⟩).symm))
  unfold φN
  rw [RingHom.comp_apply, e, liftE_emb, sumR, RingHom.comp_apply, RingHom.comp_apply]
  congr 2

theorem φN_poly (hemb : Function.Injective emb) (x : domE emb c s' s'') {P : Polynomial ℂ}
    (hP : ∀ m, IsAlgebraic ℚ (P.coeff m)) (hx : (x : Ω) = emb P) :
    φN M hemb x = polyF M.hS P := by
  rw [φN_emb M hemb x (Or.inl (Or.inl ⟨P, hP, rfl⟩)) hx, polyF, ← sumN_poly M.hS M.hρ P]

theorem K0_map_N (hemb : Function.Injective emb) (x : domE emb c s' s'')
    (hx : (x : Ω) ∈ K0Ω emb) : φN M hemb x ∈ K0N M.hS (τ := M.τ) := by
  let T : Subfield Ω := Subfield.map (domE emb c s' s'').subtype
    (Subfield.comap (φN M hemb) (K0N M.hS))
  have hT : K0Ω emb ≤ T := by
    refine Subfield.closure_le.2 ?_
    have key : ∀ P : Polynomial ℂ, (∀ m, IsAlgebraic ℚ (P.coeff m)) → emb (P : ℂ⟦X⟧) ∈ T := by
      intro P hP
      have hmem : emb (P : ℂ⟦X⟧) ∈ domE emb c s' s'' :=
        Subfield.subset_closure (Or.inl (Or.inl (emb_poly_mem emb hP)))
      refine ⟨⟨_, hmem⟩, ?_, rfl⟩
      change φN M hemb ⟨_, hmem⟩ ∈ K0N M.hS
      rw [φN_poly M hemb _ hP rfl]
      exact Subfield.subset_closure ⟨⟨P, hP⟩, rfl⟩
    rintro y (⟨z, hz, rfl⟩ | rfl)
    · have := key (Polynomial.C z) (fun m => by
        rw [Polynomial.coeff_C]; split_ifs
        · exact hz
        · exact isAlgebraic_zero)
      rwa [Polynomial.coe_C, show PowerSeries.C z = algebraMap ℂ ℂ⟦X⟧ z from rfl,
        emb.commutes] at this
    · have := key Polynomial.X (fun m => by
        rw [Polynomial.coeff_X]; split_ifs
        · exact isAlgebraic_one
        · exact isAlgebraic_zero)
      rwa [Polynomial.coe_X] at this
  obtain ⟨y, hy, hyx⟩ := hT hx
  have : y = x := Subtype.ext hyx
  rw [← this]; exact hy

theorem K0_onto_N (hemb : Function.Injective emb) (z : FN (t₀ := (M.τ : ℂ)) M.hS)
    (hz : z ∈ K0N M.hS (τ := M.τ)) :
    ∃ x : domE emb c s' s'', (x : Ω) ∈ K0Ω emb ∧ φN M hemb x = z := by
  have hle : K0N M.hS (τ := M.τ) ≤ Subfield.map (φN M hemb)
      (Subfield.comap (domE emb c s' s'').subtype (K0Ω emb)) := by
    refine Subfield.closure_le.2 ?_
    rintro _ ⟨⟨P, hP⟩, rfl⟩
    have hmem : emb (P : ℂ⟦X⟧) ∈ domE emb c s' s'' :=
      Subfield.subset_closure (Or.inl (Or.inl (emb_poly_mem emb hP)))
    exact ⟨⟨_, hmem⟩, emb_poly_mem emb hP, φN_poly M hemb _ hP rfl⟩
  obtain ⟨x, hx, rfl⟩ := hle hz
  exact ⟨x, hx, rfl⟩

theorem ht₀ : (M.τ : ℂ) ∉ M.S := M.hray M.τ M.hτ le_rfl

/-- **The model**, from the analytic input. -/
def modelN [Fintype ι'] [Fintype ι''] (hc : ∀ p, IsAlgebraic ℚ (c p))
    (hemb : Function.Injective emb) :
    Model₁ emb c s' s'' where
  F := FN (t₀ := (M.τ : ℂ)) M.hS
  Γ := Γ M.S (M.τ : ℂ)
  D := algCaseDataN M.hS M.hray M.hτ (ht₀ M) M.P
  y' := yN' M
  y'' := yN'' M
  adm :=
    { mem' := fun i => sumN_mem_A0N M.hS M.hray M.hτ M.hρ ⟨_, M.ser' i⟩ (alg_msym hc (s' i))
      mem'' := fun i => sumN_mem_A0N M.hS M.hray M.hτ M.hρ ⟨_, M.ser'' i⟩ (alg_dsym hc (s'' i))
      fin' := M.fin'
      fin'' := M.fin''
      two2 := M.two2
      two3 := M.two3 }
  φ := φN M hemb
  K0_map := K0_map_N M hemb
  K0_onto := K0_onto_N M hemb
  map' i x hx := φN_emb M hemb x (Or.inl (Or.inr ⟨i, rfl⟩)) hx
  map'' i x hx := φN_emb M hemb x (Or.inr ⟨i, rfl⟩) hx

end SemialgMoments.ThmE.Analytic
