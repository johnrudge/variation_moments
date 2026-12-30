module

public import SemialgMoments.Families.ExpanDiag
public import SemialgMoments.Families.DiffFN
public import SemialgMoments.ThmE.Analytic.TheoremE

/-!
# The analytic input of Theorem E from Lemma lattice

`inputHyp_of_lattice : LatticeHyp → InputHyp`. Every field of `ModelInput` is proved here except
the `ℚ`-finiteness of monodromy orbits. That finiteness is reduced to `LatticeHyp`, the content
of Lemma lattice for generating functions of presentations:

* `ser'`, `ser''`: Lemma mg(1) and Lemma diagpres (`dsym_split`), for a common base point;
* `P`: the period rings `periodRingsE` (Lemma invpi and Theorem B);
* `two2`: Lemma twocoeff(2) (`two2_core`);
* `two3`: Lemma twocoeff(3) (`two3_diag`);
* `fin'`, `fin''`: from `LatticeHyp`, since `z ↦ κ ∂^e z` commutes with monodromy
  (`fin_of_lattice`).
-/

@[expose] public section
noncomputable section

open Filter Topology Set Metric Complex
open scoped Classical PowerSeries

namespace SemialgMoments.ThmE.Analytic

open SemialgMoments.Monodromy SemialgMoments.ArithVar SemialgMoments.PSEval
  SemialgMoments.ThmE.Concrete SemialgMoments.MG

/-- **Lemma lattice**, in the form used for Theorem E: the monodromy orbit of the germ of the
generating function of a presentation spans a finite-dimensional `ℚ`-vector space. -/
def LatticeHyp : Prop :=
  ∀ (S : Set ℂ) (hS : S.Finite) (τ : ℝ), 0 < τ → (∀ s : ℝ, 0 < s → s ≤ τ → (s : ℂ) ∉ S) →
    (0 : ℂ) ∈ S → (∀ p ∈ S, IsAlgebraic ℚ p) →
    ∀ (n : ℕ) (M : ℕ → ℂ), HasPres n M → ∀ (ρ : ℝ) (hρ : ‖(τ : ℂ)‖ < ρ)
      (hMk : PowerSeries.mk M ∈ CR (τ : ℂ) hS ρ hρ),
      FiniteDimensional ℚ (Submodule.span ℚ (range fun γ : Γ S (τ : ℂ) =>
        γ • algebraMap (NR (τ : ℂ) hS) (FN (t₀ := (τ : ℂ)) hS) (sumN hS hρ ⟨_, hMk⟩)))

section Fin

variable {S : Set ℂ} (hS : S.Finite) {τ : ℝ}

local notation "FNτ" => FN (t₀ := (τ : ℂ)) hS
local notation "NRτ" => NR (τ : ℂ) hS
local notation "ιN" => algebraMap (NR (τ : ℂ) hS) (FN (t₀ := (τ : ℂ)) hS)

theorem dF_iterE (e : ℕ) (a : NRτ) : (dF hS)^[e] (ιN a) = ιN ((derivN hS)^[e] a) := by
  induction e generalizing a with
  | zero => rfl
  | succ e ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, dF_ι, ih]

theorem smul_dF_iter (g : Γ S (τ : ℂ)) (e : ℕ) (x : FNτ) :
    g • (dF hS)^[e] x = (dF hS)^[e] (g • x) := by
  induction e generalizing x with
  | zero => rfl
  | succ e ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', smul_dF, ih]

/-- `z ↦ κ ∂^e z` on `FN`, as an additive map. -/
def kD (κ : ℂ) (e : ℕ) : FNτ →+ FNτ where
  toFun z := algebraMap ℂ FNτ κ * (dF hS)^[e] z
  map_zero' := by
    have h0 : ∀ e : ℕ, (dF hS)^[e] (0 : FNτ) = 0 := by
      intro e
      induction e with
      | zero => rfl
      | succ e ih =>
        rw [Function.iterate_succ_apply', ih]
        have := dF_add hS (0 : FNτ) 0
        rw [add_zero] at this
        exact left_eq_add.1 this
    rw [h0, mul_zero]
  map_add' x y := by
    have ha : ∀ e : ℕ, ∀ x y : FNτ, (dF hS)^[e] (x + y) = (dF hS)^[e] x + (dF hS)^[e] y := by
      intro e
      induction e with
      | zero => intro x y; rfl
      | succ e ih =>
        intro x y
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
          Function.iterate_succ_apply', ih, dF_add]
    rw [ha, mul_add]

theorem dF_iter_const_mul (c : ℂ) (e : ℕ) (z : FNτ) :
    (dF hS)^[e] (algebraMap ℂ FNτ c * z) = algebraMap ℂ FNτ c * (dF hS)^[e] z := by
  induction e generalizing z with
  | zero => rfl
  | succ e ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, dF_mul,
      (dF_eq_zero_iff hS _).2 ⟨c, rfl⟩, zero_mul, zero_add, ih]

/-- `z ↦ κ ∂^e z`, as a `ℚ`-linear map. -/
def kDL (κ : ℂ) (e : ℕ) : FNτ →ₗ[ℚ] FNτ where
  toFun z := algebraMap ℂ FNτ κ * (dF hS)^[e] z
  map_add' := (kD hS κ e).map_add
  map_smul' q z := by
    simp only [RingHom.id_apply]
    rw [Rat.smul_def, Rat.smul_def, ← map_ratCast (algebraMap ℂ FNτ) q, dF_iter_const_mul]
    ring

/-- **`ℚ`-finiteness** passes from `x` to `κ ∂^e x`. -/
theorem fin_of_fin (κ : ℂ) (e : ℕ) (x : NRτ)
    (h : FiniteDimensional ℚ (Submodule.span ℚ (range fun γ : Γ S (τ : ℂ) => γ • ιN x))) :
    FiniteDimensional ℚ (Submodule.span ℚ (range fun γ : Γ S (τ : ℂ) =>
      γ • ιN (polyN hS (Polynomial.C κ) * (derivN hS)^[e] x))) := by
  let L : FNτ →ₗ[ℚ] FNτ := kDL hS κ e
  have hle : Submodule.span ℚ (range fun γ : Γ S (τ : ℂ) =>
      γ • ιN (polyN hS (Polynomial.C κ) * (derivN hS)^[e] x)) ≤
      (Submodule.span ℚ (range fun γ : Γ S (τ : ℂ) => γ • ιN x)).map L := by
    rw [Submodule.span_le]
    rintro _ ⟨γ, rfl⟩
    refine ⟨γ • ιN x, Submodule.subset_span ⟨γ, rfl⟩, ?_⟩
    show algebraMap ℂ FNτ κ * (dF hS)^[e] (γ • ιN x) = _
    rw [map_mul]
    dsimp only
    rw [smul_mul', ← algebraMap_FN, smul_algebraMap_FN, ← dF_iterE, smul_dF_iter]
  exact Submodule.finiteDimensional_of_le hle

end Fin

/-! ### Diagonal symbols -/

/-- **Lemma diagpres** for a diagonal symbol: `D = (2πi)^{-n} G_M` with `M` presented in
dimension `n`. -/
theorem dsym_split {Param : Type} {c : Param → ℂ} (hc : ∀ p, IsAlgebraic ℚ (c p))
    (s : DSym Param) :
    ∃ M : ℕ → ℂ, HasPres s.n M ∧ s.series c =
      dt s.e (((Polynomial.C ((2 * (Real.pi : ℂ) * I) ^ s.n)⁻¹ : Polynomial ℂ) : ℂ⟦X⟧) *
        PowerSeries.mk M) := by
  have hQ1 : MvPolynomial.constantCoeff (s.Q.ev c) = 1 := by
    rw [Tmpl.ev, MvPolynomial.constantCoeff_map, s.hQ, map_one]
  refine ⟨_, DiagPres.hasPres_diag (s.P.ev c) (s.Q.ev c) hQ1 (ev_coeff_mem hc s.P)
    (ev_coeff_mem hc s.Q), ?_⟩
  rw [DSym.series]
  congr 1
  ext m
  have hπ : (2 * (Real.pi : ℂ) * I) ^ s.n ≠ 0 := pow_ne_zero _ (mul_ne_zero
    (mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero)) I_ne_zero)
  rw [Polynomial.coe_C, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk, ← mul_assoc,
    inv_mul_cancel₀ hπ, one_mul]

theorem mgGood_split {n : ℕ} {M : ℕ → ℂ} (hM : HasPres n M) (κ : ℂ) (e : ℕ) :
    MgGood (dt e (((Polynomial.C κ : Polynomial ℂ) : ℂ⟦X⟧) * PowerSeries.mk M)) := by
  obtain ⟨S, hS, ρ₀, h0, hSa, hρ₀, hN⟩ := mk_mem_CR hM
  refine ⟨S, hS, ρ₀, h0, hSa, hρ₀, fun t₀ ht₀ ht₀ρ => ⟨(hN t₀ ht₀ ht₀ρ).1, fun ρ hρ hρρ₀ => ?_⟩⟩
  set ρ₁ := (ρ + ρ₀) / 2 with hρ₁
  have h1 : ‖t₀‖ < ρ₁ := by rw [hρ₁]; linarith
  exact cr_dt hS (mul_mem (poly_mem_CR' hS h1 _) ((hN t₀ ht₀ ht₀ρ).2 ρ₁ h1 (by rw [hρ₁]; linarith)))
    e hρ (by rw [hρ₁]; linarith)

/-! ### The input -/

/-- **The analytic input of Theorem E**, from Lemma lattice. -/
theorem inputHyp_of_lattice (hL : LatticeHyp) : InputHyp := by
  intro Param c hc ι' ι'' _ _ s' s''
  choose M'' hM'' hsplit using fun i => dsym_split hc (s'' i)
  -- the series and their undifferentiated versions
  let F : ι' ⊕ ι'' ⊕ ι' ⊕ ι'' → ℂ⟦X⟧ := fun k => match k with
    | Sum.inl i => (s' i).series c
    | Sum.inr (Sum.inl i) => (s'' i).series c
    | Sum.inr (Sum.inr (Sum.inl i)) => PowerSeries.mk (cubeMoment (s' i).n ((s' i).f.ev c)
        ((s' i).h.ev c))
    | Sum.inr (Sum.inr (Sum.inr i)) => PowerSeries.mk (M'' i)
  have hF : ∀ k, MgGood (F k) := by
    rintro (i | i | i | i)
    · obtain ⟨S, hS, ρ₀, h0, hSa, hρ₀, hN⟩ := msym_mem_CR hc (s' i)
      exact ⟨S, hS, ρ₀, h0, hSa, hρ₀, hN⟩
    · show MgGood ((s'' i).series c)
      rw [hsplit i]
      exact mgGood_split (hM'' i) _ _
    · exact mk_mem_CR (hasPres_cube (ev_coeff_mem hc _) (ev_coeff_mem hc _))
    · exact mk_mem_CR (hM'' i)
  obtain ⟨S, hS, τ, hτ, hray, h0S, hSa, ρ, hρ, hall⟩ := common_CR F hF
  have hτρ : τ < ρ := by rwa [norm_real, Real.norm_of_nonneg hτ.le] at hρ
  have ser' : ∀ i, (s' i).series c ∈ CR (τ : ℂ) hS ρ hρ := fun i => hall (Sum.inl i)
  have ser'' : ∀ i, (s'' i).series c ∈ CR (τ : ℂ) hS ρ hρ := fun i => hall (Sum.inr (Sum.inl i))
  have mk' : ∀ i, PowerSeries.mk (cubeMoment (s' i).n ((s' i).f.ev c) ((s' i).h.ev c)) ∈
      CR (τ : ℂ) hS ρ hρ := fun i => hall (Sum.inr (Sum.inr (Sum.inl i)))
  have mk'' : ∀ i, PowerSeries.mk (M'' i) ∈ CR (τ : ℂ) hS ρ hρ :=
    fun i => hall (Sum.inr (Sum.inr (Sum.inr i)))
  have hM' : ∀ i, HasPres (s' i).n (cubeMoment (s' i).n ((s' i).f.ev c) ((s' i).h.ev c)) :=
    fun i => hasPres_cube (ev_coeff_mem hc _) (ev_coeff_mem hc _)
  -- the sums as constant multiples of derivatives of sums of generating functions
  have e' : ∀ i, sumN hS hρ ⟨_, ser' i⟩ =
      polyN hS (Polynomial.C 1) * (derivN hS)^[(s' i).e] (sumN hS hρ ⟨_, mk' i⟩) := by
    intro i
    rw [show polyN hS (Polynomial.C (1 : ℂ)) = 1 from polyN_one' hS ▸ by simp, one_mul]
    exact sumN_dt hS (mk' i) (s' i).e (ser' i)
  have e'' : ∀ i, ∃ hF' : dt (s'' i).e (((Polynomial.C ((2 * (Real.pi : ℂ) * I) ^ (s'' i).n)⁻¹ :
      Polynomial ℂ) : ℂ⟦X⟧) * PowerSeries.mk (M'' i)) ∈ CR (τ : ℂ) hS ρ hρ,
      sumN hS hρ ⟨_, ser'' i⟩ = sumN hS hρ ⟨_, hF'⟩ := by
    intro i
    have h := ser'' i
    rw [hsplit i] at h
    exact ⟨h, congrArg _ (Subtype.ext (hsplit i))⟩
  exact ⟨{
    S := S
    hS := hS
    τ := τ
    hτ := hτ
    hray := hray
    ρ := ρ
    hρ := hρ
    ser' := ser'
    ser'' := ser''
    P := periodRingsE hS hray hτ h0S
    fin' := fun i => by
      rw [e' i]
      exact fin_of_fin hS 1 _ _ (hL S hS τ hτ hray h0S hSa _ _ (hM' i) ρ hρ (mk' i))
    fin'' := fun i => by
      obtain ⟨hF', h⟩ := e'' i
      rw [h, sumN_dt hS (mul_mem (poly_mem_CR' hS hρ _) (mk'' i)) _ hF']
      have hsplitN : sumN hS hρ ⟨_, mul_mem (poly_mem_CR' hS hρ
          (Polynomial.C ((2 * (Real.pi : ℂ) * I) ^ (s'' i).n)⁻¹)) (mk'' i)⟩ =
          polyN hS (Polynomial.C ((2 * (Real.pi : ℂ) * I) ^ (s'' i).n)⁻¹) *
            sumN hS hρ ⟨_, mk'' i⟩ := by
        rw [show (⟨_, mul_mem (poly_mem_CR' hS hρ _) (mk'' i)⟩ : CR (τ : ℂ) hS ρ hρ) =
          ⟨_, poly_mem_CR' hS hρ _⟩ * ⟨_, mk'' i⟩ from rfl, map_mul, sumN_poly']
      rw [hsplitN, show (derivN hS)^[(s'' i).e] _ = _ from dN_const_mul hS _ _ _]
      have h0 := fin_of_fin hS ((2 * (Real.pi : ℂ) * I) ^ (s'' i).n)⁻¹ (s'' i).e _
        (hL S hS τ hτ hray h0S hSa _ _ (hM'' i) ρ hρ (mk'' i))
      exact h0
    two2 := fun i γ => by
      rw [e' i, show polyN hS (Polynomial.C (1 : ℂ)) = 1 from polyN_one' hS ▸ by simp, one_mul]
      exact two2_core hS hray hτ h0S (hM' i) (Gf := eval (PowerSeries.mk _))
        (fun t ht => by simpa only [PowerSeries.coeff_mk] using hasSum_eval (mk' i).1 ht.le) hτρ _
        (sumN_spec hS hρ ⟨_, mk' i⟩) _ γ
    two3 := fun i γ => by
      obtain ⟨hF', h⟩ := e'' i
      rw [h]
      exact two3_diag hS hray hτ h0S (hM'' i) (mk'' i) _ hF' γ }⟩

/-- **Theorem E** from `CertIndepHyp` and Lemma lattice. -/
theorem theoremE_of_lattice {Ω : Type} [Field Ω] [CharZero Ω] [Algebra ℂ Ω]
    (emb : ℂ⟦X⟧ →ₐ[ℂ] Ω) (hemb : Function.Injective emb) (hS : CertIndepHyp emb)
    (hL : LatticeHyp) :
    (Mf emb).LinearDisjoint ((algebraicClosure (Rf emb) Ω).restrictScalars (Kt emb)) ∧
      AlgClosedIn (Mf emb) :=
  theoremE₃ emb hemb hS (inputHyp_of_lattice hL)

end SemialgMoments.ThmE.Analytic
