module

public import SemialgMoments.ThmE.Analytic.SpecialAux
public import SemialgMoments.ThmE.Analytic.Words

/-!
# Lemma complexdata from the atomic series

`Good t₀ hS f`: the series `f` converges beyond `t₀`, its sum is a Nilsson germ continuable off
`S`, and it lies in a finite-dimensional `ℂ`-span stable under continuation along loops.
`Good` is closed under polynomials, sums, products, derivatives and enlarging `S`. Hence
`ComplexDataHyp` (Lemma complexdata) follows from `AtomHyp`, the same property for the atomic
series `G_{f,h}` and `D_R` alone (`complexData_of_atoms`), as in the proof of the manuscript.
-/

@[expose] public section
noncomputable section

open Filter Topology Set Metric Complex
open scoped Classical PowerSeries

namespace SemialgMoments.ThmE.Analytic

open SemialgMoments.Monodromy SemialgMoments.PSEval SemialgMoments.ThmE.Concrete

variable {S : Set ℂ} {t₀ : ℂ} (hS : S.Finite)

/-! ### Polynomials in `NR` -/

theorem rep_polyN' (P : Polynomial ℂ) :
    rep ((polyN hS P : NR t₀ hS) : O S t₀) =ᶠ[𝓝 t₀] fun t => P.eval t :=
  rep_mk (Cont.entire (S := S) (t₀ := t₀) P.differentiable)

theorem polyN_mul (P Q : Polynomial ℂ) : polyN hS (P * Q) = (polyN hS P * polyN hS Q : NR t₀ hS) :=
  Subtype.ext (Subtype.ext (Germ.coe_eq.2 (Eventually.of_forall fun z => by simp)))

theorem polyN_add (P Q : Polynomial ℂ) : polyN hS (P + Q) = (polyN hS P + polyN hS Q : NR t₀ hS) :=
  Subtype.ext (Subtype.ext (Germ.coe_eq.2 (Eventually.of_forall fun z => by simp)))

theorem polyN_zero' : polyN hS 0 = (0 : NR t₀ hS) :=
  Subtype.ext (Subtype.ext (Germ.coe_eq.2 (Eventually.of_forall fun z => by simp)))

theorem polyN_one' : polyN hS 1 = (1 : NR t₀ hS) :=
  Subtype.ext (Subtype.ext (Germ.coe_eq.2 (Eventually.of_forall fun z => by simp)))

theorem contEquivN_polyN (γ : Loop S t₀) (P : Polynomial ℂ) :
    contEquivN hS γ (polyN hS P) = polyN hS P := Subtype.ext (contMap_polyO γ P)

/-! ### Spans -/

local notation "cst" c => polyN hS (Polynomial.C c)

theorem cSpan_zero {m : ℕ} (v : Fin m → NR t₀ hS) : (0 : NR t₀ hS) ∈ cSpan hS v :=
  ⟨0, by simp [polyN_zero']⟩

theorem cSpan_add {m : ℕ} {v : Fin m → NR t₀ hS} {x y : NR t₀ hS} (hx : x ∈ cSpan hS v)
    (hy : y ∈ cSpan hS v) : x + y ∈ cSpan hS v := by
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hy
  refine ⟨a + b, ?_⟩
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.add_apply, Polynomial.C_add, polyN_add, add_mul]

theorem cSpan_smul {m : ℕ} {v : Fin m → NR t₀ hS} (c : ℂ) {x : NR t₀ hS} (hx : x ∈ cSpan hS v) :
    (cst c) * x ∈ cSpan hS v := by
  obtain ⟨a, rfl⟩ := hx
  refine ⟨fun i => c * a i, ?_⟩
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Polynomial.C_mul, polyN_mul, mul_assoc]

theorem cSpan_sum {m : ℕ} {v : Fin m → NR t₀ hS} {κ : Type*} (s : Finset κ) (x : κ → NR t₀ hS)
    (hx : ∀ k ∈ s, x k ∈ cSpan hS v) : ∑ k ∈ s, x k ∈ cSpan hS v := by
  induction s using Finset.induction_on with
  | empty => simpa using cSpan_zero hS v
  | insert k s hk ih =>
    rw [Finset.sum_insert hk]
    exact cSpan_add hS (hx k (Finset.mem_insert_self _ _))
      (ih fun j hj => hx j (Finset.mem_insert_of_mem hj))

theorem mem_cSpan {m : ℕ} (v : Fin m → NR t₀ hS) (i : Fin m) : v i ∈ cSpan hS v := by
  refine ⟨fun j => if j = i then 1 else 0, ?_⟩
  rw [Finset.sum_eq_single i (fun j _ hj => by simp [hj, polyN_zero']) (by simp)]
  simp [polyN_one']

theorem cSpan_of_gen {m m' : ℕ} {v : Fin m → NR t₀ hS} {w : Fin m' → NR t₀ hS}
    (h : ∀ i, v i ∈ cSpan hS w) {x : NR t₀ hS} (hx : x ∈ cSpan hS v) : x ∈ cSpan hS w := by
  obtain ⟨a, rfl⟩ := hx
  exact cSpan_sum hS _ _ fun i _ => cSpan_smul hS _ (h i)

/-- A ring endomorphism fixing constants maps a span into the span of the images. -/
theorem cSpan_map {m : ℕ} {v : Fin m → NR t₀ hS} (φ : NR t₀ hS →+* NR t₀ hS)
    (hφ : ∀ c : ℂ, φ (cst c) = cst c) {x : NR t₀ hS} (hx : x ∈ cSpan hS v) :
    φ x ∈ cSpan hS (φ ∘ v) := by
  obtain ⟨a, rfl⟩ := hx
  refine ⟨a, ?_⟩
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, hφ]; rfl

/-! ### Good series -/

/-- The property of Lemma complexdata at the base point `t₀`, for the punctures `S`. -/
def Good (t₀ : ℂ) (hS : S.Finite) (f : ℂ⟦X⟧) : Prop :=
  ∃ (ρ : ℝ) (hρ : ‖t₀‖ < ρ) (hf : f ∈ CR t₀ hS ρ hρ) (m : ℕ) (v : Fin m → NR t₀ hS),
    sumN hS hρ ⟨f, hf⟩ ∈ cSpan hS v ∧ ∀ (γ : Loop S t₀) (i : Fin m), contEquivN hS γ (v i) ∈ cSpan hS v

theorem sumN_congr {ρ ρ' : ℝ} {hρ : ‖t₀‖ < ρ} {hρ' : ‖t₀‖ < ρ'} {f : ℂ⟦X⟧}
    (hf : f ∈ CR t₀ hS ρ hρ) (hf' : f ∈ CR t₀ hS ρ' hρ') :
    sumN hS hρ ⟨f, hf⟩ = sumN hS hρ' ⟨f, hf'⟩ :=
  NR_ext hS ((sumN_spec hS hρ ⟨f, hf⟩).trans
    (show eval f =ᶠ[𝓝 t₀] _ from (sumN_spec hS hρ' ⟨f, hf'⟩).symm))

theorem stable_cSpan {m : ℕ} {v : Fin m → NR t₀ hS}
    (hv : ∀ (γ : Loop S t₀) (i : Fin m), contEquivN hS γ (v i) ∈ cSpan hS v) (γ : Loop S t₀)
    {x : NR t₀ hS} (hx : x ∈ cSpan hS v) : contEquivN hS γ x ∈ cSpan hS v :=
  cSpan_of_gen hS (v := (contEquivN hS γ : NR t₀ hS →+* NR t₀ hS) ∘ v) (hv γ)
    (cSpan_map hS (contEquivN hS γ : NR t₀ hS →+* NR t₀ hS)
      (fun _ => contEquivN_polyN hS γ _) hx)

/-- Restricting the radius. -/
theorem Good.exists_le {f : ℂ⟦X⟧} (h : Good t₀ hS f) :
    ∃ ρ₀, ‖t₀‖ < ρ₀ ∧ ∀ (ρ : ℝ) (hρ : ‖t₀‖ < ρ), ρ ≤ ρ₀ →
      ∃ (hf : f ∈ CR t₀ hS ρ hρ) (m : ℕ) (v : Fin m → NR t₀ hS),
        sumN hS hρ ⟨f, hf⟩ ∈ cSpan hS v ∧
          ∀ (γ : Loop S t₀) (i : Fin m), contEquivN hS γ (v i) ∈ cSpan hS v := by
  obtain ⟨ρ₀, hρ₀, hf, m, v, hx, hv⟩ := h
  refine ⟨ρ₀, hρ₀, fun ρ hρ hle => ?_⟩
  have hf' := CR_anti hS hρ₀ hρ hle hf
  exact ⟨hf', m, v, by rw [← sumN_congr hS hf hf']; exact hx, hv⟩

theorem Good.poly (P : Polynomial ℂ) : Good t₀ hS (P : ℂ⟦X⟧) := by
  have hρ : ‖t₀‖ < ‖t₀‖ + 1 := by linarith
  refine ⟨_, hρ, poly_mem_CR' hS hρ P, 1, ![polyN hS P], ?_, fun γ i => ?_⟩
  · rw [sumN_poly']; exact mem_cSpan hS ![polyN hS P] 0
  · fin_cases i
    simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
    rw [contEquivN_polyN]; exact mem_cSpan hS ![polyN hS P] 0

theorem Good.add {f g : ℂ⟦X⟧} (hf : Good t₀ hS f) (hg : Good t₀ hS g) : Good t₀ hS (f + g) := by
  obtain ⟨ρ₁, hρ₁, H₁⟩ := hf.exists_le hS
  obtain ⟨ρ₂, hρ₂, H₂⟩ := hg.exists_le hS
  have hρ : ‖t₀‖ < min ρ₁ ρ₂ := lt_min hρ₁ hρ₂
  obtain ⟨hf', m₁, v₁, hx₁, hv₁⟩ := H₁ _ hρ (min_le_left _ _)
  obtain ⟨hg', m₂, v₂, hx₂, hv₂⟩ := H₂ _ hρ (min_le_right _ _)
  have hfg := add_mem hf' hg'
  have hsum : sumN hS hρ ⟨f + g, hfg⟩ = sumN hS hρ ⟨f, hf'⟩ + sumN hS hρ ⟨g, hg'⟩ := by
    rw [← map_add]; rfl
  have h₁ : ∀ i, v₁ i ∈ cSpan hS (Fin.append v₁ v₂) := fun i => by
    have := mem_cSpan hS (Fin.append v₁ v₂) (Fin.castAdd m₂ i); rwa [Fin.append_left] at this
  have h₂ : ∀ i, v₂ i ∈ cSpan hS (Fin.append v₁ v₂) := fun i => by
    have := mem_cSpan hS (Fin.append v₁ v₂) (Fin.natAdd m₁ i); rwa [Fin.append_right] at this
  refine ⟨_, hρ, hfg, m₁ + m₂, Fin.append v₁ v₂, ?_, fun γ i => ?_⟩
  · rw [hsum]; exact cSpan_add hS (cSpan_of_gen hS h₁ hx₁) (cSpan_of_gen hS h₂ hx₂)
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · rw [Fin.append_left]; exact cSpan_of_gen hS h₁ (hv₁ γ i)
    · rw [Fin.append_right]; exact cSpan_of_gen hS h₂ (hv₂ γ i)

/-- Products of spanning vectors. -/
def prodVec {m₁ m₂ : ℕ} (v₁ : Fin m₁ → NR t₀ hS) (v₂ : Fin m₂ → NR t₀ hS) :
    Fin (m₁ * m₂) → NR t₀ hS :=
  fun k => v₁ (finProdFinEquiv.symm k).1 * v₂ (finProdFinEquiv.symm k).2

theorem mul_mem_prodVec {m₁ m₂ : ℕ} (v₁ : Fin m₁ → NR t₀ hS) (v₂ : Fin m₂ → NR t₀ hS) (i j) :
    v₁ i * v₂ j ∈ cSpan hS (prodVec hS v₁ v₂) := by
  have := mem_cSpan hS (prodVec hS v₁ v₂) (finProdFinEquiv (i, j))
  simpa [prodVec] using this

theorem cSpan_mul {m₁ m₂ : ℕ} {v₁ : Fin m₁ → NR t₀ hS} {v₂ : Fin m₂ → NR t₀ hS} {x y : NR t₀ hS}
    (hx : x ∈ cSpan hS v₁) (hy : y ∈ cSpan hS v₂) : x * y ∈ cSpan hS (prodVec hS v₁ v₂) := by
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hy
  rw [Finset.sum_mul]
  refine cSpan_sum hS _ _ fun i _ => ?_
  rw [Finset.mul_sum]
  refine cSpan_sum hS _ _ fun j _ => ?_
  have e : (cst a i) * v₁ i * ((cst b j) * v₂ j) = (cst (a i * b j)) * (v₁ i * v₂ j) := by
    rw [Polynomial.C_mul, polyN_mul]; ring
  rw [e]
  exact cSpan_smul hS _ (mul_mem_prodVec hS v₁ v₂ i j)

theorem Good.mul {f g : ℂ⟦X⟧} (hf : Good t₀ hS f) (hg : Good t₀ hS g) : Good t₀ hS (f * g) := by
  obtain ⟨ρ₁, hρ₁, H₁⟩ := hf.exists_le hS
  obtain ⟨ρ₂, hρ₂, H₂⟩ := hg.exists_le hS
  have hρ : ‖t₀‖ < min ρ₁ ρ₂ := lt_min hρ₁ hρ₂
  obtain ⟨hf', m₁, v₁, hx₁, hv₁⟩ := H₁ _ hρ (min_le_left _ _)
  obtain ⟨hg', m₂, v₂, hx₂, hv₂⟩ := H₂ _ hρ (min_le_right _ _)
  have hfg := mul_mem hf' hg'
  have hprod : sumN hS hρ ⟨f * g, hfg⟩ = sumN hS hρ ⟨f, hf'⟩ * sumN hS hρ ⟨g, hg'⟩ := by
    rw [← map_mul]; rfl
  refine ⟨_, hρ, hfg, m₁ * m₂, prodVec hS v₁ v₂, ?_, fun γ k => ?_⟩
  · rw [hprod]; exact cSpan_mul hS hx₁ hx₂
  · simp only [prodVec, map_mul]
    exact cSpan_mul hS (hv₁ γ _) (hv₂ γ _)

/-! ### Derivatives -/

theorem absConv_derivative {f : ℂ⟦X⟧} {ρ ρ' : ℝ} (hρ' : 0 ≤ ρ') (hρρ' : ρ' < ρ)
    (hf : AbsConv f ρ) : AbsConv (PowerSeries.derivative (R := ℂ) f) ρ' := by
  have hρ : 0 < ρ := lt_of_le_of_lt hρ' hρρ'
  obtain ⟨C, hC⟩ := gbnd_of_absConv hρ hf
  have hC0 := hC.nonneg
  set q := ρ' / ρ
  have hq0 : 0 ≤ q := div_nonneg hρ' hρ.le
  have hq1 : q < 1 := (div_lt_one hρ).2 hρρ'
  have hqn : ‖q‖ < 1 := by rw [Real.norm_of_nonneg hq0]; exact hq1
  have hs1 : Summable fun n : ℕ => (n : ℝ) ^ 1 * q ^ n :=
    summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 1 hqn
  have hs0 : Summable fun n : ℕ => q ^ n := summable_geometric_of_lt_one hq0 hq1
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
    (((hs1.add hs0).mul_left (C / ρ)))
  rw [PowerSeries.coeff_derivative, norm_mul]
  have h1 := hC (n + 1)
  have e : ‖((n : ℂ) + 1)‖ = (n : ℝ) + 1 := by
    rw [show ((n : ℂ) + 1) = ((n + 1 : ℕ) : ℂ) by push_cast; ring, Complex.norm_natCast]; push_cast; ring
  rw [e]
  calc ‖PowerSeries.coeff (n + 1) f‖ * ((n : ℝ) + 1) * ρ' ^ n
      ≤ C * ρ⁻¹ ^ (n + 1) * ((n : ℝ) + 1) * ρ' ^ n := by gcongr
    _ = C / ρ * ((n : ℝ) ^ 1 * q ^ n + q ^ n) := by
      simp only [q, div_pow, inv_pow, pow_succ]; field_simp
  
theorem Good.deriv {f : ℂ⟦X⟧} (h : Good t₀ hS f) :
    Good t₀ hS (PowerSeries.derivative (R := ℂ) f) := by
  obtain ⟨ρ, hρ, hf, m, v, hx, hv⟩ := h
  set ρ' := (‖t₀‖ + ρ) / 2
  have hρ' : ‖t₀‖ < ρ' := by simp only [ρ']; linarith
  have hρ'ρ : ρ' < ρ := by simp only [ρ']; linarith
  have hρ'0 : 0 ≤ ρ' := (norm_nonneg _).trans hρ'.le
  have hρ0 : 0 < ρ := lt_of_le_of_lt (norm_nonneg _) hρ
  set x := sumN hS hρ ⟨f, hf⟩
  obtain ⟨C, hC⟩ := gbnd_of_absConv hρ0 hf.1
  have hrep : rep ((derivN hS x : NR t₀ hS) : O S t₀) =ᶠ[𝓝 t₀]
      eval (PowerSeries.derivative (R := ℂ) f) := by
    have h1 : rep ((derivN hS x : NR t₀ hS) : O S t₀) =ᶠ[𝓝 t₀] _root_.deriv (eval f) :=
      (rep_derivO (x : O S t₀)).trans (sumN_spec hS hρ ⟨f, hf⟩).deriv
    refine h1.trans ?_
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hρ'] with y hy
    refine (hC.hasDerivAt (inv_nonneg.2 hρ0.le) (lt_of_le_of_lt (norm_nonneg _) hρ') ?_ hy).deriv
    rw [← div_eq_mul_inv, div_lt_one hρ0]; exact hρ'ρ
  have hmem : PowerSeries.derivative (R := ℂ) f ∈ CR t₀ hS ρ' hρ' :=
    ⟨absConv_derivative hρ'0 hρ'ρ hf.1, derivN hS x, hrep⟩
  have hsum : sumN hS hρ' ⟨_, hmem⟩ = derivN hS x :=
    NR_ext hS ((sumN_spec hS hρ' ⟨_, hmem⟩).trans hrep.symm)
  have hd : ∀ {y : NR t₀ hS}, y ∈ cSpan hS v → derivN hS y ∈ cSpan hS (derivN hS ∘ v) := by
    rintro y ⟨a, rfl⟩
    exact ⟨a, dN_sum hS 1 v a⟩
  refine ⟨ρ', hρ', hmem, m, derivN hS ∘ v, by rw [hsum]; exact hd hx, fun γ i => ?_⟩
  simp only [Function.comp_apply]
  rw [contEquivN_derivN]
  exact hd (hv γ i)

theorem Good.dt {f : ℂ⟦X⟧} (h : Good t₀ hS f) (e : ℕ) : Good t₀ hS (Concrete.dt e f) := by
  induction e with
  | zero => exact h
  | succ e ih =>
    have : Concrete.dt (e + 1) f = PowerSeries.derivative (R := ℂ) (Concrete.dt e f) := by
      simp only [Concrete.dt, Function.iterate_succ_apply']
    rw [this]; exact ih.deriv hS

/-! ### Enlarging the punctures -/

theorem rep_contMap_of (γ : Loop S t₀) (φ : O S t₀) {F : unitInterval → ℂ → ℂ}
    (hF : IsContinuation γ.1 F) (h0 : F 0 =ᶠ[𝓝 t₀] rep φ) :
    rep (Analytic.contMap γ φ) =ᶠ[𝓝 t₀] F 1 := by
  have hmk := contMap_eq γ (rep_cont φ) hF h0
  rw [← eq_mk φ] at hmk
  rw [hmk]
  exact rep_mk (cont_end γ (rep_cont φ) hF h0)

section Lift

variable {T S' : Set ℂ} (hT : T.Finite) (hS' : S'.Finite) (hsub : T ⊆ S')

/-- The Nilsson ring for `T` inside the Nilsson ring for `S' ⊇ T`. -/
def liftN (φ : NR t₀ hT) : NR t₀ hS' := Classical.choose (NR_mono hT hS' hsub φ)

theorem rep_liftN (φ : NR t₀ hT) :
    rep ((liftN hT hS' hsub φ : NR t₀ hS') : O S' t₀) =ᶠ[𝓝 t₀] rep (φ : O T t₀) :=
  Classical.choose_spec (NR_mono hT hS' hsub φ)

/-- `liftN` as a ring homomorphism. -/
def liftHom : NR t₀ hT →+* NR t₀ hS' where
  toFun := liftN hT hS' hsub
  map_one' := NR_ext hS' ((rep_liftN hT hS' hsub 1).trans
    ((Germ.coe_eq.1 (rep_coe (1 : O T t₀))).trans (Germ.coe_eq.1 (rep_coe (1 : O S' t₀))).symm))
  map_zero' := NR_ext hS' ((rep_liftN hT hS' hsub 0).trans
    ((Germ.coe_eq.1 (rep_coe (0 : O T t₀))).trans (Germ.coe_eq.1 (rep_coe (0 : O S' t₀))).symm))
  map_mul' φ ψ := NR_ext hS' ((rep_liftN hT hS' hsub _).trans ((rep_mul (φ : O T t₀) ψ).trans
    (((rep_liftN hT hS' hsub φ).symm.mul (rep_liftN hT hS' hsub ψ).symm).trans (rep_mul _ _).symm)))
  map_add' φ ψ := NR_ext hS' ((rep_liftN hT hS' hsub _).trans ((rep_add (φ : O T t₀) ψ).trans
    (((rep_liftN hT hS' hsub φ).symm.add (rep_liftN hT hS' hsub ψ).symm).trans (rep_add _ _).symm)))

theorem liftHom_apply (φ : NR t₀ hT) : liftHom hT hS' hsub φ = liftN hT hS' hsub φ := rfl

theorem liftHom_polyN (P : Polynomial ℂ) :
    liftHom (t₀ := t₀) hT hS' hsub (polyN hT P) = polyN hS' P :=
  NR_ext hS' ((rep_liftN hT hS' hsub _).trans ((rep_polyN' hT P).trans (rep_polyN' hS' P).symm))

/-- The restriction of a loop to fewer punctures. -/
def Loop.res (γ : Loop S' t₀) : Loop T t₀ := ⟨γ.1, fun t h => γ.2 t (hsub h)⟩

theorem liftHom_cont (γ : Loop S' t₀) (φ : NR t₀ hT) :
    contEquivN hS' γ (liftHom hT hS' hsub φ) =
      liftHom hT hS' hsub (contEquivN hT (Loop.res hsub γ) φ) := by
  obtain ⟨hF, h0⟩ := contFam_spec (Loop.res hsub γ) (φ : O T t₀)
  refine NR_ext hS' ?_
  have e1 : rep ((contEquivN hS' γ (liftHom hT hS' hsub φ) : NR t₀ hS') : O S' t₀) =ᶠ[𝓝 t₀]
      contFam (Loop.res hsub γ) (φ : O T t₀) 1 :=
    rep_contMap_of γ _ hF (h0.trans (rep_liftN hT hS' hsub φ).symm)
  have e2 : rep ((contEquivN hT (Loop.res hsub γ) φ : NR t₀ hT) : O T t₀) =ᶠ[𝓝 t₀]
      contFam (Loop.res hsub γ) (φ : O T t₀) 1 :=
    rep_contMap_of (Loop.res hsub γ) _ hF h0
  exact e1.trans (e2.symm.trans (rep_liftN hT hS' hsub _).symm)

theorem liftHom_cSpan {m : ℕ} {v : Fin m → NR t₀ hT} {x : NR t₀ hT} (hx : x ∈ cSpan hT v) :
    liftHom hT hS' hsub x ∈ cSpan hS' (liftHom hT hS' hsub ∘ v) := by
  obtain ⟨a, rfl⟩ := hx
  refine ⟨a, ?_⟩
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, liftHom_polyN]; rfl

theorem Good.mono {f : ℂ⟦X⟧} (h : Good t₀ hT f) (hsub : T ⊆ S') : Good t₀ hS' f := by
  obtain ⟨ρ, hρ, hf, m, v, hx, hv⟩ := h
  have hf' := CR_mono hT hS' hsub hρ hf
  have hsum : sumN hS' hρ ⟨f, hf'⟩ = liftHom hT hS' hsub (sumN hT hρ ⟨f, hf⟩) :=
    NR_ext hS' ((sumN_spec hS' hρ ⟨f, hf'⟩).trans (show eval f =ᶠ[𝓝 t₀] _ from
      ((rep_liftN hT hS' hsub _).trans (sumN_spec hT hρ ⟨f, hf⟩)).symm))
  refine ⟨ρ, hρ, hf', m, liftHom hT hS' hsub ∘ v, ?_, fun γ i => ?_⟩
  · rw [hsum]; exact liftHom_cSpan hT hS' hsub hx
  · simp only [Function.comp_apply]
    rw [liftHom_cont]
    exact liftHom_cSpan hT hS' hsub (hv _ i)

end Lift

/-! ### Finite sums and products -/

theorem Good.const (a : ℂ) : Good t₀ hS (PowerSeries.C a) := by
  have := Good.poly hS (t₀ := t₀) (Polynomial.C a); rwa [Polynomial.coe_C] at this

theorem Good.X : Good t₀ hS (PowerSeries.X : ℂ⟦X⟧) := by
  have := Good.poly hS (t₀ := t₀) Polynomial.X; rwa [Polynomial.coe_X] at this

theorem Good.sum {κ : Type*} (s : Finset κ) (f : κ → ℂ⟦X⟧) (hf : ∀ k ∈ s, Good t₀ hS (f k)) :
    Good t₀ hS (∑ k ∈ s, f k) := by
  induction s using Finset.induction_on with
  | empty => simpa using Good.const hS (t₀ := t₀) 0
  | insert k s hk ih =>
    rw [Finset.sum_insert hk]
    exact (hf k (Finset.mem_insert_self _ _)).add hS (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

theorem Good.prod {κ : Type*} (s : Finset κ) (f : κ → ℂ⟦X⟧) (hf : ∀ k ∈ s, Good t₀ hS (f k)) :
    Good t₀ hS (∏ k ∈ s, f k) := by
  induction s using Finset.induction_on with
  | empty => simpa using Good.const hS (t₀ := t₀) 1
  | insert k s hk ih =>
    rw [Finset.prod_insert hk]
    exact (hf k (Finset.mem_insert_self _ _)).mul hS (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

theorem Good.pow {f : ℂ⟦X⟧} (h : Good t₀ hS f) (k : ℕ) : Good t₀ hS (f ^ k) := by
  have := Good.prod hS (Finset.range k) (fun _ => f) fun _ _ => h
  simpa using this

/-! ### Lemma complexdata -/

/-- The data of Lemma complexdata for one series. -/
def AtomData (f : ℂ⟦X⟧) : Prop :=
  ∃ (Sg : Set ℂ) (hSg : Sg.Finite) (τ : ℝ), 0 < τ ∧ (∀ s : ℝ, 0 < s → s < τ → (s : ℂ) ∉ Sg) ∧
    ∀ t₀ : ℝ, 0 < t₀ → t₀ < τ → Good (t₀ : ℂ) hSg f

/-- **The geometric input of Lemma complexdata**: the data hold for the series `G_{f,h}` and `D_R`
with complex coefficients (Proposition continuation, Lemmas lattice and mg over `ℂ`). -/
def AtomHyp : Prop :=
  ∀ (Param : Type) (c : Param → ℂ),
    (∀ s : MSym Param, s.e = 0 → AtomData (s.series c)) ∧
      (∀ s : DSym Param, s.e = 0 → AtomData (s.series c))

theorem AtomData.poly (P : Polynomial ℂ) : AtomData (P : ℂ⟦X⟧) :=
  ⟨∅, finite_empty, 1, one_pos, fun _ _ _ h => h, fun _ _ _ => Good.poly _ P⟩

theorem AtomData.dt {f : ℂ⟦X⟧} (h : AtomData f) (e : ℕ) : AtomData (Concrete.dt e f) := by
  obtain ⟨Sg, hSg, τ, hτ, hray, H⟩ := h
  exact ⟨Sg, hSg, τ, hτ, hray, fun t₀ h0 h1 => (H t₀ h0 h1).dt hSg e⟩

theorem atomData_varVal (hA : AtomHyp) {Param : Type} (c : Param → ℂ) (v : Var Param) :
    AtomData (varVal c v) := by
  rcases v with p | _ | s | s
  · have := AtomData.poly (Polynomial.C (c p)); rwa [Polynomial.coe_C] at this
  · have := AtomData.poly (Polynomial.X : Polynomial ℂ); rwa [Polynomial.coe_X] at this
  · have := ((hA Param c).1 { s with e := 0 } rfl).dt s.e
    exact this
  · have := ((hA Param c).2 { s with e := 0 } rfl).dt s.e
    exact this

theorem good_fval {Param : Type} (c : Param → ℂ) (W : Fam Param) {t₀ : ℂ} (hS : S.Finite)
    (h : ∀ v ∈ W.vars, Good t₀ hS (varVal c v)) : Good t₀ hS (fval c W) := by
  rw [Concrete.fval, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  refine Good.sum hS _ _ fun d hd => (?_ : Good t₀ hS _).mul hS
    (Good.prod hS _ _ fun v hv => (h v ?_).pow hS _)
  · rw [IsScalarTower.algebraMap_apply ℚ ℂ ℂ⟦X⟧]; exact Good.const hS _
  · exact (MvPolynomial.mem_vars_iff_mem_support v).2 ⟨d, hd, hv⟩

/-- **Lemma complexdata from the atomic series.** -/
theorem complexData_of_atoms (hA : AtomHyp) : ComplexDataHyp := by
  intro Param c W
  choose Sg hSg τ hτ hray H using fun v : W.vars => atomData_varVal hA c (v : Var Param)
  set Sg₀ : Set ℂ := ⋃ v, Sg v
  have hSg₀ : Sg₀.Finite := finite_iUnion hSg
  obtain ⟨τ₀, hτ₀, hτle⟩ := exists_pos_le τ hτ
  have hray' : ∀ s : ℝ, 0 < s → s < τ₀ → (s : ℂ) ∉ Sg₀ := fun s h0 h1 hs => by
    obtain ⟨v, hv⟩ := mem_iUnion.1 hs
    exact hray v s h0 (h1.trans_le (hτle v)) hv
  refine ⟨Sg₀, hSg₀, τ₀, hτ₀, hray', fun t₀ h0 h1 => ?_⟩
  have hG : Good (t₀ : ℂ) hSg₀ (fval c W) := good_fval c W hSg₀ fun v hv =>
    (H ⟨v, hv⟩ t₀ h0 (h1.trans_le (hτle _))).mono (hSg _) hSg₀ (subset_iUnion Sg ⟨v, hv⟩)
  obtain ⟨ρ, hρ, hf, m, v, hx, hv⟩ := hG
  have ht₀ : ((t₀ : ℝ) : ℂ) ∉ Sg₀ := hray' t₀ h0 h1
  refine ⟨ρ, hρ, hf, m, v, hx, fun g x hxv => ?_⟩
  obtain ⟨δ, hδ⟩ := exists_loop hSg₀ ht₀ g
  exact ⟨_, stable_cSpan hSg₀ hv δ hxv, hδ x⟩

end SemialgMoments.ThmE.Analytic
