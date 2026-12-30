module

public import SemialgMoments.Families.ZRefl
public import SemialgMoments.Families.CoreFlat
public import Mathlib.RingTheory.DedekindDomain.IntegralClosure
public import Mathlib.RingTheory.Trace.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Pi

/-!
# The splitting idempotent in `B ⊗[R] T`

Setting: `R` noetherian normal with fraction field `K`, `L/K` finite separable, `B` the integral
closure of `R` in `L`, `ψ : B → T` an `R`-algebra map to a flat `R`-domain.

**`CoreIdem.exists_idem`**: if `ψ` maps the trace dual `B^*` into `T` (in the form `hKEY`), there is
`e ∈ B ⊗[R] T` with `Ψ e = 1` and `(b ⊗ 1) e = (1 ⊗ ψ b) e`.
-/

@[expose] public section
noncomputable section

open TensorProduct Algebra Module

namespace CoreIdem

variable {R K B L : Type*} [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
  [CommRing B] [IsDomain B] [Algebra R B] [Field L] [Algebra B L] [IsFractionRing B L]
  [Algebra K L] [Algebra R L] [IsScalarTower R K L] [IsScalarTower R B L]
  [FiniteDimensional K L] [Algebra.IsSeparable K L] [IsIntegralClosure B R L]

variable (K) in
/-- Elements of `L` integral over `R` come from `B`. -/
theorem mem_of_isIntegral {x : L} (hx : IsIntegral R x) : ∃ b : B, algebraMap B L b = x :=
  IsIntegralClosure.isIntegral_iff.1 hx

variable (K L) in
/-- Traces of elements of `B` lie in `R`. -/
theorem trace_mem [IsIntegrallyClosed R] (b : B) :
    ∃ r : R, algebraMap R K r = trace K L (algebraMap B L b) := by
  have := IsIntegralClosure.isIntegral R L b
  exact IsIntegrallyClosed.isIntegral_iff.1 (isIntegral_trace this.algebraMap)

/-- Expansion in the trace-dual basis. -/
theorem expand {ι : Type*} [Fintype ι] [DecidableEq ι] (β : Basis ι K L) (x : L) :
    x = ∑ i, trace K L (x * β i) • β.traceDual i := by
  conv_lhs => rw [← β.traceDual.sum_repr x]
  simp [traceForm_apply]

theorem expand' {ι : Type*} [Fintype ι] [DecidableEq ι] (β : Basis ι K L) (x : L) :
    x = ∑ i, trace K L (x * β.traceDual i) • β i := by
  have := expand β.traceDual x
  rwa [Basis.traceDual_traceDual] at this

/-- The Casimir element is `1`. -/
theorem casimir {ι : Type*} [Fintype ι] [DecidableEq ι] (β : Basis ι K L) :
    ∑ i, β.traceDual i * β i = 1 := by
  have hnd := traceForm_nondegenerate K L
  rw [← sub_eq_zero]
  refine hnd.1 _ (fun ℓ => ?_)
  rw [traceForm_apply, sub_mul, map_sub, sub_eq_zero, one_mul, Finset.sum_mul, map_sum]
  rw [trace_eq_matrix_trace β, Matrix.trace]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Matrix.diag, leftMulMatrix_eq_repr_mul]
  conv_rhs => rw [← Basis.traceDual_traceDual β]
  rw [Basis.traceDual_repr_apply, traceForm_apply, Basis.traceDual_traceDual]
  congr 1; ring

/-- The trace dual of `B` as an `R`-submodule of `L`. -/
def Bstar (R K B L : Type*) [CommRing R] [Field K] [Algebra R K] [CommRing B] [Field L]
    [Algebra B L] [Algebra K L] [Algebra R L] [IsScalarTower R K L] : Submodule R L where
  carrier := {μ | ∀ b : B, ∃ r : R, algebraMap R K r = trace K L (μ * algebraMap B L b)}
  add_mem' := fun {x y} hx hy b => by
    obtain ⟨r, hr⟩ := hx b; obtain ⟨r', hr'⟩ := hy b
    exact ⟨r + r', by rw [map_add, hr, hr', add_mul, map_add]⟩
  zero_mem' := fun b => ⟨0, by simp⟩
  smul_mem' := fun a x hx b => by
    obtain ⟨r, hr⟩ := hx b
    refine ⟨a * r, ?_⟩
    rw [map_mul, hr, smul_mul_assoc, ← IsScalarTower.algebraMap_smul K a, map_smul, smul_eq_mul]

/-- Reflexivity in trace form. -/
theorem refl_trace [IsIntegrallyClosed R] [IsNoetherianRing R] [IsNoetherianRing B]
    [IsIntegrallyClosed B] [Algebra.IsIntegral R B] [FaithfulSMul R B] [Module.Finite R B]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (β : Basis ι K L) (β' : ι → B)
    (hβ' : ∀ i, algebraMap B L (β' i) = β i) (S : Set L) (hS : Submodule.span R S = Bstar R K B L)
    (ℓ : L) (hℓ : ∀ μ ∈ S, ∃ r : R, algebraMap R K r = trace K L (μ * ℓ)) :
    ∃ b : B, algebraMap B L b = ℓ := by
  apply ZRefl.refl (P := R) (K := K) ℓ
  intro φ hφ
  set lam : L := ∑ i, φ (β.traceDual i) • β i
  have hlam : ∀ x, trace K L (lam * x) = φ x := by
    intro x
    have : (traceForm K L lam) = φ := by
      refine β.traceDual.ext (fun k => ?_)
      rw [traceForm_apply]
      simp only [lam, Finset.sum_mul, map_sum, smul_mul_assoc, map_smul, smul_eq_mul,
        Basis.trace_mul_traceDual, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true]
    rw [← this, traceForm_apply]
  have hmem : lam ∈ Bstar R K B L := fun b => by
    obtain ⟨p, hp⟩ := hφ b
    exact ⟨p, by rw [hp, hlam]⟩
  rw [← hS] at hmem
  rw [← hlam]
  have key : ∀ x ∈ Submodule.span R S, ∃ r : R, algebraMap R K r = trace K L (x * ℓ) := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx => exact hℓ x hx
    | zero => exact ⟨0, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨r, hr⟩ := hx; obtain ⟨r', hr'⟩ := hy
      exact ⟨r + r', by rw [map_add, hr, hr', add_mul, map_add]⟩
    | smul a x _ hx =>
      obtain ⟨r, hr⟩ := hx
      refine ⟨a * r, ?_⟩
      rw [map_mul, hr, smul_mul_assoc, ← IsScalarTower.algebraMap_smul K a, map_smul, smul_eq_mul]
  exact key lam hmem

/-- **The splitting idempotent.** -/
theorem exists_idem [IsIntegrallyClosed R] [IsNoetherianRing R] [IsNoetherianRing B]
    [IsIntegrallyClosed B] [FaithfulSMul R B] [Module.Finite R B]
    {T : Type*} [CommRing T] [IsDomain T] [Algebra R T] [Module.Flat R T] [FaithfulSMul R T]
    (ψ : B →ₐ[R] T)
    (hKEY : ∀ μ ∈ Bstar R K B L, ∀ r : R, r ≠ 0 → ∀ b : B, algebraMap B L b = algebraMap R L r * μ →
      ∃ t : T, ψ b = algebraMap R T r * t) :
    ∃ e : B ⊗[R] T, CoreFlat.Ψ ψ e = 1 ∧
      ∀ b : B, (b ⊗ₜ[R] (1 : T)) * e = ((1 : B) ⊗ₜ[R] ψ b) * e := by
  classical
  haveI : Algebra.IsIntegral R B := IsIntegralClosure.isIntegral_algebra R L
  have hRL : Function.Injective (algebraMap R L) := by
    rw [IsScalarTower.algebraMap_eq R K L]
    exact (algebraMap K L).injective.comp (IsFractionRing.injective R K)
  have hBL : Function.Injective (algebraMap B L) := IsFractionRing.injective B L
  -- a basis of `L/K` inside `B`
  obtain ⟨s0, β, hβ⟩ := FiniteDimensional.exists_is_basis_integral R K L
  choose β' hβ' using fun i => mem_of_isIntegral (R := R) (B := B) (hβ i)
  -- `s` with `s β^∨ ⊆ B`
  obtain ⟨s, hs0, hsint⟩ := exists_integral_multiples R K (Finset.univ.image β.traceDual)
  choose γ hγ using fun i => mem_of_isIntegral (R := R) (B := B)
    (hsint _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  have hsL : algebraMap R L s ≠ 0 := (map_ne_zero_iff _ hRL).2 hs0
  have hsK : algebraMap R K s ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective R K)).2 hs0
  have hγ' : ∀ i, algebraMap B L (γ i) = algebraMap R L s * β.traceDual i := fun i => by
    rw [hγ, Algebra.smul_def]
  choose tr htr using trace_mem (R := R) (B := B) K L
  -- generators of `B^*`
  have hle : Bstar R K B L ≤ Submodule.span R (Set.range β.traceDual) := by
    intro μ hμ
    rw [expand β μ]
    refine Submodule.sum_mem _ (fun i _ => ?_)
    obtain ⟨r, hr⟩ := hμ (β' i)
    rw [hβ' i] at hr
    rw [← hr, IsScalarTower.algebraMap_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hfg : (Bstar R K B L).FG :=
    Submodule.FG.of_le (Submodule.fg_span (Set.finite_range _)) hle
  obtain ⟨S, hS⟩ := hfg
  have hSB : ∀ μ ∈ (S : Set L), μ ∈ Bstar R K B L := fun μ hμ => hS ▸ Submodule.subset_span hμ
  -- the map `Φ : B → ∏_μ K/R`
  let R' : Submodule R K := LinearMap.range (Algebra.linearMap R K)
  let c : K := (algebraMap R K s)⁻¹
  let Φ : B →ₗ[R] (S → K ⧸ R') := LinearMap.pi (fun μ => R'.mkQ ∘ₗ
    ((c • traceForm K L (μ : L)).restrictScalars R ∘ₗ (Algebra.linearMap B L).restrictScalars R))
  have hΦ : ∀ b μ, Φ b μ = R'.mkQ (c * trace K L (μ * algebraMap B L b)) := fun b μ => by
    simp [Φ, traceForm_apply]
  have hexact : Function.Exact (s • LinearMap.id : B →ₗ[R] B) Φ := by
    intro b
    constructor
    · intro hb
      have h1 : ∀ μ ∈ (S : Set L), ∃ r : R, algebraMap R K r =
          trace K L (μ * (c • algebraMap B L b)) := by
        intro μ hμ
        have := congrFun hb ⟨μ, hμ⟩
        rw [hΦ, Pi.zero_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at this
        obtain ⟨r, hr⟩ := this
        refine ⟨r, ?_⟩
        rw [mul_smul_comm, map_smul, smul_eq_mul]; exact hr
      obtain ⟨b', hb'⟩ := refl_trace β β' hβ' _ hS _ h1
      refine ⟨b', hBL ?_⟩
      rw [LinearMap.smul_apply, LinearMap.id_apply, Algebra.smul_def, map_mul, hb',
        ← IsScalarTower.algebraMap_apply, Algebra.smul_def, ← mul_assoc,
        IsScalarTower.algebraMap_apply R K L, ← map_mul]
      simp [c, hsK]
    · rintro ⟨b', rfl⟩
      funext μ
      rw [hΦ, Pi.zero_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      obtain ⟨r, hr⟩ := hSB μ μ.2 b'
      refine ⟨r, ?_⟩
      have e1 : algebraMap B L ((s • LinearMap.id : B →ₗ[R] B) b') =
          algebraMap K L (algebraMap R K s) * algebraMap B L b' := by
        rw [LinearMap.smul_apply, LinearMap.id_apply, Algebra.smul_def, map_mul,
          ← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply R K L]
      change algebraMap R K r = (algebraMap R K s)⁻¹ * trace K L (_ * algebraMap B L _)
      rw [e1, mul_left_comm, ← Algebra.smul_def, map_smul, smul_eq_mul, ← mul_assoc,
        inv_mul_cancel₀ hsK, one_mul, hr]
  have hexT := Module.Flat.rTensor_exact T hexact
  -- the element `e'`
  let e' : B ⊗[R] T := ∑ i, γ i ⊗ₜ[R] ψ (β' i)
  have hcomp : ∀ μ : S, ∑ i, Φ (γ i) μ ⊗ₜ[R] ψ (β' i) = 0 := by
    intro μ
    choose r hr using fun i => hSB μ μ.2 (γ i)
    have hc : ∀ i, Φ (γ i) μ = r i • R'.mkQ c := fun i => by
      rw [hΦ, ← hr, ← map_smul, Algebra.smul_def, mul_comm]
    simp_rw [hc, TensorProduct.smul_tmul, ← TensorProduct.tmul_sum]
    have hb : algebraMap B L (∑ i, r i • β' i) = algebraMap R L s * (μ : L) := by
      rw [map_sum]
      conv_rhs => rw [expand' β (μ : L), Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      have : algebraMap R K (r i) = algebraMap R K s * trace K L ((μ : L) * β.traceDual i) := by
        rw [hr, hγ', mul_left_comm, IsScalarTower.algebraMap_apply R K L, ← Algebra.smul_def,
          map_smul, smul_eq_mul]
      rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply, hβ', Algebra.smul_def,
        IsScalarTower.algebraMap_apply R K L (r i), this, map_mul,
        ← IsScalarTower.algebraMap_apply R K L s, mul_assoc]
    obtain ⟨t, ht⟩ := hKEY μ (hSB μ μ.2) s hs0 _ hb
    have hψ : ∑ i, r i • ψ (β' i) = ψ (∑ i, r i • β' i) := by simp [map_sum, map_smul]
    rw [hψ, ht, ← Algebra.smul_def, ← TensorProduct.smul_tmul, ← map_smul]
    have : s • c ∈ R' := ⟨1, by simp [c, Algebra.smul_def, hsK]⟩
    rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero R').2 this, TensorProduct.zero_tmul]
  have hΦe' : Φ.rTensor T e' = 0 := by
    apply (TensorProduct.piLeft (R := R) (N := T) (M := fun _ : S => K ⧸ R')).injective
    funext μ
    rw [map_zero, Pi.zero_apply, ← hcomp μ]
    simp [e', map_sum]
  obtain ⟨e, he⟩ := (hexT e').1 hΦe'
  have hse : s • e = e' := by
    rw [← he, LinearMap.rTensor_smul, LinearMap.rTensor_id]; rfl
  have hsT : algebraMap R T s ≠ 0 :=
    (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective R T)).2 hs0
  -- expansions inside `B`
  have hRLtr : ∀ x : B, algebraMap R L (tr x) = algebraMap K L (trace K L (algebraMap B L x)) :=
    fun x => by rw [IsScalarTower.algebraMap_apply R K L, htr]
  have E1 : ∀ x : B, s • x = ∑ k, tr (x * β' k) • γ k := by
    intro x
    apply hBL
    rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply, map_sum]
    conv_lhs => rw [expand β (algebraMap B L x), Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [Algebra.smul_def (trace K L _), Algebra.smul_def (tr _), RingHom.map_mul,
      ← IsScalarTower.algebraMap_apply R B L, hRLtr, RingHom.map_mul, hβ', hγ']
    ring
  have htrs : ∀ y : L, trace K L (algebraMap R L s * y) = algebraMap R K s * trace K L y := by
    intro y
    rw [IsScalarTower.algebraMap_apply R K L, ← Algebra.smul_def, LinearMap.map_smul, smul_eq_mul]
  have E2 : ∀ x : B, s • x = ∑ k, tr (x * γ k) • β' k := by
    intro x
    apply hBL
    rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply, map_sum]
    conv_lhs => rw [expand' β (algebraMap B L x), Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [Algebra.smul_def (trace K L _), Algebra.smul_def (tr _), RingHom.map_mul,
      ← IsScalarTower.algebraMap_apply R B L, hRLtr, RingHom.map_mul, hβ', hγ',
      mul_left_comm (algebraMap B L x), htrs, RingHom.map_mul,
      ← IsScalarTower.algebraMap_apply R K L s]
    ring
  -- `P1`
  have hcas : ∑ i, γ i * β' i = algebraMap R B s := by
    apply hBL
    simp_rw [map_sum, map_mul, hγ', hβ', mul_assoc, ← Finset.mul_sum, casimir β, mul_one,
      ← IsScalarTower.algebraMap_apply]
  have hP1 : CoreFlat.Ψ ψ e = 1 := by
    have h1 : CoreFlat.Ψ ψ e' = algebraMap R T s := by
      rw [show e' = ∑ i, γ i ⊗ₜ[R] ψ (β' i) from rfl, map_sum]
      simp_rw [CoreFlat.Ψ_tmul, ← map_mul]
      rw [← map_sum, hcas, AlgHom.commutes]
    have h2 : CoreFlat.Ψ ψ (s • e) = algebraMap R T s * CoreFlat.Ψ ψ e := by
      rw [map_smul, Algebra.smul_def]
    rw [hse, h1] at h2
    exact (mul_left_cancel₀ hsT (h2.symm.trans (mul_one _).symm))
  -- regularity of `s` on `B ⊗ T`
  have hinj := Module.Flat.rTensor_preserves_injective_linearMap (M := T)
    ((Algebra.linearMap B L).restrictScalars R) hBL
  have hreg : ∀ y : B ⊗[R] T, s • y = 0 → y = 0 := by
    intro y hy
    apply hinj
    rw [map_zero]
    have h1 : s • (((Algebra.linearMap B L).restrictScalars R).rTensor T y) = 0 := by
      rw [← map_smul, hy, map_zero]
    rw [← algebraMap_smul L s] at h1
    have := congrArg (fun z => (algebraMap R L s)⁻¹ • z) h1
    simp only [smul_smul, inv_mul_cancel₀ hsL, one_smul, smul_zero] at this
    exact this
  refine ⟨e, hP1, fun b => ?_⟩
  rw [← sub_eq_zero]
  apply hreg; apply hreg
  rw [smul_sub, ← mul_smul_comm, ← mul_smul_comm, hse, smul_sub]
  rw [show e' = ∑ i, γ i ⊗ₜ[R] ψ (β' i) from rfl]
  have hA : s • ((b ⊗ₜ[R] (1 : T)) * ∑ i, γ i ⊗ₜ[R] ψ (β' i)) =
      ∑ i, ∑ k, tr (b * γ i * β' k) • (γ k ⊗ₜ[R] ψ (β' i)) := by
    rw [Finset.mul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, TensorProduct.smul_tmul', E1,
      TensorProduct.sum_tmul]
    simp_rw [TensorProduct.smul_tmul']
  have hB : s • (((1 : B) ⊗ₜ[R] ψ b) * ∑ i, γ i ⊗ₜ[R] ψ (β' i)) =
      ∑ i, ∑ k, tr (b * β' i * γ k) • (γ i ⊗ₜ[R] ψ (β' k)) := by
    rw [Finset.mul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, ← map_mul, ← TensorProduct.tmul_smul,
      ← map_smul, E2, map_sum, TensorProduct.tmul_sum]
    simp_rw [map_smul, TensorProduct.tmul_smul]
  rw [hA, hB, sub_eq_zero, Finset.sum_comm (f := fun i k => tr (b * β' i * γ k) • (γ i ⊗ₜ[R] ψ (β' k)))]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun k _ => ?_))
  rw [show b * γ i * β' k = b * β' k * γ i by ring]

end CoreIdem
