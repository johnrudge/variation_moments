module

public import SemialgMoments.ThmE.Analytic.Words
public import SemialgMoments.ThmE.Analytic.CertGen

/-!
# Certificates at the given point

For convergent series `f_i` whose sums are Nilsson germs, linear independence of the `emb f_i`
over `K = ℂ(t)` in `Ω` gives linear independence of the germs over the rational functions
(`li_germs`), hence, by Lemma invariants(3), loops with a nonzero determinant of continuations
(`exists_loops_det`).
-/

@[expose] public section
noncomputable section

open Filter Topology Set Metric Complex
open scoped Classical PowerSeries

namespace SemialgMoments.ThmE.Analytic

open SemialgMoments.Monodromy SemialgMoments.PSEval SemialgMoments.ThmE.Concrete

variable {Ω : Type} [Field Ω] [CharZero Ω] [Algebra ℂ Ω] (emb : ℂ⟦X⟧ →ₐ[ℂ] Ω)
  {S : Set ℂ} {t₀ : ℂ} (hS : S.Finite) {ρ : ℝ} (hρ : ‖t₀‖ < ρ)

local notation "ι" => algebraMap (NR t₀ hS) (FN (t₀ := t₀) hS)

theorem poly_mem_CR' (P : Polynomial ℂ) : (P : ℂ⟦X⟧) ∈ CR t₀ hS ρ hρ := by
  have hρ0 : 0 ≤ ρ := le_trans (norm_nonneg _) hρ.le
  refine ⟨AbsConv.polynomial hρ0 P, polyN hS P, ?_⟩
  filter_upwards [rep_mk (Cont.entire (S := S) (t₀ := t₀) P.differentiable),
    eventually_le_rho hρ] with t h1 h2
  change rep (polyO P) t = _
  rw [show polyO (S := S) (t₀ := t₀) P = mk _ from rfl, h1, eval_polynomial hρ0 P h2]

theorem sumN_poly' (P : Polynomial ℂ) :
    sumN hS hρ ⟨(P : ℂ⟦X⟧), poly_mem_CR' hS hρ P⟩ = polyN hS P :=
  sumFun_eq hS hρ _ (by
    have hρ0 : 0 ≤ ρ := le_trans (norm_nonneg _) hρ.le
    filter_upwards [rep_mk (Cont.entire (S := S) (t₀ := t₀) P.differentiable),
      eventually_le_rho hρ] with t h1 h2
    change rep (polyO P) t = _
    rw [show polyO (S := S) (t₀ := t₀) P = mk _ from rfl, h1, eval_polynomial hρ0 P h2])

/-- **Linear independence passes to the germs.** -/
theorem li_germs (hemb : Function.Injective emb) {κ : Type} [Fintype κ]
    (f : κ → CR t₀ hS ρ hρ) (hli : LinearIndependent (Kt emb) fun i => emb (f i : ℂ⟦X⟧)) :
    LinearIndependent (KN (t₀ := t₀) hS) fun i => ι (sumN hS hρ (f i)) := by
  have hinj : Function.Injective (emb.toRingHom.comp (CR t₀ hS ρ hρ).subtype) :=
    hemb.comp Subtype.val_injective
  set L : FractionRing (CR t₀ hS ρ hρ) →+* Ω := IsFractionRing.lift hinj
  set E : Subfield Ω := L.fieldRange
  set e : FractionRing (CR t₀ hS ρ hρ) ≃+* E := L.rangeRestrictFieldEquiv
  set ψ : FractionRing (CR t₀ hS ρ hρ) →+* FN (t₀ := t₀) hS :=
    IsFractionRing.lift (g := (algebraMap (NR t₀ hS) (FN (t₀ := t₀) hS)).comp (sumN hS hρ))
      ((IsFractionRing.injective (NR t₀ hS) (FN (t₀ := t₀) hS)).comp (sumN_injective hS hρ))
  set φ : E →+* FN (t₀ := t₀) hS := ψ.comp e.symm.toRingHom
  have hL : ∀ x : CR t₀ hS ρ hρ, L (algebraMap _ _ x) = emb x := fun x => IsFractionRing.lift_algebraMap hinj x
  have memE : ∀ x : CR t₀ hS ρ hρ, emb (x : ℂ⟦X⟧) ∈ E := fun x => ⟨_, hL x⟩
  have hφ : ∀ x : CR t₀ hS ρ hρ, φ ⟨emb x, memE x⟩ = ι (sumN hS hρ x) := by
    intro x
    have : e.symm ⟨emb x, memE x⟩ = algebraMap _ _ x := by
      apply e.injective
      rw [RingEquiv.apply_symm_apply]
      exact Subtype.ext (hL x).symm
    simp only [φ, RingHom.coe_comp, Function.comp_apply, RingEquiv.toRingHom_eq_coe,
      RingEquiv.coe_toRingHom, this, ψ, IsFractionRing.lift_algebraMap]
  have hpoly : ∀ P : Polynomial ℂ, emb (P : ℂ⟦X⟧) ∈ E := fun P => memE ⟨_, poly_mem_CR' hS hρ P⟩
  have haeval : ∀ P : Polynomial ℂ, Polynomial.aeval (emb PowerSeries.X) P = emb (P : ℂ⟦X⟧) := by
    intro P
    rw [Polynomial.aeval_algHom_apply, Polynomial.aeval_def]
    exact congrArg emb (Polynomial.eval₂_C_X_eq_coe (φ := P))
  -- every element of `KN` is the image of an element of `K`
  have hKN : ∀ k ∈ KN (t₀ := t₀) hS, ∃ (x : Ω) (hx : x ∈ E), x ∈ Kt emb ∧ φ ⟨x, hx⟩ = k := by
    intro k hk
    induction hk using Subfield.closure_induction with
    | mem k hk =>
      obtain ⟨P, rfl⟩ := hk
      refine ⟨emb (P : ℂ⟦X⟧), hpoly P, ?_, ?_⟩
      · rw [← haeval]
        exact IntermediateField.algebra_adjoin_le_adjoin ℂ _
          (Polynomial.aeval_mem_adjoin_singleton ℂ (emb PowerSeries.X))
      · rw [show (⟨emb (P : ℂ⟦X⟧), hpoly P⟩ : E) = ⟨emb (⟨_, poly_mem_CR' hS hρ P⟩ : CR t₀ hS ρ hρ), memE _⟩
          from rfl, hφ, sumN_poly']
    | one => exact ⟨1, one_mem _, one_mem _, by
        rw [show (⟨1, one_mem E⟩ : E) = 1 from rfl, map_one]⟩
    | add a b _ _ ha hb =>
      obtain ⟨x, hx, hxK, rfl⟩ := ha
      obtain ⟨y, hy, hyK, rfl⟩ := hb
      exact ⟨x + y, add_mem hx hy, add_mem hxK hyK, by
        rw [← map_add]; rfl⟩
    | neg a _ ha =>
      obtain ⟨x, hx, hxK, rfl⟩ := ha
      exact ⟨-x, neg_mem hx, neg_mem hxK, by rw [← map_neg]; rfl⟩
    | inv a _ ha =>
      obtain ⟨x, hx, hxK, rfl⟩ := ha
      exact ⟨x⁻¹, inv_mem hx, inv_mem hxK, by rw [← map_inv₀]; rfl⟩
    | mul a b _ _ ha hb =>
      obtain ⟨x, hx, hxK, rfl⟩ := ha
      obtain ⟨y, hy, hyK, rfl⟩ := hb
      exact ⟨x * y, mul_mem hx hy, mul_mem hxK hyK, by rw [← map_mul]; rfl⟩
  rw [Fintype.linearIndependent_iff] at hli ⊢
  intro g hg i
  choose x hx hxK hφx using fun j => hKN (g j) (g j).2
  have hsum : φ (∑ j, ⟨x j, hx j⟩ * ⟨emb (f j : ℂ⟦X⟧), memE (f j)⟩) = 0 := by
    rw [map_sum]
    simp only [map_mul, hφx, hφ]
    simpa [Subfield.smul_def] using hg
  have h0 : ∑ j, (⟨x j, hx j⟩ : E) * ⟨emb (f j : ℂ⟦X⟧), memE (f j)⟩ = 0 :=
    φ.injective (by rw [hsum, map_zero])
  have h0' := congrArg Subtype.val h0
  simp only [AddSubmonoidClass.coe_finsetSum, MulMemClass.coe_mul, ZeroMemClass.coe_zero] at h0'
  have := hli (fun j => ⟨x j, hxK j⟩) (by simpa [IntermediateField.smul_def] using h0') i
  have hxi : x i = 0 := congrArg Subtype.val this
  have h0i : (⟨x i, hx i⟩ : E) = 0 := Subtype.ext hxi
  apply Subtype.ext
  rw [← hφx i, h0i, map_zero]; rfl

end SemialgMoments.ThmE.Analytic

namespace SemialgMoments.ThmE.Analytic

open SemialgMoments.Monodromy SemialgMoments.ThmE.Concrete

variable {Ω : Type} [Field Ω] [CharZero Ω] [Algebra ℂ Ω] (emb : ℂ⟦X⟧ →ₐ[ℂ] Ω)
  {S : Set ℂ} {t₀ : ℂ} (hS : S.Finite) {ρ : ℝ} (hρ : ‖t₀‖ < ρ)

/-- **Certificates at the point**: loops with a nonzero determinant of continuations. -/
theorem exists_loops_det (hemb : Function.Injective emb) (ht₀ : t₀ ∉ S) {κ : Type} [Fintype κ]
    (f : κ → CR t₀ hS ρ hρ) (hli : LinearIndependent (Kt emb) fun i => emb (f i : ℂ⟦X⟧)) :
    ∃ δ : κ → Loop S t₀,
      (Matrix.of fun j i => Analytic.contMap (δ j) ((sumN hS hρ (f i) : NR t₀ hS) : O S t₀)).det
        ≠ 0 := by
  classical
  have hli' := li_germs emb hS hρ hemb f hli
  have hK : ∀ x : FN (t₀ := t₀) hS, (∀ γ : Γ S t₀, γ • x = x) ↔ x ∈ KN hS :=
    fun x => ⟨fixedN hS ht₀ x, fun hx γ => fixKN hS γ x hx⟩
  obtain ⟨g, hg⟩ := exists_cert_det (Γ := Γ S t₀) (KN hS) hK _ hli'
  choose δ hδ using fun j => exists_loop hS ht₀ (g j)
  refine ⟨δ, fun h0 => hg ?_⟩
  have e1 : (Matrix.of fun j i => g j • algebraMap (NR t₀ hS) (FN (t₀ := t₀) hS)
      (sumN hS hρ (f i))) = (algebraMap (NR t₀ hS) (FN (t₀ := t₀) hS)).mapMatrix
        (Matrix.of fun j i => contEquivN hS (δ j) (sumN hS hρ (f i))) := by
    ext j i; simp [hδ]
  rw [e1, ← RingHom.map_det]
  have e2 : (Matrix.of fun j i => contEquivN hS (δ j) (sumN hS hρ (f i))).det = 0 := by
    apply Subtype.ext
    have := RingHom.map_det (NR t₀ hS).subtype
      (Matrix.of fun j i => contEquivN hS (δ j) (sumN hS hρ (f i)))
    refine this.trans ?_
    convert h0 using 2
    ext j i; rfl
  rw [e2, map_zero]

end SemialgMoments.ThmE.Analytic
