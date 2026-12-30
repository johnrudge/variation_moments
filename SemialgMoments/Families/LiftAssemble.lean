module

public import SemialgMoments.Families.LiftBuild
public import SemialgMoments.Families.LiftLit
public import SemialgMoments.Families.LiftAlg
public import Mathlib.RingTheory.Localization.Away.AdjoinRoot

/-!
# Lemma lift from the local Artin–Mazur hypothesis

**`statement_of_hyp5a`**: `Hyp5a ℚ̄ → LiftLit.Statement`. Everything in the manuscript's proof of
Lemma lift is formalised except step 5a (étaleness at evaluation points), which is the hypothesis.
Step 5a is proved in Families/LiftFinal (`hyp5aP_all`). The unconditional Lemma lift is
`LiftLit.statement` (Families/LiftDone).
-/

@[expose] public section
noncomputable section

open Set MvPolynomial OAI.NumberTheory.Transcendence.Geo SemialgMoments.Families.LiftFun

namespace SemialgMoments.ArithVar.VarN.LiftLit

theorem qb_I : Complex.I ∈ range (algebraMap Qb ℂ) := by
  have hI : Complex.I ∈ Problem26.KZ.Qbar := by
    rw [mem_algebraicClosure_iff]
    exact (Complex.isIntegral_I ℚ).isAlgebraic
  exact ⟨⟨Complex.I, hI⟩, rfl⟩

theorem qb_conj (q : Qb) : (starRingEnd ℂ) (algebraMap Qb ℂ q) ∈ range (algebraMap Qb ℂ) := by
  have hq : IsAlgebraic ℚ (q : ℂ) := by
    have := q.2; rw [mem_algebraicClosure_iff] at this; exact this
  have hc : (starRingEnd ℂ) (q : ℂ) ∈ Problem26.KZ.Qbar := by
    rw [mem_algebraicClosure_iff]
    exact hq.algHom (Complex.conjAe.toAlgHom.restrictScalars ℚ)
  exact ⟨⟨_, hc⟩, rfl⟩

open Classical in
theorem SA_part {p : ℕ} {u : (Fin p → ℝ) → ℂ} (c : ℂ → ℝ) (hcc : c = Complex.re ∨ c = Complex.im)
    (h : SA ∅ (fun x => if x ∈ cube p then u x else 0)) :
    SA (∅ : Set ℝ) (fun x => if x ∈ Icc (0 : Fin p → ℝ) 1 then c (u x) else 0) := by
  refine ⟨fun c' hc' => ?_⟩
  have hc'' : c' = id := hc'
  subst hc''
  have := h.coord (c := c) hcc
  have e : (fun q : (Fin p → ℝ) × ℝ =>
      id (if q.1 ∈ Icc (0 : Fin p → ℝ) 1 then c (u q.1) else 0) = q.2) =
      (fun q : (Fin p → ℝ) × ℝ => c (if q.1 ∈ cube p then u q.1 else 0) = q.2) := by
    funext q
    by_cases hq : q.1 ∈ Icc (0 : Fin p → ℝ) 1
    · have : q.1 ∈ cube p := hq
      simp [hq, this]
    · have : q.1 ∉ cube p := hq
      simp only [ite_eq_right hq, ite_eq_right this, id]
      rcases hcc with rfl | rfl <;> simp
  rw [e]; exact this

theorem polyGraph_of_SA {p : ℕ} {Ω : Set (Fin p → ℝ)} (hc : IsPreconnected Ω)
    (hcub : Icc (0 : Fin p → ℝ) 1 ⊆ Ω) {φ : (Fin p → ℝ) → ℝ} (hφ : AnalyticOnNhd ℝ φ Ω)
    (hSA : SA (∅ : Set ℝ) fun x => if x ∈ Icc (0 : Fin p → ℝ) 1 then φ x else 0) :
    PolyGraph Ω φ := by
  obtain ⟨P, hPZ, ⟨d, hd, -⟩, hP⟩ := SemialgMoments.Families.OMin.exists_poly_graph hSA
  exact ⟨P, hPZ, fun h => hd (by simp [h]),
    SemialgMoments.Families.OMin.poly_graph_extend hc hcub hφ P hP⟩

open Classical in
/-- **Lemma lift in dimension `p`, modulo the local Artin–Mazur hypothesis in dimension `p`.** -/
theorem liftData_of_hyp5aP {p : ℕ} (H : Hyp5aP Qb p) (u b : (Fin p → ℝ) → ℂ)
    (hub : ∃ Ω : Set (Fin p → ℝ), IsOpen Ω ∧ cube p ⊆ Ω ∧ AnalyticOnNhd ℝ u Ω ∧
      AnalyticOnNhd ℝ b Ω)
    (hSAu : SA ∅ (fun x => if x ∈ cube p then u x else 0))
    (hSAb : SA ∅ (fun x => if x ∈ cube p then b x else 0)) : Nonempty (LiftData p u b) := by
  obtain ⟨Ω, hΩo, hcub, hu, hb⟩ := hub
  have h0c : (0 : Fin p → ℝ) ∈ cube p := Set.left_mem_Icc.2 zero_le_one
  set Ω' := connectedComponentIn Ω 0
  have hΩ'o : IsOpen Ω' := hΩo.connectedComponentIn
  have hΩ'c : IsPreconnected Ω' := isPreconnected_connectedComponentIn
  have hcub' : cube p ⊆ Ω' :=
    (convex_Icc (0 : Fin p → ℝ) 1).isPreconnected.subset_connectedComponentIn h0c hcub
  have hΩ'Ω : Ω' ⊆ Ω := connectedComponentIn_subset _ _
  have hgood : GoodDom Ω' := ⟨hΩ'o, hΩ'c, ⟨0, hcub' h0c⟩⟩
  have hu' := hu.mono hΩ'Ω
  have hb' := hb.mono hΩ'Ω
  set φ : Fin 4 → (Fin p → ℝ) → ℝ :=
    ![fun x => (u x).re, fun x => (u x).im, fun x => (b x).re, fun x => (b x).im]
  have hre : ∀ {w : (Fin p → ℝ) → ℂ}, AnalyticOnNhd ℝ w Ω' →
      AnalyticOnNhd ℝ (fun x => (w x).re) Ω' := fun hw x hx =>
    (Complex.reCLM.analyticAt _).comp (hw x hx)
  have him : ∀ {w : (Fin p → ℝ) → ℂ}, AnalyticOnNhd ℝ w Ω' →
      AnalyticOnNhd ℝ (fun x => (w x).im) Ω' := fun hw x hx =>
    (Complex.imCLM.analyticAt _).comp (hw x hx)
  have hφ : ∀ j, AnalyticOnNhd ℝ (φ j) Ω' := by
    intro j; fin_cases j
    exacts [hre hu', him hu', hre hb', him hb']
  have hpg : ∀ j, PolyGraph Ω' (φ j) := by
    intro j; fin_cases j
    · exact polyGraph_of_SA hΩ'c hcub' (hφ 0) (SA_part Complex.re (Or.inl rfl) hSAu)
    · exact polyGraph_of_SA hΩ'c hcub' (hφ 1) (SA_part Complex.im (Or.inr rfl) hSAu)
    · exact polyGraph_of_SA hΩ'c hcub' (hφ 2) (SA_part Complex.re (Or.inl rfl) hSAb)
    · exact polyGraph_of_SA hΩ'c hcub' (hφ 3) (SA_part Complex.im (Or.inr rfl) hSAb)
  obtain ⟨A, hc, han, hft, hic, halg, hconj, hmem⟩ := exists_A1 hgood qb_I qb_conj φ hφ hpg
  have het : ∀ x : Ω', EtaleAtEval A hc x := H Ω' hgood A hc han hft hic halg
  letI : Algebra (MvPolynomial (Fin p) Qb) A := (coordA A hc).toRingHom.toAlgebra
  haveI : IsScalarTower Qb (MvPolynomial (Fin p) Qb) A :=
    IsScalarTower.of_algebraMap_eq (fun r => ((coordA A hc).commutes r).symm)
  haveI := hft
  haveI : Algebra.FiniteType (MvPolynomial (Fin p) Qb) A :=
    Algebra.FiniteType.of_restrictScalars_finiteType Qb _ A
  haveI : Algebra.FinitePresentation (MvPolynomial (Fin p) Qb) A :=
    Algebra.FinitePresentation.of_finiteType.1 inferInstance
  haveI : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing Qb A
  haveI := sub_isDomain hgood A han
  let χ : cube p → (A →+* ℂ) := fun x => (evalA A ⟨x, hcub' x.2⟩).toRingHom
  obtain ⟨f, hf, hEt⟩ := SemialgMoments.Families.LiftEtale.exists_etale_away_conj (R := MvPolynomial (Fin p) Qb) χ
    (fun a => ⟨conjF (a : Ω' → ℂ), hconj _ a.2⟩) (fun i a => rfl) (fun i => het _)
  have hf0 : f ≠ 0 := fun h => hf ⟨0, h0c⟩ (by rw [h, map_zero])
  -- the ring
  let L := Localization.Away f
  haveI : IsDomain L := IsLocalization.isDomain_localization
    (powers_le_nonZeroDivisors_of_noZeroDivisors hf0)
  haveI : Algebra.FinitePresentation A L :=
    Algebra.FinitePresentation.of_isLocalizationAway (R := A) (S := A) (S' := L) f
  have hLft : Algebra.FiniteType Qb L := Algebra.FiniteType.trans (S := A) hft inferInstance
  -- points
  have hunit : ∀ (x : Ω'), evalA A x f ≠ 0 → ∀ y : Submonoid.powers f,
      IsUnit (evalA A x (y : A)) := by
    rintro x hx ⟨_, n, rfl⟩
    rw [map_pow]; exact (isUnit_iff_ne_zero.2 hx).pow n
  let liftAt : (x : Ω') → evalA A x f ≠ 0 → (L →ₐ[Qb] ℂ) := fun x hx =>
    IsLocalization.liftAlgHom (M := Submonoid.powers f) (S := L) (hunit x hx)
  have h00 : evalA A ⟨0, hcub' h0c⟩ f ≠ 0 := hf ⟨0, h0c⟩
  let σ : (Fin p → ℝ) → (L →ₐ[Qb] ℂ) := fun x =>
    if h : ∃ hx : x ∈ Ω', evalA A ⟨x, hx⟩ f ≠ 0 then liftAt ⟨x, h.1⟩ h.2
    else liftAt ⟨0, hcub' h0c⟩ h00
  have hσ : ∀ (x : Fin p → ℝ) (hx : x ∈ Ω') (hfx : evalA A ⟨x, hx⟩ f ≠ 0),
      σ x = liftAt ⟨x, hx⟩ hfx := fun x hx hfx => by
    simp only [σ, dite_eq_left (⟨hx, hfx⟩ : ∃ hx : x ∈ Ω', evalA A ⟨x, hx⟩ f ≠ 0)]
  have hσa : ∀ (x : Fin p → ℝ) (hx : x ∈ Ω') (hfx : evalA A ⟨x, hx⟩ f ≠ 0) (a : A),
      σ x (algebraMap A L a) = (a : Ω' → ℂ) ⟨x, hx⟩ := fun x hx hfx a => by
    rw [hσ x hx hfx]
    show IsLocalization.lift (hunit _ hfx) (algebraMap A L a) = _
    rw [IsLocalization.lift_eq]; rfl
  -- U and B
  obtain ⟨qI, hqI⟩ := qb_I
  let UA : A := ⟨resR Ω' (φ 0), hmem 0⟩ + algebraMap Qb A qI * ⟨resR Ω' (φ 1), hmem 1⟩
  let BA : A := ⟨resR Ω' (φ 2), hmem 2⟩ + algebraMap Qb A qI * ⟨resR Ω' (φ 3), hmem 3⟩
  have hUA : ∀ x : Ω', (UA : Ω' → ℂ) x = u x := fun x => by
    simp only [UA, Subalgebra.coe_add, Subalgebra.coe_mul, Subalgebra.coe_algebraMap,
      Pi.add_apply, Pi.mul_apply, resR, φ]
    simp [hqI]
    rw [mul_comm Complex.I]; exact Complex.re_add_im _
  have hBA : ∀ x : Ω', (BA : Ω' → ℂ) x = b x := fun x => by
    simp only [BA, Subalgebra.coe_add, Subalgebra.coe_mul, Subalgebra.coe_algebraMap,
      Pi.add_apply, Pi.mul_apply, resR, φ]
    simp [hqI]
    rw [mul_comm Complex.I]; exact Complex.re_add_im _
  -- the analytic domain
  obtain ⟨Ff, hFf, eFf⟩ := han f f.2
  let Ω₂ : Set (Fin p → ℝ) := {x | ∃ hx : x ∈ Ω', evalA A ⟨x, hx⟩ f ≠ 0}
  have hΩ₂ : Ω₂ = Ω' ∩ Ff ⁻¹' {0}ᶜ := by
    ext x
    constructor
    · rintro ⟨hx, hfx⟩
      refine ⟨hx, fun h => hfx ?_⟩
      rw [evalA_apply, eFf ⟨x, hx⟩]; exact h
    · rintro ⟨hx, hfx⟩
      exact ⟨hx, fun h => hfx (by rw [evalA_apply, eFf ⟨x, hx⟩] at h; exact h)⟩
  have hΩ₂o : IsOpen Ω₂ := by
    rw [hΩ₂]; exact hFf.continuousOn.isOpen_inter_preimage hΩ'o isOpen_compl_singleton
  have hcub₂ : cube p ⊆ Ω₂ := fun x hx => ⟨hcub' hx, hf ⟨x, hx⟩⟩
  refine ⟨{
    A := L
    finiteType := hLft
    etale := hEt
    U := algebraMap A L UA
    B := algebraMap A L BA
    σ := σ
    z_σ := fun x hx i => by
      rw [IsScalarTower.algebraMap_apply (MvPolynomial (Fin p) Qb) A L,
        hσa x (hcub' hx) (hf ⟨x, hx⟩)]
      show coordHom Qb Ω' (X i) ⟨x, hcub' hx⟩ = _
      simp [coordHom, coordF]
    U_σ := fun x hx => by rw [hσa x (hcub' hx) (hf ⟨x, hx⟩), hUA]
    B_σ := fun x hx => by rw [hσa x (hcub' hx) (hf ⟨x, hx⟩), hBA]
    analytic := ⟨Ω₂, hΩ₂o, hcub₂, fun a => ?_⟩ }⟩
  obtain ⟨⟨r, ⟨_, n, rfl⟩⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers f) a
  obtain ⟨Fr, hFr, eFr⟩ := han r r.2
  intro x₀ hx₀
  obtain ⟨hx₀Ω, hfx₀⟩ := hx₀
  have hFfx₀ : Ff x₀ ≠ 0 := by rw [evalA_apply, eFf ⟨x₀, hx₀Ω⟩] at hfx₀; exact hfx₀
  have hG : AnalyticAt ℝ (fun x => Fr x / Ff x ^ n) x₀ :=
    (hFr x₀ hx₀Ω).div ((hFf x₀ hx₀Ω).pow n) (pow_ne_zero _ hFfx₀)
  refine hG.congr ?_
  filter_upwards [hΩ₂o.mem_nhds ⟨hx₀Ω, hfx₀⟩] with x hx
  obtain ⟨hxΩ, hfx⟩ := hx
  have hFfx : Ff x ≠ 0 := by rw [evalA_apply, eFf ⟨x, hxΩ⟩] at hfx; exact hfx
  rw [hσ x hxΩ hfx]
  show Fr x / Ff x ^ n = IsLocalization.lift (hunit _ hfx) (IsLocalization.mk' L r _)
  symm
  rw [IsLocalization.lift_mk'_spec]
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, evalA_apply, map_pow,
    Subalgebra.coe_pow, Pi.pow_apply, eFr ⟨x, hxΩ⟩, eFf ⟨x, hxΩ⟩]
  field_simp

/-- **Lemma lift, modulo the local Artin–Mazur hypothesis.** -/
theorem statement_of_hyp5a (H : Hyp5a Qb) : Statement :=
  fun p u b hub hSAu hSAb => liftData_of_hyp5aP (H p) u b hub hSAu hSAb

end SemialgMoments.ArithVar.VarN.LiftLit
