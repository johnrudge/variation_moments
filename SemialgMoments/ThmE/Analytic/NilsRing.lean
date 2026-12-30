module

public import SemialgMoments.ThmE.Analytic.Invariants

/-!
# The Nilsson ring and its monodromy-invariant field

For a finite puncture set `S` and a base point `t₀ ∉ S`, `NR hS t₀` is the subring of continuable
germs which are Nilsson at every puncture and at `∞`. It contains `ℂ[t]` and is stable under
continuation along loops, so the free group on loops acts on its field of fractions `FN`.
`fixedN` is **Lemma invariants(1)**: the elements of `FN` fixed by every loop lie in `ℂ(t)`.
-/

@[expose] public section
noncomputable section

open Filter Topology Set Metric Complex Polynomial unitInterval
open scoped Classical

namespace SemialgMoments.ThmE.Analytic

open SemialgMoments.Monodromy

variable {S : Set ℂ} {t₀ : ℂ}

/-! ### Representatives -/

theorem rep_add (φ ψ : O S t₀) : rep (φ + ψ) =ᶠ[𝓝 t₀] rep φ + rep ψ := by
  apply Germ.coe_eq.1
  rw [rep_coe, Germ.coe_add, rep_coe, rep_coe]; rfl

theorem rep_mul (φ ψ : O S t₀) : rep (φ * ψ) =ᶠ[𝓝 t₀] rep φ * rep ψ := by
  apply Germ.coe_eq.1
  rw [rep_coe, Germ.coe_mul, rep_coe, rep_coe]; rfl

theorem rep_neg (φ : O S t₀) : rep (-φ) =ᶠ[𝓝 t₀] -rep φ := by
  apply Germ.coe_eq.1
  rw [rep_coe, Germ.coe_neg, rep_coe]; rfl

/-! ### Closure properties of `NilsAt` -/

theorem NilsAt.add {e : ℂ → ℂ} (he : Continuous e) {φ ψ : O S t₀} (hφ : NilsAt φ e)
    (hψ : NilsAt ψ e) : NilsAt (φ + ψ) e := by
  obtain ⟨c1, h1⟩ := hφ.mono
  obtain ⟨c2, h2⟩ := hψ.mono
  obtain ⟨hS1, hN1⟩ := h1 (min c1 c2) (min_le_left _ _)
  obtain ⟨-, hN2⟩ := h2 (min c1 c2) (min_le_right _ _)
  refine ⟨min c1 c2, hS1, fun w₀ hw₀ δ hδ F hF hF0 => ?_⟩
  obtain ⟨Fφ, hFφ, hFφ0⟩ := (rep_cont φ).2 _ δ hδ
  obtain ⟨Fψ, hFψ, hFψ0⟩ := (rep_cont ψ).2 _ δ hδ
  obtain ⟨uφ, nφ, aφ, eφ⟩ := hN1 w₀ hw₀ δ hδ Fφ hFφ hFφ0
  obtain ⟨uψ, nψ, aψ, eψ⟩ := hN2 w₀ hw₀ δ hδ Fψ hFψ hFψ0
  have hend : F 1 =ᶠ[𝓝 (e w₀)] (Fφ + Fψ) 1 := by
    have := hF.eventuallyEq δ.continuous (hFφ.add hFψ) (t₀ := 0)
      (by rw [δ.source]; exact hF0.trans ((rep_add φ ψ).trans (hFφ0.symm.add hFψ0.symm))) 1
    simpa [δ.target] using this
  refine ⟨uφ + uψ, nφ.add nψ, aφ.add aψ, ?_⟩
  exact (hend.comp_tendsto (he.tendsto w₀)).trans (eφ.add eψ)

theorem NilsAt.mul {e : ℂ → ℂ} (he : Continuous e) {φ ψ : O S t₀} (hφ : NilsAt φ e)
    (hψ : NilsAt ψ e) : NilsAt (φ * ψ) e := by
  obtain ⟨c1, h1⟩ := hφ.mono
  obtain ⟨c2, h2⟩ := hψ.mono
  obtain ⟨hS1, hN1⟩ := h1 (min c1 c2) (min_le_left _ _)
  obtain ⟨-, hN2⟩ := h2 (min c1 c2) (min_le_right _ _)
  refine ⟨min c1 c2, hS1, fun w₀ hw₀ δ hδ F hF hF0 => ?_⟩
  obtain ⟨Fφ, hFφ, hFφ0⟩ := (rep_cont φ).2 _ δ hδ
  obtain ⟨Fψ, hFψ, hFψ0⟩ := (rep_cont ψ).2 _ δ hδ
  obtain ⟨uφ, nφ, aφ, eφ⟩ := hN1 w₀ hw₀ δ hδ Fφ hFφ hFφ0
  obtain ⟨uψ, nψ, aψ, eψ⟩ := hN2 w₀ hw₀ δ hδ Fψ hFψ hFψ0
  have hend : F 1 =ᶠ[𝓝 (e w₀)] (Fφ * Fψ) 1 := by
    have := hF.eventuallyEq δ.continuous (hFφ.mul hFψ) (t₀ := 0)
      (by rw [δ.source]; exact hF0.trans ((rep_mul φ ψ).trans (hFφ0.symm.mul hFψ0.symm))) 1
    simpa [δ.target] using this
  refine ⟨uφ * uψ, nφ.mul nψ, aφ.mul aψ, ?_⟩
  exact (hend.comp_tendsto (he.tendsto w₀)).trans (eφ.mul eψ)

theorem NilsAt.neg {e : ℂ → ℂ} (he : Continuous e) {φ : O S t₀} (hφ : NilsAt φ e) :
    NilsAt (-φ) e := by
  obtain ⟨c, hS1, hN1⟩ := hφ
  refine ⟨c, hS1, fun w₀ hw₀ δ hδ F hF hF0 => ?_⟩
  obtain ⟨Fφ, hFφ, hFφ0⟩ := (rep_cont φ).2 _ δ hδ
  obtain ⟨uφ, nφ, aφ, eφ⟩ := hN1 w₀ hw₀ δ hδ Fφ hFφ hFφ0
  have hend : F 1 =ᶠ[𝓝 (e w₀)] (-Fφ) 1 := by
    have := hF.eventuallyEq δ.continuous hFφ.neg (t₀ := 0)
      (by rw [δ.source]; exact hF0.trans ((rep_neg φ).trans hFφ0.symm.neg)) 1
    simpa [δ.target] using this
  have nneg : Nils (-uφ) := by
    have := (Nils.const (-1)).mul nφ
    exact this.congr (c := 0) fun w _ => by simp
  refine ⟨-uφ, nneg, aφ.neg, ?_⟩
  exact (hend.comp_tendsto (he.tendsto w₀)).trans eφ.neg

theorem NilsAt.polyO {e : ℂ → ℂ} (he : Differentiable ℂ e) (hNe : Nils e)
    (hSe : ∃ c : ℝ, ∀ w : ℂ, w.re < c → e w ∉ S) (P : ℂ[X]) :
    NilsAt (polyO (S := S) (t₀ := t₀) P) e := by
  obtain ⟨c, hc⟩ := hSe
  refine ⟨c, hc, fun w₀ hw₀ δ hδ F hF hF0 => ?_⟩
  have hend : F 1 =ᶠ[𝓝 (e w₀)] fun z => P.eval z := by
    have := hF.eventuallyEq δ.continuous (IsContinuation.const (γ := δ) P.differentiable)
      (t₀ := 0) (by rw [δ.source]; exact hF0.trans (rep_mk _)) 1
    simpa [δ.target] using this
  refine ⟨fun w => P.eval (e w), hNe.comp_poly P, fun w _ =>
    (P.differentiable.comp he).analyticAt w, ?_⟩
  exact hend.comp_tendsto (he.continuous.tendsto w₀)

theorem NilsAt.contMap {e : ℂ → ℂ} {φ : O S t₀} (γ : Loop S t₀) (h : NilsAt φ e) :
    NilsAt (contMap γ φ) e := by
  obtain ⟨c, hS1, hN⟩ := h
  refine ⟨c, hS1, fun w₀ hw₀ δ hδ F hF hF0 => ?_⟩
  obtain ⟨hG, hG0⟩ := contFam_spec γ φ
  have hr : rep (Analytic.contMap γ φ) =ᶠ[𝓝 t₀] contFam γ φ 1 := rep_mk _
  have hT := hG.trans' hF (hr.symm.trans hF0.symm)
  have hav : ∀ t, (γ.1.trans δ) t ∉ S := by
    intro t; rw [Path.trans_apply]; split_ifs
    · exact γ.2 _
    · exact hδ _
  obtain ⟨u, hu, hua, hue⟩ := hN w₀ hw₀ (γ.1.trans δ) hav (transFam (contFam γ φ) F) hT
    (by rw [transFam_zero]; exact hG0)
  refine ⟨u, hu, hua, ?_⟩
  rwa [transFam_one] at hue

/-! ### The charts avoid the punctures -/

theorem chartAt_avoid (hS : S.Finite) (p : ℂ) : ∃ c : ℝ, ∀ w : ℂ, w.re < c → chartAt p w ∉ S := by
  have hcl : IsClosed (S \ {p}) := (hS.subset Set.sdiff_subset).isClosed
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hcl.isOpen_compl p (by simp)
  refine ⟨Real.log r, fun w hw hmem => ?_⟩
  have hne : chartAt p w ≠ p := by simp [chartAt, Complex.exp_ne_zero]
  have hin : chartAt p w ∈ ball p r := by
    rw [mem_ball, dist_eq_norm]
    simp only [chartAt, add_sub_cancel_left, Complex.norm_exp]
    calc Real.exp w.re < Real.exp (Real.log r) := Real.exp_lt_exp.2 hw
      _ = r := Real.exp_log hr
  exact hball hin ⟨hmem, hne⟩

theorem chartInf_avoid (hS : S.Finite) : ∃ c : ℝ, ∀ w : ℂ, w.re < c → chartInf w ∉ S := by
  obtain ⟨R, hR⟩ := hS.isBounded.subset_closedBall 0
  refine ⟨-Real.log (max R 0 + 1), fun w hw hmem => ?_⟩
  have h1 := hR hmem
  rw [mem_closedBall_zero_iff] at h1
  have h2 : max R 0 + 1 < ‖chartInf w‖ := by
    simp only [chartInf, norm_inv, Complex.norm_exp, ← Real.exp_neg]
    calc max R 0 + 1 = Real.exp (Real.log (max R 0 + 1)) :=
          (Real.exp_log (by positivity)).symm
      _ < Real.exp (-w.re) := Real.exp_lt_exp.2 (by linarith)
  linarith [le_max_left R 0]

theorem nils_chartAt (p : ℂ) : Nils (chartAt p) := (Nils.const p).add Nils.exp

theorem nils_chartInf : Nils chartInf :=
  Nils.exp_neg.congr (c := 0) fun w _ => by simp [chartInf, Complex.exp_neg]

theorem differentiable_chartAt (p : ℂ) : Differentiable ℂ (chartAt p) :=
  (differentiable_const p).add differentiable_exp

theorem differentiable_chartInf : Differentiable ℂ chartInf := by
  have : chartInf = fun w => cexp (-w) := funext fun w => (Complex.exp_neg w).symm
  rw [this]; exact differentiable_exp.comp differentiable_neg

/-! ### The Nilsson ring -/

/-- Nilsson at every puncture and at `∞`. -/
def NilsCond (S : Set ℂ) (φ : O S t₀) : Prop :=
  (∀ p ∈ S, NilsAt φ (chartAt p)) ∧ NilsAt φ chartInf

variable (t₀) in
/-- The ring of continuable germs of Nilsson class. -/
def NR (hS : S.Finite) : Subring (O S t₀) where
  carrier := {φ | NilsCond S φ}
  zero_mem' := by
    have h0 : (0 : O S t₀) = polyO 0 := by
      apply Subtype.ext; apply Germ.coe_eq.2; exact Eventually.of_forall fun z => by simp
    rw [Set.mem_ofPred_eq, h0]
    exact ⟨fun p _ => NilsAt.polyO (differentiable_chartAt p) (nils_chartAt p)
      (chartAt_avoid hS p) 0,
      NilsAt.polyO differentiable_chartInf nils_chartInf (chartInf_avoid hS) 0⟩
  one_mem' := by
    have h1 : (1 : O S t₀) = polyO 1 := by
      apply Subtype.ext; apply Germ.coe_eq.2; exact Eventually.of_forall fun z => by simp
    rw [Set.mem_ofPred_eq, h1]
    exact ⟨fun p _ => NilsAt.polyO (differentiable_chartAt p) (nils_chartAt p)
      (chartAt_avoid hS p) 1,
      NilsAt.polyO differentiable_chartInf nils_chartInf (chartInf_avoid hS) 1⟩
  add_mem' := by
    rintro φ ψ ⟨h1, h2⟩ ⟨h3, h4⟩
    exact ⟨fun p hp => (h1 p hp).add (differentiable_chartAt p).continuous (h3 p hp),
      h2.add differentiable_chartInf.continuous h4⟩
  mul_mem' := by
    rintro φ ψ ⟨h1, h2⟩ ⟨h3, h4⟩
    exact ⟨fun p hp => (h1 p hp).mul (differentiable_chartAt p).continuous (h3 p hp),
      h2.mul differentiable_chartInf.continuous h4⟩
  neg_mem' := by
    rintro φ ⟨h1, h2⟩
    exact ⟨fun p hp => (h1 p hp).neg (differentiable_chartAt p).continuous,
      h2.neg differentiable_chartInf.continuous⟩

variable (hS : S.Finite)

theorem polyO_mem (P : ℂ[X]) : polyO P ∈ NR t₀ hS :=
  ⟨fun p _ => NilsAt.polyO (differentiable_chartAt p) (nils_chartAt p) (chartAt_avoid hS p) P,
    NilsAt.polyO differentiable_chartInf nils_chartInf (chartInf_avoid hS) P⟩

theorem contMap_mem (γ : Loop S t₀) {φ : O S t₀} (h : φ ∈ NR t₀ hS) :
    Analytic.contMap γ φ ∈ NR t₀ hS :=
  ⟨fun p hp => (h.1 p hp).contMap γ, h.2.contMap γ⟩

/-- Continuation along a loop as an automorphism of the Nilsson ring. -/
def contEquivN (γ : Loop S t₀) : NR t₀ hS ≃+* NR t₀ hS where
  toFun φ := ⟨Analytic.contMap γ φ, contMap_mem hS γ φ.2⟩
  invFun φ := ⟨Analytic.contMap γ.symm φ, contMap_mem hS γ.symm φ.2⟩
  left_inv φ := Subtype.ext ((contEquiv γ).left_inv φ)
  right_inv φ := Subtype.ext ((contEquiv γ).right_inv φ)
  map_mul' φ ψ := Subtype.ext (contMap_mul γ φ ψ)
  map_add' φ ψ := Subtype.ext (contMap_add γ φ ψ)

/-- The field of fractions of the Nilsson ring. -/
abbrev FN : Type := FractionRing (NR t₀ hS)

def contFieldN (γ : Loop S t₀) : RingAut (FN (t₀ := t₀) hS) :=
  IsLocalization.ringEquivOfRingEquiv (M := nonZeroDivisors (NR t₀ hS))
    (T := nonZeroDivisors (NR t₀ hS)) (FN hS) (FN hS) (contEquivN hS γ)
    (MulEquivClass.map_nonZeroDivisors (contEquivN hS γ))

def monodromyN : Γ S t₀ →* RingAut (FN (t₀ := t₀) hS) := FreeGroup.lift (contFieldN hS)

instance : MulSemiringAction (Γ S t₀) (FN (t₀ := t₀) hS) :=
  MulSemiringAction.compHom _ (monodromyN hS)

/-- A polynomial in the Nilsson ring. -/
def polyN (P : ℂ[X]) : NR t₀ hS := ⟨polyO P, polyO_mem hS P⟩

/-- `K = ℂ(t)` inside `FN`. -/
def KN : Subfield (FN (t₀ := t₀) hS) :=
  Subfield.closure (range fun P : ℂ[X] => algebraMap (NR t₀ hS) (FN (t₀ := t₀) hS) (polyN hS P))

theorem polyO_ne_zero {P : ℂ[X]} (hP : P ≠ 0) : polyO (S := S) (t₀ := t₀) P ≠ 0 := by
  intro h
  apply hP
  have h1 : (fun z => P.eval z) =ᶠ[𝓝 t₀] 0 := by
    have := congrArg Subtype.val h
    exact Germ.coe_eq.1 this
  have h2 := (show AnalyticOnNhd ℂ (fun z => P.eval z) univ from
    fun z _ => P.differentiable.analyticAt z).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    isPreconnected_univ (mem_univ t₀) h1
  exact Polynomial.funext fun r => by simpa using h2 (mem_univ r)

theorem smul_of (γ : Loop S t₀) (x : FN (t₀ := t₀) hS) :
    FreeGroup.of γ • x = contFieldN hS γ x := by
  show monodromyN hS (FreeGroup.of γ) x = _
  rw [monodromyN, FreeGroup.lift_apply_of]

theorem contFieldN_algebraMap (γ : Loop S t₀) (φ : NR t₀ hS) :
    contFieldN hS γ (algebraMap _ (FN (t₀ := t₀) hS) φ) = algebraMap _ _ (contEquivN hS γ φ) :=
  IsLocalization.ringEquivOfRingEquiv_eq (M := nonZeroDivisors (NR t₀ hS))
    (T := nonZeroDivisors (NR t₀ hS)) (S := FN hS) (Q := FN hS) _ φ

/-- **Lemma invariants(1)**: monodromy invariants of the Nilsson field are rational. -/
theorem fixedN (ht₀ : t₀ ∉ S) (x : FN (t₀ := t₀) hS) (hx : ∀ g : Γ S t₀, g • x = x) :
    x ∈ KN hS := by
  obtain ⟨⟨a, b⟩, rfl⟩ := IsLocalization.mk'_surjective (nonZeroDivisors (NR t₀ hS)) x
  simp only at hx ⊢
  have hb : (b : NR t₀ hS) ≠ 0 := nonZeroDivisors.ne_zero b.2
  have hbO : ((b : NR t₀ hS) : O S t₀) ≠ 0 := fun h => hb (Subtype.ext h)
  have hfix : ∀ γ : Loop S t₀, Analytic.contMap γ (a : O S t₀) * (b : NR t₀ hS) =
      (a : O S t₀) * Analytic.contMap γ ((b : NR t₀ hS) : O S t₀) := by
    intro γ
    have h := hx (FreeGroup.of γ)
    have hb' : algebraMap (NR t₀ hS) (FN (t₀ := t₀) hS) b ≠ 0 := by
      rw [ne_eq, IsFractionRing.to_map_eq_zero_iff]; exact hb
    have hb'' : algebraMap (NR t₀ hS) (FN (t₀ := t₀) hS) (contEquivN hS γ b) ≠ 0 := by
      rw [ne_eq, IsFractionRing.to_map_eq_zero_iff, map_eq_zero_iff _ (contEquivN hS γ).injective]
      exact hb
    rw [smul_of, IsFractionRing.mk'_eq_div, map_div₀, contFieldN_algebraMap,
      contFieldN_algebraMap, div_eq_div_iff hb'' hb', ← map_mul, ← map_mul] at h
    have h' := IsFractionRing.injective (NR t₀ hS) (FN (t₀ := t₀) hS) h
    have h'' := congrArg Subtype.val h'
    simp only [Subring.coe_mul] at h''
    change Analytic.contMap γ (a : O S t₀) * ((b : NR t₀ hS) : O S t₀) =
      (a : O S t₀) * Analytic.contMap γ ((b : NR t₀ hS) : O S t₀) at h''
    exact h''
  obtain ⟨P, Q, hQ, hPQ⟩ := invariants_core hS ht₀ hfix hbO (fun p hp => a.2.1 p hp)
    (fun p hp => b.1.2.1 p hp) a.2.2 b.1.2.2
  have hPQ' : polyN hS Q * a = polyN hS P * (b : NR t₀ hS) := Subtype.ext hPQ
  have hQ' : algebraMap (NR t₀ hS) (FN (t₀ := t₀) hS) (polyN hS Q) ≠ 0 := by
    rw [ne_eq, IsFractionRing.to_map_eq_zero_iff]
    exact fun h => polyO_ne_zero hQ (congrArg Subtype.val h)
  have hb' : algebraMap (NR t₀ hS) (FN (t₀ := t₀) hS) b ≠ 0 := by
    rw [ne_eq, IsFractionRing.to_map_eq_zero_iff]; exact hb
  have : IsLocalization.mk' (FN (t₀ := t₀) hS) a b =
      algebraMap (NR t₀ hS) (FN (t₀ := t₀) hS) (polyN hS P) / algebraMap (NR t₀ hS) (FN (t₀ := t₀) hS) (polyN hS Q) := by
    rw [IsFractionRing.mk'_eq_div, div_eq_div_iff hb' hQ', ← map_mul, ← map_mul, mul_comm,
      hPQ', mul_comm]
  rw [this]
  exact div_mem (Subfield.subset_closure ⟨P, rfl⟩) (Subfield.subset_closure ⟨Q, rfl⟩)

/-- Polynomials are fixed. -/
theorem fixKN (g : Γ S t₀) : ∀ x ∈ KN (t₀ := t₀) hS, g • x = x := by
  have hof : ∀ (P : ℂ[X]) (g : Γ S t₀),
      g • algebraMap (NR t₀ hS) (FN (t₀ := t₀) hS) (polyN hS P) =
        algebraMap (NR t₀ hS) (FN (t₀ := t₀) hS) (polyN hS P) := by
    intro P g
    have hγ : ∀ γ : Loop S t₀, FreeGroup.of γ • algebraMap (NR t₀ hS) (FN (t₀ := t₀) hS)
        (polyN hS P) = algebraMap (NR t₀ hS) (FN (t₀ := t₀) hS) (polyN hS P) := by
      intro γ
      rw [smul_of, contFieldN_algebraMap]
      congr 1
      exact Subtype.ext (contMap_polyO γ P)
    induction g using FreeGroup.induction_on with
    | one => exact one_smul _ _
    | of γ => exact hγ γ
    | inv_of γ _ => exact inv_smul_eq_iff.2 (hγ γ).symm
    | mul g g' ih ih' => rw [mul_smul, ih', ih]
  have : KN hS ≤ FixedPoints.subfield (Γ S t₀) (FN (t₀ := t₀) hS) := by
    refine Subfield.closure_le.2 ?_
    rintro _ ⟨P, rfl⟩
    exact fun g => hof P g
  exact fun x hx => this hx g

end SemialgMoments.ThmE.Analytic
