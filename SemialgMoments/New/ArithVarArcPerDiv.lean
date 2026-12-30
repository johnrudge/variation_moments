module

public import SemialgMoments.New.ArithVarArcPerLeray
public import SemialgMoments.New.PlanarGreenSA

/-!
# The divergence (Green) class

A two-variable term `(u, g · 1_S)` on a bounded semialgebraic `S ⊆ ℝ²` is a *divergence term* if
there is a semialgebraic complex vector field `V = (V₁, V₂)` (`C¹`, on all of `ℝ²`) which is
tangent to the fibres of `u` and has divergence `g` on `S`:
`V₁ ∂ₓu + V₂ ∂ᵧu = 0`, `∂ₓV₁ + ∂ᵧV₂ = g`.  Then pointwise on `S`
`u^m g = ∂ₓ(u^m V₁) + ∂ᵧ(u^m V₂)`, and the fibre lemmas `Planar.oneVarRep_fiber(_swap)`
(Fubini + FTC on the fibres of a semialgebraic set) give the moments of a one-variable pair
(`oneVarRep_div`).  For a complex observable `V = λ (∂ᵧu, -∂ₓu)` with `{λ, u} = g`: `λ` is a
`∂̄`-type primitive, and the boundary densities are `λ du` (the Green step of the arc–period
route, in the case where the primitive is semialgebraic).

* `DivTerm f g`, `divTerm_rep`;
* `arcPerDecomp_of_divClass`: `ArcPerDecomp` for pairs whose terms are of dimension `≤ 1`,
  planar, polytope or divergence terms;
* `inTwoPiI_two_of_divClass`: `VarInclusion` for such pairs (unconditional);
* `divTerm_parab`, `divTerm_square`: non-vacuity (complex observables `x² + i y`, `x + i y` with
  two-dimensional image; the first is neither planar nor polytope).
-/

@[expose] public section
noncomputable section

open Filter Topology Set Polynomial MeasureTheory Problem26
open OAI.NumberTheory.Transcendence

namespace SemialgMoments.ArithVar.ArcPer

open SemialgMoments.OneVar SemialgMoments.ArithVar.Leray SemialgMoments.ArithVar.Two
open SemialgMoments.Planar

/-- **Divergence reduction.** -/
theorem oneVarRep_div {S : Set (ℝ × ℝ)} (hS : Geo.SA ∅ (fun p : ℝ × ℝ => p ∈ S))
    {R : ℝ} (hR : ∀ x t, (x, t) ∈ S → |x| ≤ R ∧ |t| ≤ R)
    {u V₁ V₂ ux uy V₁x V₂y g : ℝ × ℝ → ℂ}
    (hu : Geo.SA ∅ u) (hV₁ : Geo.SA ∅ V₁) (hV₂ : Geo.SA ∅ V₂)
    (huc : Continuous u) (hV₁c : Continuous V₁) (hV₂c : Continuous V₂)
    (huxc : Continuous ux) (huyc : Continuous uy) (hV₁xc : Continuous V₁x)
    (hV₂yc : Continuous V₂y)
    (hux : ∀ x t, HasDerivAt (fun x => u (x, t)) (ux (x, t)) x)
    (huy : ∀ x t, HasDerivAt (fun t => u (x, t)) (uy (x, t)) t)
    (hV₁x : ∀ x t, HasDerivAt (fun x => V₁ (x, t)) (V₁x (x, t)) x)
    (hV₂y : ∀ x t, HasDerivAt (fun t => V₂ (x, t)) (V₂y (x, t)) t)
    (htan : ∀ p ∈ S, V₁ p * ux p + V₂ p * uy p = 0)
    (hdiv : ∀ p ∈ S, g p = V₁x p + V₂y p) :
    OneVarRep (fun m => ∫ p in S, u p ^ m * g p) := by
  set G1 : ℕ → ℝ × ℝ → ℂ := fun m p => (m : ℂ) * u p ^ (m - 1) * ux p * V₁ p + u p ^ m * V₁x p
  set G2 : ℕ → ℝ × ℝ → ℂ := fun m p => (m : ℂ) * u p ^ (m - 1) * uy p * V₂ p + u p ^ m * V₂y p
  have hG1c : ∀ m, Continuous (G1 m) := fun m => by simp only [G1]; fun_prop
  have hG2c : ∀ m, Continuous (G2 m) := fun m => by simp only [G2]; fun_prop
  have hd1 : ∀ m x t, HasDerivAt (fun x => u (x, t) ^ m * V₁ (x, t)) (G1 m (x, t)) x :=
    fun m x t => by
      convert ((hux x t).fun_pow m).fun_mul (hV₁x x t) using 1 <;> simp only [G1] <;> ring
  have hd2 : ∀ m x t, HasDerivAt (fun t => u (x, t) ^ m * V₂ (x, t)) (G2 m (x, t)) t :=
    fun m x t => by
      convert ((huy x t).fun_pow m).fun_mul (hV₂y x t) using 1 <;> simp only [G2] <;> ring
  have r1 := oneVarRep_fiber_swap hS hR hu hV₁ huc hV₁c hG1c hd1
  have r2 := oneVarRep_fiber hS hR hu hV₂ huc hV₂c hG2c hd2
  have hSm : MeasurableSet S := measurableSet_of_sa hS
  have hball : S ⊆ Metric.closedBall (0 : ℝ × ℝ) R := by
    rintro ⟨x, t⟩ h
    rw [mem_closedBall_zero_iff, Prod.norm_def]
    exact max_le (by simpa using (hR x t h).1) (by simpa using (hR x t h).2)
  have hint : ∀ {F : ℝ × ℝ → ℂ}, Continuous F → IntegrableOn F S := fun hF =>
    (hF.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set hball
  refine (r1.add r2).congr fun m => ?_
  rw [← integral_add (hint (hG1c m)) (hint (hG2c m))]
  refine setIntegral_congr_fun hSm fun p hp => ?_
  simp only [G1, G2]
  rw [hdiv p hp]
  linear_combination ((m : ℂ) * u p ^ (m - 1)) * htan p hp

/-- A **divergence term**: `f = u`, `g = g₀` on a bounded semialgebraic `S ⊆ ℝ²`, `g = 0` off
`S`, with a semialgebraic `C¹` complex vector field `(V₁, V₂)` tangent to the fibres of `u` and of
divergence `g₀` on `S`. -/
def DivTerm {n : ℕ} (f g : (Fin n → ℝ) → ℂ) : Prop :=
  ∃ (hn : n = 2) (S : Set (ℝ × ℝ)) (R : ℝ) (u V₁ V₂ ux uy V₁x V₂y g₀ : ℝ × ℝ → ℂ),
    Geo.SA ∅ (fun p : ℝ × ℝ => p ∈ S) ∧ (∀ x t, (x, t) ∈ S → |x| ≤ R ∧ |t| ≤ R) ∧
    Geo.SA ∅ u ∧ Geo.SA ∅ V₁ ∧ Geo.SA ∅ V₂ ∧
    Continuous u ∧ Continuous V₁ ∧ Continuous V₂ ∧ Continuous ux ∧ Continuous uy ∧
    Continuous V₁x ∧ Continuous V₂y ∧
    (∀ x t, HasDerivAt (fun x => u (x, t)) (ux (x, t)) x) ∧
    (∀ x t, HasDerivAt (fun t => u (x, t)) (uy (x, t)) t) ∧
    (∀ x t, HasDerivAt (fun x => V₁ (x, t)) (V₁x (x, t)) x) ∧
    (∀ x t, HasDerivAt (fun t => V₂ (x, t)) (V₂y (x, t)) t) ∧
    (∀ p ∈ S, V₁ p * ux p + V₂ p * uy p = 0) ∧ (∀ p ∈ S, g₀ p = V₁x p + V₂y p) ∧
    (∀ v : Fin n → ℝ, (v ⟨0, by omega⟩, v ⟨1, by omega⟩) ∈ S →
      f v = u (v ⟨0, by omega⟩, v ⟨1, by omega⟩) ∧ g v = g₀ (v ⟨0, by omega⟩, v ⟨1, by omega⟩)) ∧
    ∀ v : Fin n → ℝ, (v ⟨0, by omega⟩, v ⟨1, by omega⟩) ∉ S → g v = 0

/-- **Green reduction of a divergence term.** -/
theorem divTerm_rep {n : ℕ} {f g : (Fin n → ℝ) → ℂ} (h : DivTerm f g) :
    OneVarRep (fun m => ∫ v, f v ^ m * g v) := by
  obtain ⟨hn, S, R, u, V₁, V₂, ux, uy, V₁x, V₂y, g₀, hS, hR, hu, hV₁, hV₂, huc, hV₁c, hV₂c,
    huxc, huyc, hV₁xc, hV₂yc, hux, huy, hV₁x, hV₂y, htan, hdiv, hfg, hg0⟩ := h
  subst hn
  refine (oneVarRep_div hS hR hu hV₁ hV₂ huc hV₁c hV₂c huxc huyc hV₁xc hV₂yc hux huy hV₁x hV₂y
    htan (g := g₀) fun p hp => hdiv p hp).congr fun m => ?_
  set e := MeasurableEquiv.finTwoArrow (α := ℝ)
  have mp := volume_preserving_finTwoArrow ℝ
  have hSm : MeasurableSet S := measurableSet_of_sa hS
  have h1 := mp.setIntegral_preimage_emb e.measurableEmbedding (fun p => u p ^ m * g₀ p) S
  rw [← h1, ← integral_indicator (hSm.preimage e.measurable)]
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  by_cases hv : v ∈ e ⁻¹' S
  · rw [Set.indicator_of_mem hv]
    obtain ⟨hf, hg⟩ := hfg v hv
    simp only [hf, hg]
    rfl
  · rw [Set.indicator_of_notMem hv]
    show 0 = f v ^ m * g v
    rw [hg0 v hv, mul_zero]

/-- **`ArcPerDecomp2` restricted to the divergence class** (terms of dimension `≤ 1`, planar,
polytope or divergence terms). -/
theorem arcPerDecomp_of_divClass (P : SemialgPair)
    (h : ∀ i, P.N i ≤ 1 ∨ Planar.PlanarTerm (P.f i) (P.g i) ∨
      Polytope.PolytopeTerm (P.f i) (P.g i) ∨ DivTerm (P.f i) (P.g i)) :
    ∃ (𝒟 : PerDatum) (r : ℝ) (K : ℕ) (φ ρ : Fin K → ℂ → ℂ) (a b : Fin K → ℝ) (R : ℂ → ℂ)
      (S₀ : Set ℂ), ArcPerDecomp P.moment 𝒟 r φ ρ a b R S₀ := by
  have hrep : OneVarRep P.moment := by
    refine (OneVarRep.sum Finset.univ fun i _ => ?_).congr fun m => rfl
    rcases h i with h | h | h | h
    · exact OneVarRep.of_pair P i h
    · exact planarTerm_rep h
    · exact Polytope.polytopeTerm_rep h
    · exact divTerm_rep h
  obtain ⟨P₁, hN, hmom⟩ := hrep
  rw [← hmom]
  exact arcPerDecomp_of_le_one P₁ hN

/-- **`VarInclusion 2` restricted to the divergence class** (unconditional). -/
theorem inTwoPiI_two_of_divClass (P : SemialgPair)
    (h : ∀ i, P.N i ≤ 1 ∨ Planar.PlanarTerm (P.f i) (P.g i) ∨
      Polytope.PolytopeTerm (P.f i) (P.g i) ∨ DivTerm (P.f i) (P.g i))
    {Δ : ℝ → ℂ} (hV : VarOf P.moment Δ) : InTwoPiI 2 Δ :=
  (leray2Concl_of_arcPerDecomp (arcPerDecomp_of_divClass P h) hV).inTwoPiI

/-! ## Non-vacuity -/

/-- `x² + i y` on `[0,1]²` is a divergence term, with `V = (x, 2 i x²)`. -/
theorem divTerm_parab : DivTerm uPb gSq := by
  refine ⟨rfl, Icc 0 1 ×ˢ Icc 0 1, 1, fun p => (p.1 : ℂ) ^ 2 + Complex.I * p.2,
    fun p => (p.1 : ℂ), fun p => 2 * Complex.I * (p.1 : ℂ) ^ 2, fun p => 2 * (p.1 : ℂ),
    fun _ => Complex.I, fun _ => 1, fun _ => 0, fun _ => 1, ?_, ?_, by sadef, by sadef, by sadef,
    by fun_prop, by fun_prop, by fun_prop, by fun_prop, by fun_prop, by fun_prop, by fun_prop,
    fun x t => ?_, fun x t => ?_, fun x t => ?_, fun x t => ?_, fun p _ => ?_, fun p _ => ?_,
    fun v hv => ?_, fun v hv => ?_⟩
  · simp only [mem_prod, mem_Icc]; sadef
  · intro x t h
    simp only [mem_prod, mem_Icc] at h
    exact ⟨by rw [abs_le]; constructor <;> linarith, by rw [abs_le]; constructor <;> linarith⟩
  · simpa using ((hasDerivAt_id x).ofReal_comp.pow 2).add_const (Complex.I * (t : ℂ))
  · simpa using ((hasDerivAt_id t).ofReal_comp.const_mul Complex.I).const_add ((x : ℂ) ^ 2)
  · simpa using (hasDerivAt_id x).ofReal_comp
  · exact hasDerivAt_const (t : ℝ) (2 * Complex.I * (x : ℂ) ^ 2)
  · linear_combination (2 * (p.1 : ℂ) ^ 2) * Complex.I_sq
  · ring
  · have hv' : v ∈ Icc (0 : Fin 2 → ℝ) 1 := by
      simp only [mem_prod, mem_Icc] at hv
      exact ⟨fun i => by fin_cases i; exacts [hv.1.1, hv.2.1],
        fun i => by fin_cases i; exacts [hv.1.2, hv.2.2]⟩
    exact ⟨rfl, by simp [gSq, hv']⟩
  · have hv' : v ∉ Icc (0 : Fin 2 → ℝ) 1 := by
      intro h; apply hv
      exact ⟨⟨h.1 0, h.2 0⟩, h.1 1, h.2 1⟩
    simp [gSq, hv']

/-- `x + i y` on `[0,1]²` is a divergence term, with `V = (-i y, y)`. -/
theorem divTerm_square : DivTerm uSq gSq := by
  refine ⟨rfl, Icc 0 1 ×ˢ Icc 0 1, 1, fun p => (p.1 : ℂ) + Complex.I * p.2,
    fun p => -(Complex.I * (p.2 : ℂ)), fun p => (p.2 : ℂ), fun _ => 1,
    fun _ => Complex.I, fun _ => 0, fun _ => 1, fun _ => 1, ?_, ?_, by sadef, by sadef, by sadef,
    by fun_prop, by fun_prop, by fun_prop, by fun_prop, by fun_prop, by fun_prop, by fun_prop,
    fun x t => ?_, fun x t => ?_, fun x t => ?_, fun x t => ?_, fun p _ => ?_, fun p _ => ?_,
    fun v hv => ?_, fun v hv => ?_⟩
  · simp only [mem_prod, mem_Icc]; sadef
  · intro x t h
    simp only [mem_prod, mem_Icc] at h
    exact ⟨by rw [abs_le]; constructor <;> linarith, by rw [abs_le]; constructor <;> linarith⟩
  · simpa using (hasDerivAt_id x).ofReal_comp.add_const (Complex.I * (t : ℂ))
  · simpa using ((hasDerivAt_id t).ofReal_comp.const_mul Complex.I).const_add (x : ℂ)
  · exact hasDerivAt_const (x : ℝ) (-(Complex.I * (t : ℂ)))
  · simpa using (hasDerivAt_id t).ofReal_comp
  · ring
  · ring
  · have hv' : v ∈ Icc (0 : Fin 2 → ℝ) 1 := by
      simp only [mem_prod, mem_Icc] at hv
      exact ⟨fun i => by fin_cases i; exacts [hv.1.1, hv.2.1],
        fun i => by fin_cases i; exacts [hv.1.2, hv.2.2]⟩
    exact ⟨rfl, by simp [gSq, hv']⟩
  · have hv' : v ∉ Icc (0 : Fin 2 → ℝ) 1 := by
      intro h; apply hv
      exact ⟨⟨h.1 0, h.2 0⟩, h.1 1, h.2 1⟩
    simp [gSq, hv']

/-- The pair `parabPair` is in the divergence class (and in no class handled before). -/
theorem arcPerDecomp_parab' :
    ∃ (𝒟 : PerDatum) (r : ℝ) (K : ℕ) (φ ρ : Fin K → ℂ → ℂ) (a b : Fin K → ℝ) (R : ℂ → ℂ)
      (S₀ : Set ℂ), ArcPerDecomp parabPair.moment 𝒟 r φ ρ a b R S₀ :=
  arcPerDecomp_of_divClass parabPair fun _ => Or.inr (Or.inr (Or.inr divTerm_parab))

end SemialgMoments.ArithVar.ArcPer
