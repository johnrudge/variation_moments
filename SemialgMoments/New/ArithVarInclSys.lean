module

public import SemialgMoments.New.ArithVarInclAdm
public import SemialgMoments.New.OneVarClaimStruct

/-!
# The local system of acquired terms of an arc decomposition

For an arc decomposition `Σ M_m t^m = R(t) + Σ_k momGen_k(t)` of a one-variable pair
(`OneVar.ArcDecomp`), this file packages the continuation theory of `New/CurveContour*.lean`
in the abstract form of `New/CurveContourGlue.lean`:

* `accSys p s g`: the germ of `g` at `s` is `Σ_k t⁻¹ g_k(t⁻¹)`, `g_k` being `2πi` times an integer
  combination of branches of the algebraic function `p_k(s, w) = 0` at `1/s`;
* `germSystem_accSys`: a local system of groups on `regLoc p = {s ≠ 0, 1/s regular for all p_k}`;
* `cutSet`: `0` and the inverses of the arcs, a null set (`volume_cutSet`);
* `jFun = R + Σ_k momGen_k`; `ArcDecomp.adm_loc`: at every point off the singular set, `jFun`
  has an admissible germ (a branch of `jFun` modulo `accSys p`).
-/

@[expose] public section
noncomputable section

open Filter Topology Metric Set Polynomial MeasureTheory

namespace SemialgMoments.ArithVar.Incl

open SemialgMoments.OneVar Monodromy

variable {K : ℕ}

/-- The local system of acquired terms. -/
def accSys (p : Fin K → ℂ[X][X]) (s : ℂ) (g : ℂ → ℂ) : Prop :=
  ∃ g' : Fin K → ℂ → ℂ, (∀ k, AlgZ (p k) twoPiI s⁻¹ (g' k)) ∧
    g =ᶠ[𝓝 s] fun t => ∑ k, t⁻¹ * g' k t⁻¹

/-- Points `s ≠ 0` with `1/s` regular for every `p_k`. -/
def regLoc (p : Fin K → ℂ[X][X]) : Set ℂ := {s | s ≠ 0 ∧ ∀ k, s⁻¹ ∈ Regular (p k)}

theorem germSystem_accSys (p : Fin K → ℂ[X][X]) : GermSystem (regLoc p) (accSys p) where
  congr := by
    rintro s g g'' ⟨g', hg', he⟩ e
    exact ⟨g', hg', e.symm.trans he⟩
  zero s := ⟨fun _ _ => 0, fun _ => AlgZ.zero, Eventually.of_forall fun t => by simp⟩
  add := by
    rintro s g₁ g₂ ⟨a, ha, hea⟩ ⟨b, hb, heb⟩
    refine ⟨fun k z => a k z + b k z, fun k => (ha k).add (hb k), ?_⟩
    filter_upwards [hea, heb] with t e1 e2
    rw [e1, e2, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  neg := by
    rintro s g ⟨a, ha, hea⟩
    refine ⟨fun k z => -a k z, fun k => (ha k).neg, ?_⟩
    filter_upwards [hea] with t e1
    rw [e1, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  loc s₀ hs₀ := by
    obtain ⟨h0, hreg⟩ := hs₀
    set B : ∀ k, LocalBranches (p k) s₀⁻¹ := fun k => localBranches (hreg k) with hB
    have hev : ∀ᶠ s in 𝓝 s₀, s ≠ 0 ∧ ∀ k, s⁻¹ ∈ ball s₀⁻¹ (B k).ε := by
      refine (continuousAt_id.eventually_ne h0).and ?_
      refine eventually_all.2 fun k => ?_
      exact (continuousAt_inv₀ h0).eventually (ball_mem_nhds _ (B k).pos)
    obtain ⟨r, hr, hrb⟩ := Metric.eventually_nhds_iff_ball.1 hev
    refine ⟨r, hr, fun s hs g hg => ?_⟩
    obtain ⟨g', hg', he⟩ := hg
    have hn : ∀ k, ∃ n : Fin (p k).natDegree → ℤ,
        g' k =ᶠ[𝓝 s⁻¹] fun z => twoPiI * ∑ j, (n j : ℂ) * (B k).φ j z :=
      fun k => (hg' k).exists_eq_sum (B k) ((hrb s hs).2 k)
    choose n hn using hn
    set h : Fin K → ℂ → ℂ := fun k z => twoPiI * ∑ j, (n k j : ℂ) * (B k).φ j z with hh
    refine ⟨fun t => ∑ k, t⁻¹ * h k t⁻¹, ?_, ?_, fun s' hs' =>
      ⟨h, fun k => algZ_sum (B k) twoPiI (n k) ((hrb s' hs').2 k), EventuallyEq.rfl⟩⟩
    · intro t ht
      have ht0 := (hrb t ht).1
      refine Finset.analyticAt_fun_sum _ fun k _ => (analyticAt_inv ht0).mul ?_
      refine AnalyticAt.comp (g := h k) (f := Inv.inv) ?_ (analyticAt_inv ht0)
      have hb := (hrb t ht).2 k
      exact analyticAt_const.mul
        (Finset.analyticAt_fun_sum _ fun j _ => analyticAt_const.mul ((B k).analytic j _ hb))
    · have hs0 := (hrb s hs).1
      have hinv : ∀ k, ∀ᶠ t in 𝓝 s, g' k t⁻¹ = h k t⁻¹ := fun k =>
        (continuousAt_inv₀ hs0).eventually (hn k)
      filter_upwards [he, eventually_all.2 hinv] with t e1 e2
      rw [e1]
      exact (Finset.sum_congr rfl fun k _ => by rw [e2 k]).symm

/-- The cut: `0` and the inverses of the arcs. -/
def cutSet (φ : Fin K → ℂ → ℂ) (a b : Fin K → ℝ) : Set ℂ :=
  {s | s = 0 ∨ ∃ k, s⁻¹ ∈ arc (φ k) (a k) (b k)}

/-- The single-valued function `R + Σ_k momGen_k` (the moment series inside the disc). -/
def jFun (φ ρ : Fin K → ℂ → ℂ) (a b : Fin K → ℝ) (R : ℂ → ℂ) : ℂ → ℂ :=
  fun t => R t + ∑ k, momGen (φ k) (ρ k) (a k) (b k) t

variable {φ ρ : Fin K → ℂ → ℂ} {a b : Fin K → ℝ} {p : Fin K → ℂ[X][X]}

theorem volume_cutSet (H : ∀ k, ArcData (φ k) (ρ k) (a k) (b k) (p k)) :
    volume (cutSet φ a b) = 0 := by
  have hsub : cutSet φ a b ⊆ {0} ∪ ⋃ k, Inv.inv '' (arc (φ k) (a k) (b k) \ {0}) := by
    rintro s (h | ⟨k, hk⟩)
    · exact Or.inl h
    · by_cases hs : s = 0
      · exact Or.inl hs
      · refine Or.inr (mem_iUnion.2 ⟨k, s⁻¹, ⟨hk, by simpa using hs⟩, inv_inv s⟩)
  refine measure_mono_null hsub (measure_union_null (measure_singleton _)
    (measure_iUnion_null fun k => ?_))
  refine addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume ?_
    (measure_mono_null sdiff_subset (H k).volume_arc)
  intro x hx
  have hx0 : x ≠ 0 := hx.2
  exact ((differentiableAt_inv (𝕜 := ℂ) hx0).restrictScalars ℝ).differentiableWithinAt

theorem frequently_notMem_cutSet (H : ∀ k, ArcData (φ k) (ρ k) (a k) (b k) (p k)) (s : ℂ) :
    ∃ᶠ s' in 𝓝 s, s' ∉ cutSet φ a b := by
  intro h
  have h' : cutSet φ a b ∈ 𝓝 s := by
    filter_upwards [h] with z hz using not_not.1 hz
  exact (Measure.measure_pos_of_mem_nhds volume h').ne' (volume_cutSet H)

/-- At a non-exceptional point, `jFun` is admissible modulo `accSys`. -/
theorem adm_jFun (H : ∀ k, ArcData (φ k) (ρ k) (a k) (b k) (p k)) {R : ℂ → ℂ} {s : ℂ}
    (hR : AnalyticAt ℂ R s) (hs : s ≠ 0) (hE : ∀ k, s⁻¹ ∉ excSet (φ k) (a k) (b k) (p k)) :
    ∃ f, Adm (accSys p) (cutSet φ a b) (jFun φ ρ a b R) s f := by
  choose f hf using fun k => (H k).cau_adm (hE k)
  refine ⟨fun t => R t + ∑ k, t⁻¹ * f k t⁻¹, ?_, ?_⟩
  · exact hR.add (Finset.analyticAt_fun_sum _ fun k _ => (analyticAt_inv hs).mul
      (AnalyticAt.comp (g := f k) (f := Inv.inv) (hf k).1 (analyticAt_inv hs)))
  · have h1 : ∀ k, ∀ᶠ s' in 𝓝 s, s'⁻¹ ∉ arc (φ k) (a k) (b k) → ∃ g, AlgZ (p k) twoPiI s'⁻¹ g ∧
        cau (φ k) (ρ k) (a k) (b k) =ᶠ[𝓝 s'⁻¹] fun z => f k z + g z :=
      fun k => (continuousAt_inv₀ hs).eventually (hf k).2
    filter_upwards [eventually_all.2 h1] with s' hs' hC
    have hC0 : s' ≠ 0 := fun h => hC (Or.inl h)
    have hCk : ∀ k, s'⁻¹ ∉ arc (φ k) (a k) (b k) := fun k h => hC (Or.inr ⟨k, h⟩)
    choose g hg hcau using fun k => hs' k (hCk k)
    refine ⟨fun t => ∑ k, t⁻¹ * g k t⁻¹, ⟨g, hg, EventuallyEq.rfl⟩, ?_⟩
    have h2 : ∀ k, ∀ᶠ t in 𝓝 s', cau (φ k) (ρ k) (a k) (b k) t⁻¹ = f k t⁻¹ + g k t⁻¹ :=
      fun k => (continuousAt_inv₀ hC0).eventually (hcau k)
    filter_upwards [eventually_all.2 h2, continuousAt_id.eventually_ne hC0] with t ht ht0
    change R t + ∑ k, momGen (φ k) (ρ k) (a k) (b k) t =
      (R t + ∑ k, t⁻¹ * f k t⁻¹) + ∑ k, t⁻¹ * g k t⁻¹
    rw [add_assoc, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [momGen_eq (φ k) (ρ k) (a k) (b k) (show t ≠ 0 from ht0), ht k]
    ring

variable {M : ℕ → ℂ} {r : ℝ} {R : ℂ → ℂ} {S₀ : Set ℂ}

/-- The local system on the complement of the singular set. -/
theorem ArcDecomp.germSystem (_D : ArcDecomp M r φ ρ a b p R S₀) :
    GermSystem (ArcDecomp.singSet φ a b p S₀)ᶜ (accSys p) :=
  (germSystem_accSys p).mono fun _ hs =>
    ⟨ne_zero_of_notMem_singSet hs, regular_of_notMem_singSet hs⟩

/-- Off the singular set, `jFun` has an admissible germ. -/
theorem ArcDecomp.adm_loc (D : ArcDecomp M r φ ρ a b p R S₀) {s : ℂ}
    (hs : s ∈ (ArcDecomp.singSet φ a b p S₀)ᶜ) :
    ∃ f, Adm (accSys p) (cutSet φ a b) (jFun φ ρ a b R) s f := by
  have hs' : s ∉ ArcDecomp.singSet φ a b p S₀ := hs
  have hS₀ : s ∉ S₀ := fun h => hs' (Or.inl (Or.inr h))
  have hE : ∀ k, s⁻¹ ∉ excSet (φ k) (a k) (b k) (p k) := fun k h =>
    hs' (Or.inr (mem_iUnion.2 ⟨k, ⟨s⁻¹, h, inv_inv s⟩⟩))
  exact adm_jFun D.arcData (D.analytic_R s hS₀) (ne_zero_of_notMem_singSet hs') hE

end SemialgMoments.ArithVar.Incl
