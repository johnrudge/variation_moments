module

public import SemialgMoments.Families.ThmEInput
public import SemialgMoments.Families.LatticePt
public import SemialgMoments.Families.MG1
public import SemialgMoments.ThmE.Mom1.RootGerms

/-!
# Lemma lattice: reduction to pointwise finiteness of branch values

`latticeHyp_of_ptFin`: `LatticeHyp` holds as soon as every presentation has a branch system
(as in `pres_branch`) whose values at all but countably many points span a finite dimensional
`ℚ`-space (`PtFinBranch`).

Proof. Every monodromy image of the germ is a germ in the Nilsson ring whose representative is
a branch at the points near the base point (`IsContinuation.branch_punctured`). On a disc about
the base point these germs extend to holomorphic functions, which are branches on the punctured
disc (`BranchSys.spread_punctured`). Their values at a point lie in the span of the branch
values there, so `fd_restrict_of_pointwise` applies, and rational relations on the disc give
relations between the germs.
-/

@[expose] public section
noncomputable section

open Filter Topology Set Metric Complex
open scoped Classical PowerSeries

namespace SemialgMoments.ThmE.Analytic

open SemialgMoments.Monodromy SemialgMoments.ArithVar SemialgMoments.ArithVar.VarN
  SemialgMoments.PSEval SemialgMoments.MG SemialgMoments.LatticePt

namespace LatticeRed

/-- Rational relations transfer finiteness. -/
theorem fd_of_relations {ι V W : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup W]
    [Module ℚ W] (v : ι → V) (w : ι → W)
    (h : ∀ l : ι →₀ ℚ, Finsupp.linearCombination ℚ w l = 0 →
      Finsupp.linearCombination ℚ v l = 0)
    (hw : FiniteDimensional ℚ (Submodule.span ℚ (range w))) :
    FiniteDimensional ℚ (Submodule.span ℚ (range v)) := by
  have hker : LinearMap.ker (Finsupp.linearCombination ℚ w) ≤
      LinearMap.ker (Finsupp.linearCombination ℚ v) := fun l hl => h l hl
  let L := (LinearMap.ker (Finsupp.linearCombination ℚ w)).liftQ
    (Finsupp.linearCombination ℚ v) hker
  rw [← Finsupp.range_linearCombination] at hw
  haveI : FiniteDimensional ℚ ((ι →₀ ℚ) ⧸ LinearMap.ker (Finsupp.linearCombination ℚ w)) :=
    LinearEquiv.finiteDimensional (LinearMap.quotKerEquivRange _).symm
  have hrange : LinearMap.range L = Submodule.span ℚ (range v) := by
    rw [Submodule.range_liftQ, Finsupp.range_linearCombination]
  rw [← hrange]
  exact LinearMap.finiteDimensional_range L

/-- A disc minus a countable set is uncountable. -/
theorem not_countable_ball_diff {c : ℂ} {r : ℝ} (hr : 0 < r) {E : Set ℂ} (hE : E.Countable) :
    ¬ (ball c r \ E).Countable := by
  intro h
  have hb : (ball c r).Countable := (h.union hE).mono fun z hz => by
    by_cases hzE : z ∈ E
    · exact Or.inr hzE
    · exact Or.inl ⟨hz, hzE⟩
  exact (measure_ball_pos MeasureTheory.volume c hr).ne' (hb.measure_zero _)

/-- An absolutely convergent series is holomorphic on its disc. -/
theorem analyticOnNhd_eval {f : ℂ⟦X⟧} {ρ : ℝ} (hρ : 0 < ρ) (hf : AbsConv f ρ) :
    AnalyticOnNhd ℂ (eval f) (ball 0 ρ) := by
  obtain ⟨C, hC⟩ := gbnd_of_absConv hρ hf
  have hd : DifferentiableOn ℂ (eval f) (ball 0 ρ) := by
    intro y hy
    rw [mem_ball_zero_iff] at hy
    obtain ⟨r, hr1, hr2⟩ := exists_between hy
    have hr : 0 < r := lt_of_le_of_lt (norm_nonneg _) hr1
    exact (hC.hasDerivAt (inv_nonneg.2 hρ.le) hr
      (by rw [mul_inv_lt_iff₀ hρ, one_mul]; exact hr2) hr1).differentiableAt.differentiableWithinAt
  exact hd.analyticOnNhd isOpen_ball

/-- A branch system whose values span finite dimensional spaces off a countable set. -/
def PtFinBranch (M : ℕ → ℂ) : Prop :=
  ∃ (S' : Set ℂ) (B : ℂ → (ℂ → ℂ) → Prop), S'.Finite ∧ BranchSys S'ᶜ B ∧
    (∀ᶠ t in 𝓝[≠] (0 : ℂ), B t (fun z => ∑' m, M m * z ^ m)) ∧
    ∃ E : Set ℂ, E.Countable ∧ ∀ t ∉ E,
      FiniteDimensional ℚ (Submodule.span ℚ {v : ℂ | ∃ f, B t f ∧ f t = v})

/-- **Lemma lattice** for any Nilsson germ which is the germ of the generating function. -/
theorem lattice_of_ptFin' {S : Set ℂ} (hS : S.Finite) {t₀ : ℂ} (ht₀ : t₀ ∉ S) {ρ : ℝ}
    (hρ : ‖t₀‖ < ρ) {M : ℕ → ℂ} (hAC : AbsConv (PowerSeries.mk M) ρ) (x : NR t₀ hS)
    (hx : rep (x : O S t₀) =ᶠ[𝓝 t₀] eval (PowerSeries.mk M))
    (hP : PtFinBranch M) :
    FiniteDimensional ℚ (Submodule.span ℚ (range fun γ : Γ S t₀ =>
      γ • algebraMap (NR t₀ hS) (FN (t₀ := t₀) hS) x)) := by
  obtain ⟨S', B, hS', hB, hseed, E, hE, hfin⟩ := hP
  set Good : NR t₀ hS → Prop := fun ψ => ∀ᶠ t in 𝓝[≠] t₀, B t (rep (ψ : O S t₀)) with hGood
  have hfinc : (S'ᶜ)ᶜ.Finite := by rw [compl_compl]; exact hS'
  -- the germ of the series is a branch near `t₀`
  have hbase : Good x := by
    have hspec := hx
    have hρ0 : 0 < ρ := lt_of_le_of_lt (norm_nonneg _) hρ
    have han := analyticOnNhd_eval hρ0 hAC
    have hser : eval (PowerSeries.mk M) = fun z => ∑' m, M m * z ^ m := by
      funext z; simp [eval, PowerSeries.coeff_mk]
    have hcont : IsContinuation (seg 0 t₀) (fun _ => eval (PowerSeries.mk M)) :=
      SemialgMoments.ThmE.Analytic.isContinuation_const fun t => han _ (by
        rw [mem_ball_zero_iff]
        have := seg_mem (a := 0) (b := t₀) (convex_closedBall (0 : ℂ) ‖t₀‖)
          (mem_closedBall_self (norm_nonneg _)) (mem_closedBall_zero_iff.2 le_rfl) t
        rw [mem_closedBall_zero_iff] at this
        exact lt_of_le_of_lt this hρ)
    have h0 : ∀ᶠ s in 𝓝[≠] ((seg 0 t₀) 0),
        B s ((fun _ => eval (PowerSeries.mk M)) (0 : unitInterval)) := by
      simp only [Path.source]; rw [hser]; exact hseed
    have h1 := VarN.IsContinuation.branch_punctured hB hfinc (seg 0 t₀).continuous hcont h0 1
    simp only [Path.target] at h1
    filter_upwards [h1, nhdsWithin_le_nhds hspec.eventuallyEq_nhds] with s hs hs'
    exact hB.congr hs hs'.symm
  -- continuation along a loop keeps branches
  have hstep : ∀ (γ : Loop S t₀) (ψ : NR t₀ hS), Good ψ → Good (contEquivN hS γ ψ) := by
    intro γ ψ hψ
    obtain ⟨hF, hF0⟩ := contFam_spec γ (ψ : O S t₀)
    have h0 : ∀ᶠ s in 𝓝[≠] (γ.1 0), B s (contFam γ (ψ : O S t₀) 0) := by
      simp only [Path.source]
      filter_upwards [hψ, nhdsWithin_le_nhds hF0.eventuallyEq_nhds] with s hs hs'
      exact hB.congr hs hs'.symm
    have h1 := VarN.IsContinuation.branch_punctured hB hfinc γ.1.continuous hF h0 1
    simp only [Path.target] at h1
    have hrep : rep ((contEquivN hS γ ψ : NR t₀ hS) : O S t₀) =ᶠ[𝓝 t₀]
        contFam γ (ψ : O S t₀) 1 := by
      show rep (contMap γ (ψ : O S t₀)) =ᶠ[𝓝 t₀] _
      exact rep_mk _
    filter_upwards [h1, nhdsWithin_le_nhds hrep.eventuallyEq_nhds] with s hs hs'
    exact hB.congr hs hs'.symm
  -- the orbit consists of good germs
  have horbit : ∀ g : Γ S t₀, ∀ ψ : NR t₀ hS, Good ψ → ∃ ψ' : NR t₀ hS, Good ψ' ∧
      g • algebraMap (NR t₀ hS) (FN (t₀ := t₀) hS) ψ = algebraMap _ _ ψ' := by
    intro g
    refine FreeGroup.induction_on g ?_ ?_ ?_ ?_
    · intro ψ hψ; exact ⟨ψ, hψ, one_smul _ _⟩
    · intro γ ψ hψ
      exact ⟨_, hstep γ ψ hψ, by rw [smul_of, contFieldN_algebraMap]⟩
    · intro γ _ ψ hψ
      refine ⟨(contEquivN hS γ).symm ψ, hstep γ.symm ψ hψ, ?_⟩
      apply MulAction.injective (FreeGroup.of γ)
      show FreeGroup.of γ • _ = FreeGroup.of γ • _
      rw [smul_inv_smul, smul_of, contFieldN_algebraMap, RingEquiv.apply_symm_apply]
    · intro g h hg hh ψ hψ
      obtain ⟨ψ₁, h1, e1⟩ := hh ψ hψ
      obtain ⟨ψ₂, h2, e2⟩ := hg ψ₁ h1
      exact ⟨ψ₂, h2, by rw [mul_smul, e1, e2]⟩
  -- a disc about `t₀`
  obtain ⟨r, hr, hball⟩ : ∃ r > 0, ∀ z ∈ ball t₀ r, z ∉ S ∧ (z ≠ t₀ → z ∉ S') := by
    have hF : ((S ∪ S') \ {t₀}).Finite := (hS.union hS').subset Set.sdiff_subset
    have hmem : t₀ ∈ ((S ∪ S') \ {t₀})ᶜ := by simp
    obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 hF.isClosed.isOpen_compl t₀ hmem
    refine ⟨r, hr, fun z hz => ?_⟩
    have := hsub hz
    simp only [mem_compl_iff, Set.mem_sdiff, mem_union, mem_singleton_iff, not_and, not_not] at this
    refine ⟨fun hzS => ?_, fun hne hzS' => hne (this (Or.inr hzS'))⟩
    by_cases hzt : z = t₀
    · exact ht₀ (hzt ▸ hzS)
    · exact hzt (this (Or.inl hzS))
  -- good germs extend to the disc as branches
  have hglob : ∀ ψ : NR t₀ hS, Good ψ → ∃ u : ℂ → ℂ, AnalyticOnNhd ℂ u (ball t₀ r) ∧
      u =ᶠ[𝓝 t₀] rep (ψ : O S t₀) ∧ ∀ t ∈ ball t₀ r \ {t₀}, B t u := by
    intro ψ hψ
    have hC : ContIn (ball t₀ r) t₀ (rep (ψ : O S t₀)) := fun x δ hδ =>
      (rep_cont (ψ : O S t₀)).2 x δ fun t => (hball _ (hδ t)).1
    obtain ⟨u, hu, hut, -⟩ := exists_global (convex_ball t₀ r) isOpen_ball (mem_ball_self hr) hC
    refine ⟨u, hu, hut, ?_⟩
    have hBu : ∀ᶠ t in 𝓝[≠] t₀, B t u := by
      filter_upwards [hψ, nhdsWithin_le_nhds hut.eventuallyEq_nhds] with s hs hs'
      exact hB.congr hs hs'.symm
    have hb : ball t₀ r ∈ 𝓝[≠] t₀ := mem_nhdsWithin_of_mem_nhds (ball_mem_nhds t₀ hr)
    obtain ⟨s₁, hBs, hsb, hsne⟩ := (hBu.and (Filter.inter_mem hb self_mem_nhdsWithin)).exists
    exact hB.spread_punctured hu (fun z hz hzS' => (hball z hz.1).2 hz.2 hzS') ⟨hsb, hsne⟩ hBs
  choose ψ hψG hψe using fun g : Γ S t₀ => horbit g _ hbase
  choose u hu hut huB using fun g => hglob (ψ g) (hψG g)
  -- finiteness on the disc
  have hW : FiniteDimensional ℚ
      (Submodule.span ℚ (range fun g => (ball t₀ r).domRestrict (u g))) := by
    refine fd_restrict_of_pointwise u hu (T := ball t₀ r \ ({t₀} ∪ E))
      (fun t ht => ht.1) (not_countable_ball_diff hr ((countable_singleton t₀).union hE))
      fun t ht => ?_
    have htE : t ∉ E := fun h => ht.2 (Or.inr h)
    have htt : t ∉ ({t₀} : Set ℂ) := fun h => ht.2 (Or.inl h)
    have := hfin t htE
    refine Submodule.finiteDimensional_of_le
      (S₂ := Submodule.span ℚ {v : ℂ | ∃ f, B t f ∧ f t = v}) (Submodule.span_mono ?_)
    rintro _ ⟨g, rfl⟩
    exact ⟨u g, huB g t ⟨ht.1, htt⟩, rfl⟩
  -- relations on the disc are relations between the germs
  refine fd_of_relations _ (fun g => (ball t₀ r).domRestrict (u g)) (fun l hl => ?_) hW
  rw [Finsupp.linearCombination_apply, Finsupp.sum] at hl ⊢
  simp only [hψe]
  set κ : ℂ →+* NR t₀ hS := (Mom1.polyNHom hS).comp Polynomial.C with hκdef
  set χ : NR t₀ hS := ∑ g ∈ l.support, κ (l g : ℂ) * ψ g with hχdef
  have hκ : ∀ a : ℚ, algebraMap (NR t₀ hS) (FN (t₀ := t₀) hS) (κ (a : ℂ)) =
      (a : FN (t₀ := t₀) hS) :=
    fun a => map_ratCast ((algebraMap (NR t₀ hS) (FN (t₀ := t₀) hS)).comp κ) a
  have hsum : ∑ g ∈ l.support, l g • algebraMap (NR t₀ hS) (FN (t₀ := t₀) hS) (ψ g) =
      algebraMap _ _ χ := by
    simp only [χ, map_sum, map_mul, hκ, Rat.smul_def]
  rw [hsum]
  set ι₀ : NR t₀ hS →+* Germ (𝓝 t₀) ℂ := (O S t₀).subtype.comp (NR t₀ hS).subtype with hι₀def
  have hι₀ : Function.Injective ι₀ := Subtype.val_injective.comp Subtype.val_injective
  have hψg : ∀ g, ι₀ (ψ g) = ((u g : ℂ → ℂ) : Germ (𝓝 t₀) ℂ) := fun g => by
    show ((ψ g : O S t₀) : Germ (𝓝 t₀) ℂ) = _
    rw [← rep_coe (ψ g : O S t₀)]
    exact Germ.coe_eq.2 (hut g).symm
  have hκg : ∀ c : ℂ, ι₀ (κ c) = ((fun _ : ℂ => c : ℂ → ℂ) : Germ (𝓝 t₀) ℂ) := fun c => by
    show ((fun z => (Polynomial.C c).eval z : ℂ → ℂ) : Germ (𝓝 t₀) ℂ) = _
    exact Germ.coe_eq.2 (Eventually.of_forall fun z => by simp)
  have hχ : ι₀ χ = 0 := by
    have e1 : ι₀ χ = Germ.coeRingHom (𝓝 t₀)
        (∑ g ∈ l.support, (fun _ : ℂ => (l g : ℂ)) * u g) := by
      rw [map_sum, map_sum]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [map_mul, map_mul, hψg, hκg]
      rfl
    rw [e1]
    refine (Germ.coe_eq.2 ?_).trans Germ.coe_zero
    filter_upwards [ball_mem_nhds t₀ hr] with z hz
    have := congrFun hl ⟨z, hz⟩
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply] at this
    simp only [Finset.sum_apply, Pi.mul_apply, Pi.zero_apply]
    rw [← this]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [Rat.smul_def]
    rfl
  have : χ = 0 := hι₀ (by rw [hχ, map_zero])
  rw [this, map_zero]

theorem lattice_of_ptFin {S : Set ℂ} (hS : S.Finite) {t₀ : ℂ} (ht₀ : t₀ ∉ S) {ρ : ℝ}
    (hρ : ‖t₀‖ < ρ) {M : ℕ → ℂ} (hMk : PowerSeries.mk M ∈ CR t₀ hS ρ hρ)
    (hP : PtFinBranch M) :
    FiniteDimensional ℚ (Submodule.span ℚ (range fun γ : Γ S t₀ =>
      γ • algebraMap (NR t₀ hS) (FN (t₀ := t₀) hS) (sumN hS hρ ⟨_, hMk⟩))) :=
  lattice_of_ptFin' hS ht₀ hρ hMk.1 _ (sumN_spec hS hρ ⟨_, hMk⟩) hP

/-- **Lemma lattice from pointwise finiteness of branch values.** -/
theorem latticeHyp_of_ptFin (h : ∀ n (M : ℕ → ℂ), HasPres n M → PtFinBranch M) :
    LatticeHyp := by
  intro S hS τ hτ hray h0 halg n M hM ρ hρ hMk
  exact lattice_of_ptFin hS (hray τ hτ le_rfl) hρ hMk (h n M hM)

end LatticeRed

end SemialgMoments.ThmE.Analytic
