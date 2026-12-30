module

public import SemialgMoments.New.ArithVarLerayPer
public import SemialgMoments.New.ArithVarLerayExt
public import SemialgMoments.New.CurveContourGlue

/-!
# The periods form a local system off a finite set

`germSystem_perSys`: if the datum is good off a finite set, `PerSys 𝒟` is a `GermSystem` on the
good set: every element at a point `s` of a small disc around a good point extends analytically
to the whole disc, staying in the system (local triviality: `exists_fam_ext`; holomorphy of
periods: `analyticAt_perC`; independence of the representative: `perC_eventuallyEq_of_fam`).
-/

@[expose] public section
noncomputable section

open Filter Topology Set Metric Polynomial unitInterval Problem26
open OAI.NumberTheory.Transcendence

namespace SemialgMoments.ArithVar.Leray

open SemialgMoments.OneVar SemialgMoments.Monodromy SemialgMoments.ArithVar.Two

variable {𝒟 : PerDatum}

theorem isOpen_good (hfin : {z | ¬ 𝒟.Good z}.Finite) : IsOpen {z | 𝒟.Good z} := by
  have : {z | 𝒟.Good z} = {z | ¬ 𝒟.Good z}ᶜ := by ext; simp
  rw [this]; exact hfin.isClosed.isOpen_compl

/-- **The local system of periods.** -/
theorem germSystem_perSys (hfin : {z | ¬ 𝒟.Good z}.Finite) :
    GermSystem {z | 𝒟.Good z} (PerSys 𝒟) where
  congr h e := h.congr e
  zero s := perSys_zero s
  add h h' := h.add h'
  neg h := h.neg
  loc s₀ hs₀ := by
    have hΩo := isOpen_good hfin
    obtain ⟨r₁, hr₁, hext⟩ := exists_fam_ext (𝒟 := 𝒟) (hΩo.mem_nhds hs₀)
    obtain ⟨r₂, hr₂, hr₂Ω⟩ := Metric.isOpen_iff.1 hΩo s₀ hs₀
    set r := min r₁ r₂ with hr
    have hr0 : 0 < r := lt_min hr₁ hr₂
    have hbΩ : ∀ z ∈ ball s₀ r, 𝒟.Good z := fun z hz =>
      hr₂Ω (ball_subset_ball (min_le_right _ _) hz)
    have hbr₁ : ball s₀ r ⊆ ball s₀ r₁ := ball_subset_ball (min_le_left _ _)
    refine ⟨r, hr0, fun s hs g hg => ?_⟩
    unfold PerSys at hg
    suffices H : ∀ G : Germ (𝓝 s) ℂ, G ∈ AddSubgroup.closure (perGerms 𝒟 s) →
        ∀ g : ℂ → ℂ, (g : Germ (𝓝 s) ℂ) = G → ∃ g', AnalyticOnNhd ℂ g' (ball s₀ r) ∧
          g' =ᶠ[𝓝 s] g ∧ ∀ s' ∈ ball s₀ r, PerSys 𝒟 s' g' from H _ hg g rfl
    intro G hG
    induction hG using AddSubgroup.closure_induction with
    | mem G hG =>
      obtain ⟨U, hU, γ, hγ, rfl⟩ := hG
      intro g hgG
      have e := Germ.coe_eq.1 hgG
      have hsU : s ∈ U := mem_of_mem_nhds hU
      have hcont : Continuous (γ s) :=
        hγ.cont.comp_continuous (f := fun τ : I => (s, τ)) (by fun_prop)
          fun τ => ⟨hsU, mem_univ _⟩
      obtain ⟨γ', hγ', hγ's⟩ := hext s (hbr₁ hs) (γ s) hcont (hγ.curve s hsU) (hγ.avoid s hsU)
        (hγ.end0 s hsU) (hγ.end1 s hsU)
      have hγ'r : IsFam 𝒟 (ball s₀ r) γ' := hγ'.mono hbr₁
      refine ⟨fun z => twoPiI * perC 𝒟 z (γ' z), fun z hz => ?_, ?_, fun s' hs' =>
        perSys_of_fam (isOpen_ball.mem_nhds hs') hγ'r⟩
      · exact analyticAt_const.mul
          (analyticAt_perC (isOpen_ball.mem_nhds hz) hbΩ hγ'r)
      · set U' := U ∩ ball s₀ r with hU'
        have hU'n : U' ∈ 𝓝 s := inter_mem hU (isOpen_ball.mem_nhds hs)
        have h1 := perC_eventuallyEq_of_fam (U := U') ⟨hsU, hs⟩
          (fun z hz => hbΩ z hz.2) (hγ.mono inter_subset_left) (hγ'r.mono inter_subset_right)
          hγ's.symm
        rw [nhdsWithin_eq_nhds.2 hU'n] at h1
        filter_upwards [h1, e] with z h1 h2
        rw [h2, h1]
    | zero =>
      intro g hgG
      have e : g =ᶠ[𝓝 s] fun _ => (0 : ℂ) := Germ.coe_eq.1 hgG
      exact ⟨fun _ => 0, fun _ _ => analyticAt_const, e.symm, fun s' _ => perSys_zero s'⟩
    | add G₁ G₂ _ _ ih₁ ih₂ =>
      intro g hgG
      induction G₁ using Germ.inductionOn with | h g₁ =>
      induction G₂ using Germ.inductionOn with | h g₂ =>
      have e : g =ᶠ[𝓝 s] fun z => g₁ z + g₂ z := Germ.coe_eq.1 hgG
      obtain ⟨h₁, a₁, e₁, m₁⟩ := ih₁ g₁ rfl
      obtain ⟨h₂, a₂, e₂, m₂⟩ := ih₂ g₂ rfl
      refine ⟨fun z => h₁ z + h₂ z, fun z hz => (a₁ z hz).add (a₂ z hz), ?_,
        fun s' hs' => (m₁ s' hs').add (m₂ s' hs')⟩
      filter_upwards [e, e₁, e₂] with z a b c
      rw [a, b, c]
    | neg G _ ih =>
      intro g hgG
      induction G using Germ.inductionOn with | h g₁ =>
      have e : g =ᶠ[𝓝 s] fun z => -g₁ z := Germ.coe_eq.1 hgG
      obtain ⟨h₁, a₁, e₁, m₁⟩ := ih g₁ rfl
      refine ⟨fun z => -h₁ z, fun z hz => (a₁ z hz).neg, ?_, fun s' hs' => (m₁ s' hs').neg⟩
      filter_upwards [e, e₁] with z a b
      rw [a, b]

end SemialgMoments.ArithVar.Leray
