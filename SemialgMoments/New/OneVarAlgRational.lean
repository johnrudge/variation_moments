module

public import SemialgMoments.New.BranchBasePoint
public import SemialgMoments.New.OneVarAlgLiouville

/-!
# A loop-invariant algebraic germ is rational

`exists_rational_of_loop_invariant`: let `S` be finite and `g` a germ at `t₀ ∉ S` that continues
along every path avoiding `S`, returns to itself along every loop avoiding `S`, and satisfies a
non-trivial polynomial relation `P(z, g z) = 0`.  Then `g` is a rational function.

The continuations define a holomorphic function on `ℂ ∖ S` satisfying the same relation, and
`exists_rational_of_algebraic_off_finite` (removable singularities and Liouville) applies.
-/

@[expose] public section
noncomputable section

open Filter Topology unitInterval Polynomial

namespace SemialgMoments.OneVar

open Monodromy BranchClaim

/-- A polynomial relation is preserved by continuation. -/
theorem isContinuation_polyRel {γ : I → ℂ} {F : I → ℂ → ℂ} (hF : IsContinuation γ F)
    (P : ℂ[X][X]) :
    IsContinuation γ (fun s y => (P.map (evalRingHom y)).eval (F s y)) where
  analyticAt t := by
    have e : (fun y => (P.map (evalRingHom y)).eval (F t y)) = fun y =>
        ∑ i ∈ Finset.range (P.natDegree + 1), (P.coeff i).eval y * F t y ^ i := by
      funext y
      rw [eval_map, eval₂_eq_sum_range]
      rfl
    rw [e]
    exact Finset.analyticAt_fun_sum _ fun i _ =>
      ((Polynomial.differentiable _).analyticAt _).mul ((hF.analyticAt t).pow i)
  locally_eq t := by
    filter_upwards [hF.locally_eq t] with s hs
    filter_upwards [hs] with y hy
    rw [hy]

theorem exists_path_avoiding {S : Set ℂ} (hS : S.Finite) {a b : ℂ} (ha : a ∉ S) (hb : b ∉ S) :
    ∃ γ : Path a b, ∀ s, γ s ∉ S := by
  obtain ⟨γ', -, hav⟩ := exists_path_near_avoiding (PathConnectedSpace.somePath a b) hS ha hb
    one_pos
  exact ⟨γ', hav⟩

/-- **A loop-invariant algebraic germ is rational.** -/
theorem exists_rational_of_loop_invariant {S : Set ℂ} (hS : S.Finite) {t₀ : ℂ} (ht₀ : t₀ ∉ S)
    {g : ℂ → ℂ}
    (hpath : ∀ (z : ℂ) (γ : Path t₀ z), (∀ s, γ s ∉ S) →
      ∃ h : GermAt z, PCont γ (g : GermAt t₀) h)
    (hinv : ∀ γ : Loop S t₀, Cont γ.1 (g : GermAt t₀) (g : GermAt t₀))
    {P : ℂ[X][X]} (hP : P ≠ 0)
    (hroot : ∀ᶠ z in 𝓝 t₀, (P.map (evalRingHom z)).eval (g z) = 0) :
    ∃ A B : ℂ[X], B ≠ 0 ∧ ∀ᶠ z in 𝓝 t₀, B.eval z * g z = A.eval z := by
  classical
  have hSo : IsOpen Sᶜ := hS.isClosed.isOpen_compl
  -- choice of paths and continuations
  have hex : ∀ z : ℂ, z ∉ S → ∃ (γ : Path t₀ z) (F : I → ℂ → ℂ), (∀ s, γ s ∉ S) ∧
      IsContinuation γ F ∧ ((F 0 : ℂ → ℂ) : GermAt t₀) = (g : GermAt t₀) := by
    intro z hz
    obtain ⟨γ, hγ⟩ := exists_path_avoiding hS ht₀ hz
    obtain ⟨h, F, hF, h0, -⟩ := hpath z γ hγ
    exact ⟨γ, F, hγ, hF, h0⟩
  choose γc Fc hγc hFc hFc0 using hex
  let f : ℂ → ℂ := fun z => if hz : z ∉ S then Fc z hz 1 z else 0
  -- local constancy
  have hloc : ∀ (z : ℂ) (hz : z ∉ S), AnalyticAt ℂ (Fc z hz 1) z ∧ f =ᶠ[𝓝 z] Fc z hz 1 := by
    intro z hz
    have han : AnalyticAt ℂ (Fc z hz 1) z := by
      have := (hFc z hz).analyticAt 1
      rwa [(γc z hz).target] at this
    refine ⟨han, ?_⟩
    obtain ⟨ρ, hρ, hball⟩ := han.exists_ball_analyticOnNhd
    obtain ⟨ρ', hρ', hball'⟩ := Metric.isOpen_iff.1 hSo z hz
    set δ := min ρ ρ' with hδ
    have hδ0 : 0 < δ := lt_min hρ hρ'
    refine mem_of_superset (Metric.ball_mem_nhds z hδ0) fun z' hz' => ?_
    have hz'S : z' ∉ S := hball' (Metric.ball_subset_ball (min_le_right _ _) hz')
    have hj : JoinedIn (Metric.ball z δ) z z' :=
      ((convex_ball z δ).isPathConnected ⟨z, Metric.mem_ball_self hδ0⟩).joinedIn _
        (Metric.mem_ball_self hδ0) _ hz'
    set sg := hj.somePath with hsg
    have hsgmem : ∀ s, sg s ∈ Metric.ball z δ := hj.somePath_mem
    have hsgS : ∀ s, sg s ∉ S := fun s =>
      hball' (Metric.ball_subset_ball (min_le_right _ _) (hsgmem s))
    have hsgan : ∀ s, AnalyticAt ℂ (Fc z hz 1) (sg s) := fun s =>
      hball _ (Metric.ball_subset_ball (min_le_left _ _) (hsgmem s))
    -- continuation along `γ_z · sg`
    have hav1 : ∀ s, ((γc z hz).trans sg) s ∉ S := by
      intro s
      rw [Path.trans_apply]
      split_ifs
      · exact hγc z hz _
      · exact hsgS _
    obtain ⟨k, hk⟩ := hpath z' ((γc z hz).trans sg) hav1
    obtain ⟨h₁, H1, H2⟩ := hk.split
    have e1 : h₁ = ((Fc z hz 1 : ℂ → ℂ) : GermAt z) :=
      H1.unique ⟨Fc z hz, hFc z hz, hFc0 z hz, rfl⟩
    rw [e1] at H2
    have e2 : k = ((Fc z hz 1 : ℂ → ℂ) : GermAt z') := H2.unique (PCont.of_analytic sg hsgan)
    -- the loop `γ_z · sg · γ_{z'}⁻¹`
    let L : Loop S t₀ := ⟨((γc z hz).trans sg).trans (γc z' hz'S).symm, by
      intro s
      rw [Path.trans_apply]
      split_ifs
      · exact hav1 _
      · exact symm_avoid (hγc z' hz'S) _⟩
    obtain ⟨k', K1, K2⟩ := PCont.split (cont_iff_pCont.1 (hinv L))
    have e3 : k' = k := K1.unique hk
    rw [e3, e2] at K2
    have K3 : PCont (γc z' hz'S) (g : GermAt t₀) ((Fc z hz 1 : ℂ → ℂ) : GermAt z') := K2.of_symm
    have e4 := K3.unique ⟨Fc z' hz'S, hFc z' hz'S, hFc0 z' hz'S, rfl⟩
    have e5 : Fc z hz 1 =ᶠ[𝓝 z'] Fc z' hz'S 1 := Germ.coe_eq.1 e4
    change f z' = Fc z hz 1 z'
    simp only [f, dite_eq_left hz'S]
    exact e5.self_of_nhds.symm
  -- the relation
  have hrel : ∀ z, z ∉ S → (P.map (evalRingHom z)).eval (f z) = 0 := by
    intro z hz
    have h1 := isContinuation_polyRel (hFc z hz) P
    have h0 : (fun y => (P.map (evalRingHom y)).eval (Fc z hz 0 y)) =ᶠ[𝓝 (γc z hz 0)]
        (fun _ => (0 : ℂ)) := by
      rw [(γc z hz).source]
      filter_upwards [hroot, Germ.coe_eq.1 (hFc0 z hz)] with y hy hy'
      rw [hy', hy]
    have h2 := h1.eventuallyEq (γc z hz).continuous
      (isContinuation_const (f := fun _ => (0 : ℂ)) fun _ => analyticAt_const) (t₀ := 0) h0 1
    rw [(γc z hz).target] at h2
    have h3 := h2.self_of_nhds
    rw [(hloc z hz).2.self_of_nhds]
    exact h3
  obtain ⟨A, B, hB, hAB⟩ := exists_rational_of_algebraic_off_finite hS
    (fun z hz => ((hloc z hz).1.congr (hloc z hz).2.symm)) hP hrel
  refine ⟨A, B, hB, ?_⟩
  -- near `t₀`, `f = g`
  have e6 : ((Fc t₀ ht₀ 1 : ℂ → ℂ) : GermAt t₀) = (g : GermAt t₀) :=
    (show Cont (γc t₀ ht₀) (g : GermAt t₀) _ from ⟨Fc t₀ ht₀, hFc t₀ ht₀, hFc0 t₀ ht₀, rfl⟩).unique
      (hinv ⟨γc t₀ ht₀, hγc t₀ ht₀⟩)
  filter_upwards [(hloc t₀ ht₀).2, Germ.coe_eq.1 e6, hSo.mem_nhds ht₀] with z hz1 hz2 hzS
  rw [← hz2, ← hz1]
  exact hAB z hzS

end SemialgMoments.OneVar

end
end

#print axioms SemialgMoments.OneVar.exists_rational_of_loop_invariant
