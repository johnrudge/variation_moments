module

public import SemialgMoments.New.OneVarAlgDescent
public import SemialgMoments.New.OneVarAlgRational

/-!
# The ratio of two semi-invariant algebraic germs is in `ℚ̄(t)`

`exists_qbar_ratio_of_semi_invariant`: let `n, m` be holomorphic germs at `t₀`, algebraic over
`ℚ̄[t]`, continuable along every path avoiding the finite set `S`, and multiplied by a common
constant `χ(γ)` along every loop `γ` avoiding `S`.  Then `n / m ∈ ℚ̄(t)`.

`χ(γ)` is a root of unity of order `≤ deg P` (`P` a relation for `m`), so with `N = (deg P)!` the
germs `m^N` and `n m^{N-1}` are loop-invariant, hence rational
(`exists_rational_of_loop_invariant`); the descent to `ℚ̄` is `exists_qbar_rational`.
-/

@[expose] public section
noncomputable section

open Filter Topology unitInterval Polynomial Problem26

namespace SemialgMoments.OneVar

open Monodromy BranchClaim

theorem eventually_of_punctured {f : ℂ → ℂ} {z₀ : ℂ} (hf : AnalyticAt ℂ f z₀)
    (h : ∀ᶠ z in 𝓝[≠] z₀, f z = 0) : ∀ᶠ z in 𝓝 z₀, f z = 0 :=
  hf.frequently_zero_iff_eventually_zero.1 h.frequently

theorem isContinuation_mul {γ : I → ℂ} {F G : I → ℂ → ℂ} (hF : IsContinuation γ F)
    (hG : IsContinuation γ G) : IsContinuation γ (fun s y => F s y * G s y) where
  analyticAt t := (hF.analyticAt t).mul (hG.analyticAt t)
  locally_eq t := by
    filter_upwards [hF.locally_eq t, hG.locally_eq t] with s h1 h2
    filter_upwards [h1, h2] with y e1 e2
    rw [e1, e2]

theorem isContinuation_pow {γ : I → ℂ} {F : I → ℂ → ℂ} (hF : IsContinuation γ F) (N : ℕ) :
    IsContinuation γ (fun s y => F s y ^ N) where
  analyticAt t := (hF.analyticAt t).pow N
  locally_eq t := by
    filter_upwards [hF.locally_eq t] with s h1
    filter_upwards [h1] with y e1
    rw [e1]

/-- A complex polynomial relation for a holomorphic algebraic germ. -/
theorem AlgAt.exists_complex_rel {z₀ : ℂ} {f : ℂ → ℂ} (h : AlgAt z₀ f) (hf : AnalyticAt ℂ f z₀) :
    ∃ P : ℂ[X][X], P ≠ 0 ∧ ∀ᶠ z in 𝓝 z₀, (P.map (evalRingHom z)).eval (f z) = 0 := by
  obtain ⟨P, hP0, hP⟩ := algAt_iff.1 h
  refine ⟨P.map (mapRingHom (algebraMap KZ.Qbar ℂ)), fun h0 => hP0 ?_, ?_⟩
  · have hinj : Function.Injective (mapRingHom (algebraMap KZ.Qbar ℂ)) :=
      Polynomial.map_injective _ (algebraMap KZ.Qbar ℂ).injective
    exact (Polynomial.map_eq_zero_iff hinj).1 h0
  · have := eventually_of_punctured (analyticAt_bev P hf) hP
    filter_upwards [this] with z hz
    rw [bev_lift]; exact hz

/-- A polynomial relation is preserved by continuation along a loop. -/
theorem cont_polyRel {t₀ : ℂ} {γ : Path t₀ t₀} {f h : ℂ → ℂ}
    (H : Cont γ (f : GermAt t₀) (h : GermAt t₀)) (P : ℂ[X][X])
    (hf : ∀ᶠ z in 𝓝 t₀, (P.map (evalRingHom z)).eval (f z) = 0) :
    ∀ᶠ z in 𝓝 t₀, (P.map (evalRingHom z)).eval (h z) = 0 := by
  obtain ⟨F, hF, h0, h1⟩ := H
  have hc := isContinuation_polyRel hF P
  have e0 : (fun y => (P.map (evalRingHom y)).eval (F 0 y)) =ᶠ[𝓝 (γ 0)] (fun _ => (0 : ℂ)) := by
    rw [γ.source]
    filter_upwards [hf, Germ.coe_eq.1 h0] with y hy hy'
    rw [hy', hy]
  have h2 := hc.eventuallyEq γ.continuous
    (isContinuation_const (f := fun _ => (0 : ℂ)) fun _ => analyticAt_const) (t₀ := 0) e0 1
  rw [γ.target] at h2
  filter_upwards [h2, Germ.coe_eq.1 h1] with y hy hy'
  rw [← hy']; exact hy

/-- **The ratio of two semi-invariant algebraic germs is in `ℚ̄(t)`.** -/
theorem exists_qbar_ratio_of_semi_invariant {S : Set ℂ} (hS : S.Finite) {t₀ : ℂ} (ht₀ : t₀ ∉ S)
    {n m : ℂ → ℂ} (hn : AnalyticAt ℂ n t₀) (hm : AnalyticAt ℂ m t₀)
    (hm0 : ¬ ∀ᶠ z in 𝓝 t₀, m z = 0) (hna : AlgAt t₀ n) (hma : AlgAt t₀ m)
    (hpath : ∀ (z : ℂ) (γ : Path t₀ z), (∀ s, γ s ∉ S) → ∃ Fn Fm : I → ℂ → ℂ,
      IsContinuation γ Fn ∧ IsContinuation γ Fm ∧ Fn 0 =ᶠ[𝓝 t₀] n ∧ Fm 0 =ᶠ[𝓝 t₀] m)
    (hloop : ∀ γ : Loop S t₀, ∃ χ : ℂ, Cont γ.1 (n : GermAt t₀) (χ • (n : GermAt t₀)) ∧
      Cont γ.1 (m : GermAt t₀) (χ • (m : GermAt t₀))) :
    ∃ E B : ℂ[X], (∀ i, E.coeff i ∈ KZ.Qbar) ∧ (∀ i, B.coeff i ∈ KZ.Qbar) ∧ B ≠ 0 ∧
      ∀ᶠ z in 𝓝 t₀, E.eval z * m z = B.eval z * n z := by
  classical
  have hmne : ∀ᶠ z in 𝓝[≠] t₀, m z ≠ 0 := by
    rcases hm.eventually_eq_zero_or_eventually_ne_zero with h | h
    · exact absurd h hm0
    · exact h
  have hmg : ((m : ℂ → ℂ) : GermAt t₀) ≠ 0 := fun h => hm0 (Germ.coe_eq.1 h)
  have hsmul : ∀ c c' : ℂ, c • (m : GermAt t₀) = c' • (m : GermAt t₀) → c = c' := by
    intro c c' h
    by_contra hne
    apply hm0
    have h1 : (fun z => c * m z) =ᶠ[𝓝 t₀] fun z => c' * m z := Germ.coe_eq.1 h
    filter_upwards [h1] with z hz
    have : (c - c') * m z = 0 := by rw [sub_mul, hz, sub_self]
    rcases mul_eq_zero.1 this with h2 | h2
    · exact absurd (sub_eq_zero.1 h2) hne
    · exact h2
  -- a relation for `m`
  obtain ⟨P, hP0, hP⟩ := hma.exists_complex_rel hm
  set d := P.natDegree with hd
  -- the multipliers are roots of unity
  have hroot : ∀ (γ : Loop S t₀) (χ : ℂ), Cont γ.1 (m : GermAt t₀) (χ • (m : GermAt t₀)) →
      χ ^ d.factorial = 1 := by
    intro γ χ hχ
    have hχ0 : χ ≠ 0 := by
      rintro rfl
      rw [zero_smul] at hχ
      have h1 := (cont_iff_pCont.1 hχ).symm
      exact hmg (h1.unique (PCont.zero _))
    -- powers of the loop
    have hpow : ∀ j : ℕ, ∃ δ : Loop S t₀,
        Cont δ.1 (m : GermAt t₀) ((χ ^ j) • (m : GermAt t₀)) := by
      intro j
      induction j with
      | zero =>
        refine ⟨constLoop ht₀, ?_⟩
        rw [pow_zero, one_smul]
        exact Cont.of_analytic _ fun _ => hm
      | succ j ih =>
        obtain ⟨δ, hδ⟩ := ih
        obtain ⟨χ', -, hχ'⟩ := hloop (γ.trans δ)
        obtain ⟨h, h1, h2⟩ := Cont.split hχ'
        rw [h1.unique hχ] at h2
        have h3 := h2.unique (hδ.smul χ)
        refine ⟨γ.trans δ, ?_⟩
        rw [pow_succ', mul_smul, ← h3]
        exact hχ'
    choose δ hδ using hpow
    have hrel : ∀ j, ∀ᶠ z in 𝓝 t₀, (P.map (evalRingHom z)).eval (χ ^ j * m z) = 0 := fun j =>
      cont_polyRel (h := fun z => χ ^ j * m z) (hδ j) P hP
    have hall : ∀ᶠ z in 𝓝 t₀, ∀ j ∈ Finset.range (d + 1),
        (P.map (evalRingHom z)).eval (χ ^ j * m z) = 0 :=
      (eventually_all_finset _).2 fun j _ => hrel j
    have hlead : ∀ᶠ z in 𝓝[≠] t₀, (P.leadingCoeff).eval z ≠ 0 := by
      have han : AnalyticAt ℂ (fun z => (P.leadingCoeff).eval z) t₀ :=
        (Polynomial.differentiable _).analyticAt t₀
      rcases han.eventually_eq_zero_or_eventually_ne_zero with h | h
      · exact absurd (Polynomial.eq_zero_of_infinite_isRoot _ (infinite_of_mem_nhds t₀ h))
          (leadingCoeff_ne_zero.2 hP0)
      · exact h
    obtain ⟨z, hz1, hz2, hz3⟩ :=
      ((hall.filter_mono nhdsWithin_le_nhds).and (hmne.and hlead)).exists
    set q : ℂ[X] := P.map (evalRingHom z) with hq
    have hq0 : q ≠ 0 := by
      intro h0
      have : q.coeff d = 0 := by rw [h0, coeff_zero]
      rw [hq, coeff_map] at this
      exact hz3 this
    have hqd : q.natDegree ≤ d := natDegree_map_le
    by_contra hne
    have hinj : Set.InjOn (fun j : ℕ => χ ^ j * m z) (Finset.range (d + 1)) := by
      intro i hi j hj hij
      have hij' : χ ^ i = χ ^ j := mul_right_cancel₀ hz2 hij
      by_contra hne'
      apply hne
      have key : ∀ a b : ℕ, a < b → b ≤ d → χ ^ a = χ ^ b → χ ^ d.factorial = 1 := by
        intro a b hab hbd he
        have h1 : χ ^ (b - a) = 1 := by
          have h2 : χ ^ a * χ ^ (b - a) = χ ^ a * 1 := by
            rw [← pow_add, Nat.add_sub_cancel' hab.le, mul_one, he]
          exact mul_left_cancel₀ (pow_ne_zero _ hχ0) h2
        obtain ⟨c, hc⟩ := Nat.dvd_factorial (Nat.sub_pos_of_lt hab) ((Nat.sub_le b a).trans hbd)
        rw [hc, pow_mul, h1, one_pow]
      have hi' : i ≤ d := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
      have hj' : j ≤ d := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
      rcases lt_or_gt_of_ne hne' with h | h
      · exact key i j h hj' hij'
      · exact key j i h hi' hij'.symm
    have hsub : (Finset.range (d + 1)).image (fun j : ℕ => χ ^ j * m z) ⊆ q.roots.toFinset := by
      intro w hw
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hw
      exact Multiset.mem_toFinset.2 ((mem_roots hq0).2 (hz1 j hj))
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_image_of_injOn hinj, Finset.card_range] at h1
    have h2 := (Multiset.toFinset_card_le q.roots).trans (card_roots' q)
    omega
  set N := d.factorial with hN
  have hNpos : 0 < N := Nat.factorial_pos d
  -- the two invariant germs
  let g₁ : ℂ → ℂ := fun z => m z ^ N
  let g₂ : ℂ → ℂ := fun z => n z * m z ^ (N - 1)
  have hg₁an : AnalyticAt ℂ g₁ t₀ := hm.pow N
  have hg₂an : AnalyticAt ℂ g₂ t₀ := hn.mul (hm.pow (N - 1))
  have hpath₁ : ∀ (z : ℂ) (γ : Path t₀ z), (∀ s, γ s ∉ S) →
      ∃ h : GermAt z, PCont γ (g₁ : GermAt t₀) h := by
    intro z γ hγ
    obtain ⟨Fn, Fm, hFn, hFm, h0n, h0m⟩ := hpath z γ hγ
    refine ⟨_, _, isContinuation_pow hFm N, Germ.coe_eq.2 ?_, rfl⟩
    filter_upwards [h0m] with y hy
    simp only [g₁]; rw [hy]
  have hpath₂ : ∀ (z : ℂ) (γ : Path t₀ z), (∀ s, γ s ∉ S) →
      ∃ h : GermAt z, PCont γ (g₂ : GermAt t₀) h := by
    intro z γ hγ
    obtain ⟨Fn, Fm, hFn, hFm, h0n, h0m⟩ := hpath z γ hγ
    refine ⟨_, _, isContinuation_mul hFn (isContinuation_pow hFm (N - 1)), Germ.coe_eq.2 ?_, rfl⟩
    filter_upwards [h0n, h0m] with y hy hy'
    simp only [g₂]; rw [hy, hy']
  have hinv : ∀ γ : Loop S t₀, Cont γ.1 (g₁ : GermAt t₀) (g₁ : GermAt t₀) ∧
      Cont γ.1 (g₂ : GermAt t₀) (g₂ : GermAt t₀) := by
    intro γ
    obtain ⟨χ, hχn, hχm⟩ := hloop γ
    have hχN := hroot γ χ hχm
    obtain ⟨Fn, hFn, hn0, hn1⟩ := hχn
    obtain ⟨Fm, hFm, hm0', hm1⟩ := hχm
    have en0 : Fn 0 =ᶠ[𝓝 t₀] n := Germ.coe_eq.1 hn0
    have em0 : Fm 0 =ᶠ[𝓝 t₀] m := Germ.coe_eq.1 hm0'
    have en1 : Fn 1 =ᶠ[𝓝 t₀] fun z => χ * n z := Germ.coe_eq.1 hn1
    have em1 : Fm 1 =ᶠ[𝓝 t₀] fun z => χ * m z := Germ.coe_eq.1 hm1
    constructor
    · refine ⟨_, isContinuation_pow hFm N, Germ.coe_eq.2 ?_, Germ.coe_eq.2 ?_⟩
      · filter_upwards [em0] with y hy
        simp only [g₁]; rw [hy]
      · filter_upwards [em1] with y hy
        simp only [g₁]; rw [hy, mul_pow, hχN, one_mul]
    · refine ⟨_, isContinuation_mul hFn (isContinuation_pow hFm (N - 1)), Germ.coe_eq.2 ?_,
        Germ.coe_eq.2 ?_⟩
      · filter_upwards [en0, em0] with y hy hy'
        simp only [g₂]; rw [hy, hy']
      · filter_upwards [en1, em1] with y hy hy'
        simp only [g₂]; rw [hy, hy', mul_pow]
        have : χ * χ ^ (N - 1) = 1 := by
          rw [← pow_succ', Nat.sub_add_cancel hNpos, hχN]
        linear_combination (n y * m y ^ (N - 1)) * this
  obtain ⟨P₁, hP₁0, hP₁⟩ := (hma.fun_pow N).exists_complex_rel hg₁an
  obtain ⟨P₂, hP₂0, hP₂⟩ := (hna.fun_mul (hma.fun_pow (N - 1))).exists_complex_rel hg₂an
  obtain ⟨A₁, B₁, hB₁, h₁⟩ := exists_rational_of_loop_invariant hS ht₀ hpath₁
    (fun γ => (hinv γ).1) hP₁0 hP₁
  obtain ⟨A₂, B₂, hB₂, h₂⟩ := exists_rational_of_loop_invariant hS ht₀ hpath₂
    (fun γ => (hinv γ).2) hP₂0 hP₂
  have hpne : ∀ {B : ℂ[X]}, B ≠ 0 → ∀ᶠ z in 𝓝[≠] t₀, B.eval z ≠ 0 := by
    intro B hB
    have han : AnalyticAt ℂ (fun z => B.eval z) t₀ := B.differentiable.analyticAt t₀
    rcases han.eventually_eq_zero_or_eventually_ne_zero with h | h
    · exact absurd (Polynomial.eq_zero_of_infinite_isRoot _ (infinite_of_mem_nhds t₀ h)) hB
    · exact h
  have hA₁ : A₁ ≠ 0 := by
    rintro rfl
    apply hm0
    refine eventually_of_punctured hm ?_
    filter_upwards [h₁.filter_mono nhdsWithin_le_nhds, hpne hB₁] with z hz hz'
    rw [eval_zero] at hz
    rcases mul_eq_zero.1 hz with h | h
    · exact absurd h hz'
    · exact pow_eq_zero_iff (hNpos.ne') |>.1 h
  -- the complex rational function
  have hB' : B₂ * A₁ ≠ 0 := mul_ne_zero hB₂ hA₁
  have hcomb : ∀ᶠ z in 𝓝 t₀, (B₁ * A₂).eval z * m z = (B₂ * A₁).eval z * n z := by
    filter_upwards [h₁, h₂] with z hz1 hz2
    simp only [eval_mul]
    rw [← hz1, ← hz2]
    simp only [g₁, g₂]
    have : m z ^ N = m z ^ (N - 1) * m z := by
      rw [← pow_succ, Nat.sub_add_cancel hNpos]
    rw [this]; ring
  have halg : AlgAt t₀ (fun z => (B₁ * A₂).eval z / (B₂ * A₁).eval z) := by
    refine (hna.div hma hmne).congr ?_
    filter_upwards [hcomb.filter_mono nhdsWithin_le_nhds, hmne, hpne hB'] with z hz hz1 hz2
    field_simp
    linear_combination -hz
  obtain ⟨E, B, hE, hBq, hB0, hEB⟩ := exists_qbar_rational hB' halg
  refine ⟨E, B, hE, hBq, hB0, ?_⟩
  have han : AnalyticAt ℂ (fun z => E.eval z * m z - B.eval z * n z) t₀ :=
    ((E.differentiable.analyticAt t₀).mul hm).sub ((B.differentiable.analyticAt t₀).mul hn)
  have := eventually_of_punctured han (by
    filter_upwards [hcomb.filter_mono nhdsWithin_le_nhds, hpne hB'] with z hz hz2
    have h3 := congrArg (Polynomial.eval z) hEB
    simp only [eval_mul] at h3 hz
    have h4 : (B₂.eval z * A₁.eval z) * (E.eval z * m z - B.eval z * n z) = 0 := by
      linear_combination (-m z) * h3 + B.eval z * hz
    rcases mul_eq_zero.1 h4 with h5 | h5
    · simp only [eval_mul] at hz2
      exact absurd h5 hz2
    · exact h5)
  filter_upwards [this] with z hz
  exact sub_eq_zero.1 hz

end SemialgMoments.OneVar

end
end

#print axioms SemialgMoments.OneVar.exists_qbar_ratio_of_semi_invariant
