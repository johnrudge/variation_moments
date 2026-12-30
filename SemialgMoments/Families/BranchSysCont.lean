module

public import SemialgMoments.New.ArithVarNBranch

/-!
# Continuation along paths in a branch system

**`BranchSys.exists_continuation`**: in a branch system `B` on `Ω`, a `B`-germ continues along
every path inside `Ω`, through `B`-germs (Lebesgue number argument, one ball of the local system
at a time).
-/

open Filter Topology Set Metric unitInterval

@[expose] public section
noncomputable section

namespace SemialgMoments.ArithVar.VarN

open Monodromy

variable {Ω : Set ℂ} {B : ℂ → (ℂ → ℂ) → Prop}

/-- A continuation of `f₀` through `B`-germs along `γ` up to time `τ`. -/
def PartB (B : ℂ → (ℂ → ℂ) → Prop) (γ : I → ℂ) (f₀ : ℂ → ℂ) (τ : I) : Prop :=
  ∃ F : I → ℂ → ℂ, F 0 = f₀ ∧ (∀ t ≤ τ, AnalyticAt ℂ (F t) (γ t) ∧ B (γ t) (F t)) ∧
    ∀ t ≤ τ, ∀ᶠ s in 𝓝 t, s ≤ τ → F s =ᶠ[𝓝 (γ s)] F t

/-- **One step**: extend a partial continuation across a ball of the local system. -/
theorem PartB.step {γ : I → ℂ} (hγ : Continuous γ) {f₀ : ℂ → ℂ} {c : ℂ} {r : ℝ}
    (hl : ∀ s ∈ ball c r, ∀ f, B s f →
      ∃ f', AnalyticOnNhd ℂ f' (ball c r) ∧ f' =ᶠ[𝓝 s] f ∧ ∀ s' ∈ ball c r, B s' f')
    {τ₁ τ : I} (h12 : τ₁ ≤ τ) (hW : ∀ t, τ₁ ≤ t → t ≤ τ → γ t ∈ ball c r)
    (hP : PartB B γ f₀ τ₁) : PartB B γ f₀ τ := by
  obtain ⟨F, hF0, hFa, hFl⟩ := hP
  obtain ⟨hFa1, hFB1⟩ := hFa τ₁ le_rfl
  obtain ⟨f', hf'a, hf'e, hf'B⟩ := hl (γ τ₁) (hW τ₁ le_rfl h12) (F τ₁) hFB1
  -- `f'` and `F τ₁` agree on a ball around `γ τ₁`
  obtain ⟨ρ₁, hρ₁, hFr⟩ := hFa1.exists_ball_analyticOnNhd
  obtain ⟨ρ₂, hρ₂, hρ₂W⟩ := Metric.isOpen_iff.1 isOpen_ball (γ τ₁) (hW τ₁ le_rfl h12)
  set ρ := min ρ₁ ρ₂ with hρ
  have hρ0 : 0 < ρ := lt_min hρ₁ hρ₂
  have hEq : EqOn f' (F τ₁) (ball (γ τ₁) ρ) :=
    AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
      (hf'a.mono ((ball_subset_ball (min_le_right _ _)).trans hρ₂W))
      (hFr.mono (ball_subset_ball (min_le_left _ _))) (convex_ball _ _).isPreconnected
      (mem_ball_self hρ0) hf'e
  refine ⟨fun t => if t ≤ τ₁ then F t else f', ?_, fun t ht => ?_, fun t ht => ?_⟩
  · simp only [zero_le, ite_true]; exact hF0
  · by_cases h : t ≤ τ₁
    · simp only [h, ite_true]; exact hFa t h
    · simp only [h, ite_false]
      have hmem := hW t (le_of_not_ge h) ht
      exact ⟨hf'a _ hmem, hf'B _ hmem⟩
  · rcases lt_trichotomy t τ₁ with h | h | h
    · filter_upwards [hFl t h.le, eventually_lt_nhds h] with s hs hs1 _
      simp only [hs1.le, h.le, ite_true]
      exact hs hs1.le
    · subst h
      have hball : ∀ᶠ s in 𝓝 t, γ s ∈ ball (γ t) ρ :=
        hγ.continuousAt.eventually (isOpen_ball.mem_nhds (mem_ball_self hρ0))
      filter_upwards [hFl t le_rfl, hball] with s hs hsb _
      by_cases h2 : s ≤ t
      · simp only [h2, le_refl, ite_true]; exact hs h2
      · simp only [h2, le_refl, ite_true, ite_false]
        exact hEq.eventuallyEq_of_mem (isOpen_ball.mem_nhds hsb)
    · filter_upwards [eventually_gt_nhds h] with s hs1 _
      simp only [not_le.2 hs1, not_le.2 h, ite_false]
      exact EventuallyEq.rfl

/-- **Continuation along a path in `Ω`.** -/
theorem BranchSys.exists_continuation (hB : BranchSys Ω B) {γ : I → ℂ} (hγ : Continuous γ)
    (hγΩ : ∀ t, γ t ∈ Ω) {f₀ : ℂ → ℂ} (hf₀a : AnalyticAt ℂ f₀ (γ 0)) (hf₀ : B (γ 0) f₀) :
    ∃ F : I → ℂ → ℂ, IsContinuation γ F ∧ F 0 = f₀ ∧ ∀ t, B (γ t) (F t) := by
  have hgood := fun t : I => hB.loc (γ t) (hγΩ t)
  choose r hr hl using hgood
  obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric (s := (univ : Set I))
    (c := fun t : I => γ ⁻¹' ball (γ t) (r t)) isCompact_univ
    (fun t => isOpen_ball.preimage hγ)
    (fun t _ => mem_iUnion.2 ⟨t, mem_ball_self (hr t)⟩)
  have key : ∀ k : ℕ, ∀ τ : I, (τ : ℝ) ≤ k * (δ / 2) → PartB B γ f₀ τ := by
    intro k
    induction k with
    | zero =>
      intro τ hτ
      have hτ0 : τ = 0 := le_antisymm (by exact_mod_cast (by simpa using hτ : (τ : ℝ) ≤ 0)) bot_le
      subst hτ0
      refine ⟨fun _ => f₀, rfl, fun t ht => ?_, fun t _ => Eventually.of_forall fun _ _ =>
        EventuallyEq.rfl⟩
      have : t = 0 := le_antisymm ht bot_le
      subst this; exact ⟨hf₀a, hf₀⟩
    | succ k ih =>
      intro τ hτ
      have hτ1 : max ((τ : ℝ) - δ / 2) 0 ∈ I :=
        ⟨le_max_right _ _, max_le (by linarith [τ.2.2]) zero_le_one⟩
      set τ₁ : I := ⟨max ((τ : ℝ) - δ / 2) 0, hτ1⟩ with hτ₁
      have h1 : (τ₁ : ℝ) ≤ k * (δ / 2) := by
        refine max_le ?_ (by positivity)
        push_cast at hτ; linarith
      have h12 : τ₁ ≤ τ := by
        change (τ₁ : ℝ) ≤ τ
        exact max_le (by linarith) τ.2.1
      obtain ⟨i, hi⟩ := hleb τ (mem_univ _)
      refine PartB.step hγ (hl i) h12 (fun t ht1 ht2 => ?_) (ih τ₁ h1)
      refine hi ?_
      rw [mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt]
      have a1 : (τ₁ : ℝ) ≤ t := ht1
      have a2 : (t : ℝ) ≤ τ := ht2
      have a3 : (τ : ℝ) - δ / 2 ≤ τ₁ := le_max_left _ _
      constructor <;> linarith
  obtain ⟨k, hk⟩ := exists_nat_ge (2 / δ)
  have h1 : ((1 : I) : ℝ) ≤ k * (δ / 2) := by
    have : 2 / δ * (δ / 2) = 1 := by field_simp
    calc ((1 : I) : ℝ) = 2 / δ * (δ / 2) := by rw [this]; rfl
      _ ≤ k * (δ / 2) := by gcongr
  obtain ⟨F, h0, hFa, hcont⟩ := key k 1 h1
  exact ⟨F, ⟨fun t => (hFa t le_one').1, fun t => (hcont t le_one').mono fun s h => h le_one'⟩,
    h0, fun t => (hFa t le_one').2⟩

end SemialgMoments.ArithVar.VarN
