module

public import SemialgMoments.New.ArithVarLerayDefs

/-!
# The local system of periods: algebraic properties

* `PerSys.congr`, `perSys_zero`, `PerSys.add`, `PerSys.neg`: `PerSys 𝒟 t` is an additive group
  of germs;
* `perSys_of_fam`: the generators;
* `PerSys.spread`: an element at `t` is an element at every nearby point;
* `PerSys.exists_sum`: an element is, near `t`, `2πi Σ_j n_j perC 𝒟 z (γ_j z)` for finitely many
  families over a common neighbourhood.
-/

@[expose] public section
noncomputable section

open Filter Topology Set Polynomial unitInterval Problem26
open OAI.NumberTheory.Transcendence

namespace SemialgMoments.ArithVar.Leray

open SemialgMoments.OneVar SemialgMoments.Monodromy SemialgMoments.ArithVar.Two

variable {𝒟 : PerDatum}

theorem PerSys.congr {t : ℂ} {g g' : ℂ → ℂ} (h : PerSys 𝒟 t g) (e : g =ᶠ[𝓝 t] g') :
    PerSys 𝒟 t g' := by
  unfold PerSys at *
  rwa [← Germ.coe_eq.2 e]

theorem perSys_zero (t : ℂ) : PerSys 𝒟 t fun _ => 0 := by
  unfold PerSys
  exact (AddSubgroup.closure (perGerms 𝒟 t)).zero_mem

theorem PerSys.add {t : ℂ} {g g' : ℂ → ℂ} (h : PerSys 𝒟 t g) (h' : PerSys 𝒟 t g') :
    PerSys 𝒟 t fun z => g z + g' z := by
  unfold PerSys at *
  exact (AddSubgroup.closure (perGerms 𝒟 t)).add_mem h h'

theorem PerSys.neg {t : ℂ} {g : ℂ → ℂ} (h : PerSys 𝒟 t g) : PerSys 𝒟 t fun z => -g z := by
  unfold PerSys at *
  exact (AddSubgroup.closure (perGerms 𝒟 t)).neg_mem h

theorem PerSys.sub {t : ℂ} {g g' : ℂ → ℂ} (h : PerSys 𝒟 t g) (h' : PerSys 𝒟 t g') :
    PerSys 𝒟 t fun z => g z - g' z := by
  have := h.add h'.neg
  simpa [sub_eq_add_neg] using this

theorem perSys_of_fam {t : ℂ} {U : Set ℂ} (hU : U ∈ 𝓝 t) {γ : ℂ → I → ℂ × ℂ}
    (hγ : IsFam 𝒟 U γ) : PerSys 𝒟 t fun z => twoPiI * perC 𝒟 z (γ z) :=
  AddSubgroup.subset_closure ⟨U, hU, γ, hγ, rfl⟩

theorem IsFam.mono {U V : Set ℂ} {γ : ℂ → I → ℂ × ℂ} (h : IsFam 𝒟 U γ) (hVU : V ⊆ U) :
    IsFam 𝒟 V γ :=
  ⟨h.cont.mono (prod_mono hVU subset_rfl), fun z hz => h.curve z (hVU hz),
    fun z hz => h.avoid z (hVU hz), fun z hz => h.end0 z (hVU hz), fun z hz => h.end1 z (hVU hz)⟩

/-- **Spreading.**  An element of the local system at `t` is an element at every nearby point. -/
theorem PerSys.spread {t : ℂ} {g : ℂ → ℂ} (h : PerSys 𝒟 t g) :
    ∀ᶠ s in 𝓝 t, PerSys 𝒟 s g := by
  unfold PerSys at h
  suffices H : ∀ G : Germ (𝓝 t) ℂ, G ∈ AddSubgroup.closure (perGerms 𝒟 t) →
      ∀ g : ℂ → ℂ, (g : Germ (𝓝 t) ℂ) = G → ∀ᶠ s in 𝓝 t, PerSys 𝒟 s g from H _ h g rfl
  intro G hG
  induction hG using AddSubgroup.closure_induction with
  | mem G hG =>
    obtain ⟨U, hU, γ, hγ, rfl⟩ := hG
    intro g hg
    have e := Germ.coe_eq.1 hg
    filter_upwards [eventually_mem_nhds_iff.2 hU, eventually_eventually_nhds.2 e] with s hs he
    exact (perSys_of_fam hs hγ).congr (Filter.EventuallyEq.symm he)
  | zero =>
    intro g hg
    have e : g =ᶠ[𝓝 t] fun _ => (0 : ℂ) := Germ.coe_eq.1 hg
    filter_upwards [eventually_eventually_nhds.2 e] with s he
    exact (perSys_zero s).congr (Filter.EventuallyEq.symm he)
  | add G₁ G₂ _ _ ih₁ ih₂ =>
    intro g hg
    induction G₁ using Germ.inductionOn with | h g₁ =>
    induction G₂ using Germ.inductionOn with | h g₂ =>
    have e : g =ᶠ[𝓝 t] fun z => g₁ z + g₂ z := Germ.coe_eq.1 hg
    filter_upwards [ih₁ g₁ rfl, ih₂ g₂ rfl, eventually_eventually_nhds.2 e] with s h1 h2 he
    exact (h1.add h2).congr (Filter.EventuallyEq.symm he)
  | neg G _ ih =>
    intro g hg
    induction G using Germ.inductionOn with | h g₁ =>
    have e : g =ᶠ[𝓝 t] fun z => -g₁ z := Germ.coe_eq.1 hg
    filter_upwards [ih g₁ rfl, eventually_eventually_nhds.2 e] with s h1 he
    exact h1.neg.congr (Filter.EventuallyEq.symm he)

/-- `2πi Σ_j n_j perC 𝒟 z (γ_j z)`. -/
def perComb (𝒟 : PerDatum) {m : ℕ} (n : Fin m → ℤ) (γ : Fin m → ℂ → I → ℂ × ℂ) (z : ℂ) : ℂ :=
  twoPiI * ∑ j, (n j : ℂ) * perC 𝒟 z (γ j z)

/-- **Explicit form of the elements of the local system.** -/
theorem PerSys.exists_sum {t : ℂ} {g : ℂ → ℂ} (h : PerSys 𝒟 t g) :
    ∃ (m : ℕ) (n : Fin m → ℤ) (γ : Fin m → ℂ → I → ℂ × ℂ) (U : Set ℂ), U ∈ 𝓝 t ∧
      (∀ j, IsFam 𝒟 U (γ j)) ∧ g =ᶠ[𝓝 t] perComb 𝒟 n γ := by
  unfold PerSys at h
  suffices H : ∀ G : Germ (𝓝 t) ℂ, G ∈ AddSubgroup.closure (perGerms 𝒟 t) →
      ∃ (m : ℕ) (n : Fin m → ℤ) (γ : Fin m → ℂ → I → ℂ × ℂ) (U : Set ℂ), U ∈ 𝓝 t ∧
        (∀ j, IsFam 𝒟 U (γ j)) ∧ ((perComb 𝒟 n γ : ℂ → ℂ) : Germ (𝓝 t) ℂ) = G by
    obtain ⟨m, n, γ, U, hU, hγ, e⟩ := H _ h
    exact ⟨m, n, γ, U, hU, hγ, (Germ.coe_eq.1 e).symm⟩
  intro G hG
  induction hG using AddSubgroup.closure_induction with
  | mem G hG =>
    obtain ⟨U, hU, γ, hγ, rfl⟩ := hG
    refine ⟨1, fun _ => 1, fun _ => γ, U, hU, fun _ => hγ, ?_⟩
    congr 1
    funext z
    simp [perComb]
  | zero =>
    refine ⟨0, Fin.elim0, Fin.elim0, univ, univ_mem, fun j => j.elim0, ?_⟩
    have : (perComb 𝒟 (Fin.elim0 : Fin 0 → ℤ) Fin.elim0 : ℂ → ℂ) = 0 := by
      funext z; simp [perComb]
    rw [this]; rfl
  | add G₁ G₂ _ _ ih₁ ih₂ =>
    obtain ⟨m₁, n₁, γ₁, U₁, hU₁, hγ₁, e₁⟩ := ih₁
    obtain ⟨m₂, n₂, γ₂, U₂, hU₂, hγ₂, e₂⟩ := ih₂
    refine ⟨m₁ + m₂, Fin.append n₁ n₂, Fin.append γ₁ γ₂, U₁ ∩ U₂, inter_mem hU₁ hU₂, ?_, ?_⟩
    · intro j
      refine Fin.addCases (fun i => ?_) (fun i => ?_) j
      · rw [Fin.append_left]; exact (hγ₁ i).mono inter_subset_left
      · rw [Fin.append_right]; exact (hγ₂ i).mono inter_subset_right
    · rw [← e₁, ← e₂]
      have : (perComb 𝒟 (Fin.append n₁ n₂) (Fin.append γ₁ γ₂) : ℂ → ℂ) =
          perComb 𝒟 n₁ γ₁ + perComb 𝒟 n₂ γ₂ := by
        funext z
        simp only [perComb, Fin.sum_univ_add, Fin.append_left, Fin.append_right, Pi.add_apply]
        ring
      rw [this]; rfl
  | neg G _ ih =>
    obtain ⟨m, n, γ, U, hU, hγ, e⟩ := ih
    refine ⟨m, fun j => -n j, γ, U, hU, hγ, ?_⟩
    rw [← e]
    have : (perComb 𝒟 (fun j => -n j) γ : ℂ → ℂ) = -perComb 𝒟 n γ := by
      funext z
      simp only [perComb, Int.cast_neg, neg_mul, Finset.sum_neg_distrib, Pi.neg_apply]
      ring
    rw [this]; rfl

end SemialgMoments.ArithVar.Leray
