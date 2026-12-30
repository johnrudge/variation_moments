module

public import SemialgMoments.Families.RayZ2

/-!
# Transport on the ray `s = t`, III: the transport lemma

* **`rayFibHyp0`**: a fibre-period germ `a` of a cube datum `𝔇` at `x₁ > 0`, continued
  analytically along `(0, x₁]` (avoiding a finite set), lies in `2πi ℐ_q` near `0+`
  (`q = 𝔇.q`).  This is the transport lemma (Lemma `transportlemma` + Corollary `rays`) on the ray
  `s = r`.
* **`transport0`**: the same for a finite sum of fibre-period germs of cube data of dimension
  `≤ n`, continued as a sum.
-/

@[expose] public section
noncomputable section

open Set Filter Topology Metric MeasureTheory

namespace SemialgMoments.ArithVar.VarN

variable {kp : Set ℝ}

open OAI.NumberTheory.Transcendence.Geo SemialgMoments.Families.OMin CubeDatum Collapse RayTop

local notation "Uℝ" => (Set.univ : Set ℝ)

/-- **The transport lemma on the ray `s = r`.** -/
theorem rayFibHyp0 (𝔇 : CubeDatum) [𝔇.CoeffK kp] : ∃ E : Set ℂ, E.Finite ∧ ∀ (x₁ : ℝ) (g a : ℂ → ℂ), 0 < x₁ →
    (∀ x : ℝ, 0 < x → x ≤ x₁ → (x : ℂ) ∉ E) → 𝔇.Afib (x₁ : ℂ) a →
    g =ᶠ[𝓝 (x₁ : ℂ)] a →
    (∀ x : ℝ, 0 < x → x ≤ x₁ → AnalyticAt ℂ g x) → InTwoPiIK kp (𝔇.q + 1) fun r => g r := by
  obtain ⟨E, hE, hc⟩ := rayCubeHyp0 𝔇 (kp := kp)
  refine ⟨E, hE, fun x₁ g a hx₁ hray ha hga hg => ?_⟩
  obtain ⟨m, n, Φ, hΦ, hev⟩ := hc x₁ g a hx₁ hray ha hga hg
  obtain ⟨K, hKd⟩ : ∃ K : Fin m → (Fin (𝔇.q + 1) → ℝ) → ℂ,
      ∀ j y, K j y = resDens 𝔇 (Φ j (y 0)) (Fin.tail y) := ⟨_, fun _ _ => rfl⟩
  have hfib : ∀ j r, ArithVar.fib (K j) r = resDens 𝔇 (Φ j r) := fun j r => by
    funext x; rw [ArithVar.fib, hKd, Fin.cons_zero, Fin.tail_cons]
  have hK : ∀ j, SA kp (K j) := fun j => by
    have h1 := sa_resDens_fam 𝔇 (hΦ j)
    have h2 : SA kp fun y : Fin (𝔇.q + 1) → ℝ => (y 0, Fin.tail y) := by
      unfold Fin.tail; sadef
    have h3 := SA.comp h1 h2
    have e : K j = (fun z : ℝ × (Fin 𝔇.q → ℝ) => resDens 𝔇 (Φ j z.1) z.2) ∘
        (fun y : Fin (𝔇.q + 1) → ℝ => (y 0, Fin.tail y)) := funext fun y => hKd j y
    rw [e]; exact h3
  have hint : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ j, IntegrableOn (resDens 𝔇 (Φ j r)) Vc := by
    filter_upwards [hev] with r hr j
    obtain ⟨hcont, hnd, -⟩ := hr
    have hsl : SA Uℝ (Φ j r) := by
      have h1 := (hΦ j).to_univ
      have h2 : SA Uℝ fun x : Fin 𝔇.q → ℝ => (r, x) := by sadef
      exact h1.comp h2
    exact integrableOn_resDens_sa hsl (hcont j) fun x hx => hnd j x hx
  have hj : ∀ j, InIK kp 𝔇.q fun r => ∫ x in Vc, resDens 𝔇 (Φ j r) x := fun j =>
    inIK_of_setIntegral sa_Vc_empty (hK j) (hint.mono fun r hr => by
      rw [hfib]; exact ⟨hr j, rfl⟩)
  have hsum : InIK kp 𝔇.q fun r => ∑ j, (n j : ℂ) * ∫ x in Vc, resDens 𝔇 (Φ j r) x := by
    have := InIK.sum Finset.univ fun j _ => (hj j).zsmul (n j)
    refine this.congr ?_
    exact Eventually.of_forall fun r => by simp [zsmul_eq_mul]
  exact ⟨_, hsum, hev.mono fun r hr => hr.2.2⟩

/-- **The transport lemma on the ray `s = r`, for sums.** -/
theorem transport0 {n J : ℕ} (𝔇 : Fin J → CubeDatum) [∀ j, (𝔇 j).CoeffK kp] (hdim : ∀ j, (𝔇 j).q + 1 ≤ n) :
    ∃ E : Set ℂ, E.Finite ∧ ∀ (x₁ : ℝ) (g : ℂ → ℂ) (a : Fin J → ℂ → ℂ), 0 < x₁ →
      (∀ x : ℝ, 0 < x → x ≤ x₁ → (x : ℂ) ∉ E) → (∀ j, (𝔇 j).Afib (x₁ : ℂ) (a j)) →
      g =ᶠ[𝓝 (x₁ : ℂ)] (fun z => ∑ j, a j z) →
      (∀ x : ℝ, 0 < x → x ≤ x₁ → AnalyticAt ℂ g x) → InTwoPiIK kp n fun r => g r := by
  have hL := fun j => fibLocSysHyp_of_locTriv (WKOS.locTrivHyp (𝔇 j))
  choose EL hELf hBL using hL
  have hR := fun j => rayFibHyp0 (kp := kp) (𝔇 j)
  choose ER hERf hRj using hR
  refine ⟨⋃ j, (EL j ∪ ER j), finite_iUnion fun j => (hELf j).union (hERf j), ?_⟩
  intro x₁ g a hx₁ hclean ha hg han
  have hpiece : ∀ j, ∃ F : ℂ → ℂ, F =ᶠ[𝓝 (x₁ : ℂ)] a j ∧
      (∀ x : ℝ, 0 < x → x ≤ x₁ → AnalyticAt ℂ F x) ∧ InTwoPiIK kp n fun r => F r := by
    intro j
    have hEc : (EL j)ᶜᶜ.Finite := by rw [compl_compl]; exact hELf j
    obtain ⟨F, hFe, hF⟩ := exists_seg_continuation (hBL j) hx₁
      (fun x hx hx' h => hclean x hx hx' (mem_iUnion.2 ⟨j, Or.inl h⟩)) (ha j)
    have hI := hRj j x₁ F (a j) hx₁ (fun x hx hx' h => hclean x hx hx' (mem_iUnion.2 ⟨j, Or.inr h⟩))
      (ha j) hFe fun x hx hx' => (hF x hx hx').1
    exact ⟨F, hFe, fun x hx hx' => (hF x hx hx').1, hI.mono (hdim j)⟩
  choose F hFe hFa hFI using hpiece
  have hseg := chk_segment (D := fun z => g z - ∑ j, F j z)
    (fun x hx hx' => (han x hx hx').sub
      (Finset.analyticAt_fun_sum _ fun j _ => hFa j x hx hx'))
    (by
      filter_upwards [hg, eventually_all.2 hFe] with z h1 h2
      rw [h1, sub_eq_zero]
      exact Finset.sum_congr rfl fun j _ => (h2 j).symm)
    hx₁
  refine InTwoPiIK.congr_eventually (inTwoPiIK_sum Finset.univ fun j _ => hFI j) ?_
  exact chk_germ hx₁ fun x hx hx' => (sub_eq_zero.1 (hseg x hx hx')).symm

end SemialgMoments.ArithVar.VarN
