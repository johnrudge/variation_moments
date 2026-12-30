module

public import SemialgMoments.ThmE.LogN.LogCont
public import SemialgMoments.ThmE.Analytic.RationalAtom

/-!
# Logarithms of algebraic germs are of Nilsson class

`logN`: if `φ` is a root germ of `p ∈ ℂ[t][w]` whose branches do not vanish off `S`
(`p(t, 0) ≠ 0` for `t ∉ S`), a logarithm `L` of `φ` near `t₀` is a continuable germ of Nilsson
class: in each chart a continuation is `(ord/e) w + log g(e^{w/e}) + const`, with `g` holomorphic
and nonvanishing at `0` (the Laurent normal form of a Puiseux branch).
-/

@[expose] public section
noncomputable section

open Filter Topology Set Metric Complex Polynomial unitInterval LaurentSeries Real
open scoped Classical

namespace SemialgMoments.ThmE.LogN

open SemialgMoments.Monodromy SemialgMoments.ThmE.Analytic

variable {S : Set ℂ} {t₀ : ℂ} {p : ℂ[X][X]}

/-- The branch of a Puiseux expansion met by a continuous root function. -/
theorem exists_branch {ι : ℂ[X] →+* ℂ⸨X⸩} {γ : ℂ → ℂ} (D : PuiseuxData p ι γ)
    (hDreg : ∀ t : ℂ, t ≠ 0 → ‖t‖ < D.r → γ (t ^ (D.e : ℕ)) ∈ Regular p) {c : ℝ}
    (hc : c ≤ (D.e : ℕ) * Real.log D.r) {w₀ : ℂ} (hw₀ : w₀.re < c) {g : ℂ → ℂ}
    (hgc : ContinuousAt g w₀) (hroot : ∀ᶠ w in 𝓝 w₀, (spec p (γ (cexp w))).eval (g w) = 0) :
    ∃ s₀ ∈ puiseuxRoots p ι D.e, g =ᶠ[𝓝 w₀] fun w => s₀.sumAt (cexp (w / (D.e : ℕ))) := by
  set e : ℕ := (D.e : ℕ)
  have he : 0 < e := D.e.pos
  set τ : ℂ → ℂ := fun w => cexp (w / e)
  have hτ0 : ∀ w, τ w ≠ 0 := fun w => Complex.exp_ne_zero _
  have hτr : ∀ w : ℂ, w.re < c → ‖τ w‖ < D.r := fun w hw =>
    norm_tau he D.pos (lt_of_lt_of_le hw hc)
  have hτe : ∀ w, γ (τ w ^ e) = γ (cexp w) := fun w => by simp only [τ, tau_pow he]
  set T := (puiseuxRoots p ι D.e).toFinset
  have hopen : ∀ᶠ w in 𝓝 w₀, w.re < c :=
    (isOpen_lt continuous_re continuous_const).mem_nhds hw₀
  have hmem : ∀ᶠ w in 𝓝 w₀, ∃ s ∈ T, g w = s.sumAt (τ w) := by
    filter_upwards [hroot, hopen] with w hw hwc
    have hreg := hDreg (τ w) (hτ0 w) (hτr w hwc)
    rw [hτe] at hreg
    have hw' : (spec p (γ (τ w ^ (D.e : ℕ)))).eval (g w) = 0 := by
      rw [hτe]; exact hw
    obtain ⟨s, hs, hsv⟩ := D.exists_eq_sumAt (hτ0 w) (hτr w hwc) (by rw [hτe]; exact hreg.1) hw'
    exact ⟨s, Multiset.mem_toFinset.2 hs, hsv⟩
  obtain ⟨s₀, hs₀, h0⟩ := hmem.self_of_nhds
  have hs₀' : s₀ ∈ puiseuxRoots p ι D.e := Multiset.mem_toFinset.1 hs₀
  have hpunct : ∀ w : ℂ, w.re < c → τ w ∈ punctured D.r := fun w hw => ⟨hτ0 w, hτr w hw⟩
  have hanal : ∀ s ∈ puiseuxRoots p ι D.e, ∀ w : ℂ, w.re < c →
      AnalyticAt ℂ (fun w => s.sumAt (τ w)) w := fun s hs w hw =>
    ((D.represents s hs).analyticOnNhd _ (hpunct w hw)).comp
      ((analyticAt_id.div_const (c := (e : ℂ))).cexp)
  have hinj : Set.InjOn (fun s : ℂ⸨X⸩ => s.sumAt (τ w₀)) T := by
    intro s₁ h₁ s₂ h₂ h12
    have hreg := hDreg (τ w₀) (hτ0 w₀) (hτr w₀ hw₀)
    have hnd := nodup_roots hreg.2
    rw [D.roots_spec (hτ0 w₀) (hτr w₀ hw₀) hreg.1] at hnd
    exact Multiset.inj_on_of_nodup_map hnd s₁ (Multiset.mem_toFinset.1 h₁) s₂
      (Multiset.mem_toFinset.1 h₂) h12
  exact ⟨s₀, hs₀', eventuallyEq_of_choice T (fun s w => s.sumAt (τ w))
    (fun s hs => (hanal s (Multiset.mem_toFinset.1 hs) w₀ hw₀).continuousAt) hinj hgc hmem hs₀ h0⟩

/-- The Laurent normal form of a nonzero branch, on a disc where a logarithm of the unit exists. -/
theorem exists_log_radius {s : ℂ⸨X⸩} {r : ℝ} (hr : 0 < r) (hs : Represents s r s.sumAt) (hs0 : s ≠ 0) :
    ∃ ρ > 0, ρ ≤ r ∧ ρ ≤ 1 ∧ ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g (ball 0 ρ) ∧ g 0 ≠ 0 ∧
      (∀ z : ℂ, z ≠ 0 → ‖z‖ < ρ → s.sumAt z = z ^ s.order * g z) ∧
      ∀ z ∈ ball (0 : ℂ) ρ, g z / g 0 ∈ slitPlane := by
  obtain ⟨g, hg, hfg, hg0⟩ := hs.normal
  have hg0' : g 0 ≠ 0 := by rw [hg0]; exact fun h => hs0 (HahnSeries.coeff_order_eq_zero.1 h)
  have hc : ContinuousAt (fun z => g z / g 0) 0 :=
    (hg 0 (mem_ball_self hr)).continuousAt.div_const _
  have h1 : g 0 / g 0 ∈ slitPlane := by rw [div_self hg0']; exact one_mem_slitPlane
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1
    (hc.eventually (isOpen_slitPlane.mem_nhds h1))
  refine ⟨min (min ε r) 1, by positivity, (min_le_left _ _).trans (min_le_right _ _),
    min_le_right _ _, g, fun z hz => hg z (ball_subset_ball ((min_le_left _ _).trans
      (min_le_right _ _)) hz), hg0', fun z hz0 hz => ?_, fun z hz => hball z (ball_subset_ball
      ((min_le_left _ _).trans (min_le_left _ _)) hz)⟩
  have hzr : ‖z‖ < r := lt_of_lt_of_le hz ((min_le_left _ _).trans (min_le_right _ _))
  exact hfg ⟨hz0, hzr⟩

theorem sumAt_zero' (z : ℂ) : (0 : ℂ⸨X⸩).sumAt z = 0 := by
  show ∑' n, (0 : ℂ⸨X⸩).coeff n * z ^ n = 0
  simp

/-- **A logarithm of an algebraic germ is Nilsson at a puncture.** -/
theorem nilsAt_log {ι : ℂ[X] →+* ℂ⸨X⸩} {γ : ℂ → ℂ} (D : PuiseuxData p ι γ)
    (hDreg : ∀ t : ℂ, t ≠ 0 → ‖t‖ < D.r → γ (t ^ (D.e : ℕ)) ∈ Regular p)
    (hSe : ∃ c : ℝ, ∀ w : ℂ, w.re < c → γ (cexp w) ∉ S)
    (hch : Continuous fun w => γ (cexp w)) {g L : ℂ → ℂ}
    (hroot : ∀ᶠ z in 𝓝 t₀, (spec p z).eval (g z) = 0)
    (hexp : ∀ᶠ z in 𝓝 t₀, cexp (L z) = g z) {φ : O S t₀} (hφ : rep φ =ᶠ[𝓝 t₀] L) :
    NilsAt φ (fun w => γ (cexp w)) := by
  obtain ⟨c₁, hc₁⟩ := hSe
  set e : ℕ := (D.e : ℕ)
  have he : 0 < e := D.e.pos
  have he' : (e : ℂ) ≠ 0 := by exact_mod_cast he.ne'
  set T := ((puiseuxRoots p ι D.e).toFinset).filter (· ≠ 0)
  have hrad : ∀ s ∈ T, ∃ ρ > 0, ρ ≤ D.r ∧ ρ ≤ 1 ∧ ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g (ball 0 ρ) ∧
      g 0 ≠ 0 ∧ (∀ z : ℂ, z ≠ 0 → ‖z‖ < ρ → s.sumAt z = z ^ s.order * g z) ∧
      ∀ z ∈ ball (0 : ℂ) ρ, g z / g 0 ∈ slitPlane := fun s hs => by
    rw [Finset.mem_filter, Multiset.mem_toFinset] at hs
    exact exists_log_radius D.pos (D.represents s hs.1) hs.2
  choose! ρ hρpos hρr hρ1 Gu hGu hGu0 hGuf hGus using hrad
  obtain ⟨R, hR, hRle⟩ := exists_pos_le_fin T.finite_toSet (f := ρ) fun s hs => hρpos s hs
  set c := min c₁ (min (e * Real.log D.r) (e * Real.log R))
  refine ⟨c, fun w hw => hc₁ w (lt_of_lt_of_le hw (min_le_left _ _)),
    fun w₀ hw₀ δ hδ F hF hF0 => ?_⟩
  set G : I → ℂ → ℂ := fun s z => cexp (F s z)
  have hG : IsContinuation δ G := IsContinuation.exp hF
  have hδ0 : 𝓝 (δ 0) = 𝓝 t₀ := by rw [δ.source]
  have hroot0 : ∀ᶠ z in 𝓝 (δ 0), (spec p z).eval (G 0 z) = 0 := by
    rw [hδ0]
    filter_upwards [hF0, hφ, hexp, hroot] with z h1 h2 h3 h4
    simp only [G]; rw [h1, h2, h3]; exact h4
  have hend := root_of_continuation (p := p) δ.continuous hG hroot0 1
  rw [δ.target] at hend
  have hF1an : AnalyticAt ℂ (F 1) (γ (cexp w₀)) := by
    have := hF.analyticAt 1; rwa [δ.target] at this
  have hFc : ContinuousAt (fun w => F 1 (γ (cexp w))) w₀ :=
    hF1an.continuousAt.comp (f := fun w => γ (cexp w)) hch.continuousAt
  have hGc : ContinuousAt (fun w => G 1 (γ (cexp w))) w₀ := hFc.cexp
  have hroot1 : ∀ᶠ w in 𝓝 w₀, (spec p (γ (cexp w))).eval (G 1 (γ (cexp w))) = 0 :=
    hch.continuousAt.eventually hend
  obtain ⟨s₀, hs₀, hbr⟩ := exists_branch D hDreg (c := c)
    ((min_le_right _ _).trans (min_le_left _ _)) hw₀ hGc hroot1
  have hs00 : s₀ ≠ 0 := by
    rintro rfl
    have := hbr.self_of_nhds
    simp only [G, sumAt_zero'] at this
    exact Complex.exp_ne_zero _ this
  have hsT : s₀ ∈ T := Finset.mem_filter.2 ⟨Multiset.mem_toFinset.2 hs₀, hs00⟩
  set ρ₀ := ρ s₀
  have hRρ : R ≤ ρ₀ := hRle s₀ hsT
  set τ : ℂ → ℂ := fun w => cexp (w / e)
  have hτ0 : ∀ w, τ w ≠ 0 := fun w => Complex.exp_ne_zero _
  have hτb : ∀ w : ℂ, w.re < c → τ w ∈ ball (0 : ℂ) ρ₀ := fun w hw => by
    rw [mem_ball_zero_iff]
    exact lt_of_lt_of_le (norm_tau he hR (lt_of_lt_of_le hw
      ((min_le_right _ _).trans (min_le_right _ _)))) hRρ
  set H : ℂ → ℂ := fun q => Complex.log ((Gu s₀) q / (Gu s₀) 0)
  have hHan : ∀ q ∈ ball (0 : ℂ) ρ₀, AnalyticAt ℂ H q := fun q hq =>
    (AnalyticAt.div_const (hGu s₀ hsT q hq)).clog (hGus s₀ hsT q hq)
  set ord : ℤ := s₀.order
  set K : ℂ := F 1 (γ (cexp w₀)) - ((ord : ℂ) / e * w₀ + H (τ w₀))
  set u : ℂ → ℂ := fun w => (ord : ℂ) / e * w + H (τ w) + K
  have hτan : ∀ w, AnalyticAt ℂ τ w := fun w => (analyticAt_id.div_const (c := (e : ℂ))).cexp
  have huan : AnalyticOnNhd ℂ u {w | w.re < c} := fun w hw =>
    ((analyticAt_const.mul analyticAt_id).add ((hHan _ (hτb w hw)).comp (hτan w))).add
      analyticAt_const
  have hpow : ∀ w, τ w ^ ord = cexp ((ord : ℂ) / e * w) := fun w => by
    rw [← Complex.exp_int_mul]; congr 1; ring
  have hexpu : ∀ w : ℂ, w.re < c →
      cexp (u w) = s₀.sumAt (τ w) * (cexp K / (Gu s₀) 0) := by
    intro w hw
    have hb := hτb w hw
    have hne' := slitPlane_ne_zero (hGus s₀ hsT _ hb)
    rw [hGuf s₀ hsT (τ w) (hτ0 w) (mem_ball_zero_iff.1 hb)]
    simp only [u, H]
    rw [Complex.exp_add, Complex.exp_add, Complex.exp_log hne', ← hpow]
    field_simp
    rw [mul_comm]
  have hK : cexp K / (Gu s₀) 0 = 1 := by
    have h1 := hexpu w₀ hw₀
    have h2 : u w₀ = F 1 (γ (cexp w₀)) := by simp only [u, K]; ring
    have h3 : cexp (F 1 (γ (cexp w₀))) = s₀.sumAt (τ w₀) := hbr.self_of_nhds
    rw [h2, h3] at h1
    have hne : s₀.sumAt (τ w₀) ≠ 0 := by rw [← h3]; exact Complex.exp_ne_zero _
    have := (mul_right_eq_self₀.1 h1.symm)
    rcases this with h | h
    · exact h
    · exact absurd h hne
  have hopen : ∀ᶠ w in 𝓝 w₀, w.re < c := (isOpen_lt continuous_re continuous_const).mem_nhds hw₀
  have heq : (fun w => F 1 (γ (cexp w))) =ᶠ[𝓝 w₀] u := by
    refine eventuallyEq_of_exp hFc (huan w₀ hw₀).continuousAt ?_ (by simp only [u, K]; ring)
    filter_upwards [hbr, hopen] with w h1 h2
    rw [hexpu w h2, hK, mul_one]
    exact h1
  -- `u` is Nilsson
  have hHN : Nils fun w => H (τ w) :=
    ⟨⟨e, he, 0, Polynomial.C H, ρ₀, hρpos s₀ hsT, hρ1 s₀ hsT, CoeffAn.C hHan, e * Real.log ρ₀,
      fun w _ => by simp [ev_C, τ]⟩⟩
  have huN : Nils u := by
    have := (((Nils.const ((ord : ℂ) / e)).mul Nils.id).add hHN).add (Nils.const K)
    convert this using 1
  exact ⟨u, huN, huan, heq⟩

theorem spec_eval_zero' (z : ℂ) : (spec p z).eval 0 = (p.coeff 0).eval z := by
  rw [← coeff_zero_eq_eval_zero, spec, coeff_map]; rfl

/-- **Logarithms of nonvanishing algebraic germs continue.** -/
theorem cont_log {g L : ℂ → ℂ} (hgC : Cont S t₀ g)
    (hroot : ∀ᶠ z in 𝓝 t₀, (spec p z).eval (g z) = 0)
    (hZ : ∀ z ∉ S, (p.coeff 0).eval z ≠ 0) (hL : AnalyticAt ℂ L t₀)
    (hexp : ∀ᶠ z in 𝓝 t₀, cexp (L z) = g z) : Cont S t₀ L := by
  refine ⟨hL, fun x δ hδ => ?_⟩
  obtain ⟨G, hG, hG0⟩ := hgC.2 x δ hδ
  have hδ0 : 𝓝 (δ 0) = 𝓝 t₀ := by rw [δ.source]
  have hroot0 : ∀ᶠ z in 𝓝 (δ 0), (spec p z).eval (G 0 z) = 0 := by
    rw [hδ0]; filter_upwards [hG0, hroot] with z h1 h2; rw [h1]; exact h2
  have hne : ∀ s, G s (δ s) ≠ 0 := by
    intro s h
    have := (root_of_continuation (p := p) δ.continuous hG hroot0 s).self_of_nhds
    rw [h, spec_eval_zero'] at this
    exact hZ (δ s) (hδ s) this
  have hlam : cexp (L t₀) = G 0 (δ 0) := by
    rw [δ.source, hexp.self_of_nhds]
    have := hG0.self_of_nhds; exact this.symm
  obtain ⟨F, hF, hF0, hFe⟩ := cont_log_path δ.continuous hG hne hlam
  refine ⟨F, hF, ?_⟩
  have h1 : ContinuousAt (F 0) t₀ := by
    have := (hF.analyticAt 0).continuousAt; rwa [δ.source] at this
  refine eventuallyEq_of_exp h1 hL.continuousAt ?_ (by rw [← hF0, δ.source])
  have h2 := hFe 0
  rw [hδ0] at h2
  filter_upwards [h2, hG0, hexp] with z a1 a2 a3
  rw [a1, a2, a3]

/-- **A logarithm of a nonvanishing algebraic germ lies in the Nilsson ring.** -/
theorem exists_logN (hS : S.Finite) (hreg : (Regular p)ᶜ ⊆ S) (ht₀ : t₀ ∉ S)
    (hZ : ∀ z ∉ S, (p.coeff 0).eval z ≠ 0) {g L : ℂ → ℂ} (hg : AnalyticAt ℂ g t₀)
    (hroot : ∀ᶠ z in 𝓝 t₀, (spec p z).eval (g z) = 0) (hL : AnalyticAt ℂ L t₀)
    (hexp : ∀ᶠ z in 𝓝 t₀, cexp (L z) = g z) :
    ∃ ψ : NR t₀ hS, rep (ψ : O S t₀) =ᶠ[𝓝 t₀] L := by
  have hfin : (Regular p)ᶜ.Finite := hS.subset hreg
  have hLC : Cont S t₀ L := cont_log (cont_of_root hreg ht₀ hg hroot) hroot hZ hL hexp
  refine ⟨⟨Analytic.mk hLC, fun c _ => ?_, ?_⟩, rep_mk hLC⟩
  · obtain ⟨D, hD⟩ := exists_puiseuxData_regular_at hfin c
    exact nilsAt_log D hD (chartAt_avoid hS c) (continuous_chartAt c) hroot hexp (rep_mk hLC)
  · obtain ⟨D, hD⟩ := exists_puiseuxData_regular_infty hfin
    exact nilsAt_log D hD (chartInf_avoid hS) continuous_chartInf hroot hexp (rep_mk hLC)

end SemialgMoments.ThmE.LogN
