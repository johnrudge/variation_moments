module

public import SemialgMoments.Families.Rays1Aff
public import SemialgMoments.Families.VarInclR
public import SemialgMoments.Families.ExpReduceR

/-!
# Corollary rays(1) over `ℝ`

Real-parameter versions of `Families/Rays1.lean`, `Families/Rays1Aff.lean`: for a presentation
over `ℝ` (`HasPresR n M`), every branch of the moment series on a ray `t = ζ r` (`rays1_rayR`),
and every branch of `H(s) = G(1/s)/s` on a ray `s = a + ξ r` (`rays1_affR`), lies in `ℐ_n` over
the parameters `ℝ`. The points `ζ, a, ξ` are arbitrary complex numbers.
-/

@[expose] public section
noncomputable section

open Complex Filter Topology Set MeasureTheory Metric unitInterval MvPolynomial
open OAI.NumberTheory.Transcendence Problem26

namespace SemialgMoments.ArithVar

open VarN Monodromy BranchClaim

/-- **`2πi ℐ_{n-1} ⊆ ℐ_n`** over `ℝ`. -/
theorem inIK_univ_of_inTwoPiIK {n : ℕ} {Δ : ℝ → ℂ} (h : InTwoPiIK Set.univ n Δ) :
    InIK Set.univ n Δ := by
  cases n with
  | zero =>
    refine (InIK.zero Set.univ 0).congr ?_
    filter_upwards [show ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), Δ t = 0 from h] with t ht using ht
  | succ q =>
    obtain ⟨P, hP, hΔ⟩ := h
    refine ((hP.const_mul (c := 2 * Real.pi * Complex.I) Geo.SA.const_univ).mono
      (Nat.le_succ q)).congr ?_
    filter_upwards [hΔ] with r hr using hr

theorem pair_cutR {N : ℕ} {f g : (Fin N → ℝ) → ℂ} (hf : Geo.SA Set.univ f) (hg : Geo.SA Set.univ g)
    (hint : ∀ m : ℕ, Integrable fun x => f x ^ m * g x) :
    ∃ (B : ℝ) (c : (Fin N → ℝ) → ℂ), 0 < B ∧ Geo.SA Set.univ c ∧ (∀ x, c x ≠ 0 → ‖f x‖ ≤ B) ∧
      (∀ x, ‖c x‖ ≤ ‖g x‖) ∧ ∀ m : ℕ, ∫ x, f x ^ m * g x = ∫ x, f x ^ m * c x := by
  obtain ⟨R, hR⟩ := SemialgMoments.R.ess_bounded hf hg hint
  obtain ⟨nb, hnb⟩ := exists_nat_ge (max R 0)
  have hn : Geo.SA Set.univ (fun _ : Fin N → ℝ => (nb : ℝ)) := Geo.SA.natCast nb
  refine ⟨nb + 1, fun x => if ‖f x‖ ≤ nb then g x else 0, by positivity, by sadef,
    fun x hx => ?_, fun x => ?_, fun m => ?_⟩
  · by_contra h
    simp only [show ¬ ‖f x‖ ≤ nb from fun h' => h (h'.trans (by linarith)), ite_false] at hx
    exact hx rfl
  · simp only; split_ifs <;> simp
  · refine integral_congr_ae ?_
    filter_upwards [hR] with x hx
    by_cases h : ‖f x‖ ≤ nb
    · simp [h]
    · have : g x = 0 := by
        by_contra h0
        exact h ((hx h0).trans ((le_max_left _ _).trans hnb))
      simp [h, this]


theorem inI_series_rayR {n : ℕ} {M : ℕ → ℂ} (hM : HasPresR n M) (ζ : ℂ)
    {G : ℂ → ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (hG : ∀ t : ℂ, ‖t‖ < ρ → HasSum (fun m => M m * t ^ m) (G t)) :
    InIK Set.univ n (fun r => G (ζ * r)) := by
  obtain ⟨P, hN, hPM⟩ := hM
  have hf := fun i => semialgFunR_iff.1 (P.semialg_f i)
  have hg := fun i => semialgFunR_iff.1 (P.semialg_g i)
  have hcut := fun i => pair_cutR (hf i) (hg i) (P.integrable i)
  choose B c hB hcsa hcb hcg hcm using hcut
  have hfm := fun i => SemialgMoments.R.measurable_of_sa (hf i)
  have hcmeas := fun i => SemialgMoments.R.measurable_of_sa (hcsa i)
  have hci : ∀ i, Integrable (c i) := fun i => by
    have h0 := P.integrable i 0
    simp only [pow_zero, one_mul] at h0
    exact Integrable.mono' h0.norm (hcmeas i).aestronglyMeasurable
      (Eventually.of_forall (hcg i))
  set Bs : ℝ := ∑ i, B i + 1 with hBs
  have hBs0 : 0 < Bs := by
    have : 0 ≤ ∑ i, B i := Finset.sum_nonneg fun i _ => (hB i).le
    linarith
  have hBi : ∀ i, B i ≤ Bs := fun i => by
    have : B i ≤ ∑ i, B i :=
      Finset.single_le_sum (f := B) (fun i _ => (hB i).le) (Finset.mem_univ i)
    linarith
  set K : ∀ i, (Fin (P.N i + 1) → ℝ) → ℂ := fun i y =>
    c i (Fin.tail y) / (1 - ζ * ((y 0 : ℝ) : ℂ) * P.f i (Fin.tail y)) with hK
  have hKsa : ∀ i, Geo.SA Set.univ (K i) := fun i => by
    have h1 := hf i
    have h2 := hcsa i
    have h3 : Geo.SA Set.univ (fun _ : Fin (P.N i + 1) → ℝ => ζ) := Geo.SA.const_univ
    simp only [hK]
    unfold Fin.tail
    sadef
  set ε : ℝ := min (ρ / (‖ζ‖ + 1)) (1 / (2 * (‖ζ‖ + 1) * Bs)) with hε
  have hε0 : 0 < ε := lt_min (by positivity) (by positivity)
  have hsmall : ∀ r : ℝ, 0 < r → r < ε → ‖ζ * (r : ℂ)‖ < ρ ∧ ∀ i, ‖ζ * (r : ℂ)‖ * B i ≤ 1 / 2 := by
    intro r hr0 hrε
    have hn : ‖ζ * (r : ℂ)‖ ≤ (‖ζ‖ + 1) * r := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0]
      nlinarith [norm_nonneg ζ]
    have h1 : r < ρ / (‖ζ‖ + 1) := hrε.trans_le (min_le_left _ _)
    have h2 : r < 1 / (2 * (‖ζ‖ + 1) * Bs) := hrε.trans_le (min_le_right _ _)
    have hz1 : 0 < ‖ζ‖ + 1 := by positivity
    refine ⟨hn.trans_lt ?_, fun i => ?_⟩
    · rw [lt_div_iff₀ hz1] at h1; linarith
    · rw [lt_div_iff₀ (by positivity)] at h2
      calc ‖ζ * (r : ℂ)‖ * B i ≤ (‖ζ‖ + 1) * r * Bs :=
            mul_le_mul hn (hBi i) (hB i).le (by positivity)
        _ ≤ 1 / 2 := by nlinarith
  have hfib : ∀ i r x, fib (K i) r x = c i x / (1 - ζ * (r : ℂ) * P.f i x) := fun i r x => by
    simp only [fib, hK, Fin.tail_cons, Fin.cons_zero]
  have hrep : ∀ i, InIK Set.univ (P.N i) (fun r => ∫ x, fib (K i) r x) := fun i => by
    refine ⟨K i, hKsa i, ?_⟩
    filter_upwards [Ioo_mem_nhdsGT hε0] with r hr
    refine ⟨?_, rfl⟩
    obtain ⟨-, hs⟩ := hsmall r hr.1 hr.2
    have hb : ∀ x, ‖fib (K i) r x‖ ≤ 2 * ‖c i x‖ := fun x => by
      rw [hfib]
      by_cases h : c i x = 0
      · simp [h]
      · have h1 : ‖ζ * (r : ℂ) * P.f i x‖ ≤ 1 / 2 := by
          rw [norm_mul]
          exact (mul_le_mul_of_nonneg_left (hcb i x h) (norm_nonneg _)).trans (hs i)
        have h2 : 1 / 2 ≤ ‖1 - ζ * (r : ℂ) * P.f i x‖ := by
          have := norm_sub_norm_le (1 : ℂ) (ζ * (r : ℂ) * P.f i x)
          rw [norm_one] at this
          linarith
        rw [norm_div]
        rw [div_le_iff₀ (by linarith)]
        nlinarith [norm_nonneg (c i x)]
    refine Integrable.mono' ((hci i).norm.const_mul 2) ?_ (Eventually.of_forall hb)
    have : Measurable (fib (K i) r) := by
      have e : fib (K i) r = fun x => c i x / (1 - ζ * (r : ℂ) * P.f i x) := funext (hfib i r)
      rw [e]
      exact (hcmeas i).div (measurable_const.sub (measurable_const.mul (hfm i)))
    exact this.aestronglyMeasurable
  have hsumI : InIK Set.univ n (fun r => ∑ i, ∫ x, fib (K i) r x) :=
    InIK.sum _ fun i _ => (hrep i).mono (hN i)
  refine hsumI.congr ?_
  filter_upwards [Ioo_mem_nhdsGT hε0] with r hr
  obtain ⟨hρr, hs⟩ := hsmall r hr.1 hr.2
  have H1 := hG _ hρr
  have H2 : HasSum (fun m => M m * (ζ * (r : ℂ)) ^ m)
      (∑ i, ∫ x, c i x / (1 - ζ * (r : ℂ) * P.f i x)) := by
    have := hasSum_sum (s := Finset.univ) fun i _ =>
      pair_hasSum (hfm i) (hcmeas i) (hci i) (hcb i) (hs i)
    convert this using 1
    funext m
    rw [← hPM m, SemialgPairR.moment, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hcm i m]
  rw [H1.unique H2]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [hfib]


def scalePairR (P : SemialgPairR) (c : ℂ) : SemialgPairR where
  r := P.r
  N := P.N
  f := fun i x => c * P.f i x
  g := P.g
  semialg_f := fun i => by
    have h1 := semialgFunR_iff.1 (P.semialg_f i)
    have h2 : Geo.SA Set.univ (fun _ : Fin (P.N i) → ℝ => c) := Geo.SA.const_univ
    exact semialgFunR_iff.2 (by sadef)
  semialg_g := P.semialg_g
  integrable := fun i m => by
    have := (P.integrable i m).const_mul (c ^ m)
    refine this.congr (Eventually.of_forall fun x => ?_)
    simp only [mul_pow]; ring

theorem scalePairR_moment (P : SemialgPairR) (c : ℂ) (m : ℕ) :
    (scalePairR P c).moment m = c ^ m * P.moment m := by
  simp only [SemialgPairR.moment, scalePairR, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← integral_const_mul]
  congr 1; funext x; rw [mul_pow]; ring

theorem hasPresR_scale {n : ℕ} {M : ℕ → ℂ} (h : HasPresR n M) (c : ℂ) :
    HasPresR n fun m => c ^ m * M m := by
  obtain ⟨P, hN, hM⟩ := h
  exact ⟨scalePairR P c, hN, fun m => by rw [scalePairR_moment, hM]⟩


def shiftPairR (P : SemialgPairR) (c₁ c₀ : ℂ) : SemialgPairR where
  r := P.r
  N := P.N
  f := fun i x => c₁ * P.f i x + c₀
  g := P.g
  semialg_f := fun i => by
    have h1 := semialgFunR_iff.1 (P.semialg_f i)
    have h2 : Geo.SA Set.univ (fun _ : Fin (P.N i) → ℝ => c₁) := Geo.SA.const_univ
    have h3 : Geo.SA Set.univ (fun _ : Fin (P.N i) → ℝ => c₀) := Geo.SA.const_univ
    exact semialgFunR_iff.2 (by sadef)
  semialg_g := P.semialg_g
  integrable := fun i m => by
    have : (fun x => (c₁ * P.f i x + c₀) ^ m * P.g i x) = fun x =>
        ∑ k ∈ Finset.range (m + 1), (c₁ ^ k * c₀ ^ (m - k) * (m.choose k : ℂ)) *
          (P.f i x ^ k * P.g i x) := by
      funext x
      rw [add_pow, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [mul_pow]; ring
    rw [this]
    exact integrable_finsetSum _ fun k _ => (P.integrable i k).const_mul _

theorem shiftPairR_moment (P : SemialgPairR) (c₁ c₀ : ℂ)
    (m : ℕ) : (shiftPairR P c₁ c₀).moment m =
      ∑ k ∈ Finset.range (m + 1), (m.choose k : ℂ) * c₀ ^ (m - k) * c₁ ^ k * P.moment k := by
  change ∑ i : Fin P.r, ∫ x, (c₁ * P.f i x + c₀) ^ m * P.g i x = _
  simp only [SemialgPairR.moment, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : (fun x => (c₁ * P.f i x + c₀) ^ m * P.g i x) = fun x =>
      ∑ k ∈ Finset.range (m + 1), (m.choose k : ℂ) * c₀ ^ (m - k) * c₁ ^ k *
        (P.f i x ^ k * P.g i x) := by
    funext x
    rw [add_pow, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_pow]; ring
  rw [e, integral_finsetSum _ fun k _ => ((P.integrable i k).const_mul _)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_const_mul]

theorem hasPresR_shift {n : ℕ} {M : ℕ → ℂ} (h : HasPresR n M) (c₁ c₀ : ℂ) :
    HasPresR n fun m => ∑ k ∈ Finset.range (m + 1), (m.choose k : ℂ) * c₀ ^ (m - k) * c₁ ^ k * M k := by
  obtain ⟨P, hN, hM⟩ := h
  exact ⟨shiftPairR P c₁ c₀, hN, fun m => by rw [shiftPairR_moment]; simp only [hM]⟩


theorem rays1_rayR {n : ℕ} {M : ℕ → ℂ} (hM : HasPresR n M) {ζ : ℂ}
    (hζ : ζ ≠ 0) {β : ℝ → ℂ} (h : OneOfRay M ζ β) : InIK Set.univ n β := by
  obtain ⟨G, ρ, t₀, t₁, γ, F, Φ, hG, ht₀, ht₁, hγ, h0, h1, hF, hF0, hΦ, hΦ1, hβ⟩ := h
  have hρ : 0 < ρ := (norm_nonneg _).trans_lt ht₀
  have hGa := chk_analytic hρ hG
  have hζn : 0 < ‖ζ‖ := norm_pos_iff.2 hζ
  set t₁' : ℝ := min t₁ (ρ / (2 * ‖ζ‖)) with ht₁'
  have ht₁'0 : 0 < t₁' := lt_min ht₁ (by positivity)
  have ht₁'t : t₁' ≤ t₁ := min_le_left _ _
  have hdisc : ∀ x : ℝ, 0 < x → x ≤ t₁' → ‖ζ * (x : ℂ)‖ < ρ := fun x hx hx' => by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx]
    have : x ≤ ρ / (2 * ‖ζ‖) := hx'.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at this
    nlinarith
  -- the first path: `γ`, then down the ray to `ζ t₁'`
  set γp : Path t₀ (ζ * t₁) := ⟨⟨γ, hγ⟩, h0, h1⟩
  have hγp : PCont γp (G : GermAt t₀) (Φ : GermAt (ζ * t₁)) :=
    ⟨F, hF, Germ.coe_eq.2 hF0, Germ.coe_eq.2 hΦ1.symm⟩
  have hseg : PCont (linePath (ζ * t₁) (ζ * t₁')) (Φ : GermAt (ζ * t₁))
      (Φ : GermAt (ζ * t₁')) := by
    refine PCont.of_analytic _ fun s => ?_
    have e : linePath (ζ * t₁) (ζ * t₁') s = ζ * ((t₁ + (s : ℝ) * (t₁' - t₁) : ℝ) : ℂ) := by
      rw [linePath_apply]; push_cast; ring
    rw [e]
    have hs0 := s.2.1
    have hs1 := s.2.2
    refine hΦ _ ?_ ?_ <;> nlinarith
  obtain ⟨F₁, hF₁, hF₁0, hF₁1⟩ := pCont_trans hγp hseg
  -- the second path: straight to `ζ t₁'` inside the disc
  have hmem : ζ * (t₁' : ℂ) ∈ ball (0 : ℂ) ρ := mem_ball_zero_iff.2 (hdisc t₁' ht₁'0 le_rfl)
  obtain ⟨F₂, hF₂, hF₂0, hF₂1⟩ : PCont (linePath t₀ (ζ * t₁')) (G : GermAt t₀)
      (G : GermAt (ζ * t₁')) :=
    PCont.of_analytic _ fun s => hGa _ (linePath_mem_ball (mem_ball_zero_iff.2 ht₀) hmem s)
  have hV : VarOfRay M ζ (fun r => Φ (ζ * r) - G (ζ * r)) :=
    ⟨G, ρ, t₀, t₁', _, _, F₁, F₂, Φ, G, hG, ht₀, ht₁'0, (γp.trans _).continuous,
      (linePath t₀ (ζ * t₁')).continuous, (γp.trans _).source, (linePath _ _).source,
      (γp.trans _).target, (linePath _ _).target, hF₁, hF₂, Germ.coe_eq.1 hF₁0,
      Germ.coe_eq.1 hF₂0, fun x hx hx' => ⟨hΦ x hx (hx'.trans ht₁'t),
        hGa _ (mem_ball_zero_iff.2 (hdisc x hx hx'))⟩, Germ.coe_eq.1 hF₁1.symm,
      Germ.coe_eq.1 hF₂1.symm, Eventually.of_forall fun r => rfl⟩
  have hΔ := inIK_univ_of_inTwoPiIK (VarN.varInclusionR (hasPresR_scale hM ζ) (varOf_of_varOfRay hζ hV))
  have hP := inI_series_rayR hM ζ hρ hG
  refine (hΔ.add hP).congr ?_
  filter_upwards [hβ] with r hr
  rw [hr]; ring


namespace VarN

open SemialgMoments.OneVar CubeDatum

theorem inIK_of_start1 {k : Set ℝ} {Ω : Set ℂ} {B : ℂ → (ℂ → ℂ) → Prop} {n : ℕ} {β : ℝ → ℂ} {t₀ : ℂ}
    {t₁ : ℝ} {γ : I → ℂ} {F : I → ℂ → ℂ} {Φ : ℂ → ℂ} (ht₁ : 0 < t₁) (hγ : Continuous γ)
    (h0 : γ 0 = t₀) (h1 : γ 1 = (t₁ : ℂ)⁻¹) (hF : IsContinuation γ F)
    (hs1 : ∀ᶠ s in 𝓝[≠] t₀, B s (F 0))
    (hΦ : ∀ x : ℝ, 0 < x → x ≤ t₁ → AnalyticAt ℂ Φ (x : ℂ)⁻¹)
    (hΦ1 : Φ =ᶠ[𝓝 ((t₁ : ℂ)⁻¹)] F 1)
    (hβ : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), β r = ((r : ℂ))⁻¹ * Φ ((r : ℂ))⁻¹)
    (hfin : Ωᶜ.Finite) (hB : BranchSys Ω B)
    (hray : ∀ (g : ℂ → ℂ) (x₁ : ℝ), 0 < x₁ → (x₁ : ℂ)⁻¹ ∈ Ω → B ((x₁ : ℂ)⁻¹) g →
      (∀ x : ℝ, 0 < x → x ≤ x₁ → AnalyticAt ℂ g (x : ℂ)⁻¹) →
      InIK k n fun r => ((r : ℂ))⁻¹ * g ((r : ℂ))⁻¹) :
    InIK k n β := by
  have hb1 : ∀ᶠ s in 𝓝[≠] ((t₁ : ℂ)⁻¹), B s (F 1) := by
    have := IsContinuation.branch_punctured hB hfin hγ hF (by rw [h0]; exact hs1) 1
    rwa [h1] at this
  have hev : ∀ᶠ s in 𝓝[≠] ((t₁ : ℂ)⁻¹), B s (F 1) ∧ s ∈ Ω ∧ Φ =ᶠ[𝓝 s] F 1 :=
    hb1.and ((Incl.eventually_mem_of_finite_compl hfin _).and
      ((eventually_eventually_nhds.2 hΦ1).filter_mono nhdsWithin_le_nhds))
  have hpos : ∀ᶠ x : ℝ in 𝓝[<] t₁, 0 < x := nhdsWithin_le_nhds (lt_mem_nhds ht₁)
  obtain ⟨x₁, ⟨hb, hxΩ, he⟩, hx0, hxt⟩ :=
    (((tendsto_inv_left ht₁).eventually hev).and (hpos.and self_mem_nhdsWithin)).exists
  have hxt' : x₁ < t₁ := hxt
  have := hray Φ x₁ hx0 hxΩ (hB.congr hb (EventuallyEq.symm he)) fun x hx hx' =>
    hΦ x hx (hx'.trans hxt'.le)
  exact this.congr (by filter_upwards [hβ] with r hr using hr)


theorem rays1StartR {n : ℕ} {M : ℕ → ℂ} (hM : HasPresR n M) {β : ℝ → ℂ} (hV : OneOfStart M β) :
    InIK Set.univ n β := by
  obtain ⟨J, 𝔇, K, c, u, hq, hser⟩ := LiftProof.liftHypR n M hM
  have hbd : ∀ j, ∃ c₀ : ℕ, ∀ x ∈ cube ((𝔇 j).q + 1),
      ‖eval ((𝔇 j).σ x) (𝔇 j).U‖ + 1 ≤ c₀ := fun j => by
    obtain ⟨R, hR⟩ := (isCompact_Icc (a := (0 : Fin ((𝔇 j).q + 1) → ℝ)) (b := 1)).exists_bound_of_continuousOn
      ((contDiff_evalR (𝔇 j).U).continuous.comp (𝔇 j).σ_smooth.continuous).continuousOn
    refine ⟨⌈R⌉₊ + 1, fun x hx => ?_⟩
    have h1 : ‖eval ((𝔇 j).σ x) (𝔇 j).U‖ ≤ R := hR x hx
    push_cast
    linarith [Nat.le_ceil R]
  choose cs hcs using hbd
  have hbu : ∀ k, ∃ c₀ : ℕ, ‖u k‖ + 1 ≤ c₀ := fun k =>
    ⟨⌈‖u k‖⌉₊ + 1, by push_cast; linarith [Nat.le_ceil ‖u k‖]⟩
  choose cu hcu using hbu
  set 𝔇' : Fin (K + J) → CubeDatum := Fin.append
    (fun k => ratDatum (c k) (u k) (cu k) (hcu k))
    (fun j => CubeDatum.susp (𝔇 j) (cs j) (hcs j)) with h𝔇'
  have hdim : ∀ i, (𝔇' i).q + 1 ≤ n + 1 := by
    intro i
    induction i using Fin.addCases with
    | left k => simp only [h𝔇', Fin.append_left]; omega
    | right j => simp only [h𝔇', Fin.append_right]; have := hq j; omega
  have hL : ∀ i, FibLocSysHyp (𝔇' i) := fun i => fibLocSysHyp_of_locTriv (WKOS.locTrivHyp _)
  obtain ⟨ET, hET, hTr⟩ := transport0_of_fib (kp := Set.univ) 𝔇' hdim hL
  choose E₁ hE₁ hB using hL
  set Ω : Set ℂ := {t | t ≠ 0 ∧ t⁻¹ ∉ ET ∧ ∀ i, t⁻¹ ∉ E₁ i} with hΩ
  have hinvfin : ∀ S : Set ℂ, S.Finite → {t : ℂ | t⁻¹ ∈ S}.Finite := fun S hS =>
    (hS.image fun w => w⁻¹).subset fun t ht => ⟨t⁻¹, ht, inv_inv t⟩
  have hfin : Ωᶜ.Finite := by
    refine (((finite_singleton (0 : ℂ)).union (hinvfin ET hET)).union
      (finite_iUnion fun i => hinvfin _ (hE₁ i))).subset ?_
    intro t ht
    simp only [hΩ, mem_compl_iff, mem_ofPred_eq, not_and_or, not_not, not_forall] at ht
    rcases ht with h | h | ⟨i, h⟩
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr (mem_iUnion.2 ⟨i, h⟩)
  have hΩo : IsOpen Ω := by
    have : Ω = (Ωᶜ)ᶜ := (compl_compl Ω).symm
    rw [this]; exact hfin.isClosed.isOpen_compl
  have hBt : BranchSys Ω (tA 𝔇') := tA_branchSys hB hΩo fun t ht => ⟨ht.1, ht.2.2⟩
  have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  have hBB : BranchSys Ω fun s f => tA 𝔇' s fun z => 2 * Real.pi * Complex.I * f z :=
    hBt.const_mul h2pi
  -- the seed
  set C : ℝ := ∑ j, (cs j : ℝ) + ∑ k, (cu k : ℝ) + 1 with hC
  have hCp : 0 < C := by positivity
  have hcsC : ∀ j, (cs j : ℝ) < C := fun j => by
    have h1 : (cs j : ℝ) ≤ ∑ j, (cs j : ℝ) :=
      Finset.single_le_sum (f := fun j => (cs j : ℝ)) (fun j _ => by positivity)
        (Finset.mem_univ j)
    have h2 : (0 : ℝ) ≤ ∑ k, (cu k : ℝ) := Finset.sum_nonneg fun k _ => by positivity
    linarith
  have hcuC : ∀ k, (cu k : ℝ) < C := fun k => by
    have h1 : (cu k : ℝ) ≤ ∑ k, (cu k : ℝ) :=
      Finset.single_le_sum (f := fun k => (cu k : ℝ)) (fun k _ => by positivity)
        (Finset.mem_univ k)
    have h2 : (0 : ℝ) ≤ ∑ j, (cs j : ℝ) := Finset.sum_nonneg fun j _ => by positivity
    linarith
  have hsmall : ∀ᶠ t in 𝓝[≠] (0 : ℂ), ‖t‖ < C⁻¹ := nhdsWithin_le_nhds
    (continuous_norm.continuousAt.eventually_lt continuousAt_const (by simpa using hCp))
  have hseed : ∀ᶠ t in 𝓝[≠] (0 : ℂ),
      tA 𝔇' t fun z => 2 * Real.pi * Complex.I * ∑' m, M m * z ^ m := by
    filter_upwards [eventually_nhdsNE_germ hser, hsmall, self_mem_nhdsWithin] with t ht hts ht0
    have ht0' : t ≠ 0 := ht0
    have hbig : C < ‖t⁻¹‖ := by
      have hnt : 0 < ‖t‖ := norm_pos_iff.2 ht0'
      rw [norm_inv]
      calc C = (C⁻¹)⁻¹ := (inv_inv C).symm
        _ < ‖t‖⁻¹ := (inv_lt_inv₀ (inv_pos.2 hCp) hnt).2 hts
    refine ⟨Fin.append (fun k s => 2 * Real.pi * Complex.I * (c k / (s - u k)))
      (fun j s => 2 * Real.pi * Complex.I * (𝔇 j).per (𝔇 j).σc s), fun i => ?_, ?_⟩
    · induction i using Fin.addCases with
      | left k =>
        simp only [h𝔇', Fin.append_left]
        refine ratDatum_afib fun h => ?_
        have := hcu k
        rw [h] at hbig
        linarith [hcuC k]
      | right j =>
        simp only [h𝔇', Fin.append_right]
        refine CubeDatum.susp_afib _ _ fun x hx h => ?_
        have := hcs j x hx
        rw [← h] at this
        linarith [hcsC j]
    · filter_upwards [ht, continuousAt_id.eventually_ne ht0'] with z hz hz0
      have hz0' : z ≠ 0 := hz0
      rw [hz, Fin.sum_univ_add]
      simp only [Fin.append_left, Fin.append_right, mul_add, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun k _ => ?_
        rw [rat_term hz0']; ring
      · exact Finset.sum_congr rfl fun j _ => by ring
  -- the ray
  have hray : ∀ (g : ℂ → ℂ) (x₁ : ℝ), 0 < x₁ → (x₁ : ℂ)⁻¹ ∈ Ω →
      tA 𝔇' ((x₁ : ℂ)⁻¹) (fun z => 2 * Real.pi * Complex.I * g z) →
      (∀ x : ℝ, 0 < x → x ≤ x₁ → AnalyticAt ℂ g (x : ℂ)⁻¹) →
      InIK Set.univ n fun r => ((r : ℂ))⁻¹ * g ((r : ℂ))⁻¹ := by
    rintro g x₁ hx₁ hxΩ ⟨a, ha, hg⟩ han
    have hx0 : (x₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hx₁.ne'
    rw [inv_inv] at ha
    have hh : (fun s : ℂ => s⁻¹ * (2 * Real.pi * Complex.I * g s⁻¹)) =ᶠ[𝓝 (x₁ : ℂ)]
        fun z => ∑ i, a i z := by
      have h1 := eventuallyEq_comp_inv hx0 hg
      filter_upwards [h1, continuousAt_id.eventually_ne hx0] with z h1 h2
      beta_reduce at h1
      rw [h1, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hz : z ≠ 0 := h2
      rw [inv_inv, ← mul_assoc, inv_mul_cancel₀ hz, one_mul]
    have hxE : (x₁ : ℂ) ∉ ET := by
      have := hxΩ.2.1
      rwa [inv_inv] at this
    obtain ⟨P, hP, hPe⟩ := hTr x₁ _ a hx₁ hxE ha hh fun x hx hx' => by
      have hx0' : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hx.ne'
      exact (analyticAt_inv hx0').mul
        (analyticAt_const.mul ((han x hx hx').comp (analyticAt_inv hx0')))
    refine hP.congr ?_
    filter_upwards [hPe] with r hr
    apply mul_left_cancel₀ h2pi
    rw [← hr]; ring
  obtain ⟨t₀, t₁, γ, F, Φ, ht₁, hγ, h0, h1, hF, hst, hΦ, hΦ1, hβ⟩ := hV
  exact inIK_of_start1 ht₁ hγ h0 h1 hF (hst Ω _ hfin hBB hseed) hΦ hΦ1 hβ hfin hBB hray

end VarN

theorem rays1_affR {n : ℕ} {M : ℕ → ℂ} (hM : HasPresR n M) {a ξ : ℂ}
    (hξ : ξ ≠ 0) {β : ℝ → ℂ} (h : OneOfAff M a ξ β) : InIK Set.univ n β := by
  obtain ⟨G, ρ, t₀, t₁, γ, F, Φ, hG, ht₀, hat₀, ht₁, hγ, h0, h1, hγa, hF, hF0, hΦ, hΦ1,
    hβ⟩ := h
  have hρ : 0 < ρ := (norm_nonneg _).trans_lt ht₀
  have hGa := chk_analytic hρ hG
  have hM' : HasPresR n (affMom M a ξ) := by
    exact hasPresR_shift hM ξ⁻¹ (-a / ξ)
  have hat₀' : a * t₀ ≠ 1 := fun h => by rw [h, norm_one] at hat₀; exact lt_irrefl _ hat₀
  have ht₁0 : t₁ ≠ 0 := ht₁.ne'
  obtain ⟨hd₁, -⟩ := hΦ t₁ ht₁ le_rfl
  set ν : ℂ → ℂ := fun t => ξ * t / (1 - a * t) with hν
  have hγt : ∀ {γ : unitInterval → ℂ}, Continuous γ → (∀ τ, a * γ τ ≠ 1) →
      Continuous fun τ => ν (γ τ) := fun {γ} hγ hγa =>
    (continuous_const.mul hγ).div (continuous_const.sub (continuous_const.mul hγ))
      fun τ => sub_ne_zero.2 (Ne.symm (hγa τ))
  have hν1 : ν (a + ξ * t₁)⁻¹ = (t₁ : ℂ)⁻¹ := by
    have ht₁' : (t₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht₁0
    simp only [hν]
    field_simp
    ring
  -- the start condition
  have hstart : ∀ {F : unitInterval → ℂ → ℂ}, F 0 =ᶠ[𝓝 t₀] G →
      ∀ (Ω : Set ℂ) (B : ℂ → (ℂ → ℂ) → Prop), Ωᶜ.Finite → VarN.BranchSys Ω B →
      (∀ᶠ s in 𝓝[≠] (0 : ℂ), B s fun t => ∑' m, affMom M a ξ m * t ^ m) →
      ∀ᶠ s in 𝓝[≠] (ν t₀), B s (mobG a ξ (F 0)) := by
    intro F hF0 Ω B hfin hB hseed
    have hid := eventually_affMom hG hρ (a := a) hξ
    have hseedG : ∀ᶠ s in 𝓝[≠] (0 : ℂ), B s (mobG a ξ G) := by
      filter_upwards [hseed, (eventually_eventually_nhds.2 hid).filter_mono nhdsWithin_le_nhds]
        with s hs hid'
      refine hB.congr hs ?_
      filter_upwards [hid'] with z hz
      exact hz.tsum_eq
    obtain ⟨ε, hε, hεB⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hseedG)
    -- a small starting point on the segment `[0, t₀]`
    have hcont : ContinuousAt (fun c : ℝ => ν ((c : ℂ) * t₀)) 0 := by
      simp only [hν]
      exact ContinuousAt.div (by fun_prop) (by fun_prop) (by simp)
    have hsmall : ∀ᶠ c : ℝ in 𝓝[>] (0 : ℝ), ‖ν ((c : ℂ) * t₀)‖ < ε ∧ c < 1 :=
      nhdsWithin_le_nhds ((hcont.norm.eventually_lt continuousAt_const (by simpa [hν] using hε)).and
        (eventually_lt_nhds one_pos))
    obtain ⟨c, ⟨hcε, hc1⟩, hc0⟩ := (hsmall.and self_mem_nhdsWithin).exists
    have hc0' : (0 : ℝ) < c := hc0
    set lam : unitInterval → ℝ := fun τ => c + (τ : ℝ) * (1 - c) with hlam
    have hlam0 : ∀ τ, 0 ≤ lam τ := fun τ => by
      have := τ.2.1; simp only [hlam]; nlinarith
    have hlam1 : ∀ τ, lam τ ≤ 1 := fun τ => by
      have := τ.2.2; simp only [hlam]; nlinarith
    set w : unitInterval → ℂ := fun τ => (lam τ : ℂ) * t₀ with hw
    have hwn : ∀ τ, ‖w τ‖ ≤ ‖t₀‖ := fun τ => by
      simp only [hw, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hlam0 τ)]
      exact mul_le_of_le_one_left (norm_nonneg _) (hlam1 τ)
    have hwa : ∀ τ, a * w τ ≠ 1 := fun τ h => by
      have : ‖a * w τ‖ ≤ ‖a * t₀‖ := by
        simp only [hw, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hlam0 τ)]
        nlinarith [norm_nonneg a, norm_nonneg t₀, hlam1 τ, hlam0 τ,
          mul_nonneg (norm_nonneg a) (norm_nonneg t₀)]
      rw [h, norm_one] at this
      exact lt_irrefl _ (this.trans_lt hat₀)
    set κ : unitInterval → ℂ := fun τ => ν (w τ) with hκ
    have hwc : Continuous w := by
      simp only [hw, hlam]; fun_prop
    have hκc : Continuous κ := hγt hwc hwa
    have hκan : ∀ τ, AnalyticAt ℂ (mobG a ξ G) (κ τ) := fun τ =>
      analyticAt_mobG (mob_den_ne (hwa τ) hξ) (by
        rw [mob_inv (hwa τ) hξ]
        exact hGa _ (mem_ball_zero_iff.2 ((hwn τ).trans_lt ht₀)))
    have hκ0 : κ 0 = ν ((c : ℂ) * t₀) := by simp [hκ, hw, hlam]
    have hκ1 : κ 1 = ν t₀ := by simp [hκ, hw, hlam]
    have hst0 : ∀ᶠ s in 𝓝[≠] (κ 0), B s (mobG a ξ G) := by
      have hne : ∀ᶠ s in 𝓝[≠] (κ 0), s ≠ 0 := by
        by_cases hk : κ 0 = 0
        · rw [hk]; exact self_mem_nhdsWithin
        · exact nhdsWithin_le_nhds (continuousAt_id.eventually_ne hk)
      have hball : ∀ᶠ s in 𝓝[≠] (κ 0), dist s 0 < ε := by
        refine nhdsWithin_le_nhds (isOpen_ball.mem_nhds ?_)
        rw [mem_ball, dist_zero_right, hκ0]; exact hcε
      filter_upwards [hne, hball] with s h1 h2 using hεB h2 h1
    have hP := VarN.IsContinuation.branch_punctured hB hfin hκc
      (Monodromy.isContinuation_const hκan) hst0 1
    rw [hκ1] at hP
    have heq : mobG a ξ (F 0) =ᶠ[𝓝 (ν t₀)] mobG a ξ G :=
      mobG_congr (mob_den_ne hat₀' hξ) (mob_inv hat₀' hξ) hF0
    filter_upwards [hP, (eventually_eventually_nhds.2 heq).filter_mono nhdsWithin_le_nhds]
      with s hs he
    exact hB.congr hs (EventuallyEq.symm he)
  -- the moved data
  have hV : VarN.OneOfStart (affMom M a ξ) (fun r => ξ * β r) := by
    refine ⟨ν t₀, t₁, fun τ => ν (γ τ), fun τ z => ξ / (a * z + ξ) * F τ (z / (a * z + ξ)),
      mobG a ξ Φ, ht₁, hγt hγ hγa, by simp only [h0], by simp only [h1]; exact hν1,
      isContinuation_mob hF hξ hγa, fun Ω B hfin hB hseed => hstart hF0 Ω B hfin hB hseed,
      fun x hx hx' => ?_, ?_, ?_⟩
    · obtain ⟨hd, hΦa⟩ := hΦ x hx hx'
      have hd' := aff_den hx.ne' hd
      exact analyticAt_mobG hd' (by rw [aff_pt hx.ne' hd]; exact hΦa)
    · exact mobG_congr (aff_den ht₁0 hd₁) (aff_pt ht₁0 hd₁) hΦ1
    · filter_upwards [hβ, Ioc_mem_nhdsGT ht₁] with r hr hr'
      obtain ⟨hd, -⟩ := hΦ r hr'.1 hr'.2
      have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr'.1.ne'
      simp only [mobG, aff_pt hr'.1.ne' hd, hr]
      rw [show a * (r : ℂ)⁻¹ + ξ = (a + ξ * r) / r by field_simp]
      field_simp
  have := (VarN.rays1StartR hM' hV).const_mul (c := ξ⁻¹) Geo.SA.const_univ
  refine this.congr (Eventually.of_forall fun r => ?_)
  show β r = ξ⁻¹ * (ξ * β r)
  rw [← mul_assoc, inv_mul_cancel₀ hξ, one_mul]


end SemialgMoments.ArithVar

end
