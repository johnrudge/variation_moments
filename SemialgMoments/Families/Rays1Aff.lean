module

public import SemialgMoments.Families.Rays1
public import SemialgMoments.Families.Susp

/-!
# Corollary `rays`(1) on the rays `s = a + ξ r`

Every branch of `H` on a ray `s = a + ξ r` (`a, ξ ∈ ℚ̄`, `ξ ≠ 0`) lies in `ℐ_n`.

Proof. By Lemma lift with an algebraic rational part (`liftHypQ`), near `t = 0`
`G(t) = Σ_k c_k/(1 - u_k t) + Σ_j t⁻¹ ∫_{σ_j} ω_{j,1/t}`.  Both kinds of term are
`(2πi)⁻¹ t⁻¹ a(1/t)` with `a` a fibre-period germ of a cube datum of dimension one more:
`c/(s - u)` for `ratDatum` (`ratDatum_afib`) and `∫_σ ω_s` for the suspension (`susp_afib`; the
complement `Y ∖ F_s` is a fibre of `susp 𝔇`).  So `2πi G` lies in the `t`-plane system `tA` of
these data, which is a local system (`tA_branchSys`), and so does `2πi` times every branch.  On
the ray `s = r` the transport lemma for fibre periods (`transport0_of_fib`, in dimension `n + 1`)
gives `2πi · branch ∈ 2πi ℐ_n` (`rays1Start`).  The general ray is moved to `s = r` by the
substitution `s = a + ξ s'` (`shiftPair`, as in `varInclusion_aff`).

* `VarN.OneOfStart`, **`VarN.rays1Start`**: the ray `s = r`.
* `OneOfAff`, **`rays1_aff`**: the ray `s = a + ξ r`.
-/

open Filter Topology Set Metric unitInterval Complex MeasureTheory Problem26 MvPolynomial
open OAI.NumberTheory.Transcendence

@[expose] public section
noncomputable section

namespace SemialgMoments.ArithVar

namespace VarN

open SemialgMoments.OneVar Monodromy CubeDatum

theorem BranchSys.const_mul {Ω : Set ℂ} {B : ℂ → (ℂ → ℂ) → Prop} (hB : BranchSys Ω B) {c : ℂ}
    (hc : c ≠ 0) : BranchSys Ω fun s f => B s fun z => c * f z where
  congr := fun {s f g} hf hfg => hB.congr hf (by filter_upwards [hfg] with z hz; rw [hz])
  loc := by
    intro s₀ hs₀
    obtain ⟨r, hr, hloc⟩ := hB.loc s₀ hs₀
    refine ⟨r, hr, fun s hs f hf => ?_⟩
    obtain ⟨f', hf'a, hf'e, hf'B⟩ := hloc s hs _ hf
    refine ⟨fun z => c⁻¹ * f' z, fun z hz => analyticAt_const.mul (hf'a z hz), ?_,
      fun s' hs' => ?_⟩
    · filter_upwards [hf'e] with z hz
      rw [hz, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]
    · refine hB.congr (hf'B s' hs') (Eventually.of_forall fun z => ?_)
      show f' z = c * (c⁻¹ * f' z)
      rw [← mul_assoc, mul_inv_cancel₀ hc, one_mul]

/-- `β(r) = r⁻¹ Φ(1/r)`: a branch of `H(s) = G(1/s)/s` on the ray `s = r`, obtained by continuing
`G` along a path from a point `t₀` at which the initial germ belongs to every branch system
containing the moment series near `0`. -/
def OneOfStart (M : ℕ → ℂ) (β : ℝ → ℂ) : Prop :=
  ∃ (t₀ : ℂ) (t₁ : ℝ) (γ : I → ℂ) (F : I → ℂ → ℂ) (Φ : ℂ → ℂ),
    0 < t₁ ∧ Continuous γ ∧ γ 0 = t₀ ∧ γ 1 = (t₁ : ℂ)⁻¹ ∧ IsContinuation γ F ∧
    (∀ (Ω : Set ℂ) (B : ℂ → (ℂ → ℂ) → Prop), Ωᶜ.Finite → BranchSys Ω B →
      (∀ᶠ s in 𝓝[≠] (0 : ℂ), B s fun t => ∑' m, M m * t ^ m) →
      ∀ᶠ s in 𝓝[≠] t₀, B s (F 0)) ∧
    (∀ x : ℝ, 0 < x → x ≤ t₁ → AnalyticAt ℂ Φ (x : ℂ)⁻¹) ∧
    Φ =ᶠ[𝓝 ((t₁ : ℂ)⁻¹)] F 1 ∧
    ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), β r = ((r : ℂ))⁻¹ * Φ ((r : ℂ))⁻¹

/-- **The analytic glue for one branch.** -/
theorem inI_of_start1 {Ω : Set ℂ} {B : ℂ → (ℂ → ℂ) → Prop} {n : ℕ} {β : ℝ → ℂ} {t₀ : ℂ}
    {t₁ : ℝ} {γ : I → ℂ} {F : I → ℂ → ℂ} {Φ : ℂ → ℂ} (ht₁ : 0 < t₁) (hγ : Continuous γ)
    (h0 : γ 0 = t₀) (h1 : γ 1 = (t₁ : ℂ)⁻¹) (hF : IsContinuation γ F)
    (hs1 : ∀ᶠ s in 𝓝[≠] t₀, B s (F 0))
    (hΦ : ∀ x : ℝ, 0 < x → x ≤ t₁ → AnalyticAt ℂ Φ (x : ℂ)⁻¹)
    (hΦ1 : Φ =ᶠ[𝓝 ((t₁ : ℂ)⁻¹)] F 1)
    (hβ : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), β r = ((r : ℂ))⁻¹ * Φ ((r : ℂ))⁻¹)
    (hfin : Ωᶜ.Finite) (hB : BranchSys Ω B)
    (hray : ∀ (g : ℂ → ℂ) (x₁ : ℝ), 0 < x₁ → (x₁ : ℂ)⁻¹ ∈ Ω → B ((x₁ : ℂ)⁻¹) g →
      (∀ x : ℝ, 0 < x → x ≤ x₁ → AnalyticAt ℂ g (x : ℂ)⁻¹) →
      InI n fun r => ((r : ℂ))⁻¹ * g ((r : ℂ))⁻¹) :
    InI n β := by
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

theorem rat_term {c u z : ℂ} (hz : z ≠ 0) : c / (1 - u * z) = z⁻¹ * (c / (z⁻¹ - u)) := by
  rw [inv_mul_eq_div, div_div, sub_mul, inv_mul_cancel₀ hz]

/-- **Corollary `rays`(1) on the ray `s = r`.** -/
theorem rays1Start {n : ℕ} {M : ℕ → ℂ} (hM : HasPres n M) {β : ℝ → ℂ} (hV : OneOfStart M β) :
    InI n β := by
  obtain ⟨J, 𝔇, K, c, u, hc, hu, hq, halg, hser⟩ := LiftProof.liftHypQ n M hM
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
  have h𝔇'a : ∀ i, (𝔇' i).Alg := fun i => by
    induction i using Fin.addCases with
    | left k => rw [h𝔇', Fin.append_left]; exact ratDatum_alg (hc k) (hu k) _ _
    | right j => rw [h𝔇', Fin.append_right]; exact CubeDatum.susp_alg _ (halg j) _ _
  haveI : ∀ i, (𝔇' i).CoeffK ∅ := fun i => (h𝔇'a i).coeffK
  obtain ⟨ET, hET, hTr⟩ := transport0_of_fib (kp := ∅) 𝔇' hdim hL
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
      InI n fun r => ((r : ℂ))⁻¹ * g ((r : ℂ))⁻¹ := by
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
  exact inI_of_start1 ht₁ hγ h0 h1 hF (hst Ω _ hfin hBB hseed) hΦ hΦ1 hβ hfin hBB hray

end VarN

/-- `β(r) = (a + ξ r)⁻¹ Φ((a + ξ r)⁻¹)`: a branch of `H(s) = G(1/s)/s` on the ray `s = a + ξ r`,
obtained by continuing `G` from a base point `t₀` with `|a t₀| < 1` (near `s = ∞`) along a path
which avoids `t = 1/a` (that is `s = a`). -/
def OneOfAff (M : ℕ → ℂ) (a ξ : ℂ) (β : ℝ → ℂ) : Prop :=
  ∃ (G : ℂ → ℂ) (ρ : ℝ) (t₀ : ℂ) (t₁ : ℝ) (γ : unitInterval → ℂ)
    (F : unitInterval → ℂ → ℂ) (Φ : ℂ → ℂ),
    (∀ t : ℂ, ‖t‖ < ρ → HasSum (fun m => M m * t ^ m) (G t)) ∧ ‖t₀‖ < ρ ∧ ‖a * t₀‖ < 1 ∧
    0 < t₁ ∧ Continuous γ ∧ γ 0 = t₀ ∧ γ 1 = (a + ξ * t₁)⁻¹ ∧ (∀ τ, a * γ τ ≠ 1) ∧
    Monodromy.IsContinuation γ F ∧ F 0 =ᶠ[𝓝 t₀] G ∧
    (∀ x : ℝ, 0 < x → x ≤ t₁ → a + ξ * x ≠ 0 ∧ AnalyticAt ℂ Φ (a + ξ * x)⁻¹) ∧
    Φ =ᶠ[𝓝 ((a + ξ * t₁)⁻¹)] F 1 ∧
    ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), β r = (a + ξ * r)⁻¹ * Φ (a + ξ * r)⁻¹

/-- **Corollary `rays`(1) on the rays `s = a + ξ r`.** For a presentation of dimension at most
`n`, every branch of `H` on the ray `s = a + ξ r` (`a, ξ ∈ ℚ̄`, `ξ ≠ 0`) lies in `ℐ_n`. -/
theorem rays1_aff {n : ℕ} {M : ℕ → ℂ} (hM : HasPres n M) {a ξ : ℂ} (ha : a ∈ KZ.Qbar)
    (hξq : ξ ∈ KZ.Qbar) (hξ : ξ ≠ 0) {β : ℝ → ℂ} (h : OneOfAff M a ξ β) : InI n β := by
  obtain ⟨G, ρ, t₀, t₁, γ, F, Φ, hG, ht₀, hat₀, ht₁, hγ, h0, h1, hγa, hF, hF0, hΦ, hΦ1,
    hβ⟩ := h
  have hρ : 0 < ρ := (norm_nonneg _).trans_lt ht₀
  have hGa := chk_analytic hρ hG
  have hM' : HasPres n (affMom M a ξ) := by
    exact hasPres_shift hM (inv_mem hξq) (div_mem (neg_mem ha) hξq)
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
  have := (VarN.rays1Start hM' hV).qbar_mul (inv_mem hξq)
  refine this.congr (Eventually.of_forall fun r => ?_)
  show β r = ξ⁻¹ * (ξ * β r)
  rw [← mul_assoc, inv_mul_cancel₀ hξ, one_mul]

/-- **Corollary `raycoeff` for one branch on the rays `s = a + ξ r`.** -/
theorem raycoeff1_aff {n : ℕ} {M : ℕ → ℂ} (hM : HasPres n M) {a ξ : ℂ} (ha : a ∈ KZ.Qbar)
    (hξq : ξ ∈ KZ.Qbar) (hξ : ξ ≠ 0) {β : ℝ → ℂ} (h : OneOfAff M a ξ β) :
    ∃ (e : ℕ) (k₀ : ℤ) (J : ℕ) (g : ℕ → ℂ → ℂ), ConvExp β e k₀ J g ∧
      ∀ (k : ℤ) (j : ℕ), j ≤ J → convCoeff g k₀ k j ∈ saSpan (n - j) := by
  have hI := rays1_aff hM ha hξq hξ h
  obtain ⟨G, ρ, t₀, t₁, γ, F, Φ, -, -, -, ht₁, -, -, -, -, -, -, hΦ, -, hβ⟩ := h
  obtain ⟨η, hη, hc⟩ := exists_continuousOn_of_eventually ht₁ (fun x hx hx' => by
    obtain ⟨hd, hΦa⟩ := hΦ x hx hx'
    have h1 : ContinuousAt (fun y : ℝ => (a + ξ * (y : ℂ))⁻¹) x :=
      ((continuous_const.add (continuous_const.mul Complex.continuous_ofReal)).continuousAt).inv₀
        hd
    exact h1.mul (ContinuousAt.comp (f := fun y : ℝ => (a + ξ * (y : ℂ))⁻¹)
      hΦa.continuousAt h1)) hβ
  exact coeff_of_inI hI hη hc

end SemialgMoments.ArithVar
