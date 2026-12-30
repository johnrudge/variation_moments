module

public import SemialgMoments.Families.RaysInv
public import SemialgMoments.Families.RayZ3

/-!
# Corollary `rays`(2) on the ray `s = r` (branches of `H` near a finite point)

Theorem A (`LiftProof.varInclusion_all`) treats branches of the moment generating function
`G(t) = Σ M_m t^m` on the positive ray `t → 0⁺`, that is `s = 1/t → ∞`.  Here the same is proved
for branches of the Cauchy transform `H(s) = G(1/s)/s` on the ray `s = r → 0⁺`, that is `t = 1/r`:

* `VarOfInf M Δ`: `Δ(r) = r⁻¹ (Φ(1/r) - Φ'(1/r))` for two continuations `Φ, Φ'` of `G` from near
  `0` to points `t = 1/x` of the ray (so `Δ` is a difference of two branches of `H` at `s = r`).
* **`varInclusionInf`**: for a presentation of dimension `≤ n`, every such `Δ` is in
  `2πi ℐ_{n-1}`.

The proof is that of Theorem A with the ray replaced: `inTwoPiI_of_branchSys_inf` (the analytic
glue, ending on `t = 1/x`), `sA`/`transport0_of_fib` (the sum of fibre periods in the `s`-plane,
transported along `s = x` with `rayFibHyp0`, the transport lemma for the fibre pair on this ray),
and the unconditional inputs `liftHyp`, `locTrivHyp`, `lerayHyp`.
-/

open Filter Topology Set Metric unitInterval

@[expose] public section
noncomputable section

namespace SemialgMoments.ArithVar.VarN

variable {kp : Set ℝ}

open SemialgMoments.OneVar Monodromy CubeDatum

/-- `Δ(r) = r⁻¹ (Φ(1/r) - Φ'(1/r))`: a difference of two branches of `H(s) = G(1/s)/s` on the
ray `s = r`, obtained by continuing `G` along two paths from near `0` to `1/t₁`. -/
def VarOfInf (M : ℕ → ℂ) (Δ : ℝ → ℂ) : Prop :=
  ∃ (G : ℂ → ℂ) (ρ : ℝ) (t₀ : ℂ) (t₁ : ℝ) (γ γ' : I → ℂ) (F F' : I → ℂ → ℂ) (Φ Φ' : ℂ → ℂ),
    (∀ t : ℂ, ‖t‖ < ρ → HasSum (fun m => M m * t ^ m) (G t)) ∧ ‖t₀‖ < ρ ∧ 0 < t₁ ∧
    Continuous γ ∧ Continuous γ' ∧ γ 0 = t₀ ∧ γ' 0 = t₀ ∧ γ 1 = (t₁ : ℂ)⁻¹ ∧
    γ' 1 = (t₁ : ℂ)⁻¹ ∧ IsContinuation γ F ∧ IsContinuation γ' F' ∧
    F 0 =ᶠ[𝓝 t₀] G ∧ F' 0 =ᶠ[𝓝 t₀] G ∧
    (∀ x : ℝ, 0 < x → x ≤ t₁ → AnalyticAt ℂ Φ (x : ℂ)⁻¹ ∧ AnalyticAt ℂ Φ' (x : ℂ)⁻¹) ∧
    Φ =ᶠ[𝓝 ((t₁ : ℂ)⁻¹)] F 1 ∧ Φ' =ᶠ[𝓝 ((t₁ : ℂ)⁻¹)] F' 1 ∧
    ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), Δ r = ((r : ℂ))⁻¹ * (Φ ((r : ℂ))⁻¹ - Φ' ((r : ℂ))⁻¹)

theorem tendsto_inv_left {t₁ : ℝ} (ht₁ : 0 < t₁) :
    Tendsto (fun x : ℝ => ((x : ℂ))⁻¹) (𝓝[<] t₁) (𝓝[≠] ((t₁ : ℂ)⁻¹)) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have hc : ContinuousAt (fun x : ℝ => ((x : ℂ))⁻¹) t₁ :=
      (Complex.continuous_ofReal.continuousAt).inv₀ (Complex.ofReal_ne_zero.2 ht₁.ne')
    exact hc.tendsto.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with x hx
    simp only [mem_compl_iff, mem_singleton_iff, inv_inj, Complex.ofReal_inj]
    exact (ne_of_lt hx)

variable {Ω : Set ℂ} {B : ℂ → (ℂ → ℂ) → Prop}

/-- **The analytic glue on the ray `t = 1/x`.** -/
theorem inTwoPiI_of_branchSys_inf {n : ℕ} {M : ℕ → ℂ} {Δ : ℝ → ℂ} (hV : VarOfInf M Δ)
    (hfin : Ωᶜ.Finite) {A : ℂ → (ℂ → ℂ) → Prop} (hB : BranchSys Ω B)
    (hseed : ∀ᶠ s in 𝓝[≠] (0 : ℂ), B s fun t => ∑' m, M m * t ^ m)
    (hAc : ∀ {s : ℂ} {g g' : ℂ → ℂ}, A s g → g =ᶠ[𝓝 s] g' → A s g')
    (hdiff : ∀ s ∈ Ω, ∀ f g : ℂ → ℂ, B s f → B s g → A s fun z => f z - g z)
    (hray : ∀ (g : ℂ → ℂ) (x₁ : ℝ), 0 < x₁ → (x₁ : ℂ)⁻¹ ∈ Ω → A ((x₁ : ℂ)⁻¹) g →
      (∀ x : ℝ, 0 < x → x ≤ x₁ → AnalyticAt ℂ g (x : ℂ)⁻¹) →
      InTwoPiIK kp n fun r => ((r : ℂ))⁻¹ * g ((r : ℂ))⁻¹) :
    InTwoPiIK kp n Δ := by
  obtain ⟨G, ρ, t₀, t₁, γ, γ', F, F', Φ, Φ', hG, ht₀, ht₁, hγ, hγ', h0, h0', h1, h1', hF, hF',
    hF0, hF0', hΦ, hΦ1, hΦ1', hΔ⟩ := hV
  have hρ : 0 < ρ := (norm_nonneg _).trans_lt ht₀
  have hGa := chk_analytic hρ hG
  have hGt : ∀ t : ℂ, ‖t‖ < ρ → G t = ∑' m, M m * t ^ m := fun t ht => (hG t ht).tsum_eq.symm
  -- a base point near `0`
  have hseed' : ∀ᶠ s in 𝓝 (0 : ℂ), s ≠ 0 → B s G := by
    have hb : ∀ᶠ s in 𝓝[≠] (0 : ℂ), ∀ᶠ z in 𝓝 s, ‖z‖ < ρ := by
      refine (eventually_eventually_nhds.2 ?_).filter_mono nhdsWithin_le_nhds
      exact continuous_norm.continuousAt.eventually_lt continuousAt_const (by simpa using hρ)
    have : ∀ᶠ s in 𝓝[≠] (0 : ℂ), B s G := by
      filter_upwards [hseed, hb] with s hs hb
      refine hB.congr hs ?_
      filter_upwards [hb] with z hz using (hGt z hz).symm
    exact eventually_nhdsWithin_iff.1 this
  obtain ⟨s₀, hs₀B, hs₀ρ, hs₀0⟩ := (((eventually_eventually_nhds.2 hseed').filter_mono
    (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℂ)))).and
    (((show ∀ᶠ s in 𝓝 (0 : ℂ), s ∈ ball (0 : ℂ) ρ from ball_mem_nhds (0 : ℂ) hρ).filter_mono
      nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := ({0}ᶜ : Set ℂ))))).exists
  have hstart : ∀ᶠ s in 𝓝[≠] s₀, B s G := by
    refine nhdsWithin_le_nhds ?_
    filter_upwards [hs₀B, continuousAt_id.eventually_ne hs₀0] with z h1 h2 using h1 h2
  -- the segment from `s₀` to `t₀`
  set sg : I → ℂ := fun τ => s₀ + ((τ : ℝ) : ℂ) * (t₀ - s₀) with hsg
  have hsgc : Continuous sg := by
    refine continuous_const.add (Continuous.mul ?_ continuous_const)
    exact Complex.continuous_ofReal.comp continuous_subtype_val
  have hsgb : ∀ τ, sg τ ∈ ball (0 : ℂ) ρ := by
    intro τ
    have h2 : t₀ ∈ ball (0 : ℂ) ρ := mem_ball_zero_iff.2 ht₀
    have := (convex_ball (0 : ℂ) ρ).add_smul_sub_mem hs₀ρ h2 ⟨τ.2.1, τ.2.2⟩
    simpa [hsg, Complex.real_smul] using this
  have hsgF : IsContinuation sg (fun _ => G) :=
    Monodromy.isContinuation_const fun τ => hGa _ (hsgb τ)
  have hsg0 : sg 0 = s₀ := by simp [hsg]
  have hsg1 : sg 1 = t₀ := by simp [hsg]
  have hPs : ∀ᶠ s in 𝓝[≠] t₀, B s G := by
    have := IsContinuation.branch_punctured hB hfin hsgc hsgF (by rw [hsg0]; exact hstart) 1
    rwa [hsg1] at this
  -- along the two paths
  have hpath : ∀ {γ : I → ℂ} {F : I → ℂ → ℂ}, Continuous γ → γ 0 = t₀ → γ 1 = (t₁ : ℂ)⁻¹ →
      IsContinuation γ F → F 0 =ᶠ[𝓝 t₀] G → ∀ᶠ s in 𝓝[≠] ((t₁ : ℂ)⁻¹), B s (F 1) := by
    intro γ F hγ h0 h1 hF hF0
    have hst : ∀ᶠ s in 𝓝[≠] (γ 0), B s (F 0) := by
      rw [h0]
      filter_upwards [hPs, (eventually_eventually_nhds.2 hF0).filter_mono nhdsWithin_le_nhds]
        with s hs he
      exact hB.congr hs (EventuallyEq.symm he)
    have := IsContinuation.branch_punctured hB hfin hγ hF hst 1
    rwa [h1] at this
  have hev : ∀ᶠ s in 𝓝[≠] ((t₁ : ℂ)⁻¹), (B s (F 1) ∧ B s (F' 1)) ∧ s ∈ Ω ∧
      (Φ =ᶠ[𝓝 s] F 1 ∧ Φ' =ᶠ[𝓝 s] F' 1) :=
    ((hpath hγ h0 h1 hF hF0).and (hpath hγ' h0' h1' hF' hF0')).and
      ((Incl.eventually_mem_of_finite_compl hfin ((t₁ : ℂ)⁻¹)).and
      (((eventually_eventually_nhds.2 hΦ1).and (eventually_eventually_nhds.2 hΦ1')).filter_mono
        nhdsWithin_le_nhds))
  have hpos : ∀ᶠ x : ℝ in 𝓝[<] t₁, 0 < x :=
    nhdsWithin_le_nhds ((lt_mem_nhds ht₁))
  obtain ⟨x₁, ⟨⟨hb1, hb2⟩, hxΩ, he1, he2⟩, hx0, hxt⟩ :=
    (((tendsto_inv_left ht₁).eventually hev).and (hpos.and self_mem_nhdsWithin)).exists
  have hxt' : x₁ < t₁ := hxt
  have hA : A ((x₁ : ℂ)⁻¹) fun z => Φ z - Φ' z := by
    refine hAc (hdiff _ hxΩ _ _ hb1 hb2) ?_
    filter_upwards [he1, he2] with z e1 e2
    rw [e1, e2]
  have := hray (fun z => Φ z - Φ' z) x₁ hx0 hxΩ hA fun x hx hx' =>
    ((hΦ x hx (hx'.trans hxt'.le)).1.sub (hΦ x hx (hx'.trans hxt'.le)).2)
  refine InTwoPiIK.congr_eventually this ?_
  filter_upwards [hΔ] with t ht using ht.symm

/-! ## The sum of fibre periods in the `s`-plane -/

/-- Sums of fibre-period germs at `s`. -/
def sA {J : ℕ} (𝔇 : Fin J → CubeDatum) (s : ℂ) (g : ℂ → ℂ) : Prop :=
  ∃ a : Fin J → ℂ → ℂ, (∀ j, (𝔇 j).Afib s (a j)) ∧ g =ᶠ[𝓝 s] fun z => ∑ j, a j z

theorem sA_branchSys {J : ℕ} {𝔇 : Fin J → CubeDatum} {E : Fin J → Set ℂ} {Ω : Set ℂ}
    (hB : ∀ j, BranchSys (E j)ᶜ (𝔇 j).Afib) (hΩo : IsOpen Ω)
    (hΩ : ∀ s ∈ Ω, ∀ j, s ∉ E j) : BranchSys Ω (sA 𝔇) where
  congr := by
    rintro s f g ⟨a, ha, hf⟩ hfg
    exact ⟨a, ha, hfg.symm.trans hf⟩
  loc := by
    intro s₀ hs₀
    have hloc := fun j => (hB j).loc s₀ (hΩ s₀ hs₀ j)
    choose r hr hlocr using hloc
    set V : Set ℂ := ⋂ j, ball s₀ (r j) with hV
    have hVo : IsOpen V := isOpen_iInter_of_finite fun j => isOpen_ball
    obtain ⟨ρ, hρ, hρV⟩ := Metric.isOpen_iff.1 hVo s₀ (mem_iInter.2 fun j => mem_ball_self (hr j))
    have hmem : ∀ z ∈ ball s₀ ρ, ∀ j, z ∈ ball s₀ (r j) := fun z hz j => mem_iInter.1 (hρV hz) j
    refine ⟨ρ, hρ, ?_⟩
    rintro s hs f ⟨a, ha, hf⟩
    have hext := fun j => hlocr j s (hmem s hs j) (a j) (ha j)
    choose a' ha'a ha'e ha'B using hext
    refine ⟨fun z => ∑ j, a' j z, ?_, ?_, ?_⟩
    · intro z hz
      exact Finset.analyticAt_fun_sum _ fun j _ => ha'a j z (hmem z hz j)
    · refine EventuallyEq.symm (hf.trans ?_)
      filter_upwards [eventually_all.2 ha'e] with z hz
      exact Finset.sum_congr rfl fun j _ => (hz j).symm
    · intro s' hs'
      exact ⟨a', fun j => ha'B j s' (hmem s' hs' j), EventuallyEq.rfl⟩

/-- **Transport along the ray `s = x`** of a sum of fibre periods, from `FibLocSysHyp` and the
transport lemma `rayFibHyp0`. -/
theorem transport0_of_fib {n J : ℕ} (𝔇 : Fin J → CubeDatum) [∀ j, (𝔇 j).CoeffK kp] (hdim : ∀ j, (𝔇 j).q + 1 ≤ n)
    (hL : ∀ j, FibLocSysHyp (𝔇 j)) :
    ∃ E : Set ℂ, E.Finite ∧ ∀ (x₁ : ℝ) (g : ℂ → ℂ) (a : Fin J → ℂ → ℂ), 0 < x₁ →
      ((x₁ : ℂ) ∉ E) → (∀ j, (𝔇 j).Afib (x₁ : ℂ) (a j)) →
      g =ᶠ[𝓝 (x₁ : ℂ)] (fun z => ∑ j, a j z) →
      (∀ x : ℝ, 0 < x → x ≤ x₁ → AnalyticAt ℂ g x) → InTwoPiIK kp n fun r => g r := by
  choose EL hELf hBL using hL
  have hR := fun j => rayFibHyp0 (kp := kp) (𝔇 j)
  choose ER hERf hRj using hR
  refine ⟨⋃ j, (EL j ∪ ER j), finite_iUnion fun j => (hELf j).union (hERf j), ?_⟩
  intro x₁ g a hx₁ hx₁E ha hg han
  set Ω : Set ℂ := {s | ∀ j, s ∉ EL j} with hΩ
  have hΩfin : Ωᶜ.Finite := by
    refine (finite_iUnion fun j => hELf j).subset ?_
    intro t ht
    simp only [hΩ, mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_not] at ht
    obtain ⟨j, h⟩ := ht
    exact mem_iUnion.2 ⟨j, h⟩
  have hBt : BranchSys Ω (sA 𝔇) :=
    sA_branchSys hBL (isOpen_of_finite_compl hΩfin) fun s hs => hs
  set Bad : Set ℝ := (fun x : ℝ => (x : ℂ)) ⁻¹' ⋃ j, (EL j ∪ ER j) with hBad
  have hBadf : Bad.Finite :=
    Finite.preimage (fun x _ y _ hxy => Complex.ofReal_injective hxy)
      (finite_iUnion fun j => (hELf j).union (hERf j))
  obtain ⟨ε, hε, hεx, hεB⟩ := Incl.exists_Ioo_avoid hBadf hx₁
  set x₂ : ℝ := ε / 2 with hx₂
  have hx₂0 : 0 < x₂ := by positivity
  have hx₂1 : x₂ ≤ x₁ := by linarith
  have hclean : ∀ x : ℝ, 0 < x → x ≤ x₂ → ∀ j, (x : ℂ) ∉ EL j ∪ ER j := fun x hx hx' j h =>
    hεB x ⟨hx, by linarith⟩ (mem_iUnion.2 ⟨j, h⟩)
  have hx₁Ω : (x₁ : ℂ) ∈ Ω := fun j h => hx₁E (mem_iUnion.2 ⟨j, Or.inl h⟩)
  have hx₂Ω : (x₂ : ℂ) ∈ Ω := fun j h => hclean x₂ hx₂0 le_rfl j (Or.inl h)
  have hA2 : sA 𝔇 x₂ g := branch_of_segment hBt hΩfin hx₂1 hx₁Ω hx₂Ω
    (fun x hx hx' => han x (hx₂0.trans_le hx) hx') ⟨a, ha, hg⟩
  obtain ⟨a', ha', hg'⟩ := hA2
  have hpiece : ∀ j, ∃ F : ℂ → ℂ, F =ᶠ[𝓝 (x₂ : ℂ)] a' j ∧
      (∀ x : ℝ, 0 < x → x ≤ x₂ → AnalyticAt ℂ F x) ∧ InTwoPiIK kp n fun r => F r := by
    intro j
    obtain ⟨F, hFe, hF⟩ := exists_seg_continuation (hBL j) hx₂0
      (fun x hx hx' h => hclean x hx hx' j (Or.inl h)) (ha' j)
    have hI := hRj j x₂ F (a' j) hx₂0 (fun x hx hx' h => hclean x hx hx' j (Or.inr h)) (ha' j)
      hFe fun x hx hx' => (hF x hx hx').1
    exact ⟨F, hFe, fun x hx hx' => (hF x hx hx').1, hI.mono (hdim j)⟩
  choose F hFe hFa hFI using hpiece
  have hseg := chk_segment (D := fun z => g z - ∑ j, F j z)
    (fun x hx hx' => (han x hx (hx'.trans hx₂1)).sub
      (Finset.analyticAt_fun_sum _ fun j _ => hFa j x hx hx'))
    (by
      filter_upwards [hg', eventually_all.2 hFe] with z h1 h2
      rw [h1, sub_eq_zero]
      exact Finset.sum_congr rfl fun j _ => (h2 j).symm)
    hx₂0
  refine InTwoPiIK.congr_eventually (inTwoPiIK_sum Finset.univ fun j _ => hFI j) ?_
  exact chk_germ hx₂0 fun x hx hx' => (sub_eq_zero.1 (hseg x hx hx')).symm

/-! ## The assembly -/

theorem varInclusionInf_of_hyps {n : ℕ} (hL : LiftHyp n)
    (hLoc : ∀ 𝔇 : CubeDatum, 𝔇.q + 1 ≤ n → LocSysHyp 𝔇)
    (hLer : ∀ 𝔇 : CubeDatum, 𝔇.q + 1 ≤ n → LerayHyp 𝔇)
    (hFib : ∀ 𝔇 : CubeDatum, 𝔇.q + 1 ≤ n → FibLocSysHyp 𝔇)
    {M : ℕ → ℂ} (hM : HasPres n M) {Δ : ℝ → ℂ} (hV : VarOfInf M Δ) : InTwoPiI n Δ := by
  obtain ⟨J, 𝔇, Pn, Pd, hPd, hdim, halg, hser⟩ := hL M hM
  have hLoc' := fun j => hLoc (𝔇 j) (hdim j)
  have hLer' := fun j => hLer (𝔇 j) (hdim j)
  choose E₁ hE₁ hB using hLoc'
  choose E₂ hE₂ hLe using hLer'
  haveI : ∀ j, (𝔇 j).CoeffK ∅ := fun j => (halg j).coeffK
  obtain ⟨ET, hET, hTr⟩ := transport0_of_fib (kp := ∅) 𝔇 hdim fun j => hFib (𝔇 j) (hdim j)
  set R : ℂ → ℂ := fun z => Pn.eval z / Pd.eval z with hRdef
  set Ω : Set ℂ := {t | t ≠ 0 ∧ Pd.eval t ≠ 0 ∧ t⁻¹ ∉ ET ∧ ∀ j, t⁻¹ ∉ E₁ j ∪ E₂ j} with hΩ
  have hroots : {t : ℂ | Pd.eval t = 0}.Finite := Polynomial.finite_setOfPred_isRoot hPd
  have hinvfin : ∀ S : Set ℂ, S.Finite → {t : ℂ | t⁻¹ ∈ S}.Finite := fun S hS => by
    refine (hS.image fun w => w⁻¹).subset fun t ht => ⟨t⁻¹, ht, inv_inv t⟩
  have hfin : Ωᶜ.Finite := by
    refine ((((finite_singleton (0 : ℂ)).union hroots).union (hinvfin ET hET)).union
      (finite_iUnion fun j => hinvfin _ ((hE₁ j).union (hE₂ j)))).subset ?_
    intro t ht
    simp only [hΩ, mem_compl_iff, mem_ofPred_eq, not_and_or, not_not, not_forall] at ht
    rcases ht with h | h | h | ⟨j, h⟩
    · exact Or.inl (Or.inl (Or.inl h))
    · exact Or.inl (Or.inl (Or.inr h))
    · exact Or.inl (Or.inr h)
    · exact Or.inr (mem_iUnion.2 ⟨j, h⟩)
  have hΩo : IsOpen Ω := by
    have : Ω = (Ωᶜ)ᶜ := (compl_compl Ω).symm
    rw [this]; exact hfin.isClosed.isOpen_compl
  have hR : ∀ z, z ∈ Ω → AnalyticAt ℂ R z := fun z hz =>
    (Polynomial.differentiable Pn).analyticAt z |>.div
      ((Polynomial.differentiable Pd).analyticAt z) hz.2.1
  have hBt : BranchSys Ω (tB 𝔇 R) :=
    tB_branchSys (E := fun j => E₁ j ∪ E₂ j)
      (fun j => (hB j).mono (compl_subset_compl.2 subset_union_left)) hR hΩo
      fun t ht => ⟨ht.1, ht.2.2.2⟩
  -- the seed
  have hfar := fun j => bper_σc_far (𝔇 j)
  choose K hK using hfar
  have hseed : ∀ᶠ t in 𝓝[≠] (0 : ℂ), tB 𝔇 R t fun t => ∑' m, M m * t ^ m := by
    set K' : ℝ := ∑ j, |K j| + 1 with hK'
    have hK'p : 0 < K' := by positivity
    have hKj : ∀ j, K j < K' := fun j => by
      have : |K j| ≤ ∑ j, |K j| :=
        Finset.single_le_sum (f := fun j => |K j|) (fun j _ => abs_nonneg _) (Finset.mem_univ j)
      linarith [le_abs_self (K j)]
    have hsmall : ∀ᶠ t in 𝓝[≠] (0 : ℂ), ‖t‖ < K'⁻¹ := nhdsWithin_le_nhds
      (continuous_norm.continuousAt.eventually_lt continuousAt_const (by simpa using hK'p))
    filter_upwards [eventually_nhdsNE_germ hser, hsmall, self_mem_nhdsWithin] with t ht hts ht0
    refine ⟨fun j => (𝔇 j).per (𝔇 j).σc, fun j => hK j _ ?_, ht⟩
    have ht0' : t ≠ 0 := ht0
    have hnt : 0 < ‖t‖ := norm_pos_iff.2 ht0'
    rw [norm_inv]
    calc K j < K' := hKj j
      _ = (K'⁻¹)⁻¹ := (inv_inv K').symm
      _ < ‖t‖⁻¹ := (inv_lt_inv₀ (inv_pos.2 hK'p) hnt).2 hts
  -- the comparison of two branches
  have hdiff : ∀ s ∈ Ω, ∀ f g : ℂ → ℂ, tB 𝔇 R s f → tB 𝔇 R s g → tA 𝔇 s fun z => f z - g z :=
    fun s hs f g hf hg => tB_diff (E := fun j => E₁ j ∪ E₂ j)
      (fun j s' hs' => hLe j s' fun h => hs' (Or.inr h)) hs.1 hs.2.2.2 hf hg
  have hAc : ∀ {s : ℂ} {g g' : ℂ → ℂ}, tA 𝔇 s g → g =ᶠ[𝓝 s] g' → tA 𝔇 s g' := by
    rintro s g g' ⟨a, ha, hg⟩ he
    exact ⟨a, ha, he.symm.trans hg⟩
  -- the ray
  have hray : ∀ (g : ℂ → ℂ) (x₁ : ℝ), 0 < x₁ → (x₁ : ℂ)⁻¹ ∈ Ω → tA 𝔇 ((x₁ : ℂ)⁻¹) g →
      (∀ x : ℝ, 0 < x → x ≤ x₁ → AnalyticAt ℂ g (x : ℂ)⁻¹) →
      InTwoPiI n fun r => ((r : ℂ))⁻¹ * g ((r : ℂ))⁻¹ := by
    rintro g x₁ hx₁ hxΩ ⟨a, ha, hg⟩ han
    have hx0 : (x₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hx₁.ne'
    rw [inv_inv] at ha
    have hh : (fun s : ℂ => s⁻¹ * g s⁻¹) =ᶠ[𝓝 (x₁ : ℂ)] fun z => ∑ j, a j z := by
      have h1 := eventuallyEq_comp_inv hx0 hg
      filter_upwards [h1, continuousAt_id.eventually_ne hx0] with z h1 h2
      rw [h1, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hz : z ≠ 0 := h2
      rw [inv_inv, ← mul_assoc, inv_mul_cancel₀ hz, one_mul]
    have hxE : (x₁ : ℂ) ∉ ET := by
      have := hxΩ.2.2.1
      rwa [inv_inv] at this
    exact hTr x₁ _ a hx₁ hxE ha hh fun x hx hx' => by
      have hx0' : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hx.ne'
      exact (analyticAt_inv hx0').mul ((han x hx hx').comp (analyticAt_inv hx0'))
  exact inTwoPiI_of_branchSys_inf hV hfin hBt hseed hAc hdiff hray

/-- **Corollary `rays`(2) on the ray `s = r`.**  For a presentation of dimension at most `n`,
a difference of two branches of `H(s) = G(1/s)/s` on the ray `s = r` lies in `2πi ℐ_{n-1}`. -/
theorem varInclusionInf {n : ℕ} {M : ℕ → ℂ} (hM : HasPres n M) {Δ : ℝ → ℂ}
    (hV : VarOfInf M Δ) : InTwoPiI n Δ :=
  varInclusionInf_of_hyps (LiftProof.liftHyp n)
    (fun 𝔇 _ => TrivHyp.locSysHyp_of_locTriv (WKOS.locTrivHyp 𝔇))
    (fun 𝔇 _ => TubeOps.lerayHyp 𝔇)
    (fun 𝔇 _ => fibLocSysHyp_of_locTriv (WKOS.locTrivHyp 𝔇)) hM hV

end SemialgMoments.ArithVar.VarN
