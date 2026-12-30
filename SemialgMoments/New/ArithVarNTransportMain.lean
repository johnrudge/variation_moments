module

public import SemialgMoments.New.ArithVarNTransportRay
public import SemialgMoments.New.ArithVarNLerayGuard

/-!
# `TransportHyp n` from `FibLocSysHyp` and `RayFibHyp`

* `transportHyp_of_fib`: if the cube data of dimension `≤ n` satisfy `FibLocSysHyp` (fibre
  periods form a local system off a finite set) and `RayFibHyp` (transport lemma for one fibre
  period on a ray avoiding a finite set), then `TransportHyp n`.  The proof crosses the singular
  points of the ray with the sum (which alone is analytic there), splits the sum below them,
  continues every piece along the rest of the ray, applies the transport lemma to each piece and
  adds up.
* Non-vacuity: `rayFibHyp_of_q_zero` (every curve datum, `E = ∅`), `fibLocSysHyp_line`.
* `transportHyp_of_fib_one`: the reduction recovers `TransportHyp 1` for data with `FibLocSysHyp`.
* `varInclusion_all_of_fib`: the main theorem with `FibLocSysHyp`, `RayFibHyp` in place of
  `TransportHyp`.
-/

@[expose] public section
noncomputable section

open Filter Topology Set Metric

namespace SemialgMoments.ArithVar.VarN

open CubeDatum

/-- `2πi ℐ_{n-1}` is closed under finite sums. -/
theorem inTwoPiIK_sum {k : Set ℝ} {n : ℕ} {ι : Type*} (s : Finset ι) {P : ι → ℝ → ℂ}
    (h : ∀ i ∈ s, InTwoPiIK k n (P i)) : InTwoPiIK k n fun r => ∑ i ∈ s, P i r := by
  cases n with
  | zero =>
    change ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), ∑ i ∈ s, P i t = 0
    have : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), ∀ i ∈ s, P i t = 0 := by
      rw [Finset.eventually_all]
      exact h
    filter_upwards [this] with t ht
    exact Finset.sum_eq_zero ht
  | succ q =>
    choose! Q hQ hQe using h
    refine ⟨fun r => ∑ i ∈ s, Q i r, InIK.sum s hQ, ?_⟩
    have : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), ∀ i ∈ s, P i t = 2 * Real.pi * Complex.I * Q i t := by
      rw [Finset.eventually_all]
      exact hQe
    filter_upwards [this] with t ht
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl ht

theorem inTwoPiI_sum {n : ℕ} {ι : Type*} (s : Finset ι) {P : ι → ℝ → ℂ}
    (h : ∀ i ∈ s, InTwoPiI n (P i)) : InTwoPiI n fun r => ∑ i ∈ s, P i r :=
  inTwoPiIK_sum s h

theorem finite_inv_preimage {S : Set ℂ} (hS : S.Finite) : {t : ℂ | t⁻¹ ∈ S}.Finite :=
  (hS.image fun w => w⁻¹).subset fun t ht => ⟨t⁻¹, ht, inv_inv t⟩

theorem isOpen_of_finite_compl {Ω : Set ℂ} (h : Ωᶜ.Finite) : IsOpen Ω := by
  have : Ω = (Ωᶜ)ᶜ := (compl_compl Ω).symm
  rw [this]
  exact h.isClosed.isOpen_compl

/-- **The body of `TransportHyp n` for one family of cube data**, from `FibLocSysHyp` and
`RayFibHyp` for its members. -/
theorem transport_of_fibK {k : Set ℝ} {n J : ℕ} (𝔇 : Fin J → CubeDatum) (hdim : ∀ j, (𝔇 j).q + 1 ≤ n)
    (hL : ∀ j, FibLocSysHyp (𝔇 j)) (hR : ∀ j, RayFibHypK k (𝔇 j)) :
    ∃ E : Set ℂ, E.Finite ∧ ∀ (x₁ : ℝ) (g : ℂ → ℂ) (a : Fin J → ℂ → ℂ), 0 < x₁ →
      ((x₁ : ℂ)⁻¹ ∉ E) → (∀ j, (𝔇 j).Afib (x₁ : ℂ)⁻¹ (a j)) →
      g =ᶠ[𝓝 (x₁ : ℂ)] (fun z => ∑ j, z⁻¹ * a j z⁻¹) →
      (∀ x : ℝ, 0 < x → x ≤ x₁ → AnalyticAt ℂ g x) → InTwoPiIK k n fun r => g r := by
  choose EL hELf hBL using hL
  choose ER hERf hRj using hR
  refine ⟨⋃ j, (EL j ∪ ER j), finite_iUnion fun j => (hELf j).union (hERf j), ?_⟩
  intro x₁ g a hx₁ hx₁E ha hg han
  -- the sum system
  set Ω : Set ℂ := {t | t ≠ 0 ∧ ∀ j, t⁻¹ ∉ EL j} with hΩ
  have hΩfin : Ωᶜ.Finite := by
    refine ((finite_singleton (0 : ℂ)).union
      (finite_iUnion fun j => finite_inv_preimage (hELf j))).subset ?_
    intro t ht
    simp only [hΩ, mem_compl_iff, Set.mem_ofPred_eq, not_and_or, not_not, not_forall] at ht
    rcases ht with h | ⟨j, h⟩
    · exact Or.inl h
    · exact Or.inr (mem_iUnion.2 ⟨j, h⟩)
  have hBt : BranchSys Ω (tA 𝔇) :=
    tA_branchSys hBL (isOpen_of_finite_compl hΩfin) fun t ht => ht
  -- a clean initial segment `(0, x₂]`
  set Bad : Set ℝ := (fun x : ℝ => ((x : ℂ))⁻¹) ⁻¹' ⋃ j, (EL j ∪ ER j) with hBad
  have hBadf : Bad.Finite := by
    refine Finite.preimage (fun x _ y _ hxy => ?_) (finite_iUnion fun j => (hELf j).union (hERf j))
    exact Complex.ofReal_injective (inv_injective hxy)
  obtain ⟨ε, hε, hεx, hεB⟩ := Incl.exists_Ioo_avoid hBadf hx₁
  set x₂ : ℝ := ε / 2 with hx₂
  have hx₂0 : 0 < x₂ := by positivity
  have hx₂1 : x₂ ≤ x₁ := by linarith
  have hclean : ∀ x : ℝ, 0 < x → x ≤ x₂ → ∀ j, (x : ℂ)⁻¹ ∉ EL j ∪ ER j := fun x hx hx' j h =>
    hεB x ⟨hx, by linarith⟩ (mem_iUnion.2 ⟨j, h⟩)
  have hne : ∀ x : ℝ, 0 < x → (x : ℂ) ≠ 0 := fun x hx => Complex.ofReal_ne_zero.2 hx.ne'
  have hx₁Ω : (x₁ : ℂ) ∈ Ω :=
    ⟨hne x₁ hx₁, fun j h => hx₁E (mem_iUnion.2 ⟨j, Or.inl h⟩)⟩
  have hx₂Ω : (x₂ : ℂ) ∈ Ω :=
    ⟨hne x₂ hx₂0, fun j h => hclean x₂ hx₂0 le_rfl j (Or.inl h)⟩
  -- cross the singular points with the sum
  have hA2 : tA 𝔇 x₂ g := branch_of_segment hBt hΩfin hx₂1 hx₁Ω hx₂Ω
    (fun x hx hx' => han x (hx₂0.trans_le hx) hx') ⟨a, ha, hg⟩
  obtain ⟨a', ha', hg'⟩ := hA2
  -- below them: one piece at a time
  have hpiece : ∀ j, ∃ F : ℂ → ℂ, F =ᶠ[𝓝 (x₂ : ℂ)] (fun z => z⁻¹ * a' j z⁻¹) ∧
      (∀ x : ℝ, 0 < x → x ≤ x₂ → AnalyticAt ℂ F x) ∧ InTwoPiIK k n fun r => F r := by
    intro j
    set Ωj : Set ℂ := {t | t ≠ 0 ∧ t⁻¹ ∉ EL j} with hΩj
    have hΩjf : Ωjᶜ.Finite := by
      refine ((finite_singleton (0 : ℂ)).union (finite_inv_preimage (hELf j))).subset ?_
      intro t ht
      simp only [hΩj, mem_compl_iff, Set.mem_ofPred_eq, not_and_or, not_not] at ht
      exact ht
    have hBj : BranchSys Ωj (tA1 (𝔇 j)) :=
      tA1_branchSys (hBL j) (isOpen_of_finite_compl hΩjf) fun t ht => ht
    obtain ⟨F, hFe, hF⟩ := exists_seg_continuation hBj hx₂0
      (fun x hx hx' => ⟨hne x hx, fun h => hclean x hx hx' j (Or.inl h)⟩)
      (⟨a' j, ha' j, EventuallyEq.rfl⟩ : tA1 (𝔇 j) x₂ _)
    obtain ⟨b, hb, hFb⟩ := (hF x₂ hx₂0 le_rfl).2
    have hI := hRj j x₂ F b hx₂0 (fun x hx hx' h => hclean x hx hx' j (Or.inr h)) hb hFb
      fun x hx hx' => (hF x hx hx').1
    exact ⟨F, hFe, fun x hx hx' => (hF x hx hx').1, hI.mono (hdim j)⟩
  choose F hFe hFa hFI using hpiece
  -- `g` is the sum of the pieces on `(0, x₂]`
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

theorem transport_of_fib {n J : ℕ} (𝔇 : Fin J → CubeDatum) (hdim : ∀ j, (𝔇 j).q + 1 ≤ n)
    (hL : ∀ j, FibLocSysHyp (𝔇 j)) (hR : ∀ j, RayFibHyp (𝔇 j)) :
    ∃ E : Set ℂ, E.Finite ∧ ∀ (x₁ : ℝ) (g : ℂ → ℂ) (a : Fin J → ℂ → ℂ), 0 < x₁ →
      ((x₁ : ℂ)⁻¹ ∉ E) → (∀ j, (𝔇 j).Afib (x₁ : ℂ)⁻¹ (a j)) →
      g =ᶠ[𝓝 (x₁ : ℂ)] (fun z => ∑ j, z⁻¹ * a j z⁻¹) →
      (∀ x : ℝ, 0 < x → x ≤ x₁ → AnalyticAt ℂ g x) → InTwoPiI n fun r => g r :=
  transport_of_fibK 𝔇 hdim hL hR

/-- **`TransportHyp n` from a fibre local system and the transport lemma on clean rays.** -/
theorem transportHyp_of_fib {n : ℕ} (hL : ∀ 𝔇 : CubeDatum, 𝔇.q + 1 ≤ n → FibLocSysHyp 𝔇)
    (hR : ∀ 𝔇 : CubeDatum, 𝔇.Alg → 𝔇.q + 1 ≤ n → RayFibHyp 𝔇) : TransportHyp n :=
  fun _ 𝔇 hdim halg =>
  transport_of_fib 𝔇 hdim (fun j => hL _ (hdim j)) (fun j => hR _ (halg j) (hdim j))

/-! ## Non-vacuity -/

/-- **`RayFibHyp` holds for every curve datum**, with `E = ∅` (`transport_curve`). -/
theorem rayFibHyp_of_q_zero (𝔇 : CubeDatum) (h𝔇 : 𝔇.Alg) (hq : 𝔇.q = 0) : RayFibHyp 𝔇 := by
  refine ⟨∅, finite_empty, fun x₁ g a hx₁ _ ha hg han => ?_⟩
  rw [hq]
  refine transport_curve (fun _ : Fin 1 => 𝔇) (fun _ => h𝔇) (fun _ => hq) (a := fun _ => a) hx₁
    (fun _ => ha) ?_ han
  simpa using hg

/-- The constant germ `2πi K` is a fibre period of the line datum at every point. -/
theorem line_afib_const (s₀ : ℂ) (K : ℤ) :
    lineDatum.Afib s₀ fun _ => 2 * Real.pi * Complex.I * (K : ℂ) := by
  set Φ : lineDatum.FibFam s₀ :=
    { m := 1
      coef := fun _ => K
      Ψ := fun _ s _ _ => s
      smooth := fun _ => contDiff_pi.2 fun _ => contDiff_fst
      mem := Eventually.of_forall fun s _ _ _ => ⟨⟨fun i => Fin.elim0 i, by
        change MvPolynomial.eval _ (1 : MvPolynomial (Fin 1) ℂ) ≠ 0; simp⟩, by
        exact MvPolynomial.eval_X (f := fun _ : Fin 1 => s) 0⟩
      cycle := Eventually.of_forall fun _ => trivial } with hΦ
  refine ⟨Φ, ?_⟩
  filter_upwards [line_fibPer Φ] with s hs
  rw [hs]
  simp only [Finset.univ_unique, Finset.sum_singleton]
  rfl

/-- **`FibLocSysHyp` for the line datum** (`E = ∅`). -/
theorem fibLocSysHyp_line : FibLocSysHyp lineDatum := by
  refine ⟨∅, finite_empty, ⟨fun {s f g} ⟨Φ, hΦ⟩ hfg => ⟨Φ, hfg.symm.trans hΦ⟩, ?_⟩⟩
  intro s₀ _
  refine ⟨1, one_pos, fun s _ f hf => ?_⟩
  obtain ⟨K, hK⟩ := line_afib hf
  exact ⟨fun _ => 2 * Real.pi * Complex.I * (K : ℂ), fun _ _ => analyticAt_const, hK.symm,
    fun s' _ => line_afib_const s' K⟩

/-- `RayFibHyp` for the line datum. -/
theorem rayFibHyp_line : RayFibHyp lineDatum := rayFibHyp_of_q_zero lineDatum lineDatum_alg rfl

/-- **Cross-check.**  The reduction, fed with the two hypotheses proved for the line datum,
reproduces the body of `TransportHyp 1` for any number of copies of the line datum
(`transportHyp_line_fam`, proved directly in `ArithVarNLineTransport`). -/
theorem transport_line_of_fib (J : ℕ) :
    ∃ E : Set ℂ, E.Finite ∧ ∀ (x₁ : ℝ) (g : ℂ → ℂ) (a : Fin J → ℂ → ℂ), 0 < x₁ →
      ((x₁ : ℂ)⁻¹ ∉ E) → (∀ j, lineDatum.Afib (x₁ : ℂ)⁻¹ (a j)) →
      g =ᶠ[𝓝 (x₁ : ℂ)] (fun z => ∑ j, z⁻¹ * a j z⁻¹) →
      (∀ x : ℝ, 0 < x → x ≤ x₁ → AnalyticAt ℂ g x) → InTwoPiI 1 fun r => g r :=
  transport_of_fib (n := 1) (fun _ : Fin J => lineDatum) (fun _ => le_rfl)
    (fun _ => fibLocSysHyp_line) (fun _ => rayFibHyp_line)

/-! ## The main theorem with the narrower transport inputs -/

/-- **`∀ n, VarInclusion n`** from `LiftHyp`, `LocSysHyp`, `TubeHyp` and the two narrow transport
inputs `FibLocSysHyp`, `RayFibHyp`. -/
theorem varInclusion_all_of_fib (hL : ∀ n, LiftHyp n)
    (hLoc : ∀ 𝔇 : CubeDatum, LocSysHyp 𝔇) (hTube : ∀ 𝔇 : CubeDatum, TubeHyp 𝔇)
    (hFL : ∀ 𝔇 : CubeDatum, FibLocSysHyp 𝔇) (hRF : ∀ 𝔇 : CubeDatum, 𝔇.Alg → RayFibHyp 𝔇) :
    ∀ n, VarInclusion n :=
  varInclusion_all_of_tubeHyp hL hLoc hTube fun _ =>
    transportHyp_of_fib (fun 𝔇 _ => hFL 𝔇) (fun 𝔇 h𝔇 _ => hRF 𝔇 h𝔇)

/-- The same, using that `RayFibHyp` is proved for curve data: only data with `q ≥ 1` need it. -/
theorem varInclusion_all_of_fib' (hL : ∀ n, LiftHyp n)
    (hLoc : ∀ 𝔇 : CubeDatum, LocSysHyp 𝔇) (hTube : ∀ 𝔇 : CubeDatum, TubeHyp 𝔇)
    (hFL : ∀ 𝔇 : CubeDatum, FibLocSysHyp 𝔇) (hRF : ∀ 𝔇 : CubeDatum, 1 ≤ 𝔇.q → RayFibHyp 𝔇) :
    ∀ n, VarInclusion n :=
  varInclusion_all_of_fib hL hLoc hTube hFL fun 𝔇 h𝔇 => by
    rcases Nat.eq_zero_or_pos 𝔇.q with h | h
    · exact rayFibHyp_of_q_zero 𝔇 h𝔇 h
    · exact hRF 𝔇 h

end SemialgMoments.ArithVar.VarN
