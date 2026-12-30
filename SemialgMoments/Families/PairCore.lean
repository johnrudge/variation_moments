module

public import SemialgMoments.Families.HomCF

/-!
# The pairing from a single-chain core

`CoreHyp 𝔇` (cited; an Ohmoto–Shiota-type statement): for a continuous semialgebraic face-adapted
relative cycle `Z` of `(F_s, D ∩ F_s)` and a face retraction `R` near `Z`, the integral of the
residue density over `Z` equals the fibre period of the smoothed chain `π ∘ bern_n Z` for all
large `n`.

**`pairing_of_core`**: under `CoreHyp`, `perVc Z = fibPerC Z'` whenever the smooth relative cycle
`Z'` is face-adapted homologous to `Z`. Write `Z - Z' = ∂e + d` and smooth everything with
`S_n = π ∘ bern_n`, a chain map. Then
* `fibPerC (∂ S_n e) = 0` by Stokes;
* `fibPerC (S_n c) = 0` for a cube `c` of `d` lying in one face, since `S_n c` stays in `D`;
* `fibPerC (S_n c) → fibPerC c = 0` for a smooth cube `c` of `d`, by `C¹` convergence and the
  vanishing on smooth cubes of `D`;
* `fibPerC (S_n Z') → fibPerC Z'`, by `C¹` convergence.
-/

@[expose] public section
noncomputable section

open Set Filter Topology Metric MeasureTheory

namespace SemialgMoments.ArithVar.VarN.RayTop

open OAI.NumberTheory.Transcendence.Geo OAI.NumberTheory.Transcendence.Geo.SA
open CubeDatum TrivChains TrivHyp SemialgMoments.Families.Bern FibStokes

local notation "Uℝ" => (Set.univ : Set ℝ)

variable (𝔇 : CubeDatum)

/-- **The single-chain core of the pairing** (hypothesis, of Ohmoto–Shiota type). -/
def CoreHyp : Prop :=
  ∃ E : Set ℂ, E.Finite ∧ ∀ s ∉ E, ∀ Z : Chain 𝔇.q 𝔇.N,
    RelCycC 𝔇.q Z (𝔇.F s) (𝔇.D ∩ 𝔇.F s) → (∀ c ∈ Z.support, SA Uℝ c) →
    BdryInFaces 𝔇 𝔇.q Z → ∀ (V : Set (Fin 𝔇.N → ℂ)) (R : FaceRetr 𝔇 s V),
    (∀ c ∈ Z.support, ∀ x ∈ cube 𝔇.q, c x ∈ V) →
    ∀ᶠ n in atTop, fibPerC 𝔇 (TrivChains.push R.π (bernC n Z)) = perVc 𝔇 Z

variable {𝔇}

/-- Bernstein approximations of finitely many continuous cubes eventually lie in an open
neighbourhood of their images. -/
theorem eventually_bern_mem {q N : ℕ} (S : Finset (Cub q N)) {K V : Set (Fin N → ℂ)}
    (hK : IsCompact K) (hV : IsOpen V) (hKV : K ⊆ V)
    (hS : ∀ c ∈ S, ContinuousOn c (cube q) ∧ ∀ x ∈ cube q, c x ∈ K) :
    ∀ᶠ n in atTop, ∀ c ∈ S, ∀ x ∈ cube q, bern n c x ∈ V := by
  obtain ⟨η, hη, hηV⟩ := hK.exists_cthickening_subset_open hV hKV
  refine (Filter.eventually_all_finset S).2 fun c hc => ?_
  obtain ⟨n₀, -, hn₀⟩ := bern_tendsto (hS c hc).1 hη
  refine eventually_atTop.2 ⟨n₀, fun n hn x hx => hηV ?_⟩
  refine mem_cthickening_of_dist_le _ (c x) _ _ ((hS c hc).2 x hx) ?_
  rw [dist_eq_norm]; exact hn₀ n hn x hx

theorem fibPerC_push_bernC (R : (Fin 𝔇.N → ℂ) → (Fin 𝔇.N → ℂ)) (n : ℕ) (X : Chain 𝔇.q 𝔇.N) :
    fibPerC 𝔇 (TrivChains.push R (bernC n X)) =
      ∑ c ∈ X.support, (X c : ℂ) * ∫ x in cube 𝔇.q, resDens 𝔇 (R ∘ bern n c) x := by
  classical
  conv_lhs => rw [← Finsupp.sum_single X]
  rw [Finsupp.sum, map_sum, map_sum, fibPerC_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [bernC, opC_single, push_single, fibPerC_single]

theorem bern_eqOn {q N : ℕ} {c c' : Cub q N} (h : EqOn c c' (cube q)) (n : ℕ) (hn : 0 < n) :
    bern n c = bern n c' := by
  funext x
  simp only [bern]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [h (gp_mem_cube n hn k)]

/-- **The pairing from the core.** -/
theorem pairing_of_core (hC : CoreHyp 𝔇) : ∃ E : Set ℂ, E.Finite ∧
    ∀ s ∉ E, ∀ Z Z' : Chain 𝔇.q 𝔇.N, RelCycC 𝔇.q Z (𝔇.F s) (𝔇.D ∩ 𝔇.F s) →
      (∀ c ∈ Z.support, SA Uℝ c) → BdryInFaces 𝔇 𝔇.q Z → SuppIn Z' (𝔇.F s) →
      RelCycle 𝔇.q Z' (𝔇.D ∩ 𝔇.F s) → HomCF 𝔇 (𝔇.F s) (𝔇.D ∩ 𝔇.F s) Z Z' →
      perVc 𝔇 Z = fibPerC 𝔇 Z' := by
  classical
  obtain ⟨E₁, hE₁, hcore⟩ := hC
  obtain ⟨E₂, hE₂, hR⟩ := faceRetrHyp 𝔇
  refine ⟨E₁ ∪ E₂ ∪ K₀ 𝔇, (hE₁.union hE₂).union (K₀_finite 𝔇), ?_⟩
  intro s hs Z Z' hZ hZsa hZf hZ' _ hh
  simp only [mem_union, not_or] at hs
  obtain ⟨⟨hs₁, hs₂⟩, hs₀⟩ := hs
  obtain ⟨e, d, he, hd, hg, hed⟩ := hh
  have hZs : SuppInC Z (𝔇.F s) := hZ.supp
  set K := chainImg Z ∪ chainImg e ∪ chainImg d ∪ chainImg Z' with hKdef
  have hKc : IsCompact K := ((isCompact_chainImg hZs).union (isCompact_chainImg he)).union
    (isCompact_chainImg hd) |>.union (isCompact_chainImg (suppInC_of_suppIn hZ'))
  have hKF : K ⊆ 𝔇.F s := by
    rintro y (((hy | hy) | hy) | hy)
    · exact chainImg_sub hZs hy
    · exact chainImg_sub he hy
    · exact (chainImg_sub hd hy).2
    · exact chainImg_sub (suppInC_of_suppIn hZ') hy
  obtain ⟨V, hKV, ⟨R⟩⟩ := hR s hs₂ K hKc hKF
  have hZV : ∀ c ∈ Z.support, ∀ x ∈ cube 𝔇.q, c x ∈ V := fun c hc x hx =>
    hKV (Or.inl (Or.inl (Or.inl (mem_chainImg hc hx))))
  have hdV : ∀ c ∈ d.support, ∀ x ∈ cube 𝔇.q, c x ∈ V := fun c hc x hx =>
    hKV (Or.inl (Or.inr (mem_chainImg hc hx)))
  have hZ'V : ∀ c ∈ Z'.support, ∀ x ∈ cube 𝔇.q, c x ∈ V := fun c hc x hx =>
    hKV (Or.inr (mem_chainImg hc hx))
  have hπ2 : ContDiff ℝ 2 R.π := R.smooth.of_le (WithTop.coe_le_coe.2 le_top)
  have hgood : ∀ y ∈ V, R.π y ∈ 𝔇.Y ∧ MvPolynomial.eval (R.π y) 𝔇.U = s ∧
      gradSq 𝔇 (R.π y) ≠ 0 := fun y hy => by
    have hF := R.mem y hy
    exact ⟨hF.1, hF.2, gradSq_ne_zero_of 𝔇 hF.1 (by rw [hF.2]; exact hs₀)⟩
  -- the eventual statements
  have hev_e := eventually_bern_mem e.support (isCompact_chainImg he) R.isOpen
    (fun y hy => hKV (Or.inl (Or.inl (Or.inr hy))))
    fun c hc => ⟨(he c hc).1, fun x hx => mem_chainImg hc hx⟩
  have hev_d := eventually_bern_mem d.support (isCompact_chainImg hd) R.isOpen
    (fun y hy => hKV (Or.inl (Or.inr hy)))
    fun c hc => ⟨(hd c hc).1, fun x hx => mem_chainImg hc hx⟩
  have hev_core := hcore s hs₁ Z hZ hZsa hZf V R hZV
  -- the chain identity after smoothing
  set Sn : ℕ → Chain 𝔇.q 𝔇.N → Chain 𝔇.q 𝔇.N :=
    fun n X => TrivChains.push R.π (bernC n X) with hSn
  have hid : ∀ n, 0 < n → Sn n Z - Sn n Z' =
      bdry (TrivChains.push R.π (bernC n e)) + Sn n d := fun n hn => by
    simp only [hSn]
    rw [← map_sub, ← map_sub, hed, map_add, map_add, ← bdry_bernC n hn, push_bdry]
  -- Stokes for the smoothed `e`
  have hstokes : ∀ n, (∀ c ∈ e.support, ∀ x ∈ cube (𝔇.q + 1), bern n c x ∈ V) →
      fibPerC 𝔇 (bdry (TrivChains.push R.π (bernC n e))) = 0 := fun n hn => by
    refine fibPerC_bdry_eq_zero 𝔇 s _ fun c' hc' => ?_
    obtain ⟨c'', hc'', rfl⟩ := mem_support_push hc'
    obtain ⟨c, hc, rfl⟩ := mem_support_opC hc''
    exact ⟨hπ2.comp ((contDiff_bern n c).of_le (WithTop.coe_le_coe.2 le_top)),
      fun x hx => hgood _ (hn c hc x hx)⟩
  -- the relative term
  have hdlim : Tendsto (fun n => fibPerC 𝔇 (Sn n d)) atTop (𝓝 0) := by
    simp only [hSn, fibPerC_push_bernC]
    rw [show (0 : ℂ) = ∑ c ∈ d.support, (d c : ℂ) * 0 by simp]
    refine tendsto_finsetSum _ fun c hc => (Tendsto.const_mul _ ?_)
    rcases hg c hc with hface | hsm
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [hev_d, eventually_gt_atTop 0] with n hn hn0
      obtain ⟨j, ε, hε, -, hj⟩ := inFace_bern hface n hn0
      refine (integral_resDens_D 𝔇 hs₀
        (hπ2.comp ((contDiff_bern n c).of_le (WithTop.coe_le_coe.2 le_top))) fun x hx => ?_).symm
      have hb := hn c hc x hx
      have hF := R.mem _ hb
      refine ⟨⟨hF.1, j, ?_⟩, hF.2⟩
      have := R.face _ hb j ε hε (hj x)
      simp only [Function.comp_apply, this]
      exact hε
    · obtain ⟨c₁, hsm, hceq⟩ := hsm
      have hc2 : ContDiff ℝ 2 c₁ := hsm.of_le (WithTop.coe_le_coe.2 le_top)
      have h0 : ∫ x in cube 𝔇.q, resDens 𝔇 c₁ x = 0 :=
        integral_resDens_D 𝔇 hs₀ hc2 fun x hx => by
          rw [← hceq hx]; exact ⟨((hd c hc).2 x hx).1, ((hd c hc).2 x hx).2.2⟩
      rw [← h0]
      refine (integral_bern_tendsto 𝔇 hs₀ R hc2 fun x hx => by
        rw [← hceq hx]; exact ⟨((hd c hc).2 x hx).2, hdV c hc x hx⟩).congr' ?_
      filter_upwards [eventually_gt_atTop 0] with n hn
      rw [bern_eqOn hceq n hn]
  have hZ'lim : Tendsto (fun n => fibPerC 𝔇 (Sn n Z')) atTop (𝓝 (fibPerC 𝔇 Z')) :=
    fibPerC_bern_tendsto 𝔇 hs₀ R fun c hc =>
      ⟨(hZ' c hc).1.of_le (WithTop.coe_le_coe.2 le_top), fun x hx => ⟨(hZ' c hc).2 x hx, hZ'V c hc x hx⟩⟩
  -- conclusion
  have h1 : Tendsto (fun n => fibPerC 𝔇 (Sn n Z) - fibPerC 𝔇 (Sn n Z')) atTop
      (𝓝 (perVc 𝔇 Z - fibPerC 𝔇 Z')) := by
    refine Tendsto.sub (tendsto_const_nhds.congr' ?_) hZ'lim
    filter_upwards [hev_core] with n hn
    exact hn.symm
  have h2 : Tendsto (fun n => fibPerC 𝔇 (Sn n Z) - fibPerC 𝔇 (Sn n Z')) atTop (𝓝 0) := by
    refine hdlim.congr' ?_
    filter_upwards [hev_e, eventually_gt_atTop 0] with n hn hn0
    rw [sub_eq_add_neg, ← fibPerC_neg, ← fibPerC_add, ← sub_eq_add_neg, hid n hn0, fibPerC_add, hstokes n hn, zero_add]
  exact sub_eq_zero.1 (tendsto_nhds_unique h1 h2)

end SemialgMoments.ArithVar.VarN.RayTop
