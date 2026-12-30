module

public import SemialgMoments.Families.SimpApprox2
public import SemialgMoments.Families.OAITriang

/-!
# A semialgebraic chart of a compact piece of a fibre, from a triangulation

`SC 𝔇 r M = {eqs = 0, r U = 1, M² |h|² ≥ 1, |y_m| ≤ M}` is a compact subset of `F_{1/r}`, defined
over `ℚ` (with `Q̄`-coefficients), and every compact subset of `F_{1/r}` lies in some `SC 𝔇 r M`
(`exists_SC`). **`exists_chart`**: `SC 𝔇 r M` has a `Chart`, obtained from the triangulation
`triangulate_set` of its realification compatible with the faces `{z_i = 0}`, `{z_i = 1}`; the
carrier property is `carrier_closed` (a closed union of open simplices is closed under faces).
-/

@[expose] public section
noncomputable section

open Set Filter Topology Metric
open OAI.NumberTheory.Transcendence.Geo OAI.NumberTheory.Transcendence.Geo.SA
open SemialgMoments.Families.OMin OAI.NumberTheory.Transcendence

namespace SemialgMoments.ArithVar.VarN.RayTop

variable {kp : Set ℝ}

open CubeDatum TrivChains TrivHyp

/-! ## Carriers -/

theorem mem_region_of_face_eq {V : Type} [Fintype V] [PartialOrder V] {K A : Set V}
    {w w' : barycentricSimplex V} (h : Cut.face w = Cut.face w') (hw : w ∈ Cut.region K A) :
    w' ∈ Cut.region K A := by
  simp only [Cut.region, Set.mem_ofPred_eq] at hw ⊢
  rw [← h]; exact hw

/-- **Carrier lemma**: a closed set of simplex points whose membership depends only on the
support is closed under passing to smaller supports. -/
theorem carrier_closed {V : Type} [Fintype V] {R : Set (barycentricSimplex V)} (hR : IsClosed R)
    (hface : ∀ w w' : barycentricSimplex V, Cut.face w = Cut.face w' → w ∈ R → w' ∈ R)
    {p w : barycentricSimplex V} (hp : p ∈ R) (hw : Cut.face w ⊆ Cut.face p) : w ∈ R := by
  set c : ℝ → ℝ := fun t => max 0 (min t 1) with hc
  have hc0 : ∀ t, 0 ≤ c t := fun t => le_max_left _ _
  have hc1 : ∀ t, c t ≤ 1 := fun t => max_le zero_le_one (min_le_right _ _)
  have hmem : ∀ t, (1 - c t) • w.val + c t • p.val ∈ barycentricSimplex V := fun t => by
    refine ⟨fun i => ?_, ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact add_nonneg (mul_nonneg (by linarith [hc1 t]) (w.2.1 i)) (mul_nonneg (hc0 t) (p.2.1 i))
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, w.2.2, p.2.2]
      ring
  let γ : ℝ → barycentricSimplex V := fun t => ⟨_, hmem t⟩
  have hcc : Continuous c := continuous_const.max (continuous_id.min continuous_const)
  have hγc : Continuous γ :=
    Continuous.subtype_mk (((continuous_const.sub hcc).smul continuous_const).add
      (hcc.smul continuous_const)) _
  have hγ0 : γ 0 = w := Subtype.ext (by simp [γ, hc])
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), γ t ∈ R := by
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with t ht
    have hct : c t = t := by simp [hc, ht.1.le, ht.2.le]
    refine hface p _ ?_ hp
    ext i
    change 0 < p.val i ↔ 0 < ((1 - c t) • w.val + c t • p.val) i
    simp only [hct, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    constructor
    · intro hi
      nlinarith [w.2.1 i, ht.2, mul_pos ht.1 hi]
    · intro hi
      by_contra hpi
      have hp0 : p.val i = 0 := le_antisymm (not_lt.1 hpi) (p.2.1 i)
      have hw0 : w.val i = 0 := le_antisymm (not_lt.1 fun h => hpi (hw h)) (w.2.1 i)
      rw [hp0, hw0] at hi; simp at hi
  have ht : Tendsto γ (𝓝[>] 0) (𝓝 w) :=
    hγ0 ▸ hγc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  exact hR.mem_of_tendsto ht hev

theorem contΨ_of {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y] {S : Set X}
    (hS : IsCompact S) {L : X → Y} {Ψ : Y → X} (hL : ContinuousOn L S)
    (hinv : ∀ y ∈ S, Ψ (L y) = y) : ContinuousOn Ψ (L '' S) := by
  rw [continuousOn_iff_isClosed]
  intro t ht
  refine ⟨L '' (S ∩ t), ((hS.inter_right ht).image_of_continuousOn
    (hL.mono inter_subset_left)).isClosed, ?_⟩
  ext w
  constructor
  · rintro ⟨hwt, y, hy, rfl⟩
    exact ⟨⟨y, ⟨hy, by rwa [mem_preimage, hinv y hy] at hwt⟩, rfl⟩, y, hy, rfl⟩
  · rintro ⟨⟨y, ⟨hy, hyt⟩, rfl⟩, hw⟩
    exact ⟨by rw [mem_preimage, hinv y hy]; exact hyt, hw⟩

/-! ## The compact pieces -/

variable (𝔇 : CubeDatum) [𝔇.CoeffK kp]

/-- A compact piece of `F_{1/r}`, defined over `ℚ`. -/
def SC (r : ℚ) (M : ℕ) : Set (Fin 𝔇.N → ℂ) :=
  {y | (∀ i, MvPolynomial.eval y (𝔇.eqs i) = 0) ∧ ((r : ℝ) : ℂ) * MvPolynomial.eval y 𝔇.U = 1 ∧
    1 ≤ (M : ℝ) ^ 2 * Complex.normSq (MvPolynomial.eval y 𝔇.h) ∧
    ∀ m, Complex.normSq (y m) ≤ (M : ℝ) ^ 2}

/-- Its realification. -/
def SCR (r : ℚ) (M : ℕ) : Set (Fin (𝔇.N + 𝔇.N + 1) → ℝ) := {u | u 0 = 0 ∧ decR u ∈ SC 𝔇 r M}

variable {𝔇}

theorem SC_sub_F {r : ℚ} (hr : 0 < r) (M : ℕ) : SC 𝔇 r M ⊆ 𝔇.F (((r : ℝ) : ℂ))⁻¹ := by
  intro y hy
  refine ⟨⟨hy.1, fun h0 => ?_⟩, eq_inv_of_mul_eq_one_right hy.2.1⟩
  have := hy.2.2.1
  rw [h0, map_zero, mul_zero] at this
  linarith

theorem isCompact_SC (r : ℚ) (M : ℕ) : IsCompact (SC 𝔇 r M) := by
  have hev : ∀ p : MvPolynomial (Fin 𝔇.N) ℂ, Continuous fun y => MvPolynomial.eval y p :=
    fun p => MvPolynomial.continuous_eval p
  have hcl : IsClosed (SC 𝔇 r M) := by
    simp only [SC, Set.ofPred_and, Set.ofPred_forall]
    exact (isClosed_iInter fun i => isClosed_eq (hev _) continuous_const).inter
      ((isClosed_eq (continuous_const.mul (hev _)) continuous_const).inter
        ((isClosed_le continuous_const
          (continuous_const.mul (Complex.continuous_normSq.comp (hev _)))).inter
          (isClosed_iInter fun m =>
            isClosed_le (Complex.continuous_normSq.comp (continuous_apply m)) continuous_const)))
  refine Metric.isCompact_of_isClosed_isBounded hcl ?_
  refine (isBounded_iff_forall_norm_le).2 ⟨M, fun y hy => ?_⟩
  refine (pi_norm_le_iff_of_nonneg (Nat.cast_nonneg M)).2 fun m => ?_
  have h := hy.2.2.2 m
  rw [Complex.normSq_eq_norm_sq] at h
  nlinarith [norm_nonneg (y m), (Nat.cast_nonneg M : (0 : ℝ) ≤ M)]

theorem exists_SC {r : ℚ} (hr : 0 < r) {K : Set (Fin 𝔇.N → ℂ)} (hK : IsCompact K)
    (hKF : K ⊆ 𝔇.F (((r : ℝ) : ℂ))⁻¹) : ∃ M : ℕ, K ⊆ SC 𝔇 r M := by
  obtain ⟨B, hB⟩ := hK.isBounded.exists_norm_le
  obtain ⟨μ, hμ, hμK⟩ : ∃ μ > 0, ∀ y ∈ K, μ ≤ Complex.normSq (MvPolynomial.eval y 𝔇.h) := by
    rcases K.eq_empty_or_nonempty with rfl | hne
    · exact ⟨1, one_pos, by simp⟩
    · obtain ⟨y₀, hy₀, hmin⟩ := hK.exists_isMinOn hne
        (Complex.continuous_normSq.comp (MvPolynomial.continuous_eval _)).continuousOn
      exact ⟨_, Complex.normSq_pos.2 (hKF hy₀).1.2, fun y hy => hmin hy⟩
  obtain ⟨M, hM⟩ := exists_nat_ge (max B (1 / μ) + 1)
  have hBM : B ≤ M := by linarith [le_max_left B (1 / μ)]
  have hμM : 1 / μ ≤ M := by linarith [le_max_right B (1 / μ)]
  have hM1 : (1 : ℝ) ≤ M := by linarith [one_div_pos.2 hμ, le_max_right B (1 / μ)]
  have hMμ : 1 ≤ (M : ℝ) * μ := by rwa [div_le_iff₀ hμ] at hμM
  refine ⟨M, fun y hy => ⟨(hKF hy).1.1, ?_, ?_, fun m => ?_⟩⟩
  · rw [show MvPolynomial.eval y 𝔇.U = _ from (hKF hy).2]
    exact mul_inv_cancel₀ (Complex.ofReal_ne_zero.2 (Rat.cast_ne_zero.2 hr.ne'))
  · have := hμK y hy
    nlinarith
  · rw [Complex.normSq_eq_norm_sq]
    have h1 := norm_le_pi_norm y m
    have h2 := hB y hy
    nlinarith [norm_nonneg (y m)]

theorem encR_decR {N : ℕ} (u : Fin (N + N + 1) → ℝ) : encR (u 0) (decR u) = u := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [encR]
  · simp only [encR, Fin.cons_succ]
    refine Fin.addCases (fun l => ?_) (fun l => ?_) j
    · simp [Fin.append_left, decR]
    · rw [Fin.append_right]; rfl

theorem encR_mem_SCR {r : ℚ} {M : ℕ} {y : Fin 𝔇.N → ℂ} :
    encR 0 y ∈ SCR 𝔇 r M ↔ y ∈ SC 𝔇 r M := by
  simp [SCR, encR_zero, decR_encR]

theorem encR_decR_of_mem {r : ℚ} {M : ℕ} {u : Fin (𝔇.N + 𝔇.N + 1) → ℝ} (hu : u ∈ SCR 𝔇 r M) :
    encR 0 (decR u) = u := by
  conv_rhs => rw [← encR_decR u]
  rw [hu.1]

theorem isCompact_SCR (r : ℚ) (M : ℕ) : IsCompact (SCR 𝔇 r M) := by
  have : SCR 𝔇 r M = (fun y => encR 0 y) '' SC 𝔇 r M := by
    ext u
    constructor
    · intro hu; exact ⟨decR u, hu.2, encR_decR_of_mem hu⟩
    · rintro ⟨y, hy, rfl⟩; exact encR_mem_SCR.2 hy
  rw [this]
  exact (isCompact_SC r M).image (continuous_encR.comp (continuous_const.prodMk continuous_id))

theorem sa_SCR (r : ℚ) (M : ℕ) : SA kp fun u => u ∈ SCR 𝔇 r M := by
  have hd := sa_decR (N := 𝔇.N) (kp := kp)
  have hU : SA kp fun u : Fin (𝔇.N + 𝔇.N + 1) → ℝ => MvPolynomial.eval (decR u) 𝔇.U :=
    𝔇.sa_U hd
  have hh : SA kp fun u : Fin (𝔇.N + 𝔇.N + 1) → ℝ => MvPolynomial.eval (decR u) 𝔇.h :=
    𝔇.sa_h hd
  have he : ∀ i, SA kp fun u : Fin (𝔇.N + 𝔇.N + 1) → ℝ => MvPolynomial.eval (decR u) (𝔇.eqs i) :=
    fun i => 𝔇.sa_eqs i hd
  simp only [SCR, SC, Set.mem_ofPred_eq]
  sadef

theorem isClosed_TR (b : Fin (𝔇.q + 1) × Bool) : IsClosed (TR 𝔇 b) :=
  isClosed_eq ((continuous_apply (Fin.castAdd 𝔇.k b.1)).comp continuous_decR) continuous_const

end SemialgMoments.ArithVar.VarN.RayTop
