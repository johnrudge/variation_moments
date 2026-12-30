module

public import SemialgMoments.New.ArithVarNFibLocMain
public import SemialgMoments.New.ArithVarNLineTube
public import SemialgMoments.New.ArithVarNLerayGuard

/-!
# `LerayHyp` from the Leray tube exactness at a single fibre

`TubeHyp 𝔇` (`ArithVarNLerayHyp`) asks, for every `s'` near `s` and every small `ε > 0`, for a
chain-level decomposition `Z = tube Φ s' ε + ∂e' + d'` with `e'` in `Y ∖ F_{s'}`, all with the
same fibre family `Φ`.  This uniformity in `s'` (a *family-level* statement) is superfluous: by the
homotopy calculus for two-parameter families of fibre cycles (`FibLoc.per_mkG`, which rests on the
density lemma `FibLoc.sum_integral_perDens_eq_zero` and needs the cycle condition only parameter by
parameter), the period at `s'` of the tube of radius `ε` *centred at `s`* is
`-2πi · fibPer Φ (s')` for all `s'` inside the tube (`per_tube_eq`).  So one decomposition at the
centre `s`, with one radius `ε` over which `Φ` is a family of relative fibre cycles, gives the
`Afib` germ (`afib_of_tubeDecompAt`); `e'` avoids the fibres `F_{s'}`, `s'` near `s`, by
compactness.

* `TubeHypAt 𝔇`: the Leray tube sequence
  `H_q(F_s, F_s ∩ D) → H_p(Y ∖ F_s, D ∖ F_s) → H_p(Y, D)` is exact at the middle term for `s` off a
  finite set, in chain form, for one regular fibre `F_s` at a time.
* `lerayHyp_of_tubeHypAt : TubeHypAt 𝔇 → LerayHyp 𝔇` (no local triviality needed).
* `tubeHypAt_of_tubeHyp : TubeHyp 𝔇 → TubeHypAt 𝔇` (the new input is implied by the old one).
* Non-vacuity: `tubeHypAt_line` (`q = 0`, non-empty fibres), `tubeHypAt_of_U_const` (all `q`).
* Guard: `not_tubeHypAtNoBdry_line` (without the boundary condition `Z = ∂e + d` it fails).
* `varInclusion_all_current'''`: `∀ n, VarInclusion n` with `TubeHypAt` in place of `TubeHyp`.

Not done (see the analysis in the report): deriving `TubeHypAt` itself from `LocTrivHyp` needs a
chain-level slicing of `e` along `F_s` (Thom isomorphism / Künneth for `B × F_s` plus excision).
-/

@[expose] public section
noncomputable section

open Filter Topology Metric Set MeasureTheory

namespace SemialgMoments.ArithVar.VarN

open CubeDatum LerayTube LerayHypProof FibLoc

/-- **Leray tube exactness at one regular fibre** (chain form).  Off a finite set `E`: a chain `Z`
in `Y` avoiding the fibres near `s` which is a boundary relative to `D` in `Y` is, up to a boundary
of a chain in `Y ∖ F_s` and a chain in `D`, the Leray tube of some radius `ε > 0` around `F_s`,
`tube Φ s ε = Σ_j n_j [(θ, x) ↦ Ψ_j(s + ε e^{2πiθ}, x)]`, over a smooth family `Φ` of relative
`q`-cycles of `(F_w, F_w ∩ D)`, `w` in the closed disc `B̄(s, ε)`. -/
def TubeHypAt (𝔇 : CubeDatum) : Prop :=
  ∃ E : Set ℂ, E.Finite ∧ ∀ s ∉ E, ∀ Z : Chain (𝔇.q + 1) 𝔇.N, SuppIn Z 𝔇.Y → 𝔇.Avoids Z s →
    (∃ (e : Chain (𝔇.q + 2) 𝔇.N) (d : Chain (𝔇.q + 1) 𝔇.N),
      SuppIn e 𝔇.Y ∧ SuppIn d 𝔇.D ∧ Z = bdry e + d) →
    ∃ (Φ : 𝔇.FibFam s) (ε : ℝ), 0 < ε ∧
      (∀ w ∈ closedBall s ε, (∀ j, ∀ x ∈ cube 𝔇.q, Φ.Ψ j w x ∈ 𝔇.F w) ∧
        RelCycle 𝔇.q (∑ j, Φ.coef j • Finsupp.single (Φ.Ψ j w) (1 : ℤ)) (𝔇.D ∩ 𝔇.F w)) ∧
      ∃ (e' : Chain (𝔇.q + 2) 𝔇.N) (d' : Chain (𝔇.q + 1) 𝔇.N),
        SuppIn e' (𝔇.Y \ 𝔇.F s) ∧ SuppIn d' 𝔇.D ∧ Z = tube 𝔇 Φ s ε + bdry e' + d'

namespace TubeTriv

theorem relCycle_mono {q N : ℕ} {Z : Chain q N} {S T : Set (Fin N → ℂ)} (h : RelCycle q Z S)
    (hST : S ⊆ T) : RelCycle q Z T := by
  cases q with
  | zero => trivial
  | succ q => exact TrivHyp.suppIn_mono (Z := bdry Z) h hST

variable {𝔇 : CubeDatum}

/-- **The period of a tube inside the tube**: for `s'` in the open disc `B(s, ε)`, the period at
`s'` of the tube of radius `ε` centred at `s` is `-2πi · fibPer Φ (s')`.  (Homotope the tube to a
small tube centred at `s'` inside `Y ∖ F_{s'}`, then let its radius tend to `0`.) -/
theorem per_tube_eq {s : ℂ} (Φ : 𝔇.FibFam s) {ε : ℝ} (hε : 0 < ε)
    (hgood : ∀ w ∈ closedBall s ε, (∀ j, ∀ x ∈ cube 𝔇.q, Φ.Ψ j w x ∈ 𝔇.F w) ∧
      RelCycle 𝔇.q (∑ j, Φ.coef j • Finsupp.single (Φ.Ψ j w) (1 : ℤ)) (𝔇.D ∩ 𝔇.F w))
    {s' : ℂ} (hs' : s' ∈ ball s ε) :
    𝔇.per (tube 𝔇 Φ s ε) s' = -(2 * Real.pi * Complex.I) * 𝔇.fibPer Φ s' := by
  set d := dist s' s with hd
  have hd1 : d < ε := hs'
  have hd0 : 0 ≤ d := dist_nonneg
  have key : ∀ ε' ∈ Ioo 0 (ε - d),
      -(2 * Real.pi * Complex.I) * tubeAvg Φ s' ε' = 𝔇.per (tube 𝔇 Φ s ε) s' := by
    intro ε' hε'
    have hε'0 : 0 < ε' := hε'.1
    have hε'd : ε' < ε - d := hε'.2
    set W : ℝ → ℝ → ℂ := fun t θ =>
      circ (s + (t : ℂ) * (s' - s)) (ε + t * (ε' - ε)) θ with hW
    have hWs : ContDiff ℝ (⊤ : ℕ∞) fun p : ℝ × ℝ => W p.1 p.2 := by
      have hc : ContDiff ℝ (⊤ : ℕ∞) fun p : ℝ × ℝ => s + (p.1 : ℂ) * (s' - s) :=
        contDiff_const.add ((Complex.ofRealCLM.contDiff.comp contDiff_fst).mul contDiff_const)
      have hρ : ContDiff ℝ (⊤ : ℕ∞) fun p : ℝ × ℝ => ε + p.1 * (ε' - ε) :=
        contDiff_const.add (contDiff_fst.mul contDiff_const)
      exact contDiff_circ' hc hρ contDiff_snd
    have hgeo : ∀ t ∈ Icc (0 : ℝ) 1, ∀ θ : ℝ, W t θ ∈ closedBall s ε ∧ W t θ ≠ s' := by
      intro t ht θ
      set cc := s + (t : ℂ) * (s' - s)
      have hρ0 : 0 ≤ ε + t * (ε' - ε) := by nlinarith [ht.1, ht.2]
      have h1 : dist (W t θ) cc = ε + t * (ε' - ε) := by
        simp only [hW]; rw [dist_circ, abs_of_nonneg hρ0]
      have h2 : dist cc s = t * d := dist_seg_eq _ _ ht.1
      have h3 : dist cc s' = (1 - t) * d := by
        have : cc = s' + ((1 - t : ℝ) : ℂ) * (s - s') := by simp only [cc]; push_cast; ring
        rw [this, dist_seg_eq _ _ (by linarith [ht.2]), dist_comm s s']
      constructor
      · rw [mem_closedBall]
        have := dist_triangle (W t θ) cc s
        nlinarith [ht.1, ht.2]
      · intro he
        rw [he, dist_comm, h3] at h1
        nlinarith [ht.1, ht.2]
    have hmk := per_mkG 𝔇 Φ.coef (φ := fun _ y => y) contDiff_snd (Ψ := Φ.Ψ) Φ.smooth
      (A := fun _ _ => (0 : ℂ)) (W := W) contDiff_const hWs s'
      (fun j t ht θ _ x hx => by
        have hm := (hgood _ (hgeo t ht θ).1).1 j x hx
        exact ⟨hm.1, fun h => (hgeo t ht θ).2 (hm.2.symm.trans h)⟩)
      (fun t => ⟨rfl, by simp only [hW, circ_zero_eq_one]⟩)
      (fun t ht θ _ => relCycle_mono (hgood _ (hgeo t ht θ).1).2 inter_subset_left)
    have e0 : tube 𝔇 Φ s ε = ∑ j, Φ.coef j • Finsupp.single (fun v : Fin (𝔇.q + 1) → ℝ =>
        (fun (_ : ℂ) (y : Fin 𝔇.N → ℂ) => y) ((fun _ _ => (0 : ℂ)) (0 : ℝ) (v 0))
          (Φ.Ψ j (W 0 (v 0)) (Fin.tail v))) 1 :=
      chain_eq _ fun j => by funext v; simp [hW, tubeCube]
    have e1 : tube 𝔇 Φ s' ε' = ∑ j, Φ.coef j • Finsupp.single (fun v : Fin (𝔇.q + 1) → ℝ =>
        (fun (_ : ℂ) (y : Fin 𝔇.N → ℂ) => y) ((fun _ _ => (0 : ℂ)) (1 : ℝ) (v 0))
          (Φ.Ψ j (W 1 (v 0)) (Fin.tail v))) 1 :=
      chain_eq _ fun j => by funext v; simp [hW, tubeCube]
    have ht := per_tube Φ isOpen_ball (W := ball s ε)
      (fun s'' hs'' j x hx => (hgood s'' (ball_subset_closedBall hs'')).1 j x hx) hε'0.ne'
      (fun θ => by
        rw [mem_ball]
        have := dist_triangle (circ s' ε' θ) s' s
        rw [dist_circ, abs_of_pos hε'0] at this
        linarith)
    rw [e1, ← hmk, ← e0] at ht
    rw [ht, tubeAvg]
  have := eq_at_zero (f := fun ε' => -(2 * Real.pi * Complex.I) * tubeAvg Φ s' ε')
    (g := fun _ => 𝔇.per (tube 𝔇 Φ s ε) s')
    (continuous_const.mul (continuous_tubeAvg Φ s')).continuousAt continuousAt_const
    (by linarith) key
  simp only [tubeAvg_zero] at this
  exact this.symm

/-- **One tube decomposition at the centre gives the residue formula** (the boundary condition on
`Z` is not used). -/
theorem afib_of_tubeDecompAt {s : ℂ} {Z : Chain (𝔇.q + 1) 𝔇.N} (Φ : 𝔇.FibFam s) {ε : ℝ}
    (hε : 0 < ε)
    (hgood : ∀ w ∈ closedBall s ε, (∀ j, ∀ x ∈ cube 𝔇.q, Φ.Ψ j w x ∈ 𝔇.F w) ∧
      RelCycle 𝔇.q (∑ j, Φ.coef j • Finsupp.single (Φ.Ψ j w) (1 : ℤ)) (𝔇.D ∩ 𝔇.F w))
    {e' : Chain (𝔇.q + 2) 𝔇.N} {d' : Chain (𝔇.q + 1) 𝔇.N} (he' : SuppIn e' (𝔇.Y \ 𝔇.F s))
    (hd' : SuppIn d' 𝔇.D) (hZ : Z = tube 𝔇 Φ s ε + bdry e' + d') :
    𝔇.Afib s (𝔇.per Z) := by
  refine ⟨negFam Φ, ?_⟩
  -- `e'` avoids the fibres near `s` (compactness)
  have hav : ∀ᶠ s' in 𝓝 s, ∀ c ∈ e'.support, ∀ x ∈ cube (𝔇.q + 2),
      MvPolynomial.eval (c x) 𝔇.U ≠ s' := by
    rw [Filter.eventually_all_finset]
    intro c hc
    have hK : IsCompact ((fun x => MvPolynomial.eval (c x) 𝔇.U) '' cube (𝔇.q + 2)) :=
      (TrivPer.isCompact_cube _).image
        ((MvPolynomial.continuous_eval _).comp (he' c hc).1.continuous)
    have hs : s ∉ (fun x => MvPolynomial.eval (c x) 𝔇.U) '' cube (𝔇.q + 2) := by
      rintro ⟨x, hx, hxs⟩
      exact ((he' c hc).2 x hx).2 ⟨((he' c hc).2 x hx).1, hxs⟩
    filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hs] with s' hs' x hx h
    exact hs' ⟨x, hx, h⟩
  filter_upwards [hav, ball_mem_nhds s hε] with s' hs' hb
  have hstokes : 𝔇.per (bdry e') s' = 0 :=
    LerayStokes.per_bdry_eq_zero 𝔇 e' s' fun c hc =>
      ⟨(he' c hc).1, fun x hx => ⟨((he' c hc).2 x hx).1, hs' c hc x hx⟩⟩
  rw [hZ, LerayCalc.per_add, LerayCalc.per_add, hstokes,
    LerayFaces.per_eq_zero_of_suppIn_D 𝔇 d' hd' s', per_tube_eq Φ hε hgood hb, fibPer_negFam]
  ring

end TubeTriv

open TubeTriv

/-- **`LerayHyp` from the Leray tube exactness at one fibre.** -/
theorem lerayHyp_of_tubeHypAt {𝔇 : CubeDatum} (h : TubeHypAt 𝔇) : LerayHyp 𝔇 := by
  obtain ⟨E, hE, hT⟩ := h
  refine ⟨E, hE, fun s hs Z hZ hav hb => ?_⟩
  obtain ⟨Φ, ε, hε, hgood, e', d', he', hd', hZe⟩ := hT s hs Z hZ hav hb
  exact afib_of_tubeDecompAt Φ hε hgood he' hd' hZe

/-- **The new input is implied by the old one**: `TubeHyp → TubeHypAt` (take `s' = s` and a
radius inside the disc where the fibre family is defined). -/
theorem tubeHypAt_of_tubeHyp {𝔇 : CubeDatum} (h : TubeHyp 𝔇) : TubeHypAt 𝔇 := by
  obtain ⟨E, hE, hT⟩ := h
  refine ⟨E, hE, fun s hs Z hZ hav hb => ?_⟩
  obtain ⟨Φ, hΦ⟩ := hT s hs Z hZ hav hb
  obtain ⟨δ, hδ, hgood⟩ := Metric.eventually_nhds_iff_ball.1 (Φ.mem.and Φ.cycle)
  obtain ⟨ε, hdec, hεI⟩ := (hΦ.self_of_nhds.and (Ioo_mem_nhdsGT (half_pos hδ))).exists
  refine ⟨Φ, ε, hεI.1, fun w hw => hgood w ?_, hdec⟩
  exact closedBall_subset_ball (by linarith [hεI.2]) hw

/-- Non-vacuity, `q = 0` with non-empty fibres: the line datum. -/
theorem tubeHypAt_line : TubeHypAt lineDatum := tubeHypAt_of_tubeHyp tubeHyp_line

/-- Non-vacuity in every dimension: constant `U`. -/
theorem tubeHypAt_of_U_const (𝔇 : CubeDatum) (u₀ : ℂ) (hU : 𝔇.U = MvPolynomial.C u₀) :
    TubeHypAt 𝔇 :=
  tubeHypAt_of_tubeHyp (tubeHyp_of_U_const 𝔇 u₀ hU)

/-- Cross-check: the reduction reproduces `LerayHyp lineDatum`. -/
theorem lerayHyp_line_of_tubeAt : LerayHyp lineDatum := lerayHyp_of_tubeHypAt tubeHypAt_line

/-- `TubeHypAt` with the boundary condition `Z = ∂e + d` dropped. -/
def TubeHypAtNoBdry (𝔇 : CubeDatum) : Prop :=
  ∃ E : Set ℂ, E.Finite ∧ ∀ s ∉ E, ∀ Z : Chain (𝔇.q + 1) 𝔇.N, SuppIn Z 𝔇.Y → 𝔇.Avoids Z s →
    ∃ (Φ : 𝔇.FibFam s) (ε : ℝ), 0 < ε ∧
      (∀ w ∈ closedBall s ε, (∀ j, ∀ x ∈ cube 𝔇.q, Φ.Ψ j w x ∈ 𝔇.F w) ∧
        RelCycle 𝔇.q (∑ j, Φ.coef j • Finsupp.single (Φ.Ψ j w) (1 : ℤ)) (𝔇.D ∩ 𝔇.F w)) ∧
      ∃ (e' : Chain (𝔇.q + 2) 𝔇.N) (d' : Chain (𝔇.q + 1) 𝔇.N),
        SuppIn e' (𝔇.Y \ 𝔇.F s) ∧ SuppIn d' 𝔇.D ∧ Z = tube 𝔇 Φ s ε + bdry e' + d'

/-- **Guard**: `TubeHypAt` without the boundary condition fails for the line datum (it would make
the period of the standard cube a fibre-period germ far out, contradicting
`not_afib_line_σc`). -/
theorem not_tubeHypAtNoBdry_line : ¬ TubeHypAtNoBdry lineDatum := by
  rintro ⟨E, hE, hT⟩
  have hinj : Function.Injective fun n : ℕ => (n : ℂ) + 3 := fun a b h => by
    simpa using h
  obtain ⟨n, hn⟩ := (hE.preimage hinj.injOn).exists_notMem
  set s : ℂ := (n : ℂ) + 3 with hsdef
  have hs : 2 < ‖s‖ := by
    have : s = ((n + 3 : ℝ) : ℂ) := by rw [hsdef]; push_cast; ring
    rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have : (0 : ℝ) ≤ n := n.cast_nonneg
    linarith
  obtain ⟨Φ, ε, hε, hgood, e', d', he', hd', hZ⟩ :=
    hT s hn lineDatum.σc suppIn_line_σc (avoids_line_σc hs)
  exact not_afib_line_σc hs (afib_of_tubeDecompAt Φ hε hgood he' hd' hZ)

/-- **`∀ n, VarInclusion n`** from Lemma lift, local triviality of `U : (Y, D) → ℂ`, the Leray
tube exactness at single regular fibres (`TubeHypAt`, in place of the family version
`TubeHyp`), the plane models for `q = 1` and transport along clean rays for `q ≥ 2`. -/
theorem varInclusion_all_current''' (hL : ∀ n, LiftHyp n)
    (hLoc : ∀ 𝔇 : CubeDatum, LocTrivHyp 𝔇) (hTube : ∀ 𝔇 : CubeDatum, TubeHypAt 𝔇)
    (hP : ∀ 𝔇 : CubeDatum, 𝔇.q = 1 → RayOne.PlaneRepHyp 𝔇)
    (hRF : ∀ 𝔇 : CubeDatum, 𝔇.Alg → 2 ≤ 𝔇.q → RayFibHyp 𝔇) :
    ∀ n, VarInclusion n :=
  varInclusion_all_of_hyps hL (fun 𝔇 => TrivHyp.locSysHyp_of_locTriv (hLoc 𝔇))
    (fun 𝔇 => lerayHyp_of_tubeHypAt (hTube 𝔇))
    (fun _ => transportHyp_of_fib (fun 𝔇 _ => fibLocSysHyp_of_locTriv (hLoc 𝔇)) fun 𝔇 h𝔇 _ => by
      rcases Nat.lt_or_ge 𝔇.q 2 with h | h
      · rcases Nat.eq_zero_or_pos 𝔇.q with h0 | h0
        · exact rayFibHyp_of_q_zero 𝔇 h𝔇 h0
        · have hq : 𝔇.q = 1 := by omega
          exact RayOne.rayFibHyp_of_planeRep 𝔇 hq (fibLocSysHyp_of_locTriv (hLoc 𝔇)) (hP 𝔇 hq)
      · exact hRF 𝔇 h𝔇 h)

/-- The same with `RayFibHyp` for all `q ≥ 1` (the analogue of `varInclusion_all_current'`). -/
theorem varInclusion_all_currentAt' (hL : ∀ n, LiftHyp n)
    (hLoc : ∀ 𝔇 : CubeDatum, LocTrivHyp 𝔇) (hTube : ∀ 𝔇 : CubeDatum, TubeHypAt 𝔇)
    (hRF : ∀ 𝔇 : CubeDatum, 𝔇.Alg → 1 ≤ 𝔇.q → RayFibHyp 𝔇) :
    ∀ n, VarInclusion n :=
  varInclusion_all_of_hyps hL (fun 𝔇 => TrivHyp.locSysHyp_of_locTriv (hLoc 𝔇))
    (fun 𝔇 => lerayHyp_of_tubeHypAt (hTube 𝔇))
    (fun _ => transportHyp_of_fib (fun 𝔇 _ => fibLocSysHyp_of_locTriv (hLoc 𝔇)) fun 𝔇 h𝔇 _ => by
      rcases Nat.eq_zero_or_pos 𝔇.q with h0 | h0
      · exact rayFibHyp_of_q_zero 𝔇 h𝔇 h0
      · exact hRF 𝔇 h𝔇 h0)

end SemialgMoments.ArithVar.VarN
