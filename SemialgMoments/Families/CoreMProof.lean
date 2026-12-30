module

public import SemialgMoments.Families.SmallCore

/-!
# Proof of `CoreM`, hence of Theorem B

`goodW_unit`: for any unit `U` analytic and positive near the closed cube and any locally
analytic weight, `(x^d U, w)` is good. A fine grid makes the logarithmic derivatives of the
unit small in the monomial coordinates (on cells touching the coordinate hyperplanes), and
`goodW_smallU` applies on every cell. Gates are analytic, so this gives `CoreM`.
-/

@[expose] public section
noncomputable section

open Complex Filter Topology Set MeasureTheory Function
open OAI.NumberTheory.Transcendence Geo Rect Problem26

namespace SemialgMoments.ArithVar

variable {N : ℕ}

theorem continuous_aff (L : ℕ) (k : Fin N → Fin L) : Continuous (Ana.aff L k) :=
  continuous_pi fun i => ((continuous_apply i).const_add _).div_const _

theorem analyticAt_aff_coord (L : ℕ) (k : Fin N → Fin L) (i : Fin N) (x : BoxSpace N) :
    AnalyticAt ℝ (fun y => Ana.aff L k y i) x :=
  (analyticAt_const.add
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => ℝ) i).analyticAt x)).div_const

theorem analyticAt_aff (L : ℕ) (k : Fin N → Fin L) (x : BoxSpace N) :
    AnalyticAt ℝ (Ana.aff L k) x :=
  AnalyticAt.pi fun i => analyticAt_aff_coord L k i x

theorem aff_mem_tile {L : ℕ} (hL : 0 < L) (k : Fin N → Fin L) {x : BoxSpace N} (hx : x ∈ tile) :
    Ana.aff L k x ∈ tile := by
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  refine mem_tile.2 fun i => ⟨div_nonneg (by linarith [(mem_tile.1 hx i).1,
    (Nat.cast_nonneg (k i : ℕ) : (0 : ℝ) ≤ _)]) hL'.le, ?_⟩
  show ((k i : ℝ) + x i) / L ≤ 1
  rw [div_le_one hL']
  have h1 : ((k i : ℕ) : ℝ) + 1 ≤ L := by exact_mod_cast (k i).isLt
  linarith [(mem_tile.1 hx i).2]

/-- **The monomial core with an arbitrary analytic unit.** -/
theorem goodW_unit (d : Fin N → ℕ) {U : BoxSpace N → ℝ} (hU : Ana.AnaG U)
    (hpos : ∀ x ∈ tile, 0 < U x) {w : BoxSpace N → ℂ} (hw : Ana.AnaL w) :
    GoodW (fun x => (∏ i, x i ^ d i) * U x) w := by
  classical
  obtain ⟨g, O0, hO0, hs0, hg0, e0⟩ := hU
  set O := O0 ∩ {x | 0 < g x}
  have hO : IsOpen O :=
    hg0.continuousOn.isOpen_inter_preimage hO0 (isOpen_lt continuous_const continuous_id)
  have hsO : tile ⊆ O := fun x hx => ⟨hs0 hx, by rw [Set.mem_ofPred_eq, ← e0 hx]; exact hpos x hx⟩
  have hg : AnalyticOnNhd ℝ g O := fun x hx => hg0 x hx.1
  have hgc : ContinuousOn g tile := hg.continuousOn.mono hsO
  -- bound on the logarithmic derivatives
  obtain ⟨p, hp, hmin⟩ := compact_tile.exists_isMinOn ⟨_, box_tile half_box⟩ hgc
  have hc0 : 0 < g p := (hsO hp).2
  have hpdc : ContinuousOn (fun y => ∑ i, |pd i g y|) tile := by
    refine continuousOn_finsetSum _ fun i _ => ?_
    refine ContinuousOn.abs ?_
    have : AnalyticOnNhd ℝ (pd i g) O := fun y hy =>
      ((ContinuousLinearMap.apply ℝ ℝ (Pi.single i (1 : ℝ) : BoxSpace N)).analyticAt _).comp
        (hg.fderiv y hy)
    exact this.continuousOn.mono hsO
  obtain ⟨K1, hK1⟩ := compact_tile.exists_bound_of_continuousOn hpdc
  have hK10 : 0 ≤ K1 := (norm_nonneg _).trans (hK1 p hp)
  set K := K1 / g p
  have hK0 : 0 ≤ K := div_nonneg hK10 hc0.le
  have hK : ∀ y ∈ tile, ∀ i, |pd i g y| ≤ K * g y := by
    intro y hy i
    have h1 : |pd i g y| ≤ ∑ i, |pd i g y| :=
      Finset.single_le_sum (f := fun i => |pd i g y|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    have h2 : ∑ i, |pd i g y| ≤ K1 := le_trans (le_abs_self _) (by
      have := hK1 y hy; rwa [Real.norm_eq_abs] at this)
    calc |pd i g y| ≤ K1 := h1.trans h2
      _ = K * g p := (div_mul_cancel₀ K1 hc0.ne').symm
      _ ≤ K * g y := mul_le_mul_of_nonneg_left (hmin hy) hK0
  -- the grid
  set L : ℕ := ⌈2 * K⌉₊ + 1
  have hL : 0 < L := Nat.succ_pos _
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have hKL : 2 * K ≤ L := by
    have := Nat.le_ceil (2 * K)
    have e : (L : ℝ) = (⌈2 * K⌉₊ : ℝ) + 1 := by simp [L]
    linarith
  set U' : BoxSpace N → ℝ := fun x => g (clampv x)
  have hU'c : Continuous U' := hgc.comp_continuous continuous_clampv clampv_mem_tile
  have hwi : IntegrableOn w box := by
    simpa using integrableOn_test (φ := fun _ => (1 : ℝ)) measurable_const (B := 1)
      (fun _ => by simp) (u := fun _ => (0 : ℝ)) continuousOn_const hw.continuousOn
  have hu : Measurable fun x : BoxSpace N => (∏ i, x i ^ d i) * U' x :=
    (Finset.measurable_prod _ fun i _ => (measurable_pi_apply i).pow_const _).mul hU'c.measurable
  suffices h : GoodW (fun x => (∏ i, x i ^ d i) * U' x) w by
    exact h.congr_box (fun x hx => by
      simp only [U', clampv_of_mem_box hx, e0 (box_tile hx)]) fun _ _ => rfl
  refine goodW_of_cells hL hu hwi fun k => ?_
  set d' : Fin N → ℕ := fun i => if (k i : ℕ) = 0 then d i else 0
  set P : BoxSpace N → ℝ := fun x =>
    ∏ i, if (k i : ℕ) = 0 then (L : ℝ)⁻¹ ^ d i else Ana.aff L k x i ^ d i
  set gk : BoxSpace N → ℝ := fun x => P x * g (Ana.aff L k x)
  set Ok : Set (BoxSpace N) := Ana.aff L k ⁻¹' O ∩ ⋂ i, {x | -1 / 2 < x i}
  have hsplit : ∀ x ∈ box, (∏ i, Ana.aff L k x i ^ d i) * U' (Ana.aff L k x) =
      (∏ i, x i ^ d' i) * gk x := by
    intro x hx
    simp only [U', clampv_of_mem_box (aff_mem_box hL k hx), gk, P, d', ← mul_assoc,
      ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    split_ifs with h
    · simp only [Ana.aff, h, Nat.cast_zero, zero_add]; rw [div_eq_mul_inv, mul_pow]
    · simp
  have hsOk : tile ⊆ Ok := fun x hx => ⟨hsO (aff_mem_tile hL k hx), mem_iInter.2 fun i => by
    have := (mem_tile.1 hx i).1; show -1 / 2 < x i; linarith⟩
  have hPpos : ∀ x ∈ Ok, 0 < P x := by
    intro x hx
    refine Finset.prod_pos fun i _ => ?_
    split_ifs with h
    · positivity
    · have h1 : (1 : ℝ) ≤ (k i : ℕ) := by exact_mod_cast Nat.one_le_iff_ne_zero.2 h
      have h2 : -1 / 2 < x i := mem_iInter.1 hx.2 i
      have : 0 < Ana.aff L k x i := by
        simp only [Ana.aff]; exact div_pos (by push_cast at h1 ⊢; linarith) hL'
      positivity
  have hSm : SmallU d' gk Ok := by
    refine ⟨(hO.preimage (continuous_aff L k)).inter (isOpen_iInter_of_finite fun i =>
      isOpen_lt continuous_const (continuous_apply i)), hsOk, fun x hx => ?_,
      fun x hx => mul_pos (hPpos x hx) hx.1.2, ?_⟩
    · refine (Finset.analyticAt_fun_prod _ fun i _ => ?_).mul
        (AnalyticAt.comp (f := Ana.aff L k) (hg _ hx.1) (analyticAt_aff L k x))
      by_cases h : (k i : ℕ) = 0
      · simp only [h, ite_true]; exact analyticAt_const
      · simp only [h, ite_false]; exact (analyticAt_aff_coord L k i x).pow _
    · intro x hx i hi
      have hki : (k i : ℕ) = 0 := by
        by_contra h
        have : d' i = 0 := ite_eq_right h
        omega
      have hax := aff_mem_tile hL k hx
      have hPu : ∀ t, P (update x i t) = P x := fun t => Finset.prod_congr rfl fun i' _ => by
        by_cases h : (k i' : ℕ) = 0
        · simp only [h, ite_true]
        · have hne : i' ≠ i := fun e => h (e ▸ hki)
          simp only [h, ite_false, Ana.aff, update_of_ne hne]
      have haffu : ∀ t, Ana.aff L k (update x i t) = update (Ana.aff L k x) i (t / L) := by
        intro t; funext i'
        rcases eq_or_ne i' i with rfl | hne
        · simp [Ana.aff, hki]
        · simp [Ana.aff, update_of_ne hne]
      have hfun : (fun t => gk (update x i t)) =
          fun t => P x * g (update (Ana.aff L k x) i (t / L)) := by
        funext t; simp only [gk, hPu, haffu]
      have hpt : Ana.aff L k x i = x i / L := by simp [Ana.aff, hki]
      have hD0 := hasDerivAt_pd (hg _ (hsO hax)).differentiableAt i (x := Ana.aff L k x)
      rw [hpt] at hD0
      have hD1 := (hD0.comp (x i) ((hasDerivAt_id (x i)).div_const (L : ℝ))).const_mul (P x)
      refine ⟨P x * (pd i g (Ana.aff L k x) * (1 / L)), ?_, ?_⟩
      · rw [hfun]; exact hD1
      · have hP0 : 0 ≤ P x := (hPpos x (hsOk hx)).le
        have hxi : |x i| ≤ 1 := abs_le.2 ⟨by linarith [(mem_tile.1 hx i).1], (mem_tile.1 hx i).2⟩
        have hpdb := hK _ hax i
        have hgpos : 0 < g (Ana.aff L k x) := (hsO hax).2
        show |x i * (P x * (pd i g (Ana.aff L k x) * (1 / L)))| ≤ P x * g (Ana.aff L k x) / 2
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hP0, abs_of_pos (by positivity : (0 : ℝ) < 1 / L)]
        calc |x i| * (P x * (|pd i g (Ana.aff L k x)| * (1 / L)))
            ≤ 1 * (P x * (K * g (Ana.aff L k x) * (1 / L))) := by gcongr
          _ = P x * g (Ana.aff L k x) * (K / L) := by ring
          _ ≤ P x * g (Ana.aff L k x) * (1 / 2) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [div_le_iff₀ hL']; linarith
          _ = P x * g (Ana.aff L k x) / 2 := by ring
  have hwk : Ana.AnaL (fun x => w (Ana.aff L k x)) :=
    hw.comp (fun i p _ => ⟨_, analyticAt_aff_coord L k i p, Eventually.of_forall fun _ => rfl⟩)
      fun x hx => aff_mem_tile hL k hx
  exact (goodW_smallU d' hSm hwk).congr_box (fun x hx => (hsplit x hx).symm) fun _ _ => rfl

/-- **`CoreM` holds** in every dimension. -/
theorem coreM_holds (N : ℕ) : CoreM N := by
  intro d hd0 _ U b b' hU hUpos hb hb'
  set dn : Fin N → ℕ := fun i => (d i).toNat
  have hlaur : ∀ x, laur d x = ∏ i, x i ^ dn i := fun x => Finset.prod_congr rfl fun i _ => by
    rw [← zpow_natCast, Int.toNat_of_nonneg (hd0 i)]
  have hw : Ana.AnaL (fun x => (b x : ℂ) + Complex.I * b' x) :=
    hb.anaG.anaL.ofReal.add ((Ana.AnaL.const Complex.I).mul hb'.anaG.anaL.ofReal)
  obtain ⟨ρ, hρ, F, h1, h2, h3, h4⟩ := goodW_unit dn hU.anaG hUpos hw
  refine ⟨ρ, hρ, F, h1, h2, h3, fun φ hm hB hs => ?_⟩
  rw [← h4 φ ⟨hm, hB, hs⟩]
  simp only [hlaur]

/-- **Theorem B, unconditionally**: expansion of `Δ ∈ V_{q+1}` near `0+` with coefficients in
the filtration. -/
theorem thmB_uncond {q : ℕ} {Δ : ℝ → ℂ} (hΔ : InV (q + 1) Δ) :
    ∃ (e : ℕ) (k₀ : ℤ) (J : ℕ) (g : ℕ → ℂ → ℂ), ConvExp Δ e k₀ J g ∧
      ∀ (k : ℤ) (j : ℕ), j ≤ J → FiltVar.piSA (q + 1) j (convCoeff g k₀ k j) :=
  thmB_of_coreM (coreM_holds _) hΔ

/-- **Theorem B for differential operators with algebraic coefficients, unconditionally.** -/
theorem thmB_diffOp_uncond {q : ℕ} {Δ : ℝ → ℂ} (hΔ : InV (q + 1) Δ) (m : ℕ)
    (p r : Fin (m + 1) → Polynomial ℂ)
    (hp : ∀ i k, (p i).coeff k ∈ KZ.Qbar) (hr : ∀ i k, (r i).coeff k ∈ KZ.Qbar)
    (hr0 : ∀ i, r i ≠ 0) :
    ∃ (e : ℕ) (k₀ : ℤ) (J : ℕ) (g : ℕ → ℂ → ℂ),
      ConvExp (fun t : ℝ => ∑ i : Fin (m + 1),
        (p i).eval (t : ℂ) / (r i).eval (t : ℂ) * iteratedDeriv i Δ t) e k₀ J g ∧
      ∀ (k : ℤ) (j : ℕ), j ≤ J → FiltVar.piSA (q + 1) j (convCoeff g k₀ k j) :=
  thmB_diffOp_of_coreM (coreM_holds _) hΔ m p r hp hr hr0

end SemialgMoments.ArithVar
