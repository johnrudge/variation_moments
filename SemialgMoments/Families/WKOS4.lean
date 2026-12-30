module

public import SemialgMoments.Families.WKOS3

/-!
# The weighted KOS theorem, IV: the weighted Malgrange condition holds

**`wmalgrangeHyp : WMalgrangeHyp 𝔇`** for every cube datum, unconditionally.

Proof (`Kσ_finite`): if the real levels `Kσ κ σ` of a stratum were infinite, they would contain an
interval. The best precision `e(c, R)` tends to `0` for each level `c` there. Near-optimal points
can be taken at face distance `≥ R^{-k}` with `k` uniform off finitely many levels
(`unif_small_witnessC`). The curve skeleton then gives, for every `ε`, a curve of good points over
an interval of levels of length `h` independent of `ε`. Along it the projected value changes by
at most `11 |ι| ε` (`curve_estimate`), a contradiction.

Consequences: `CtrlLiftHyp` and `LocTrivHyp` hold for every cube datum.
-/

@[expose] public section
noncomputable section

open Set Filter Topology

namespace SemialgMoments.ArithVar.VarN.WKOS

open OAI.NumberTheory.Transcendence.Geo OAI.NumberTheory.Transcendence.Geo.SA
open CubeDatum LerayCalc ExplLift QLin QLift SemialgMoments.Families.OMin

variable (𝔇 : CubeDatum)

local notation "Uℝ" => (Set.univ : Set ℝ)

/-- **Each stratum has finitely many weighted critical levels.** -/
theorem Kσ_finite {κ : ℂ} (hκ : ‖κ‖ = 1) (σ : Strat 𝔇) : (Kσ 𝔇 κ σ).Finite := by
  by_contra hinf
  obtain ⟨h1, h2, -, h4⟩ := sa_point_facts 𝔇
  have h5 := sa_pointPred 𝔇 κ σ
  have h7 := sa_ρ 𝔇
  have hSA : SA Uℝ fun c => c ∈ Kσ 𝔇 κ σ := by
    simp only [Kσ, Lκ, Set.mem_ofPred_eq]; sadef
  obtain ⟨c1, c2, hc, hsub⟩ := exists_Ioo_subset_of_infinite hSA hinf
  -- the best precision
  let A : ℝ → ℝ → Set ℝ := fun c R => {t | ∃ y, (y ∈ 𝔇.Y ∧ inStrat 𝔇 σ y) ∧ ρ 𝔇 y ≤ R ∧
    max |Lκ κ (MvPolynomial.eval y 𝔇.U) - c| (R * Real.sqrt (NQy 𝔇 y)) = t}
  let e : ℝ → ℝ → ℝ := fun c R => sInf (A c R)
  have he : SA Uℝ fun p : ℝ × ℝ => e p.1 p.2 :=
    sa_sInf (X := ℝ × ℝ) (A := fun p t => ∃ y, (y ∈ 𝔇.Y ∧ inStrat 𝔇 σ y) ∧ ρ 𝔇 y ≤ p.2 ∧
      max |Lκ κ (MvPolynomial.eval y 𝔇.U) - p.1| (p.2 * Real.sqrt (NQy 𝔇 y)) = t)
      (by simp only [Lκ]; sadef)
  have hAbdd : ∀ c R, BddBelow (A c R) := fun c R =>
    ⟨0, by rintro t ⟨y, -, -, rfl⟩; exact (abs_nonneg _).trans (le_max_left _ _)⟩
  have he0 : ∀ c R, 0 ≤ e c R := fun c R => by
    by_cases hne : (A c R).Nonempty
    · exact le_csInf hne (by rintro t ⟨y, -, -, rfl⟩; exact (abs_nonneg _).trans (le_max_left _ _))
    · rw [not_nonempty_iff_eq_empty] at hne
      show 0 ≤ sInf (A c R); rw [hne, Real.sInf_empty]
  -- near-optimal points with controlled face distance
  have hS : SA Uℝ fun p : (ℝ × ℝ) × (Fin 𝔇.N → ℂ) => (p.2 ∈ 𝔇.Y ∧ inStrat 𝔇 σ p.2) ∧
      ρ 𝔇 p.2 ≤ p.1.2 ∧
      |Lκ κ (MvPolynomial.eval p.2 𝔇.U) - p.1.1| ≤ 2 * e p.1.1 p.1.2 + 1 / p.1.2 ∧
      p.1.2 * Real.sqrt (NQy 𝔇 p.2) ≤ 2 * e p.1.1 p.1.2 + 1 / p.1.2 := by
    simp only [Lκ]; sadef
  obtain ⟨k, Z, hZ, hk⟩ := unif_small_witnessC (n := 𝔇.N)
    (S := fun c R y => (y ∈ 𝔇.Y ∧ inStrat 𝔇 σ y) ∧ ρ 𝔇 y ≤ R ∧
      |Lκ κ (MvPolynomial.eval y 𝔇.U) - c| ≤ 2 * e c R + 1 / R ∧
      R * Real.sqrt (NQy 𝔇 y) ≤ 2 * e c R + 1 / R) hS (sa_φσ 𝔇 σ) (φσ_nonneg 𝔇 σ)
  obtain ⟨c1', c2', hc', hsub', havoid⟩ := exists_Ioo_avoid hZ hc
  -- good points exist at all large scales
  have hK : ∀ ε > 0, ∀ c ∈ Ioo c1' c2', ∀ R₀ : ℝ, ∃ R ≥ R₀, ∃ x, Good 𝔇 κ σ k ε R c x := by
    intro ε hε c hcI R₀
    have hcK : c ∈ Kσ 𝔇 κ σ := hsub (hsub' hcI)
    obtain ⟨T1, hT1⟩ : ∃ T, ∀ R ≥ T, e c R < ε / 3 := by
      refine eventually_good (P := fun R => e c R < ε / 3) (by sadef) fun R₀ => ?_
      obtain ⟨R, hR, y, hy, hσy, hρ, hN, hL⟩ := hcK (ε / 3) (by positivity) R₀
      exact ⟨R, hR, (csInf_le (hAbdd c R) ⟨y, ⟨hy, hσy⟩, hρ, rfl⟩).trans_lt (max_lt hL hN)⟩
    obtain ⟨T2, hT2⟩ := hk c (havoid c hcI)
    obtain ⟨R', -, y₀, hy₀, hσ₀, hρ₀, -, -⟩ := hcK 1 one_pos 0
    set R := max (max R₀ (max T1 T2)) (max (3 / ε) (max 1 R'))
    have hRR₀ : R₀ ≤ R := le_trans (le_max_left _ _) (le_max_left _ _)
    have hRT1 : T1 ≤ R := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)
    have hRT2 : T2 ≤ R := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _)
    have hR3 : 3 / ε ≤ R := le_trans (le_max_left _ _) (le_max_right _ _)
    have hR1 : 1 ≤ R := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)
    have hRR' : R' ≤ R := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)
    have hRpos : 0 < R := by linarith
    have hinvR : 1 / R ≤ ε / 3 := by
      rw [div_le_iff₀ hRpos]; rw [div_le_iff₀ hε] at hR3; linarith
    have heR := hT1 R hRT1
    have hne : ∃ y, (y ∈ 𝔇.Y ∧ inStrat 𝔇 σ y) ∧ ρ 𝔇 y ≤ R ∧
        |Lκ κ (MvPolynomial.eval y 𝔇.U) - c| ≤ 2 * e c R + 1 / R ∧
        R * Real.sqrt (NQy 𝔇 y) ≤ 2 * e c R + 1 / R := by
      have hAne : (A c R).Nonempty := ⟨_, y₀, ⟨hy₀, hσ₀⟩, hρ₀.trans hRR', rfl⟩
      obtain ⟨t, ⟨y, hyY, hyρ, rfl⟩, ht⟩ := exists_lt_of_csInf_lt hAne
        (lt_add_of_pos_right (sInf (A c R)) (by positivity : (0 : ℝ) < 1 / R))
      have hle : sInf (A c R) + 1 / R ≤ 2 * e c R + 1 / R := by
        have := he0 c R; simp only [e] at this ⊢; linarith
      exact ⟨y, hyY, hyρ, ((le_max_left _ _).trans ht.le).trans hle,
        ((le_max_right _ _).trans ht.le).trans hle⟩
    obtain ⟨y, ⟨⟨hyY, hyσ⟩, hyρ, hyL, hyN⟩, hyφ⟩ := hT2 R hRT2 hne
    refine ⟨R, hRR₀, enc 𝔇 y, ?_⟩
    have hd := dec_enc 𝔇 y
    refine ⟨by rw [hd]; exact hyY, by rw [hd]; exact hyσ, by rw [hd]; exact hyρ, ?_, ?_,
      by rw [hd]; exact hyφ, by rw [hd]; simp [enc], by rw [hd]; simp [enc], hR1⟩
    · rw [hd]; linarith
    · rw [hd]; linarith
  -- the curve
  obtain ⟨h, hh, hskel⟩ := curve_skeleton (G := Good 𝔇 κ σ k) (sa_Good 𝔇 κ σ k) hc' hK
  set C : ℝ := 11 * Fintype.card (ι 𝔇)
  have hC : 0 ≤ C := by positivity
  set ε := h / (C + 3)
  have hε : 0 < ε := div_pos hh (by linarith)
  obtain ⟨R, hR, u, v, huv, γ, hG, hγd, hγc, hmono⟩ := hskel ε hε (R₁ k)
  have huv' : u ≤ v := by linarith
  have hest := curve_estimate 𝔇 hκ huv' hR hG hγd hγc hmono
  have hfv := (hG v ⟨huv', le_rfl⟩).2.2.2.2.1
  have hfu := (hG u ⟨le_rfl, huv'⟩).2.2.2.2.1
  rw [abs_lt] at hfv hfu
  rw [abs_le] at hest
  have hhε : h = (C + 3) * ε := by simp only [ε]; field_simp
  nlinarith

/-- **The weighted Malgrange condition holds for every cube datum.** -/
theorem wmalgrangeHyp : WMalgrangeHyp 𝔇 :=
  wmalgrange_of_finite 𝔇 (Kbad_finite_of 𝔇 (fun σ => Kσ_finite 𝔇 (by simp) σ)
    (fun σ => Kσ_finite 𝔇 (by simp) σ))

/-- **Controlled lifts exist for every cube datum.** -/
theorem ctrlLiftHyp : CtrlLiftHyp 𝔇 := ctrlLiftHyp_of_wmalgrange (wmalgrangeHyp 𝔇)

/-- **Local triviality of `U` over the complement of a finite set, for every cube datum.** -/
theorem locTrivHyp : LocTrivHyp 𝔇 := locTrivHyp_of_wmalgrange (wmalgrangeHyp 𝔇)

/-- **`∀ n, VarInclusion n`** without the Malgrange hypothesis. -/
theorem varInclusion_all_of (hL : ∀ n, LiftHyp n) (hTube : ∀ 𝔇 : CubeDatum, TubeHypAt 𝔇)
    (hP : ∀ 𝔇 : CubeDatum, 𝔇.q = 1 → RayOne.PlaneRepHyp 𝔇)
    (hRF : ∀ 𝔇 : CubeDatum, 2 ≤ 𝔇.q → RayFibHyp 𝔇) : ∀ n, VarInclusion n :=
  varInclusion_all_wmalgrange hL wmalgrangeHyp hTube hP hRF

end SemialgMoments.ArithVar.VarN.WKOS
