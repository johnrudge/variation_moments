module

public import SemialgMoments.New.ArithVarNTrivHyp
public import SemialgMoments.New.ArithVarNLineLocSys
public import SemialgMoments.New.ArithVarNLerayGuard

/-!
# `LocTrivHyp`: non-vacuity, a guard, and the main theorem

* `locTrivHyp_line : LocTrivHyp lineDatum` (`Y = ℂ`, `U = z`, `D = {0, 1}`, `E = {0, 1}`), by the
  explicit isotopy `φ_a(y) = y + (a - s₀) ρ(y)` with a bump `ρ` around `s₀`.
* `planeDatum` (`p = 2`, `Y = ℂ²`, `U = z₁ + z₂`, `b = 1`, `σ = id` on `[0,1]²`, fibres are lines)
  and `locTrivHyp_plane : LocTrivHyp planeDatum` (`E = {0, 1, 2}`), by
  `φ_a(y) = y + (a - s₀) ρ(U y) (α(y₁), 1 - α(y₁))`, where `α` vanishes at `y₁ ∈ {0, 1}` and is `1`
  away from them: near `F_{s₀}`, the motion is along the face `{y₁ ∈ {0,1}}` resp.
  `{y₂ ∈ {0,1}}` (these cannot meet near `F_{s₀}` as `s₀ ∉ {0,1,2}`).
* Consequences: `locSysHyp_line'` (independent re-derivation of `LocSysHyp lineDatum`) and the new
  `locSysHyp_plane : LocSysHyp planeDatum`.
* Guard: `not_locTrivHypNoExc_line`: without the finite exceptional set the hypothesis is false
  (at `s₀ = 0` the point `0 ∈ D ∩ F_0` would have to move to `a ∉ D`).
* `varInclusion_all_of_locTriv`: the main theorem with `LocTrivHyp` in place of `LocSysHyp`.
-/

@[expose] public section
noncomputable section

open Filter Topology Metric Set Problem26

namespace SemialgMoments.ArithVar.VarN

open CubeDatum TrivChains TrivHyp

namespace TrivEx

/-! ## The fibre condition for a bump translation -/

/-- `w ↦ w + (a - s₀) ρ(w)` is the translation by `a - s₀` over `B(s₀, r)`, and maps the outside
of `B(s₀, 3r)` outside `B(s₀, 2r)`, when `ρ = 1` on `B(s₀, 3r)`, `0 ≤ ρ ≤ 1`, `|a - s₀| < r`. -/
theorem bump_fib {ρ : ℂ → ℝ} {s₀ : ℂ} {r : ℝ} (h1 : ∀ w ∈ ball s₀ (3 * r), ρ w = 1)
    (h0 : ∀ w, 0 ≤ ρ w) (hle : ∀ w, ρ w ≤ 1) {a : ℂ} (ha : a ∈ ball s₀ r) {u : ℂ}
    (hu : u ∈ ball s₀ r) (w : ℂ) :
    w + (a - s₀) * (ρ w : ℂ) = u + (a - s₀) ↔ w = u := by
  have hr : 0 < r := pos_of_mem_ball ha
  constructor
  · intro h
    by_cases hw : w ∈ ball s₀ (3 * r)
    · rw [h1 w hw, Complex.ofReal_one, mul_one] at h
      exact add_right_cancel h
    · exfalso
      rw [mem_ball, not_lt, dist_eq_norm] at hw
      have ha' : ‖a - s₀‖ < r := by rw [← dist_eq_norm]; exact ha
      have hu' : ‖u - s₀‖ < r := by rw [← dist_eq_norm]; exact hu
      have hρ : ‖(a - s₀) * (ρ w : ℂ)‖ ≤ ‖a - s₀‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (h0 w)]
        exact mul_le_of_le_one_right (norm_nonneg _) (hle w)
      have e1 : w - s₀ = (u - s₀) + (a - s₀) - (a - s₀) * (ρ w : ℂ) := by
        linear_combination h
      have : ‖w - s₀‖ ≤ ‖u - s₀‖ + ‖a - s₀‖ + ‖(a - s₀) * (ρ w : ℂ)‖ := by
        rw [e1]
        linarith [norm_sub_le ((u - s₀) + (a - s₀)) ((a - s₀) * (ρ w : ℂ)),
          norm_add_le (u - s₀) (a - s₀)]
      linarith
  · rintro rfl
    have : w ∈ ball s₀ (3 * r) := by
      rw [mem_ball] at hu ⊢; linarith
    rw [h1 w this, Complex.ofReal_one, mul_one]

/-- The bump around `s₀`: `1` on `B̄(s₀, 3r)`, `0` outside `B(s₀, 4r)`. -/
def bump (s₀ : ℂ) {r : ℝ} (hr : 0 < r) : ContDiffBump s₀ :=
  ⟨3 * r, 4 * r, by positivity, by linarith⟩

theorem bump_one {s₀ : ℂ} {r : ℝ} (hr : 0 < r) : ∀ w ∈ ball s₀ (3 * r), bump s₀ hr w = 1 :=
  fun _ hw => (bump s₀ hr).one_of_mem_closedBall (ball_subset_closedBall hw)

theorem bump_zero {s₀ : ℂ} {r : ℝ} (hr : 0 < r) {w : ℂ} (hw : 4 * r ≤ dist w s₀) :
    bump s₀ hr w = 0 :=
  (bump s₀ hr).zero_of_le_dist hw

theorem bump_ne_zero {s₀ : ℂ} {r : ℝ} (hr : 0 < r) {w : ℂ} (hw : bump s₀ hr w ≠ 0) :
    dist w s₀ < 4 * r := by
  by_contra h
  exact hw (bump_zero hr (not_lt.1 h))

/-! ## The line datum -/

theorem lineφ_smooth {s₀ : ℂ} {r : ℝ} (hr : 0 < r) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : ℂ × (Fin 1 → ℂ) =>
      fun i => p.2 i + (p.1 - s₀) * ((bump s₀ hr (p.2 0) : ℝ) : ℂ)) := by
  refine contDiff_pi.2 fun i => ?_
  have hb : ContDiff ℝ (⊤ : ℕ∞) fun p : ℂ × (Fin 1 → ℂ) => ((bump s₀ hr (p.2 0) : ℝ) : ℂ) :=
    Complex.ofRealCLM.contDiff.comp ((bump s₀ hr).contDiff.comp
      ((contDiff_apply ℝ ℂ (0 : Fin 1)).comp contDiff_snd))
  exact ((contDiff_apply ℝ ℂ i).comp contDiff_snd).add
    ((contDiff_fst.sub contDiff_const).mul hb)

/-- **Non-vacuity on the line.** -/
theorem locTrivHyp_line : LocTrivHyp lineDatum := by
  refine ⟨{0, 1}, (finite_singleton 1).insert 0, fun s₀ hs₀ => ?_⟩
  have h0 : s₀ ≠ 0 := fun h => hs₀ (Or.inl h)
  have h1 : s₀ ≠ 1 := fun h => hs₀ (Or.inr h)
  set r := min ‖s₀‖ ‖s₀ - 1‖ / 4 with hrdef
  have hr : 0 < r := by
    have : 0 < min ‖s₀‖ ‖s₀ - 1‖ := lt_min (norm_pos_iff.2 h0) (norm_pos_iff.2 (sub_ne_zero.2 h1))
    positivity
  refine ⟨r, hr, fun K _ _ => ?_⟩
  set φ : ℂ → (Fin 1 → ℂ) → (Fin 1 → ℂ) :=
    fun a y i => y i + (a - s₀) * ((bump s₀ hr (y 0) : ℝ) : ℂ) with hφ
  have hfar : ∀ w : ℂ, w = 0 ∨ w = 1 → bump s₀ hr w = 0 := by
    rintro w (rfl | rfl)
    · refine bump_zero hr ?_
      rw [dist_comm, dist_zero_right, hrdef]
      linarith [min_le_left ‖s₀‖ ‖s₀ - 1‖, norm_nonneg s₀]
    · refine bump_zero hr ?_
      rw [dist_comm, dist_eq_norm, hrdef]
      linarith [min_le_right ‖s₀‖ ‖s₀ - 1‖, norm_nonneg (s₀ - 1)]
  refine ⟨φ, lineφ_smooth hr, ?_, fun a ha (y : Fin 1 → ℂ) _ =>
    ⟨LineLS.mem_Y _, fun hD => ?_, fun u hu => ?_⟩⟩
  · funext (y : Fin 1 → ℂ) i
    show y i + (s₀ - s₀) * _ = y i
    simp
  · have hz : bump s₀ hr (y 0) = 0 := hfar _ ((LineLS.mem_D_iff y).1 hD)
    have : φ a y = y := by
      funext i
      show y i + (a - s₀) * ((bump s₀ hr (y 0) : ℝ) : ℂ) = y i
      rw [hz]; simp
    rw [this]; exact hD
  · erw [LineLS.evalU, LineLS.evalU]
    exact bump_fib (bump_one hr) (fun w => (bump s₀ hr).nonneg) (fun w => (bump s₀ hr).le_one)
      ha hu (y 0)

/-- `LocSysHyp lineDatum`, re-derived from local triviality. -/
theorem locSysHyp_line' : LocSysHyp lineDatum := locSysHyp_of_locTriv locTrivHyp_line

/-! ## Guard: the exceptional set is needed -/

/-- `LocTrivHyp` with an empty exceptional set. -/
def LocTrivHypNoExc (𝔇 : CubeDatum) : Prop :=
  ∀ s₀ : ℂ, ∃ r > 0, ∀ K : Set (Fin 𝔇.N → ℂ), IsCompact K → K ⊆ 𝔇.Y →
    ∃ φ : ℂ → (Fin 𝔇.N → ℂ) → (Fin 𝔇.N → ℂ),
      ContDiff ℝ (⊤ : ℕ∞) (fun p : ℂ × (Fin 𝔇.N → ℂ) => φ p.1 p.2) ∧ φ s₀ = id ∧
      ∀ a ∈ ball s₀ r, ∀ y ∈ K, φ a y ∈ 𝔇.Y ∧ (y ∈ 𝔇.D → φ a y ∈ 𝔇.D) ∧
        ∀ u ∈ ball s₀ r,
          (MvPolynomial.eval (φ a y) 𝔇.U = u + (a - s₀) ↔ MvPolynomial.eval y 𝔇.U = u)

/-- **Guard**: on the line, local triviality fails at `s₀ = 0` (a face point in the fibre). -/
theorem not_locTrivHypNoExc_line : ¬ LocTrivHypNoExc lineDatum := by
  intro h
  obtain ⟨r, hr, hK⟩ := h 0
  obtain ⟨φ, -, -, hprop⟩ := hK {0} isCompact_singleton (fun y _ => LineLS.mem_Y y)
  set t : ℝ := min (r / 2) (1 / 2) with ht
  have ht0 : 0 < t := lt_min (half_pos hr) (by norm_num)
  have ha : (t : ℂ) ∈ ball (0 : ℂ) r := by
    rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0]
    linarith [min_le_left (r / 2) (1 / 2)]
  obtain ⟨-, hD, hfib⟩ := hprop (t : ℂ) ha 0 rfl
  have hU : MvPolynomial.eval (φ (t : ℂ) 0) lineDatum.U = 0 + ((t : ℂ) - 0) :=
    (hfib 0 (mem_ball_self hr)).2 (by erw [LineLS.evalU]; rfl)
  erw [LineLS.evalU] at hU
  rw [zero_add, sub_zero] at hU
  have h0D : (0 : Fin 1 → ℂ) ∈ lineDatum.D := (LineLS.mem_D_iff _).2 (Or.inl rfl)
  rcases (LineLS.mem_D_iff _).1 (hD h0D) with h | h
  · rw [hU] at h
    exact ht0.ne' (Complex.ofReal_eq_zero.1 h)
  · rw [hU] at h
    have : t = 1 := by exact_mod_cast h
    linarith [min_le_right (r / 2) (1 / 2)]

/-! ## The plane datum: positive-dimensional fibres -/

theorem qbar_coeff_one2 (d : Fin 2 →₀ ℕ) : (1 : MvPolynomial (Fin 2) ℂ).coeff d ∈ KZ.Qbar := by
  classical
  by_cases h : d = 0
  · subst h; simp
  · simp [MvPolynomial.coeff_one, Ne.symm h]

theorem qbar_coeff_X2 (i : Fin 2) (d : Fin 2 →₀ ℕ) :
    (MvPolynomial.X i : MvPolynomial (Fin 2) ℂ).coeff d ∈ KZ.Qbar := by
  classical
  by_cases h : Finsupp.single i 1 = d
  · simp [MvPolynomial.coeff_X, h]
  · simp [MvPolynomial.coeff_X, h]

/-- The plane datum: `Y = ℂ²`, `U = z₁ + z₂`, `b = 1`, `σ = id` on `[0,1]²`. -/
def planeDatum : CubeDatum where
  q := 1
  k := 0
  eqs := Fin.elim0
  h := (1 : MvPolynomial (Fin 2) ℂ)
  U := MvPolynomial.X 0 + MvPolynomial.X 1
  b := (1 : MvPolynomial (Fin 2) ℂ)
  etale := fun y _ _ => by simp
  σ := fun x j => (x j : ℂ)
  σ_smooth := by
    refine contDiff_pi.2 fun j => ?_
    exact Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ ℝ j)
  σ_mem := fun _ _ => ⟨fun i => Fin.elim0 i, by
    change MvPolynomial.eval _ (1 : MvPolynomial (Fin 2) ℂ) ≠ 0
    simp⟩
  σ_z := fun x _ i => rfl

theorem planeDatum_alg : CubeDatum.Alg (planeDatum) where
  qbar_eqs := fun i => Fin.elim0 i
  qbar_h := qbar_coeff_one2
  qbar_U := fun d => by
    have := add_mem (qbar_coeff_X2 0 d) (qbar_coeff_X2 1 d)
    convert this using 1
    exact MvPolynomial.coeff_add d _ _
  qbar_b := qbar_coeff_one2


theorem plane_mem_Y (y : Fin 2 → ℂ) : y ∈ planeDatum.Y :=
  ⟨fun i => Fin.elim0 i, by
    change MvPolynomial.eval y (1 : MvPolynomial (Fin 2) ℂ) ≠ 0
    simp⟩

theorem plane_mem_D_iff (y : Fin 2 → ℂ) :
    y ∈ planeDatum.D ↔ ∃ i : Fin 2, y i = 0 ∨ y i = 1 := by
  constructor
  · rintro ⟨-, i, hi⟩; exact ⟨i, hi⟩
  · rintro ⟨i, hi⟩; exact ⟨plane_mem_Y y, i, hi⟩

theorem plane_evalU (y : Fin 2 → ℂ) : MvPolynomial.eval y planeDatum.U = y 0 + y 1 := by
  change MvPolynomial.eval y (MvPolynomial.X 0 + MvPolynomial.X 1 : MvPolynomial (Fin 2) ℂ) = _
  simp

/-- The bumps at `0` and `1` of radius `r`. -/
def bump0 {r : ℝ} (hr : 0 < r) : ContDiffBump (0 : ℂ) := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
def bump1 {r : ℝ} (hr : 0 < r) : ContDiffBump (1 : ℂ) := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩

/-- `α = 1 - β₀ - β₁`: `0` at `0` and `1` (for `r ≤ 1`), `1` at distance `≥ r` from both. -/
def alpha {r : ℝ} (hr : 0 < r) (w : ℂ) : ℝ := 1 - bump0 hr w - bump1 hr w

theorem contDiff_alpha {r : ℝ} (hr : 0 < r) : ContDiff ℝ (⊤ : ℕ∞) (alpha hr) :=
  (contDiff_const.sub (bump0 hr).contDiff).sub (bump1 hr).contDiff

theorem alpha_zero_of {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) {w : ℂ} (hw : w = 0 ∨ w = 1) :
    alpha hr w = 0 := by
  rcases hw with rfl | rfl
  · have h0 : bump0 hr 0 = 1 := (bump0 hr).one_of_mem_closedBall (mem_closedBall_self (ContDiffBump.rIn_pos _).le)
    have h1 : bump1 hr 0 = 0 := (bump1 hr).zero_of_le_dist (by simpa [bump1] using hr1)
    simp [alpha, h0, h1]
  · have h0 : bump0 hr 1 = 0 := (bump0 hr).zero_of_le_dist (by simpa [bump0] using hr1)
    have h1 : bump1 hr 1 = 1 := (bump1 hr).one_of_mem_closedBall (mem_closedBall_self (ContDiffBump.rIn_pos _).le)
    simp [alpha, h0, h1]

theorem alpha_one_of {r : ℝ} (hr : 0 < r) {w : ℂ} (h0 : r ≤ dist w 0) (h1 : r ≤ dist w 1) :
    alpha hr w = 1 := by
  have e0 : bump0 hr w = 0 := (bump0 hr).zero_of_le_dist h0
  have e1 : bump1 hr w = 0 := (bump1 hr).zero_of_le_dist h1
  simp [alpha, e0, e1]

/-- The plane isotopy. -/
def planeφ (s₀ : ℂ) {r : ℝ} (hr : 0 < r) (a : ℂ) (y : Fin 2 → ℂ) : Fin 2 → ℂ :=
  fun i => y i + (a - s₀) * ((bump s₀ hr (y 0 + y 1) : ℝ) : ℂ) *
    (if i = 0 then ((alpha hr (y 0) : ℝ) : ℂ) else 1 - ((alpha hr (y 0) : ℝ) : ℂ))

theorem planeφ_smooth (s₀ : ℂ) {r : ℝ} (hr : 0 < r) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : ℂ × (Fin 2 → ℂ) => planeφ s₀ hr p.1 p.2) := by
  refine contDiff_pi.2 fun i => ?_
  have hy : ∀ j : Fin 2, ContDiff ℝ (⊤ : ℕ∞) fun p : ℂ × (Fin 2 → ℂ) => p.2 j := fun j =>
    (contDiff_apply ℝ ℂ j).comp contDiff_snd
  have hb : ContDiff ℝ (⊤ : ℕ∞) fun p : ℂ × (Fin 2 → ℂ) =>
      ((bump s₀ hr (p.2 0 + p.2 1) : ℝ) : ℂ) :=
    Complex.ofRealCLM.contDiff.comp ((bump s₀ hr).contDiff.comp ((hy 0).add (hy 1)))
  have hα : ContDiff ℝ (⊤ : ℕ∞) fun p : ℂ × (Fin 2 → ℂ) => ((alpha hr (p.2 0) : ℝ) : ℂ) :=
    Complex.ofRealCLM.contDiff.comp ((contDiff_alpha hr).comp (hy 0))
  simp only [planeφ]
  refine (hy i).add (((contDiff_fst.sub contDiff_const).mul hb).mul ?_)
  split_ifs
  · exact hα
  · exact contDiff_const.sub hα

theorem planeφ_U (s₀ : ℂ) {r : ℝ} (hr : 0 < r) (a : ℂ) (y : Fin 2 → ℂ) :
    planeφ s₀ hr a y 0 + planeφ s₀ hr a y 1 =
      (y 0 + y 1) + (a - s₀) * ((bump s₀ hr (y 0 + y 1) : ℝ) : ℂ) := by
  simp [planeφ] <;> ring

/-- **Non-vacuity in dimension 2** (fibres are lines). -/
theorem locTrivHyp_plane : LocTrivHyp planeDatum := by
  refine ⟨{0, 1, 2}, ((finite_singleton 2).insert 1).insert 0, fun s₀ hs₀ => ?_⟩
  have h0 : s₀ ≠ 0 := fun h => hs₀ (Or.inl h)
  have h1 : s₀ ≠ 1 := fun h => hs₀ (Or.inr (Or.inl h))
  have h2 : s₀ ≠ 2 := fun h => hs₀ (Or.inr (Or.inr h))
  set m := min (min ‖s₀‖ ‖s₀ - 1‖) (min ‖s₀ - 2‖ 1) with hm
  have hm0 : 0 < m := lt_min (lt_min (norm_pos_iff.2 h0) (norm_pos_iff.2 (sub_ne_zero.2 h1)))
    (lt_min (norm_pos_iff.2 (sub_ne_zero.2 h2)) one_pos)
  set r := m / 5 with hrdef
  have hr : 0 < r := by positivity
  have hm1 : m ≤ ‖s₀‖ := (min_le_left _ _).trans (min_le_left _ _)
  have hm2 : m ≤ ‖s₀ - 1‖ := (min_le_left _ _).trans (min_le_right _ _)
  have hm3 : m ≤ ‖s₀ - 2‖ := (min_le_right _ _).trans (min_le_left _ _)
  have hm4 : m ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  have hr1 : r ≤ 1 := by rw [hrdef]; linarith
  refine ⟨r, hr, fun K _ _ => ⟨planeφ s₀ hr, planeφ_smooth s₀ hr, ?_,
    fun a ha (y : Fin 2 → ℂ) _ => ⟨plane_mem_Y _, fun hD => ?_, fun u hu => ?_⟩⟩⟩
  · funext (y : Fin 2 → ℂ) i
    show y i + (s₀ - s₀) * _ * _ = y i
    simp
  · obtain ⟨i, hi⟩ := (plane_mem_D_iff y).1 hD
    have hcases : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
    rcases hcases i with rfl | rfl
    · -- `y₁ ∈ {0,1}`: the first coordinate does not move
      have hα := alpha_zero_of hr hr1 hi
      refine (plane_mem_D_iff _).2 ⟨0, ?_⟩
      have : planeφ s₀ hr a y 0 = y 0 := by simp [planeφ, hα]
      rw [this]; exact hi
    · -- `y₂ ∈ {0,1}`: either nothing moves, or the second coordinate does not move
      refine (plane_mem_D_iff _).2 ⟨1, ?_⟩
      by_cases hb : bump s₀ hr (y 0 + y 1) = 0
      · have : planeφ s₀ hr a y 1 = y 1 := by simp [planeφ, hb]
        rw [this]; exact hi
      · have hd := bump_ne_zero hr hb
        have hfar : ∀ c : ℂ, c = 0 ∨ c = 1 ∨ c = 2 → m ≤ ‖s₀ - c‖ := by
          rintro c (rfl | rfl | rfl)
          · simpa using hm1
          · exact hm2
          · exact hm3
        have hdist : ∀ c : ℂ, c = 0 ∨ c = 1 → r ≤ dist (y 0) c := by
          intro c hc
          have hyc : y 1 + c = 0 ∨ y 1 + c = 1 ∨ y 1 + c = 2 := by
            rcases hi with h | h <;> rcases hc with rfl | rfl <;> rw [h] <;> norm_num
          have hf := hfar _ hyc
          rw [dist_eq_norm]
          have e : s₀ - (y 1 + c) = (s₀ - (y 0 + y 1)) + (y 0 - c) := by ring
          rw [e] at hf
          have h3 := norm_add_le (s₀ - (y 0 + y 1)) (y 0 - c)
          rw [dist_eq_norm, ← norm_neg] at hd
          have : -(y 0 + y 1 - s₀) = s₀ - (y 0 + y 1) := by ring
          rw [this] at hd
          rw [hrdef] at hd ⊢
          linarith
        have hα := alpha_one_of hr (hdist 0 (Or.inl rfl)) (hdist 1 (Or.inr rfl))
        have : planeφ s₀ hr a y 1 = y 1 := by simp [planeφ, hα]
        rw [this]; simpa using hi
  · erw [plane_evalU, plane_evalU, planeφ_U]
    exact bump_fib (bump_one hr) (fun w => (bump s₀ hr).nonneg) (fun w => (bump s₀ hr).le_one)
      ha hu _

/-- **`LocSysHyp` for the plane datum** (a new instance with positive-dimensional fibres). -/
theorem locSysHyp_plane : LocSysHyp planeDatum := locSysHyp_of_locTriv locTrivHyp_plane

end TrivEx

/-! ## The main theorem -/

/-- **The main theorem with `LocTrivHyp` in place of `LocSysHyp`.** -/
theorem varInclusion_all_of_locTriv (hL : ∀ n, LiftHyp n)
    (hLoc : ∀ 𝔇 : CubeDatum, LocTrivHyp 𝔇) (hTube : ∀ 𝔇 : CubeDatum, TubeHyp 𝔇)
    (hT : ∀ n, TransportHyp n) : ∀ n, VarInclusion n :=
  varInclusion_all_of_tubeHyp hL (fun 𝔇 => TrivHyp.locSysHyp_of_locTriv (hLoc 𝔇)) hTube hT

end SemialgMoments.ArithVar.VarN
