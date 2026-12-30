module

public import SemialgMoments.Families.KOSSkel

/-!
# The Kurdyka–Orro–Simon theorem (real form)

For a semialgebraic `f : ℝⁿ → ℝ` let `Kc f` be the set of **generalised critical values**: levels
`c` approached by points `x` in arbitrarily large boxes `|xᵢ| ≤ R` with `R · Σ |∂ᵢ f(x)| → 0`.
Critical values and asymptotic critical values (`‖x‖ → ∞`, `‖x‖ ‖df(x)‖ → 0`) both lie in `Kc f`.

**`kos_finite : (Kc f).Finite`** (Kurdyka–Orro–Simon 2000), proved by the length argument:
along a curve of good points (`curve_skeleton`) at scale `R` with monotone coordinates, `f` changes
by at most `(ε/R) · 2nR = 2nε` (`length_bound`), while the level changes by `h`, independent of `ε`.
-/

@[expose] public section
noncomputable section

open Set

namespace SemialgMoments.Families.OMin

open OAI.NumberTheory.Transcendence.Geo

local notation "U" => (Set.univ : Set ℝ)

theorem abs_deriv_of_monotoneOn {g : ℝ → ℝ} {u v c : ℝ} (hc : c ∈ Ioo u v)
    (hg : MonotoneOn g (Icc u v)) : 0 ≤ deriv g c := by
  have h1 : 0 ≤ derivWithin g (Ioo u v) c := (hg.mono Ioo_subset_Icc_self).derivWithin_nonneg
  rwa [derivWithin_of_isOpen isOpen_Ioo hc] at h1

/-- **The length bound.** Along a curve with monotone coordinates on which `Σ |∂ᵢ f| ≤ η`,
`f` changes by at most `η Σ |Δγᵢ|`. -/
theorem length_bound {n : ℕ} {f : (Fin n → ℝ) → ℝ} {γ : ℝ → Fin n → ℝ} {u v η : ℝ} (huv : u ≤ v)
    (hd : ∀ c ∈ Icc u v, ∃ l, DForm f (γ c) l ∧ ∑ i, |l i| ≤ η)
    (hγd : ∀ i, ∀ c ∈ Ioo u v, DifferentiableAt ℝ (fun t => γ t i) c)
    (hγc : ∀ i, ContinuousOn (fun t => γ t i) (Icc u v))
    (hmono : ∀ i, MonotoneOn (fun t => γ t i) (Icc u v) ∨ AntitoneOn (fun t => γ t i) (Icc u v)) :
    |f (γ v) - f (γ u)| ≤ η * ∑ i, |γ v i - γ u i| := by
  classical
  set σ : Fin n → ℝ := fun i => if MonotoneOn (fun t => γ t i) (Icc u v) then 1 else -1
  have hσd : ∀ i, ∀ c ∈ Ioo u v, |deriv (fun t => γ t i) c| = σ i * deriv (fun t => γ t i) c :=
    fun i c hc => by
      by_cases hm : MonotoneOn (fun t => γ t i) (Icc u v)
      · simp only [σ, ite_eq_left hm, one_mul]; exact abs_of_nonneg (abs_deriv_of_monotoneOn hc hm)
      · have ha := (hmono i).resolve_left hm
        simp only [σ, ite_eq_right hm]
        have : 0 ≤ deriv (fun t => -γ t i) c := abs_deriv_of_monotoneOn hc ha.neg
        rw [deriv.fun_neg] at this
        rw [abs_of_nonpos (by linarith)]; ring
  have hσv : ∀ i, |γ v i - γ u i| = σ i * (γ v i - γ u i) := fun i => by
    by_cases hm : MonotoneOn (fun t => γ t i) (Icc u v)
    · simp only [σ, ite_eq_left hm, one_mul]
      exact abs_of_nonneg (sub_nonneg.2 (hm ⟨le_rfl, huv⟩ ⟨huv, le_rfl⟩ huv))
    · have ha := (hmono i).resolve_left hm
      simp only [σ, ite_eq_right hm]
      rw [abs_of_nonpos (sub_nonpos.2 (ha ⟨le_rfl, huv⟩ ⟨huv, le_rfl⟩ huv))]; ring
  have hfd : ∀ c ∈ Icc u v, DifferentiableAt ℝ f (γ c) := fun c hc => by
    obtain ⟨l, hl, -⟩ := hd c hc; exact (hasFDerivAt_of_DForm hl).differentiableAt
  have hγ' : ∀ c ∈ Ioo u v, HasDerivAt γ (fun i => deriv (fun t => γ t i) c) c := fun c hc =>
    hasDerivAt_pi.2 fun i => (hγd i c hc).hasDerivAt
  have key := abs_sub_le_of_deriv_le (F := fun t => f (γ t))
    (G := fun t => η * ∑ i, σ i * γ t i)
    (F' := fun c => fderiv ℝ f (γ c) (fun i => deriv (fun t => γ t i) c))
    (G' := fun c => η * ∑ i, σ i * deriv (fun t => γ t i) c) huv
    (fun c hc => (hfd c hc).continuousAt.comp_continuousWithinAt
      (continuousWithinAt_pi.2 fun i => hγc i c hc))
    (continuousOn_const.mul (continuousOn_finsetSum _ fun i _ =>
      continuousOn_const.mul (hγc i)))
    (fun c hc => (hfd c (Ioo_subset_Icc_self hc)).hasFDerivAt.comp_hasDerivAt c (hγ' c hc))
    (fun c hc => by
      refine HasDerivAt.const_mul η ?_
      exact HasDerivAt.fun_sum fun i _ => ((hγd i c hc).hasDerivAt).const_mul (σ i))
    (fun c hc => by
      obtain ⟨l, hl, hle⟩ := hd c (Ioo_subset_Icc_self hc)
      rw [(hasFDerivAt_of_DForm hl).fderiv, Lof_apply]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [abs_mul, ← hσd i c hc]
      have : |l i| ≤ η := (Finset.single_le_sum (f := fun j => |l j|) (fun j _ => abs_nonneg _)
        (Finset.mem_univ i)).trans hle
      exact mul_le_mul_of_nonneg_right this (abs_nonneg _))
  calc |f (γ v) - f (γ u)| ≤ η * ∑ i, σ i * γ v i - η * ∑ i, σ i * γ u i := key
    _ = η * ∑ i, |γ v i - γ u i| := by
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      congr 1; exact Finset.sum_congr rfl fun i _ => by rw [hσv]; ring

/-- The generalised critical values. -/
def Kc {n : ℕ} (f : (Fin n → ℝ) → ℝ) : Set ℝ :=
  {c | ∀ ε > 0, ∀ R₀ : ℝ, ∃ R ≥ R₀, ∃ x : Fin n → ℝ, (∀ i, |x i| ≤ R) ∧
    ∃ l, DForm f x l ∧ |f x - c| < ε ∧ R * ∑ i, |l i| < ε}

/-- **Kurdyka–Orro–Simon**: a semialgebraic function has finitely many generalised critical
values. -/
theorem kos_finite {n : ℕ} {f : (Fin n → ℝ) → ℝ} (hf : SA U f) : (Kc f).Finite := by
  by_contra hinf
  have hSA : SA U fun c => c ∈ Kc f := by simp only [Kc, DForm, Set.mem_ofPred_eq]; sadef
  obtain ⟨c1, c2, hc, hsub⟩ := exists_Ioo_subset_of_infinite hSA hinf
  obtain ⟨h, hh, hskel⟩ := curve_skeleton
    (G := fun ε R c x => (∀ i, |x i| ≤ R) ∧ ∃ l, DForm f x l ∧ |f x - c| < ε ∧ R * ∑ i, |l i| < ε)
    (by simp only [DForm]; sadef) hc (fun ε hε c hc' R₀ => hsub hc' ε hε R₀)
  have hn : (0 : ℝ) < 2 * n + 3 := by positivity
  set ε := h / (2 * n + 3)
  have hε : 0 < ε := div_pos hh hn
  obtain ⟨R, hR1, u, v, huv, γ, hG, hγd, hγc, hmono⟩ := hskel ε hε 1
  have hR : 0 < R := by linarith
  have huv' : u ≤ v := by linarith
  have hb := length_bound (f := f) (η := ε / R) huv' (fun c hc => by
      obtain ⟨-, l, hl, -, hlR⟩ := hG c hc
      exact ⟨l, hl, by rw [le_div_iff₀ hR, mul_comm]; exact hlR.le⟩) hγd hγc hmono
  have hsum : ∑ i, |γ v i - γ u i| ≤ n * (2 * R) := by
    calc ∑ i, |γ v i - γ u i| ≤ ∑ _i : Fin n, 2 * R := Finset.sum_le_sum fun i _ => by
          have h1 := (hG v ⟨huv', le_rfl⟩).1 i
          have h2 := (hG u ⟨le_rfl, huv'⟩).1 i
          rw [abs_le] at h1 h2 ⊢; constructor <;> linarith
      _ = n * (2 * R) := by simp
  have hfv := (hG v ⟨huv', le_rfl⟩).2.choose_spec.2.1
  have hfu := (hG u ⟨le_rfl, huv'⟩).2.choose_spec.2.1
  rw [abs_lt] at hfv hfu
  have h3 : |f (γ v) - f (γ u)| ≤ 2 * n * ε := by
    calc _ ≤ ε / R * ∑ i, |γ v i - γ u i| := hb
      _ ≤ ε / R * (n * (2 * R)) := mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = 2 * n * ε := by field_simp
  rw [abs_le] at h3
  have h4 : h = (2 * n + 3) * ε := by simp only [ε]; field_simp
  nlinarith

end SemialgMoments.Families.OMin
