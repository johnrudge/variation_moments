module

public import SemialgMoments.ThmE.Furst.FurstAux
public import SemialgMoments.ThmE.Furst.Contour
public import SemialgMoments.ThmE.Furst.AlgGerm
public import SemialgMoments.ThmE.Furst.SqFree

/-!
# Furstenberg's theorem: diagonals of rational functions in two variables are algebraic

`furstenberg`: for `P, Q ∈ ℂ[x, y]` with `Q(0, 0) = 1`, the diagonal of `P/Q` is algebraic over
`ℂ[t]`. This proves `FurstenbergHyp`.

Proof. For small `t`, `2πi D(t) = ∮_{|x|=r} A_t(x)/C_t(x) dx` with `A = x^d P(x, t/x)` and
`C = x^{d+1} Q(x, t/x)` in `ℂ[t][x]`. With the squarefree part `S` of `C` over `ℂ(t)`,
`e A/C = A W / S^M`; Hermite reduction (a Bézout relation for `S, S'`) lowers `S^M` to `S`; at
a regular point `t₁` the simple-pole residue formula expresses `D` near `t₁` through the root
germs of `S`. All terms are algebraic germs, and the identity theorem transfers algebraicity back
to the power series.
-/

@[expose] public section
noncomputable section

open Filter Topology Complex Real Metric Set Polynomial
open scoped Classical

namespace SemialgMoments.ThmE.Furst

open SemialgMoments.Monodromy SemialgMoments.ThmE.Analytic SemialgMoments.ThmE.Concrete

theorem exists_good_point {B : Set ℂ} (hB : B.Finite) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ t₁ : ℂ, ‖t₁‖ < ρ ∧ t₁ ∉ B := by
  have hinf : (((↑) : ℝ → ℂ) '' Ioo 0 ρ).Infinite :=
    Set.Infinite.image (Complex.ofReal_injective.injOn) (Set.Ioo_infinite hρ)
  obtain ⟨t, ⟨s, hs, rfl⟩, htB⟩ := (hinf.sdiff hB).nonempty
  refine ⟨s, ?_, htB⟩
  rw [Complex.norm_real, Real.norm_of_nonneg hs.1.le]; exact hs.2

theorem spec_pow' (p : ℂ[X][X]) (n : ℕ) (t : ℂ) : spec (p ^ n) t = spec p t ^ n :=
  Polynomial.map_pow _ _

theorem integrand_eq (P Q : MvPolynomial (Fin 2) ℂ) (hQ : MvPolynomial.constantCoeff Q = 1)
    {r : ℝ} (hr : 0 < r) (hrK : r * max 1 (l1 (1 - Q)) < 1) {d : ℕ}
    (hdP : ∀ α ∈ P.support, α 1 ≤ d) (hdQ : ∀ α ∈ Q.support, α 1 ≤ d) {t : ℂ} (ht : ‖t‖ ≤ r ^ 2)
    {x : ℂ} (hx : x ∈ sphere (0 : ℂ) r) :
    (spec (X * liftP d Q) t).eval x ≠ 0 ∧
      E2 ((P : MvPowerSeries (Fin 2) ℂ) * (Q : MvPowerSeries (Fin 2) ℂ)⁻¹) x (t / x) / x =
        (spec (liftP d P) t).eval x / (spec (X * liftP d Q) t).eval x := by
  have hxn : ‖x‖ = r := by simpa using hx
  have hx0 : x ≠ 0 := by rintro rfl; simp at hxn; linarith
  have htx : ‖t / x‖ ≤ r := by rw [norm_div, hxn, div_le_iff₀ hr]; nlinarith
  obtain ⟨hQ0, hE⟩ := E2_div P Q hQ hxn.le htx hrK
  have hC : (spec (X * liftP d Q) t).eval x = x * (x ^ d * MvPolynomial.eval ![x, t / x] Q) := by
    rw [spec_mul', eval_mul, eval_liftP hdQ t hx0]; simp [spec]
  refine ⟨by rw [hC]; exact mul_ne_zero hx0 (mul_ne_zero (pow_ne_zero _ hx0) hQ0), ?_⟩
  rw [hE, hC, eval_liftP hdP t hx0]
  field_simp

/-- **Furstenberg's theorem** for two variables. -/
theorem furstenberg (P Q : MvPolynomial (Fin 2) ℂ) (hQ : MvPolynomial.constantCoeff Q = 1) :
    IsAlgebraic ℂ[X] (diagSeries 2 P Q) := by
  set K := max 1 (l1 (1 - Q)) with hK
  have hK1 : 1 ≤ K := le_max_left _ _
  have hK0 : 0 < K := lt_of_lt_of_le one_pos hK1
  set r : ℝ := 1 / (2 * K) with hrdef
  have hr : 0 < r := by positivity
  have hrK : r * K < 1 := by
    rw [hrdef, div_mul_eq_mul_div, one_mul, div_lt_one (by positivity)]; linarith
  have hr2 : 0 < r ^ 2 := by positivity
  set d := P.totalDegree + Q.totalDegree
  have hdP : ∀ α ∈ P.support, α 1 ≤ d := fun α hα =>
    (le_of_mem_support hα).trans (Nat.le_add_right _ _)
  have hdQ : ∀ α ∈ Q.support, α 1 ≤ d := fun α hα =>
    (le_of_mem_support hα).trans (Nat.le_add_left _ _)
  set Ap := liftP d P
  set Cp : ℂ[X][X] := X * liftP d Q
  have hint : ∀ {t : ℂ}, ‖t‖ ≤ r ^ 2 → ∀ {x : ℂ}, x ∈ sphere (0 : ℂ) r →
      (spec Cp t).eval x ≠ 0 ∧
      E2 ((P : MvPowerSeries (Fin 2) ℂ) * (Q : MvPowerSeries (Fin 2) ℂ)⁻¹) x (t / x) / x =
        (spec Ap t).eval x / (spec Cp t).eval x :=
    fun ht _ hx => integrand_eq P Q hQ hr hrK hdP hdQ ht hx
  have hCne : Cp ≠ 0 := by
    intro h
    have := (hint (t := 0) (by simp; positivity) (x := r) (by simp [abs_of_pos hr])).1
    rw [h] at this; simp [spec] at this
  obtain ⟨S, V, W, e, e', M, hM, he, he', hsep, hSV, hSW⟩ := exists_sqfree hCne
  obtain ⟨k, rfl⟩ : ∃ k, M = k + 1 := ⟨M - 1, by omega⟩
  obtain ⟨U₀, V₀, Dd, hDd, hUV⟩ := exists_bezout hsep
  have hSne : S ≠ 0 := by
    rintro rfl; rw [Polynomial.map_zero] at hsep; exact not_separable_zero hsep
  have hfin := finite_compl_regular hsep
  set B : Set ℂ := (Regular S)ᶜ ∪ {z | IsRoot e z} ∪ {z | IsRoot e' z} ∪ {z | IsRoot Dd z}
  have hB : B.Finite := ((hfin.union (Polynomial.finite_setOfPred_isRoot he)).union
    (Polynomial.finite_setOfPred_isRoot he')).union (Polynomial.finite_setOfPred_isRoot hDd)
  obtain ⟨t₁, ht₁, ht₁B⟩ := exists_good_point hB hr2
  simp only [B, Set.mem_union, Set.mem_compl_iff, Set.mem_ofPred_eq, not_or, not_not,
    IsRoot.def] at ht₁B
  obtain ⟨⟨⟨hreg, he₁⟩, he'₁⟩, hD₁⟩ := ht₁B
  obtain ⟨ε, φ, hε, hφan, hlead, hφroot, hφinj⟩ := exists_local_branches hreg
  have hlead₁ : S.leadingCoeff.eval t₁ ≠ 0 := hlead t₁ (mem_ball_self hε)
  -- `S` has no zero on the circle
  have hSnz : ∀ t : ℂ, ‖t‖ ≤ r ^ 2 → e'.eval t ≠ 0 → ∀ x ∈ sphere (0 : ℂ) r,
      (spec S t).eval x ≠ 0 := by
    intro t ht ht' x hx h0
    have := congrArg (fun p => (spec p t).eval x) hSV
    simp only [spec_mul', eval_mul, spec_C', eval_C, h0, zero_mul] at this
    exact mul_ne_zero ht' (hint ht hx).1 this.symm
  have hφcont : ∀ j, ContinuousAt (φ j) t₁ := fun j => (hφan j t₁ (mem_ball_self hε)).continuousAt
  have hne_r : ∀ j, ‖φ j t₁‖ ≠ r := by
    intro j h
    exact hSnz t₁ ht₁.le he'₁ (φ j t₁) (by simpa using h) (hφroot t₁ (mem_ball_self hε) j)
  have hind : ∀ᶠ z in 𝓝 t₁, ∀ j, (‖φ j z‖ < r ↔ ‖φ j t₁‖ < r) := by
    refine eventually_all.2 fun j => ?_
    rcases lt_or_gt_of_ne (hne_r j) with h | h
    · filter_upwards [(hφcont j).norm.eventually (gt_mem_nhds h)] with z hz
      exact ⟨fun _ => h, fun _ => hz⟩
    · filter_upwards [(hφcont j).norm.eventually (lt_mem_nhds h)] with z hz
      exact ⟨fun h' => absurd h' (not_lt.2 hz.le), fun h' => absurd h' (not_lt.2 h.le)⟩
  -- the explicit formula
  set J := Finset.univ.filter fun j => ‖φ j t₁‖ < r
  set Astar := redF U₀ V₀ k (Ap * W)
  set F : ℂ → ℂ := fun z => (e.eval z)⁻¹ * ((Dd.eval z)⁻¹ ^ k * ((S.leadingCoeff.eval z)⁻¹ *
    ∑ j ∈ J, (spec Astar z).eval (φ j z) * ∏ i ∈ Finset.univ.erase j, (φ j z - φ i z)⁻¹))
  have h2pi : (2 * π * I : ℂ) ≠ 0 := by simp [pi_ne_zero, I_ne_zero]
  have hmain : ∀ z, z ∈ ball t₁ ε → ‖z‖ < r ^ 2 → e.eval z ≠ 0 → e'.eval z ≠ 0 →
      Dd.eval z ≠ 0 → (∀ j, (‖φ j z‖ < r ↔ ‖φ j t₁‖ < r)) →
      PSEval.eval (diagSeries 2 P Q) z = F z := by
    intro z hzb hzr hez he'z hDz hindz
    have hSz := hSnz z hzr.le he'z
    have hcont := diag_contour P Q hQ hr hrK hzr.le
    have e1 : (∮ x in C(0, r),
        E2 ((P : MvPowerSeries (Fin 2) ℂ) * (Q : MvPowerSeries (Fin 2) ℂ)⁻¹) x (z / x) / x) =
        ∮ x in C(0, r), (e.eval z)⁻¹ * ((spec (Ap * W) z).eval x / (spec S z).eval x ^ (k + 1)) := by
      refine circleIntegral.integral_congr hr.le fun x hx => ?_
      obtain ⟨hC0, hE⟩ := hint hzr.le hx
      rw [hE]
      have hW : e.eval z * ((spec S z).eval x) ^ (k + 1) =
          (spec Cp z).eval x * (spec W z).eval x := by
        have := congrArg (fun p => (spec p z).eval x) hSW
        rwa [spec_mul' (C e) (S ^ (k + 1)) z, spec_mul' Cp W z, spec_pow', spec_C', eval_mul,
          eval_mul, eval_pow, eval_C] at this
      have hSx := pow_ne_zero (k + 1) (hSz x hx)
      rw [spec_mul' Ap W z, eval_mul, eq_comm, inv_mul_eq_div, div_div,
        div_eq_div_iff (mul_ne_zero hSx hez) hC0]
      linear_combination (-(spec Ap z).eval x) * hW
    have hUVz : ∀ x, (spec U₀ z).eval x * (spec S z).eval x +
        (spec V₀ z).eval x * (derivative (spec S z)).eval x = Dd.eval z := by
      intro x
      have := congrArg (fun p => (spec p z).eval x) hUV
      simpa [spec_mul', spec_add', spec_derivative, spec_C'] using this
    have e2 := hermite_iter hr (spec S z) (spec U₀ z) (spec V₀ z) hDz hUVz hSz k
      (spec (Ap * W) z)
    rw [← spec_redF] at e2
    have hfac : ∀ x, (spec S z).eval x =
        S.leadingCoeff.eval z * ∏ ξ ∈ Finset.univ.image (fun j => φ j z), (x - ξ) := by
      intro x
      rw [eval_factor (spec_ne_zero (hlead z hzb)) (natDegree_spec (hlead z hzb))
        (fun j => φ j z) (hφinj z hzb) (fun j => hφroot z hzb j) x, leadingCoeff_spec (hlead z hzb)]
    have himg : ∀ ξ ∈ Finset.univ.image (fun j => φ j z), ‖ξ‖ ≠ r := by
      intro ξ hξ h
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hξ
      exact hSz (φ j z) (by simpa using h) (hφroot z hzb j)
    have e3 : (∮ x in C(0, r), (spec Astar z).eval x / (spec S z).eval x) =
        (S.leadingCoeff.eval z)⁻¹ * (2 * π * I * ∑ j ∈ J,
          (spec Astar z).eval (φ j z) * ∏ i ∈ Finset.univ.erase j, (φ j z - φ i z)⁻¹) := by
      have hc : ∀ x ∈ sphere (0 : ℂ) r, (spec Astar z).eval x / (spec S z).eval x =
          (S.leadingCoeff.eval z)⁻¹ *
            ((spec Astar z).eval x / ∏ ξ ∈ Finset.univ.image (fun j => φ j z), (x - ξ)) := by
        intro x _
        rw [hfac x, div_mul_eq_div_div_swap, div_eq_inv_mul]
      rw [circleIntegral.integral_congr hr.le hc, circleIntegral.integral_const_mul,
        circ_res hr _ himg, sum_image_res (fun j => φ j z) (hφinj z hzb)]
      congr 3
      exact Finset.filter_congr fun j _ => hindz j
    rw [e1, circleIntegral.integral_const_mul, e2, e3] at hcont
    apply mul_left_cancel₀ h2pi
    rw [hcont]
    simp only [F]
    ring
  have hev : ∀ᶠ z in 𝓝 t₁, F z = PSEval.eval (diagSeries 2 P Q) z := by
    filter_upwards [ball_mem_nhds t₁ hε, (isOpen_lt continuous_norm continuous_const).mem_nhds ht₁,
      e.continuous.continuousAt.eventually_ne he₁, e'.continuous.continuousAt.eventually_ne he'₁,
      Dd.continuous.continuousAt.eventually_ne hD₁, hind] with z h1 h2 h3 h4 h5 h6
    exact (hmain z h1 h2 h3 h4 h5 h6).symm
  -- algebraicity of the explicit formula
  have halgφ : ∀ j, AlgF t₁ (φ j) := fun j =>
    AlgF.root hSne (by filter_upwards [ball_mem_nhds t₁ hε] with z hz; exact hφroot z hz j)
  have halgA : ∀ j, AlgF t₁ fun z => (spec Astar z).eval (φ j z) := by
    intro j
    simp_rw [spec_eval]
    exact AlgF.sum _ fun n _ => (AlgF.poly _).mul ((halgφ j).pow n)
  have halgInv : ∀ j i, i ≠ j → AlgF t₁ fun z => (φ j z - φ i z)⁻¹ := by
    intro j i hij
    refine AlgF.inv ((halgφ j).sub (halgφ i)) ((hφcont j).sub (hφcont i)) ?_
    exact sub_ne_zero.2 fun h => hij (hφinj t₁ (mem_ball_self hε) h.symm)
  have hF : AlgF t₁ F :=
    ((AlgF.poly e).inv e.continuous.continuousAt he₁).mul
      ((((AlgF.poly Dd).inv Dd.continuous.continuousAt hD₁).pow k).mul
        (((AlgF.poly _).inv (Polynomial.continuous _).continuousAt hlead₁).mul
          (AlgF.sum _ fun j _ => (halgA j).mul
            (AlgF.prod _ fun i hi => halgInv j i (Finset.ne_of_mem_erase hi)))))
  have habs : PSEval.AbsConv (diagSeries 2 P Q) (r ^ 2) :=
    (gbnd_diag P Q hQ).absConv hr2.le (by
      rw [← mul_pow]; exact pow_lt_one₀ (by positivity) hrK (by norm_num)) (by positivity)
  exact isAlgebraic_of_algF habs ht₁ (hF.congr hev)

/-- `FurstenbergHyp` holds. -/
theorem furstenbergHyp : FurstenbergHyp := fun P Q hQ => furstenberg P Q hQ

end SemialgMoments.ThmE.Furst
