module

public import SemialgMoments.Families.QLift

/-!
# Semialgebraic functions are polynomially bounded at infinity

**`sa_poly_bound`**: for `f : ℝ → ℝ` semialgebraic there are `k` and `R₀` with
`|f R| ≤ R^k` for `R ≥ R₀`. Proof: the graph has empty interior, so it lies in the zero set of a
nonzero `g ∈ ℝ[t, x]`; for large `x` the leading coefficient in `t` is bounded below, the others
are `O(x^K)`, and Cauchy's bound on roots finishes the argument.

`sa_pos_lower`: a semialgebraic function that is eventually positive is eventually at least `R^{-k}`.
-/

@[expose] public section
noncomputable section

open Set Filter Topology Polynomial

namespace SemialgMoments.Families.OMin

open OAI.NumberTheory.Transcendence.Geo

local notation "U" => (Set.univ : Set ℝ)

/-- A nonzero real polynomial is eventually bounded below in absolute value. -/
theorem uni_lower {p : ℝ[X]} (hp : p ≠ 0) : ∃ c > 0, ∀ᶠ x in atTop, c ≤ |p.eval x| := by
  by_cases hd : 0 < p.degree
  · exact ⟨1, one_pos, (Polynomial.abs_tendsto_atTop p hd).eventually_ge_atTop 1⟩
  · have hc : p = Polynomial.C (p.coeff 0) := Polynomial.eq_C_of_degree_le_zero (not_lt.1 hd)
    have h0 : p.coeff 0 ≠ 0 := fun h => hp (by rw [hc, h, map_zero])
    refine ⟨|p.coeff 0|, abs_pos.2 h0, Eventually.of_forall fun x => ?_⟩
    rw [hc, Polynomial.eval_C, Polynomial.coeff_C_zero]

/-- Polynomials in one variable grow at most polynomially. -/
theorem mv1_upper (h : MvPolynomial (Fin 1) ℝ) :
    ∃ C K, ∀ x : ℝ, 1 ≤ x → |MvPolynomial.eval ![x] h| ≤ C * x ^ K := by
  induction h using MvPolynomial.induction_on with
  | C r => exact ⟨|r|, 0, fun x _ => by simp⟩
  | add p q hp hq =>
    obtain ⟨C₁, K₁, h₁⟩ := hp
    obtain ⟨C₂, K₂, h₂⟩ := hq
    refine ⟨|C₁| + |C₂|, max K₁ K₂, fun x hx => ?_⟩
    have e1 : x ^ K₁ ≤ x ^ max K₁ K₂ := pow_le_pow_right₀ hx (le_max_left _ _)
    have e2 : x ^ K₂ ≤ x ^ max K₁ K₂ := pow_le_pow_right₀ hx (le_max_right _ _)
    have hx0 : 0 ≤ x ^ K₁ := by positivity
    have hx1 : 0 ≤ x ^ K₂ := by positivity
    rw [map_add]
    calc |MvPolynomial.eval ![x] p + MvPolynomial.eval ![x] q|
        ≤ |MvPolynomial.eval ![x] p| + |MvPolynomial.eval ![x] q| := abs_add_le _ _
      _ ≤ C₁ * x ^ K₁ + C₂ * x ^ K₂ := add_le_add (h₁ x hx) (h₂ x hx)
      _ ≤ |C₁| * x ^ max K₁ K₂ + |C₂| * x ^ max K₁ K₂ := by
          gcongr
          · exact (le_abs_self C₁).trans (le_mul_of_one_le_right (abs_nonneg _) le_rfl) |>.trans
              (by nlinarith [abs_nonneg C₁, le_abs_self C₁])
          · nlinarith [abs_nonneg C₂, le_abs_self C₂]
      _ = _ := by ring
  | mul_X p i hp =>
    obtain ⟨C, K, hC⟩ := hp
    refine ⟨C, K + 1, fun x hx => ?_⟩
    have hi : i = 0 := Fin.fin_one_eq_zero i
    subst hi
    rw [map_mul, MvPolynomial.eval_X, abs_mul, pow_succ]
    simp only [Matrix.cons_val_zero]
    rw [abs_of_pos (by linarith : (0 : ℝ) < x)]
    nlinarith [hC x hx, abs_nonneg (MvPolynomial.eval ![x] p)]

/-- The univariate polynomial of `h ∈ ℝ[x]` (as `MvPolynomial (Fin 1)`). -/
def uniOf (h : MvPolynomial (Fin 1) ℝ) : ℝ[X] :=
  Polynomial.map (MvPolynomial.eval (Fin.elim0 : Fin 0 → ℝ)) (MvPolynomial.finSuccEquiv ℝ 0 h)

theorem eval_uniOf (h : MvPolynomial (Fin 1) ℝ) (x : ℝ) :
    (uniOf h).eval x = MvPolynomial.eval ![x] h := by
  rw [uniOf, ← MvPolynomial.eval_eq_eval_mv_eval']
  congr 1

theorem eval_elim0_injective :
    Function.Injective (MvPolynomial.eval (Fin.elim0 : Fin 0 → ℝ)) := by
  have : (MvPolynomial.eval (Fin.elim0 : Fin 0 → ℝ) : MvPolynomial (Fin 0) ℝ → ℝ) =
      MvPolynomial.isEmptyAlgEquiv ℝ (Fin 0) := by
    funext p
    induction p using MvPolynomial.induction_on with
    | C r => simp
    | add p q hp hq => simp [hp, hq]
    | mul_X p i _ => exact i.elim0
  rw [this]; exact (MvPolynomial.isEmptyAlgEquiv ℝ (Fin 0)).injective

theorem uniOf_ne_zero {h : MvPolynomial (Fin 1) ℝ} (hh : h ≠ 0) : uniOf h ≠ 0 := by
  rw [uniOf]
  intro h0
  have h1 : MvPolynomial.finSuccEquiv ℝ 0 h = 0 :=
    (Polynomial.map_injective _ eval_elim0_injective) (by rw [h0, Polynomial.map_zero])
  exact hh ((MvPolynomial.finSuccEquiv ℝ 0).injective (by rw [h1, map_zero]))

theorem mv1_lower {h : MvPolynomial (Fin 1) ℝ} (hh : h ≠ 0) :
    ∃ c > 0, ∀ᶠ x in atTop, c ≤ |MvPolynomial.eval ![x] h| := by
  obtain ⟨c, hc, hev⟩ := uni_lower (uniOf_ne_zero hh)
  exact ⟨c, hc, hev.mono fun x hx => by rwa [eval_uniOf] at hx⟩

/-- The graph of a function `ℝ → ℝ` has empty interior in `ℝ²`. -/
theorem interior_graph (f : ℝ → ℝ) : interior {p : Fin 2 → ℝ | p 0 = f (p 1)} = ∅ := by
  refine eq_empty_of_forall_notMem fun p hp => ?_
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hp)
  set q := Function.update p 0 (p 0 + ε / 2)
  have hq : q ∈ Metric.ball p ε := by
    rw [Metric.mem_ball, dist_pi_lt_iff hε]
    intro i
    by_cases hi : i = 0
    · subst hi; simp [q, Real.dist_eq, abs_of_pos hε, half_lt_self hε]
    · simp [q, hi, hε]
  have h1 := hball hq
  have h2 := interior_subset hp
  simp only [Set.mem_ofPred_eq, q, Function.update_self] at h1 h2
  rw [Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)] at h1
  linarith

/-- **Polynomial boundedness.** -/
theorem sa_poly_bound {f : ℝ → ℝ} (hf : SA U f) :
    ∃ k : ℕ, ∃ R₀ : ℝ, ∀ x, R₀ ≤ x → |f x| ≤ x ^ k := by
  have hS : SA U fun p : Fin 2 → ℝ => p ∈ {p : Fin 2 → ℝ | p 0 = f (p 1)} := by
    simp only [Set.mem_ofPred_eq]; sadef
  obtain ⟨g, hg0, hsub⟩ := subset_zeroSet_of_interior_empty hS (interior_graph f)
  set Q := MvPolynomial.finSuccEquiv ℝ 1 g
  have hQ : Q ≠ 0 := fun h => hg0 ((MvPolynomial.finSuccEquiv ℝ 1).injective (by rw [map_zero]; exact h))
  set d := Q.natDegree
  have hlead : Q.coeff d ≠ 0 := by rw [Polynomial.coeff_natDegree]; exact Polynomial.leadingCoeff_ne_zero.2 hQ
  obtain ⟨c, hc, hlow⟩ := mv1_lower hlead
  choose C K hCK using fun i : ℕ => mv1_upper (Q.coeff i)
  set Kmax := (Finset.range d).sup K
  set Csum := ∑ i ∈ Finset.range d, |C i|
  -- the root bound
  have hroot : ∀ᶠ x in atTop, |f x| ≤ Csum / c * x ^ Kmax + 1 := by
    filter_upwards [hlow, eventually_ge_atTop 1] with x hx hx1
    set px := Polynomial.map (MvPolynomial.eval ![x]) Q
    have hcoeff : ∀ i, px.coeff i = MvPolynomial.eval ![x] (Q.coeff i) := fun i =>
      Polynomial.coeff_map _ _
    have hpd : px.coeff d ≠ 0 := by
      rw [hcoeff]; intro h; rw [h, abs_zero] at hx; linarith
    have hpx0 : px ≠ 0 := fun h => hpd (by rw [h, Polynomial.coeff_zero])
    have hdeg : px.natDegree = d := by
      apply le_antisymm
      · exact (Polynomial.natDegree_map_le).trans le_rfl
      · exact Polynomial.le_natDegree_of_ne_zero hpd
    have hisroot : px.IsRoot (f x) := by
      have := hsub (show (![f x, x] : Fin 2 → ℝ) ∈ {p : Fin 2 → ℝ | p 0 = f (p 1)} from rfl)
      simp only [Set.mem_ofPred_eq] at this
      rw [Polynomial.IsRoot.def]
      show Polynomial.eval (f x) (Polynomial.map (MvPolynomial.eval ![x]) Q) = 0
      rw [← MvPolynomial.eval_eq_eval_mv_eval']
      convert this using 2
      congr 1
    have hb := Polynomial.IsRoot.norm_lt_cauchyBound hpx0 hisroot
    rw [Polynomial.cauchyBound, hdeg] at hb
    have hlc : px.leadingCoeff = MvPolynomial.eval ![x] (Q.coeff d) := by
      rw [Polynomial.leadingCoeff, hdeg, hcoeff]
    have hb' : |f x| < ((Finset.range d).sup fun i => ‖px.coeff i‖₊ : NNReal) /
        ‖MvPolynomial.eval ![x] (Q.coeff d)‖ + 1 := by
      rw [← hlc]
      have := hb
      rw [← NNReal.coe_lt_coe] at this
      simpa [Real.norm_eq_abs] using this
    have hsup : (((Finset.range d).sup fun i => ‖px.coeff i‖₊ : NNReal) : ℝ) ≤ Csum * x ^ Kmax := by
      have hle : ((Finset.range d).sup fun i => ‖px.coeff i‖₊) ≤
          Real.toNNReal (Csum * x ^ Kmax) := Finset.sup_le fun i hi => by
        rw [← NNReal.coe_le_coe, coe_nnnorm, hcoeff, Real.norm_eq_abs,
          Real.coe_toNNReal _ (by positivity)]
        calc |MvPolynomial.eval ![x] (Q.coeff i)| ≤ C i * x ^ K i := hCK i x hx1
          _ ≤ |C i| * x ^ Kmax := by
              gcongr
              · exact le_abs_self _
              · exact Finset.le_sup (f := K) hi
          _ ≤ Csum * x ^ Kmax := by
              gcongr
              exact Finset.single_le_sum (f := fun i => |C i|) (fun _ _ => abs_nonneg _) hi
      have := NNReal.coe_le_coe.2 hle
      rwa [Real.coe_toNNReal _ (by positivity)] at this
    have hxd : c ≤ ‖MvPolynomial.eval ![x] (Q.coeff d)‖ := by rwa [Real.norm_eq_abs]
    have hpos : 0 < ‖MvPolynomial.eval ![x] (Q.coeff d)‖ := hc.trans_le hxd
    calc |f x| ≤ (((Finset.range d).sup fun i => ‖px.coeff i‖₊ : NNReal) : ℝ) /
          ‖MvPolynomial.eval ![x] (Q.coeff d)‖ + 1 := hb'.le
      _ ≤ Csum * x ^ Kmax / c + 1 := by
          gcongr
      _ = Csum / c * x ^ Kmax + 1 := by ring
  -- absorb the constants
  obtain ⟨R₁, hR₁⟩ := eventually_atTop.1 hroot
  refine ⟨Kmax + 1, max (max R₁ 1) (Csum / c + 1), fun x hx => ?_⟩
  have hx1 : 1 ≤ x := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hx)
  have hxC : Csum / c + 1 ≤ x := le_trans (le_max_right _ _) hx
  have hcs : 0 ≤ Csum / c := by positivity
  have hxk : 1 ≤ x ^ Kmax := one_le_pow₀ hx1
  calc |f x| ≤ Csum / c * x ^ Kmax + 1 := hR₁ x (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hx))
    _ ≤ (Csum / c + 1) * x ^ Kmax := by nlinarith
    _ ≤ x * x ^ Kmax := by gcongr
    _ = x ^ (Kmax + 1) := by ring

/-- **Eventually positive semialgebraic functions are at least `R^{-k}`.** -/
theorem sa_pos_lower {f : ℝ → ℝ} (hf : SA U f) (hpos : ∀ᶠ x in atTop, 0 < f x) :
    ∃ k : ℕ, ∀ᶠ x in atTop, (x ^ k)⁻¹ ≤ f x := by
  have hg : SA U fun x => (f x)⁻¹ := by sadef
  obtain ⟨k, R₀, hk⟩ := sa_poly_bound hg
  refine ⟨k, ?_⟩
  filter_upwards [hpos, eventually_ge_atTop (max R₀ 1)] with x hx hxR
  have hx1 : 1 ≤ x := le_trans (le_max_right _ _) hxR
  have h1 := hk x (le_trans (le_max_left _ _) hxR)
  rw [abs_of_pos (inv_pos.2 hx)] at h1
  have hxk : 0 < x ^ k := by positivity
  rw [inv_le_comm₀ hxk hx]
  exact h1

end SemialgMoments.Families.OMin
