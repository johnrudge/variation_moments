module

public import SemialgMoments.Families.KOSReal

/-!
# Uniform polynomial bounds in one-parameter families

**`unif_poly_bound`**: for a semialgebraic `f : ℝ × ℝ → ℝ` there are `k` and a finite set `Z` of
parameters such that `|f(c, R)| ≤ R^k` for large `R`, for every `c ∉ Z`. The exponent is uniform:
the graph lies in the zero set of a nonzero `g(t, R, c)`; off the finitely many `c` where
`g(·, ·, c) = 0`, Cauchy's root bound gives `|t| ≤ C_c R^D + 1` with `D` independent of `c`.
-/

@[expose] public section
noncomputable section

open Set Filter Topology Polynomial

namespace SemialgMoments.Families.OMin

open OAI.NumberTheory.Transcendence.Geo

local notation "U" => (Set.univ : Set ℝ)

/-- A polynomial of degree `≤ D` is `O(R^D)` on `[1, ∞)`. -/
theorem poly_le_pow {p : ℝ[X]} {D : ℕ} (hp : p.natDegree ≤ D) {R : ℝ} (hR : 1 ≤ R) :
    |p.eval R| ≤ (∑ j ∈ Finset.range (D + 1), |p.coeff j|) * R ^ D := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hp), Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj => ?_)
  rw [abs_mul, abs_pow, abs_of_pos (by linarith : (0 : ℝ) < R)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)))
    (abs_nonneg _)

/-- The graph of `(R, c) ↦ f c R` has empty interior in `ℝ³`. -/
theorem interior_graph₃ (f : ℝ → ℝ → ℝ) :
    interior {v : Fin 3 → ℝ | v 0 = f (v 2) (v 1)} = ∅ := by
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
  rw [Function.update_of_ne (by decide : (1 : Fin 3) ≠ 0),
    Function.update_of_ne (by decide : (2 : Fin 3) ≠ 0)] at h1
  linarith

/-- **Uniform polynomial bound** in a one-parameter semialgebraic family. -/
theorem unif_poly_bound {f : ℝ → ℝ → ℝ} (hf : SA U fun p : ℝ × ℝ => f p.1 p.2) :
    ∃ k : ℕ, ∃ Z : Set ℝ, Z.Finite ∧ ∀ c ∉ Z, ∃ R₀ : ℝ, ∀ R, R₀ ≤ R → |f c R| ≤ R ^ k := by
  have hS : SA U fun v : Fin 3 → ℝ => v ∈ {v : Fin 3 → ℝ | v 0 = f (v 2) (v 1)} := by
    simp only [Set.mem_ofPred_eq]; sadef
  obtain ⟨g, hg0, hsub⟩ := subset_zeroSet_of_interior_empty hS (interior_graph₃ f)
  -- the tower `ℝ[c][R][t]`
  set G : (MvPolynomial (Fin 1) ℝ)[X][X] :=
    Polynomial.map (MvPolynomial.finSuccEquiv ℝ 1 : MvPolynomial (Fin 2) ℝ →+* _)
      (MvPolynomial.finSuccEquiv ℝ 2 g) with hG
  have hG0 : G ≠ 0 := by
    intro h
    have h1 : MvPolynomial.finSuccEquiv ℝ 2 g = 0 := Polynomial.map_injective _
      (MvPolynomial.finSuccEquiv ℝ 1).injective (by rw [← hG, h, Polynomial.map_zero])
    exact hg0 ((MvPolynomial.finSuccEquiv ℝ 2).injective (by rw [h1, map_zero]))
  -- a nonzero coefficient `h(c)`
  obtain ⟨i₀, hi₀⟩ : ∃ i, G.coeff i ≠ 0 := by
    by_contra h; push Not at h; exact hG0 (Polynomial.ext fun i => by simp [h i])
  obtain ⟨j₀, hj₀⟩ : ∃ j, (G.coeff i₀).coeff j ≠ 0 := by
    by_contra h; push Not at h; exact hi₀ (Polynomial.ext fun j => by simp [h j])
  set hc := uniOf ((G.coeff i₀).coeff j₀)
  have hc0 : hc ≠ 0 := uniOf_ne_zero hj₀
  -- the specialisation at `c`
  let Pc : ℝ → ℝ[X][X] := fun c => Polynomial.map (Polynomial.mapRingHom (MvPolynomial.eval ![c])) G
  have hPc_coeff : ∀ c i, (Pc c).coeff i = Polynomial.map (MvPolynomial.eval ![c]) (G.coeff i) :=
    fun c i => by simp [Pc, Polynomial.coeff_map]
  set D := (Finset.range (G.natDegree + 1)).sup fun i => (G.coeff i).natDegree
  have hDi : ∀ c i, ((Pc c).coeff i).natDegree ≤ D := fun c i => by
    rw [hPc_coeff]
    refine Polynomial.natDegree_map_le.trans ?_
    by_cases hi : i ≤ G.natDegree
    · exact Finset.le_sup (f := fun i => (G.coeff i).natDegree)
        (Finset.mem_range.2 (Nat.lt_succ_of_le hi))
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (not_le.1 hi)]; simp
  refine ⟨D + 1, {c | hc.IsRoot c}, Polynomial.finite_setOfPred_isRoot hc0, fun c hcZ => ?_⟩
  have hPc0 : Pc c ≠ 0 := by
    intro h
    apply hcZ
    have : ((Pc c).coeff i₀).coeff j₀ = 0 := by rw [h]; simp
    rw [hPc_coeff, Polynomial.coeff_map] at this
    show hc.IsRoot c
    rw [Polynomial.IsRoot.def, eval_uniOf]; exact this
  -- leading coefficient bounded below, the others `O(R^D)`
  set d := (Pc c).natDegree
  have hlead : (Pc c).coeff d ≠ 0 := by
    rw [Polynomial.coeff_natDegree]; exact Polynomial.leadingCoeff_ne_zero.2 hPc0
  obtain ⟨c₀, hc₀, hlow⟩ := uni_lower hlead
  set Csum := ∑ i ∈ Finset.range d, ∑ j ∈ Finset.range (D + 1), |((Pc c).coeff i).coeff j|
  have hCs : 0 ≤ Csum := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  -- the evaluation identity
  have heval : ∀ R t, MvPolynomial.eval ![t, R, c] g = ((Pc c).map (Polynomial.evalRingHom R)).eval t :=
    fun R t => by
      have hring : (Polynomial.evalRingHom R).comp ((Polynomial.mapRingHom
          (MvPolynomial.eval ![c])).comp (MvPolynomial.finSuccEquiv ℝ 1 : MvPolynomial (Fin 2) ℝ →+* _))
          = MvPolynomial.eval (Fin.cons R ![c]) := RingHom.ext fun Q => by
        rw [MvPolynomial.eval_eq_eval_mv_eval']; rfl
      rw [show (![t, R, c] : Fin 3 → ℝ) = Fin.cons t (Fin.cons R ![c]) from rfl,
        MvPolynomial.eval_eq_eval_mv_eval']
      simp only [Pc, G, Polynomial.map_map, hring]
  have hroot : ∀ᶠ R in atTop, |f c R| ≤ Csum / c₀ * R ^ D + 1 := by
    filter_upwards [hlow, eventually_ge_atTop 1] with R hR hR1
    set px := (Pc c).map (Polynomial.evalRingHom R)
    have hcoeff : ∀ i, px.coeff i = ((Pc c).coeff i).eval R := fun i => Polynomial.coeff_map _ _
    have hpd : px.coeff d ≠ 0 := by
      rw [hcoeff]; intro h; rw [h, abs_zero] at hR; linarith
    have hpx0 : px ≠ 0 := fun h => hpd (by rw [h, Polynomial.coeff_zero])
    have hdeg : px.natDegree = d :=
      le_antisymm Polynomial.natDegree_map_le (Polynomial.le_natDegree_of_ne_zero hpd)
    have hisroot : px.IsRoot (f c R) := by
      have := hsub (show (![f c R, R, c] : Fin 3 → ℝ) ∈ {v : Fin 3 → ℝ | v 0 = f (v 2) (v 1)} from rfl)
      simp only [Set.mem_ofPred_eq] at this
      rw [Polynomial.IsRoot.def, ← heval]; exact this
    have hb := Polynomial.IsRoot.norm_lt_cauchyBound hpx0 hisroot
    rw [Polynomial.cauchyBound, hdeg] at hb
    have hlc : px.leadingCoeff = ((Pc c).coeff d).eval R := by
      rw [Polynomial.leadingCoeff, hdeg, hcoeff]
    have hb' : |f c R| < ((Finset.range d).sup fun i => ‖px.coeff i‖₊ : NNReal) /
        ‖((Pc c).coeff d).eval R‖ + 1 := by
      rw [← hlc]
      have := hb
      rw [← NNReal.coe_lt_coe] at this
      simpa [Real.norm_eq_abs] using this
    have hsup : (((Finset.range d).sup fun i => ‖px.coeff i‖₊ : NNReal) : ℝ) ≤ Csum * R ^ D := by
      have hle : ((Finset.range d).sup fun i => ‖px.coeff i‖₊) ≤
          Real.toNNReal (Csum * R ^ D) := Finset.sup_le fun i hi => by
        rw [← NNReal.coe_le_coe, coe_nnnorm, hcoeff, Real.norm_eq_abs,
          Real.coe_toNNReal _ (by positivity)]
        calc |((Pc c).coeff i).eval R|
            ≤ (∑ j ∈ Finset.range (D + 1), |((Pc c).coeff i).coeff j|) * R ^ D :=
              poly_le_pow (hDi c i) hR1
          _ ≤ Csum * R ^ D := by
              gcongr
              exact Finset.single_le_sum (f := fun i => ∑ j ∈ Finset.range (D + 1),
                |((Pc c).coeff i).coeff j|) (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) hi
      have := NNReal.coe_le_coe.2 hle
      rwa [Real.coe_toNNReal _ (by positivity)] at this
    have hxd : c₀ ≤ ‖((Pc c).coeff d).eval R‖ := by rwa [Real.norm_eq_abs]
    have hpos : 0 < ‖((Pc c).coeff d).eval R‖ := hc₀.trans_le hxd
    calc |f c R| ≤ (((Finset.range d).sup fun i => ‖px.coeff i‖₊ : NNReal) : ℝ) /
          ‖((Pc c).coeff d).eval R‖ + 1 := hb'.le
      _ ≤ Csum * R ^ D / c₀ + 1 := by gcongr
      _ = Csum / c₀ * R ^ D + 1 := by ring
  obtain ⟨R₁, hR₁⟩ := eventually_atTop.1 hroot
  refine ⟨max (max R₁ 1) (Csum / c₀ + 1), fun R hR => ?_⟩
  have hR1 : 1 ≤ R := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hR)
  have hRC : Csum / c₀ + 1 ≤ R := le_trans (le_max_right _ _) hR
  have hcs : 0 ≤ Csum / c₀ := by positivity
  have hRk : 1 ≤ R ^ D := one_le_pow₀ hR1
  calc |f c R| ≤ Csum / c₀ * R ^ D + 1 := hR₁ R (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hR))
    _ ≤ (Csum / c₀ + 1) * R ^ D := by nlinarith
    _ ≤ R * R ^ D := by gcongr
    _ = R ^ (D + 1) := by ring

end SemialgMoments.Families.OMin
