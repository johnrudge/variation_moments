module

public import SemialgMoments.Families.LiftLit
public import SemialgMoments.Families.Dim

/-!
# Lemma lift, step 1: semialgebraic functions are algebraic over `ℚ(x)`

* `QF.frontier_subset_zeroSetR`: the frontier of a quantifier-free set lies in the zero set of a
  nonzero polynomial with coefficients from the ring of the formula.
* `frontier_subset_zeroSet_int`: for sets semialgebraic over `ℚ` (no parameters) the polynomial
  has integer coefficients.
* **`exists_poly_graph`**: a function semialgebraic over `ℚ` on `Q_n` satisfies
  `P(x, φ(x)) = 0` on `Q_n` for a polynomial `P` with integer coefficients which genuinely
  involves the last variable.
-/

@[expose] public section
noncomputable section

open Set Topology MvPolynomial

namespace SemialgMoments.Families.OMin

open OAI.NumberTheory.Transcendence.Geo

theorem QF.frontier_subset_zeroSetR {R : Type*} [CommRing R] {e : R →+* ℝ} {n : ℕ}
    {p : (Fin n → ℝ) → Prop} (hp : SA.QF e p) :
    ∃ f : MvPolynomial (Fin n) R, MvPolynomial.map e f ≠ 0 ∧
      frontier {x | p x} ⊆ {x | eval x (MvPolynomial.map e f) = 0} := by
  induction hp with
  | pos f =>
    have hev : ∀ x, MvPolynomial.eval₂ e x f = eval x (MvPolynomial.map e f) := fun x =>
      (MvPolynomial.eval_map e x f).symm
    simp_rw [hev]
    by_cases hg : MvPolynomial.map e f = 0
    · exact ⟨1, by simp, by simp [hg]⟩
    · exact ⟨f, hg, (frontier_lt_subset_eq continuous_const
        (MvPolynomial.continuous_eval _)).trans fun x hx => hx.symm⟩
  | and _ _ ih ij =>
    obtain ⟨g₁, h₁, s₁⟩ := ih
    obtain ⟨g₂, h₂, s₂⟩ := ij
    refine ⟨g₁ * g₂, by rw [map_mul]; exact mul_ne_zero h₁ h₂,
      (frontier_inter_subset _ _).trans fun x hx => ?_⟩
    simp only [Set.mem_ofPred_eq, map_mul, mul_eq_zero]
    rcases hx with hx | hx
    · exact Or.inl (s₁ hx.1)
    · exact Or.inr (s₂ hx.2)
  | not _ ih =>
    obtain ⟨g, hg, s⟩ := ih
    rename_i q _
    refine ⟨g, hg, ?_⟩
    have : {x : Fin n → ℝ | ¬ q x} = {x | q x}ᶜ := rfl
    rw [this, frontier_compl]; exact s

/-- **Frontiers of sets semialgebraic over `ℚ` lie in zero sets of integer polynomials.** -/
theorem frontier_subset_zeroSet_int {n : ℕ} {S : Set (Fin n → ℝ)}
    (hS : SA (∅ : Set ℝ) fun x => x ∈ S) :
    ∃ g : MvPolynomial (Fin n) ℝ, g ≠ 0 ∧ (∀ d, g.coeff d ∈ range (Int.cast : ℤ → ℝ)) ∧
      frontier S ⊆ {x | eval x g = 0} := by
  have hqe : SA.QE := SA.QE.assembled
  obtain ⟨f, hf, hsub⟩ := QF.frontier_subset_zeroSetR hS.qf
  refine ⟨_, hf, fun d => ?_, hsub⟩
  have hm : ((f.coeff d : Subring.closure (∅ : Set ℝ)) : ℝ) ∈ (⊥ : Subring ℝ) := by
    rw [← Subring.closure_empty]; exact (f.coeff d).2
  obtain ⟨m, hm⟩ := Subring.mem_bot.1 hm
  convert (show ((f.coeff d : Subring.closure (∅ : Set ℝ)) : ℝ) ∈ range (Int.cast : ℤ → ℝ)
    from ⟨m, hm⟩) using 1
  exact MvPolynomial.coeff_map _ _ _

/-- `eval` does not see the last variable if no monomial contains it. -/
theorem eval_snoc_indep {n : ℕ} {P : MvPolynomial (Fin (n + 1)) ℝ}
    (hP : ∀ d, P.coeff d ≠ 0 → d (Fin.last n) = 0) (x : Fin n → ℝ) (t t' : ℝ) :
    eval (Fin.snoc x t : Fin (n + 1) → ℝ) P = eval (Fin.snoc x t' : Fin (n + 1) → ℝ) P := by
  rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq']
  refine Finset.sum_congr rfl fun d hd => ?_
  have h0 := hP d (MvPolynomial.mem_support_iff.1 hd)
  congr 1
  rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
  simp [h0]

open Classical in
/-- **A function semialgebraic over `ℚ` on the cube is algebraic over `ℚ(x)`.** -/
theorem exists_poly_graph {n : ℕ} {φ : (Fin n → ℝ) → ℝ}
    (hφ : SA (∅ : Set ℝ) fun x => if x ∈ Icc (0 : Fin n → ℝ) 1 then φ x else 0) :
    ∃ P : MvPolynomial (Fin (n + 1)) ℝ, (∀ d, P.coeff d ∈ range (Int.cast : ℤ → ℝ)) ∧
      (∃ d, P.coeff d ≠ 0 ∧ d (Fin.last n) ≠ 0) ∧
      ∀ x ∈ Icc (0 : Fin n → ℝ) 1, eval (Fin.snoc x (φ x) : Fin (n + 1) → ℝ) P = 0 := by
  classical
  set g : (Fin n → ℝ) → ℝ := fun x => if x ∈ Icc (0 : Fin n → ℝ) 1 then φ x else 0 with hgd
  have hg : SA (∅ : Set ℝ) g := hφ
  set S : Set (Fin (n + 1) → ℝ) := {v | Fin.init v ∈ Icc (0 : Fin n → ℝ) 1 ∧
    v (Fin.last n) = g (Fin.init v)} with hSd
  have hcube : SA (∅ : Set ℝ) fun x : Fin n → ℝ => x ∈ Icc (0 : Fin n → ℝ) 1 := by
    have : (fun x : Fin n → ℝ => x ∈ Icc (0 : Fin n → ℝ) 1) = fun x => ∀ j, 0 ≤ x j ∧ x j ≤ 1 := by
      ext x; simp only [mem_Icc, Pi.le_def, ← forall_and, Pi.zero_apply, Pi.one_apply]
    rw [this]; sadef
  have hSsa : SA (∅ : Set ℝ) fun v => v ∈ S := by
    show SA (∅ : Set ℝ) fun v : Fin (n + 1) → ℝ => Fin.init v ∈ Icc (0 : Fin n → ℝ) 1 ∧
      v (Fin.last n) = g (Fin.init v)
    unfold Fin.init
    sadef
  have hint : interior S = ∅ := by
    refine eq_empty_iff_forall_notMem.2 fun v hv => ?_
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 isOpen_interior v hv
    set w : Fin (n + 1) → ℝ := Function.update v (Fin.last n) (v (Fin.last n) + ε / 2)
    have hw : w ∈ Metric.ball v ε := by
      rw [Metric.mem_ball, dist_pi_lt_iff hε]
      intro i
      by_cases hi : i = Fin.last n
      · subst hi; simp [w, Real.dist_eq, abs_of_pos hε, half_lt_self hε]
      · simp [w, Function.update_of_ne hi, hε]
    have h1 := interior_subset (hball hw)
    have h2 := interior_subset hv
    have hinit : Fin.init w = Fin.init v := by
      funext i; simp [w, Fin.init, Function.update_of_ne (Fin.castSucc_lt_last i).ne]
    have e1 := h1.2
    rw [hinit] at e1
    have e2 := h2.2
    simp only [w, Function.update_self] at e1
    linarith
  obtain ⟨P, hP0, hPZ, hPS⟩ := frontier_subset_zeroSet_int hSsa
  have hPv : ∀ x ∈ Icc (0 : Fin n → ℝ) 1, eval (Fin.snoc x (φ x) : Fin (n + 1) → ℝ) P = 0 := by
    intro x hx
    refine hPS (subset_frontier_of_interior_empty hint ?_)
    refine ⟨by simpa [Fin.init_snoc] using hx, ?_⟩
    show (Fin.snoc x (φ x) : Fin (n + 1) → ℝ) (Fin.last n) = g (Fin.init (Fin.snoc x (φ x) : Fin (n + 1) → ℝ))
    rw [Fin.snoc_last, Fin.init_snoc, hgd]
    exact (ite_eq_left hx).symm
  refine ⟨P, hPZ, ?_, hPv⟩
  by_contra hno
  push Not at hno
  apply hP0
  set V : Set (Fin (n + 1) → ℝ) := {v | ∀ i : Fin n, 0 < v (Fin.castSucc i) ∧
    v (Fin.castSucc i) < 1} with hVd
  have hVo : IsOpen V := by
    simp only [hVd, ofPred_forall]
    exact isOpen_iInter_of_finite fun i =>
      (isOpen_lt continuous_const (continuous_apply _)).inter
        (isOpen_lt (continuous_apply _) continuous_const)
  have hVne : V.Nonempty := ⟨fun _ => 1 / 2, fun i => by norm_num⟩
  refine eq_zero_of_vanish_open hVo hVne fun v hv => ?_
  have hx : Fin.init v ∈ Icc (0 : Fin n → ℝ) 1 := ⟨fun i => (hv i).1.le, fun i => (hv i).2.le⟩
  have := eval_snoc_indep (fun d hd => hno d hd) (Fin.init v) (v (Fin.last n)) (φ (Fin.init v))
  rw [Fin.snoc_init_self] at this
  rw [this]
  exact hPv _ hx

/-- **The polynomial relation extends to a connected neighbourhood** (identity theorem). -/
theorem poly_graph_extend {n : ℕ} {φ : (Fin n → ℝ) → ℝ} {Ω : Set (Fin n → ℝ)}
    (hΩc : IsPreconnected Ω) (hcub : Icc (0 : Fin n → ℝ) 1 ⊆ Ω) (hφ : AnalyticOnNhd ℝ φ Ω)
    (P : MvPolynomial (Fin (n + 1)) ℝ)
    (h : ∀ x ∈ Icc (0 : Fin n → ℝ) 1, eval (Fin.snoc x (φ x) : Fin (n + 1) → ℝ) P = 0) :
    ∀ x ∈ Ω, eval (Fin.snoc x (φ x) : Fin (n + 1) → ℝ) P = 0 := by
  set F : (Fin n → ℝ) → ℝ := fun x => eval (Fin.snoc x (φ x) : Fin (n + 1) → ℝ) P with hFd
  have hF : AnalyticOnNhd ℝ F Ω := by
    have h1 : ∀ i : Fin (n + 1), AnalyticOnNhd ℝ
        (fun x : Fin n → ℝ => (Fin.snoc x (φ x) : Fin (n + 1) → ℝ) i) Ω := by
      intro i
      induction i using Fin.lastCases with
      | last => simpa using hφ
      | cast j =>
        simp only [Fin.snoc_castSucc]
        exact fun x _ => (ContinuousLinearMap.proj (R := ℝ) j).analyticAt x
    have := AnalyticOnNhd.aeval_mvPolynomial (A := ℝ) h1 P
    simpa [hFd, MvPolynomial.coe_aeval_eq_eval] using this
  set z₀ : Fin n → ℝ := fun _ => 1 / 2
  have hz₀ : Icc (0 : Fin n → ℝ) 1 ∈ 𝓝 z₀ := by
    rw [← Set.pi_univ_Icc]
    exact set_pi_mem_nhds finite_univ fun i _ => Icc_mem_nhds (by norm_num) (by norm_num)
  have hev : F =ᶠ[𝓝 z₀] 0 := Filter.eventually_of_mem hz₀ fun x hx => h x hx
  exact fun x hx => hF.eqOn_zero_of_preconnected_of_eventuallyEq_zero hΩc
    (hcub (mem_of_mem_nhds hz₀)) hev hx

end SemialgMoments.Families.OMin
