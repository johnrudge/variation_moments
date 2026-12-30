module

public import SemialgMoments.Families.TubeHalf

/-!
# The Leray tube decomposition, unconditionally

**`tubeHypAtW 𝔇 : TubeHypAtW 𝔇`** for every cube datum, hence **`lerayHyp 𝔇 : LerayHyp 𝔇`** (the
Leray residue formula at regular fibres) and

**`varInclusion_all_of_lift : (∀ n, LiftHyp n) → ∀ n, VarInclusion n`**.

Assembly: off the finite set of the controlled lift, split the null-homology near `F_s`
(`exists_near_cycle`), build the setup from two local trivialisations, apply `tube_core`, and
identify `Ap(X) - Am(X)` with the tube over `X` up to period-null chains (`per_half`).
-/

@[expose] public section
noncomputable section

open Set Filter Topology Metric MeasureTheory Complex

namespace SemialgMoments.ArithVar.VarN.TubeOps

open CubeDatum TrivChains LerayCalc LerayTube

variable {𝔇 : CubeDatum} {s : ℂ}

theorem mapDomain_eq_sum {p p' N : ℕ} (f : Cub p N → Cub p' N) (X : Chain p N) :
    Finsupp.mapDomain f X = ∑ c ∈ X.support, X c • Finsupp.single (f c) (1 : ℤ) := by
  rw [Finsupp.mapDomain, Finsupp.sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finsupp.smul_single_one]

theorem per_chain_sum {Z : Chain 𝔇.q 𝔇.N} (f : Cub 𝔇.q 𝔇.N → Cub (𝔇.q + 1) 𝔇.N) (s' : ℂ) :
    𝔇.per (∑ c ∈ Z.support, Z c • Finsupp.single (f c) (1 : ℤ)) s' =
      ∑ c ∈ Z.support, (Z c : ℂ) * ∫ x in cube (𝔇.q + 1), 𝔇.perDens (f c) s' x := by
  rw [per_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [per_zsmul, per_single]; simp

namespace TubeSetup

variable (S : TubeSetup 𝔇 s)

/-- The tube cube over a fibre cube. -/
def tcube (c : Cub 𝔇.q 𝔇.N) : Cub (𝔇.q + 1) 𝔇.N :=
  tubeCube 𝔇 (fun w x => S.T.φ w (c x)) s S.ρs

theorem Ap_eq (c : Cub 𝔇.q 𝔇.N) : prismCube S.Ap c = S.tcube c ∘ glin (1 / 2) 0 := by
  funext v
  simp only [prismCube, Ap, tcube, tubeCube, Function.comp_apply, glin, Fin.cons_zero,
    Fin.tail_cons, circ]
  congr 3; push_cast; ring

theorem Am_eq (c : Cub 𝔇.q 𝔇.N) : prismCube S.Am c = S.tcube c ∘ glin (-1 / 2) 1 := by
  funext v
  simp only [prismCube, Am, tcube, tubeCube, Function.comp_apply, glin, Fin.cons_zero,
    Fin.tail_cons, circ]
  congr 2
  have : 2 * ↑Real.pi * I * ((((-1 / 2 : ℝ) * v 0 + 1 : ℝ)) : ℂ) =
      -(↑(v 0) * ↑Real.pi) * I + 2 * Real.pi * I := by push_cast; ring
  rw [this, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

theorem contDiff_tcube {c : Cub 𝔇.q 𝔇.N} (hc : ContDiff ℝ (⊤ : ℕ∞) c) :
    ContDiff ℝ (⊤ : ℕ∞) (S.tcube c) := by
  have htail : ContDiff ℝ (⊤ : ℕ∞) fun v : Fin (𝔇.q + 1) → ℝ => Fin.tail v := by
    unfold Fin.tail; exact contDiff_pi.2 fun i => contDiff_apply ℝ ℝ i.succ
  refine S.T.smooth.comp (ContDiff.prodMk ?_ (hc.comp htail))
  exact contDiff_const.add (contDiff_const.mul (Complex.contDiff_exp.comp
    (contDiff_const.mul (ofRealCLM.contDiff.comp (contDiff_apply ℝ ℝ 0)))))

/-- **The arcs make the tube**, up to period-null chains. -/
theorem perNull_arcs {X : Chain 𝔇.q 𝔇.N} (hX : ∀ c ∈ X.support, ContDiff ℝ (⊤ : ℕ∞) c ∧
      ∀ x ∈ cube 𝔇.q, c x ∈ S.K' ∧ c x ∈ 𝔇.F s) :
    PerNull 𝔇 s (prism S.Ap X - prism S.Am X -
      ∑ c ∈ X.support, X c • Finsupp.single (S.tcube c) (1 : ℤ)) := by
  filter_upwards [ball_mem_nhds s S.ρs_pos] with s' hs'
  have hP : ∀ H : ℝ → (Fin 𝔇.N → ℂ) → Fin 𝔇.N → ℂ,
      prism H X = ∑ c ∈ X.support, X c • Finsupp.single (prismCube H c) (1 : ℤ) := fun H =>
    mapDomain_eq_sum (prismCube H) X
  rw [hP, hP, per_sub, per_sub, per_chain_sum, per_chain_sum, per_chain_sum,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_eq_zero fun c hc => ?_
  have hsm := S.contDiff_tcube (hX c hc).1
  have hcont : ContinuousOn (fun v => 𝔇.perDens (S.tcube c) s' v) (cube (𝔇.q + 1)) := by
    refine (FibLoc.continuousOn_perDens 𝔇 hsm s').mono fun v hv => ?_
    show MvPolynomial.eval (S.tcube c v) 𝔇.U ≠ s'
    have hx : Fin.tail v ∈ cube 𝔇.q := ⟨fun i => hv.1 i.succ, fun i => hv.2 i.succ⟩
    have hn : ‖(S.ρs : ℂ) * Complex.exp (2 * Real.pi * I * (v 0 : ℂ))‖ = S.ρs := by
      rw [norm_mul, show (2 * Real.pi * I * (v 0 : ℂ)) = ((2 * Real.pi * v 0 : ℝ) : ℂ) * I by
        push_cast; ring, Complex.norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_eq_abs,
        abs_of_pos S.ρs_pos]
    have h := (S.T_spec ((hX c hc).2 _ hx).1 ((hX c hc).2 _ hx).2 (hn.le.trans S.ρs_lt.le)).2.2
    simp only [tcube, tubeCube, circ]
    rw [h]
    intro he
    rw [mem_ball, Complex.dist_eq, ← he, add_sub_cancel_left, hn] at hs'
    exact lt_irrefl _ hs'
  rw [S.Ap_eq, S.Am_eq, ← mul_sub, ← mul_sub, per_half (hsm.differentiable (by simp)) hcont,
    sub_self, mul_zero]

end TubeSetup

/-- Shrinking the radius of a trivialisation. -/
def Triv.mono {r r' : ℝ} {K : Set (Fin 𝔇.N → ℂ)} (T : Triv 𝔇 s r K) (h : r' ≤ r) : Triv 𝔇 s r' K where
  φ := T.φ
  smooth := T.smooth
  id := T.id
  prop := fun a ha y hy => by
    obtain ⟨h1, h2, h3⟩ := T.prop a (ball_subset_ball h ha) y hy
    exact ⟨h1, h2, fun u hu => h3 u (ball_subset_ball h hu)⟩

open scoped Classical in
/-- **The Leray tube decomposition** (weak form), for every cube datum. -/
theorem tubeHypAtW (𝔇 : CubeDatum) : TubeHypAtW 𝔇 := by
  obtain ⟨E₁, hE₁, hC⟩ := WKOS.ctrlLiftHyp 𝔇
  obtain ⟨E₂, hE₂, hT⟩ := WKOS.locTrivHyp 𝔇
  refine ⟨E₁ ∪ E₂, hE₁.union hE₂, fun s hs Z hZ hav hb => ?_⟩
  rw [mem_union, not_or] at hs
  obtain ⟨r₁, hr₁, ⟨L⟩⟩ := hC s hs.1
  obtain ⟨r₂, hr₂, hTr⟩ := hT s hs.2
  set r := min r₁ r₂ with hr
  have hr0 : 0 < r := lt_min hr₁ hr₂
  obtain ⟨e, d, he, hd, hZe⟩ := hb
  obtain ⟨K, hKc, hKY, ρ₀, hρ₀, hnear⟩ :=
    exists_near_cycle hav (fun c hc => (hZ c hc).1) he hd hZe
  set ρ := min ρ₀ (r / 5) with hρdef
  have hρ : 0 < ρ := lt_min hρ₀ (by linarith)
  have hρr : 4 * ρ < r := by have := min_le_right ρ₀ (r / 5); linarith
  have mkTriv : ∀ K₀ : Set (Fin 𝔇.N → ℂ), IsCompact K₀ → K₀ ⊆ 𝔇.Y → Nonempty (Triv 𝔇 s r K₀) := by
    intro K₀ hK₀ hK₀Y
    obtain ⟨φ, hφ, hid, hprop⟩ := hTr K₀ hK₀ hK₀Y
    exact ⟨Triv.mono ⟨φ, hφ, hid, hprop⟩ (min_le_right _ _)⟩
  obtain ⟨P⟩ := mkTriv K hKc hKY
  set K' : Set (Fin 𝔇.N → ℂ) :=
    (fun p : ℂ × (Fin 𝔇.N → ℂ) => P.φ p.1 p.2) '' (closedBall s (2 * ρ) ×ˢ K) with hK'
  have hK'c : IsCompact K' := (isCompact_closedBall s _ |>.prod hKc).image P.smooth.continuous
  have hball : closedBall s (2 * ρ) ⊆ ball s r := closedBall_subset_ball (by linarith)
  have hK'Y : K' ⊆ 𝔇.Y := by
    rintro _ ⟨⟨a, y⟩, ⟨ha, hy⟩, rfl⟩
    exact (P.prop a (hball ha) y hy).1
  obtain ⟨T⟩ := mkTriv K' hK'c hK'Y
  let S : TubeSetup 𝔇 s :=
    { r := r, ρ := ρ, hρ := hρ, hρr := hρr, K := K, K' := K', P := P, T := T
      mapsK := fun a ha y hy => ⟨(a, y), ⟨ha, hy⟩, rfl⟩
      reg := fun y hy hd => ⟨L.ξ y, L.tangent y (L.cover y hy (by
          have := min_le_left r₁ r₂; linarith)),
        by rw [L.lift y (L.cover y hy (by have := min_le_left r₁ r₂; linarith))]; exact one_ne_zero⟩ }
  obtain ⟨W, hW, hZW⟩ := hnear ρ ⟨hρ, min_le_left _ _⟩ (ρ / 4) (by linarith)
  obtain ⟨X, hX, hXrel, hWX⟩ := S.tube_core hW
  -- the fibre family
  set ι := X.support with hι
  set eq := ι.equivFin with heq
  have hTs : ∀ w ∈ closedBall s S.ρs, ∀ c ∈ X.support, ∀ x ∈ cube 𝔇.q,
      T.φ w (c x) ∈ 𝔇.F w ∧ (c x ∈ 𝔇.D → T.φ w (c x) ∈ 𝔇.D) := by
    intro w hw c hc x hx
    have hw' : ‖w - s‖ ≤ S.ρ := by
      rw [mem_closedBall, Complex.dist_eq] at hw; exact hw.trans S.ρs_lt.le
    have h := S.T_spec ((hX c hc).2 x hx).1 ((hX c hc).2 x hx).2 hw'
    rw [add_sub_cancel] at h
    exact ⟨⟨h.1, h.2.2⟩, h.2.1⟩
  have hsum : ∀ w, (∑ j, X (eq.symm j : Cub 𝔇.q 𝔇.N) •
      Finsupp.single (fun x => T.φ w ((eq.symm j : Cub 𝔇.q 𝔇.N) x)) (1 : ℤ)) =
      push (T.φ w) X := by
    intro w
    rw [show push (T.φ w) X = Finsupp.mapDomain (fun c => T.φ w ∘ c) X from rfl,
      mapDomain_eq_sum, ← Finset.sum_coe_sort X.support]
    exact Fintype.sum_equiv eq.symm _ _ fun _ => rfl
  have hrelw : ∀ w ∈ closedBall s S.ρs, RelCycle 𝔇.q (push (T.φ w) X) (𝔇.D ∩ 𝔇.F w) :=
    fun w hw => relCycle_push' hXrel (T.smooth.comp (contDiff_const.prodMk contDiff_id))
      fun c hc x hx hD => ⟨(hTs w hw c hc x hx).2 hD, (hTs w hw c hc x hx).1⟩
  let Φ : 𝔇.FibFam s :=
    { m := ι.card
      coef := fun j => X (eq.symm j : Cub 𝔇.q 𝔇.N)
      Ψ := fun j w x => T.φ w ((eq.symm j : Cub 𝔇.q 𝔇.N) x)
      smooth := fun j => T.smooth.comp (contDiff_fst.prodMk
        ((hX _ (eq.symm j).2).1.comp contDiff_snd))
      mem := by
        filter_upwards [closedBall_mem_nhds s S.ρs_pos] with w hw j x hx
        exact (hTs w hw _ (eq.symm j).2 x hx).1
      cycle := by
        filter_upwards [closedBall_mem_nhds s S.ρs_pos] with w hw
        rw [hsum w]; exact hrelw w hw }
  refine ⟨Φ, S.ρs, S.ρs_pos, fun w hw => ⟨fun j x hx => (hTs w hw _ (eq.symm j).2 x hx).1, ?_⟩, ?_⟩
  · show RelCycle 𝔇.q (∑ j, X (eq.symm j : Cub 𝔇.q 𝔇.N) •
      Finsupp.single (fun x => T.φ w ((eq.symm j : Cub 𝔇.q 𝔇.N) x)) (1 : ℤ)) (𝔇.D ∩ 𝔇.F w)
    rw [hsum w]; exact hrelw w hw
  have htube : tube 𝔇 Φ s S.ρs = ∑ c ∈ X.support, X c • Finsupp.single (S.tcube c) (1 : ℤ) := by
    rw [tube, ← Finset.sum_coe_sort X.support]
    exact Fintype.sum_equiv eq.symm _ _ fun _ => rfl
  have hfin : TEq 𝔇 s (prism S.Ap X - prism S.Am X) (tube 𝔇 Φ s S.ρs) := by
    have h := TEq.of_perNull (S.perNull_arcs hX) (tube 𝔇 Φ s S.ρs)
    rw [htube, add_sub_cancel] at h
    rwa [htube]
  obtain ⟨e', d', z, he', hd', hz, hZ'⟩ := (hZW.trans hWX).trans hfin
  exact ⟨e', d', z, he', hd', hz, hZ'⟩

/-- **The Leray residue formula at regular fibres**, unconditionally. -/
theorem lerayHyp (𝔇 : CubeDatum) : LerayHyp 𝔇 := lerayHyp_of_tubeHypAtW (tubeHypAtW 𝔇)

/-- **The variation inclusion from the lift hypothesis alone.** -/
theorem varInclusion_all_of_lift (hL : ∀ n, LiftHyp n) : ∀ n, VarInclusion n :=
  varInclusion_all_of_lift_tubeW hL tubeHypAtW

end SemialgMoments.ArithVar.VarN.TubeOps
