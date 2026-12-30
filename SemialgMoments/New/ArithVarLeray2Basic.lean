module

public import SemialgMoments.New.ArithVarTwoChecks
public import SemialgMoments.New.ArithVarInclMass

/-!
# `Leray2`: its conclusion for the classes already handled

`Leray2Concl Δ` is the conclusion of the hypothesis `Leray2` for one germ `Δ` (the period
representation on an initial segment of the ray), so that `Leray2 ↔ ∀ Δ ∈ 𝒱_2, Leray2Concl Δ`
(`leray2_iff`, by `Iff.rfl`).

* `leray2Concl_of_inTwoPiI_one`: every `Δ ∈ 2πi ℐ_0` satisfies `Leray2Concl` (a semialgebraic
  germ `k = u + i v` is a sum of two periods of `dx` on the line `w = 0`, along the segments from
  `0` to `u(r)` and to `i v(r)`, whose end points are algebraic over `ℚ̄(r)`);
* restrictions of `Leray2` (named as such): `leray2_restrict_inV_one` (all of `𝒱_1`) and
  `leray2_restrict_polytopeClass` (pairs in `≤ 2` variables whose terms are of dimension `≤ 1`,
  planar `F(αx + βy)` terms, or polytope terms).
-/

@[expose] public section
noncomputable section

open Filter Topology Set Polynomial MeasureTheory unitInterval Problem26
open OAI.NumberTheory.Transcendence

namespace SemialgMoments.ArithVar.Two

open SemialgMoments.OneVar SemialgMoments.Monodromy SemialgMoments.ArithVar.Incl

/-- The conclusion of `Leray2` for one germ `Δ`. -/
def Leray2Concl (Δ : ℝ → ℂ) : Prop :=
  ∃ (P N D : KZ.Qbar[X][X][X]) (B : KZ.Qbar[X][X]) (m : ℕ) (n : Fin m → ℤ)
    (c : Fin m → ℝ → I → ℂ × ℂ) (E₀ E₁ : Fin m → KZ.Qbar[X][X]) (r₂ : ℝ),
    0 < r₂ ∧ FamOK P D B r₂ ∧ (∀ j, ChainOK P B (E₀ j) (E₁ j) r₂ (c j)) ∧
    ∀ r ∈ Ioc (0 : ℝ) r₂, Δ r = 2 * Real.pi * Complex.I * perSum P N D n c r

theorem leray2_iff : Leray2 ↔ ∀ Δ : ℝ → ℂ, InV 2 Δ → Leray2Concl Δ := Iff.rfl

/-- `Leray2Concl Δ` gives `Δ ∈ 2πi ℐ_1` (unconditionally). -/
theorem Leray2Concl.inTwoPiI {Δ : ℝ → ℂ} (h : Leray2Concl Δ) : InTwoPiI 2 Δ := by
  obtain ⟨P, N, D, B, m, n, c, E₀, E₁, r₂, hr₂, hfam, hc, hΔe⟩ := h
  exact inTwoPiI_two_of_periods n hr₂ hfam hc hΔe

/-! ## Algebraic relations over `ℚ̄` -/

/-- A polynomial in `ℂ[X][X]` with coefficients in `ℚ̄` comes from `ℚ̄[X][X]`. -/
theorem exists_qbar_of_qpoly2 {P : ℂ[X][X]} (hP0 : P ≠ 0) (hq : QPoly2 P) :
    ∃ Q : KZ.Qbar[X][X], Q ≠ 0 ∧ ∀ z w : ℂ, bev Q z w = (spec P z).eval w := by
  have hlift : P ∈ Polynomial.lifts (Polynomial.mapRingHom (algebraMap KZ.Qbar ℂ)) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    have : P.coeff n ∈ Polynomial.lifts (algebraMap KZ.Qbar ℂ) := by
      rw [Polynomial.lifts_iff_coeff_lifts]
      intro j
      exact ⟨⟨_, hq n j⟩, rfl⟩
    obtain ⟨q, hq'⟩ := (Polynomial.mem_lifts _).1 this
    exact ⟨q, by simpa using hq'⟩
  obtain ⟨Q, hQ⟩ := (Polynomial.mem_lifts _).1 hlift
  refine ⟨Q, ?_, fun z w => ?_⟩
  · rintro rfl
    apply hP0
    rw [← hQ]
    simp
  · rw [← hQ, bev, spec, Polynomial.map_map, Polynomial.eval_map]
    congr 1
    refine Polynomial.ringHom_ext (fun a => ?_) ?_ <;> simp

/-- A real semialgebraic function satisfies a nonzero algebraic relation over `ℚ̄`. -/
theorem exists_alg_qbar_real {u : ℝ → ℝ} (hu : Geo.SA ∅ u) :
    ∃ Q : KZ.Qbar[X][X], Q ≠ 0 ∧ ∀ r : ℝ, bev Q (r : ℂ) (u r) = 0 := by
  obtain ⟨P, hP0, hq, hroot⟩ := sa_algRel hu
  obtain ⟨Q, hQ0, hQ⟩ := exists_qbar_of_qpoly2 hP0 hq
  exact ⟨Q, hQ0, fun r => by rw [hQ]; exact hroot r⟩

/-- The constant `i ∈ ℚ̄`. -/
def iQ : KZ.Qbar := ⟨Complex.I, mem_algebraicClosure_iff.2 (Complex.isIntegral_I ℚ).isAlgebraic⟩

/-- Rotation of the root: `bev (rotI Q) r x = bev Q r (-i x)`. -/
def rotI (Q : KZ.Qbar[X][X]) : KZ.Qbar[X][X] := Q.comp (C (C (-iQ)) * X)

theorem bev_rotI (Q : KZ.Qbar[X][X]) (r x : ℂ) : bev (rotI Q) r x = bev Q r (-Complex.I * x) := by
  simp only [rotI, bev, Polynomial.eval₂_comp]
  congr 1
  simp [iQ]

theorem rotI_ne_zero {Q : KZ.Qbar[X][X]} (hQ : Q ≠ 0) : rotI Q ≠ 0 := by
  intro h
  rcases (Polynomial.comp_eq_zero_iff).1 h with h | ⟨-, h⟩
  · exact hQ h
  · have := congrArg (fun p => p.coeff 1) h
    have hi : (-iQ : KZ.Qbar) ≠ 0 := by
      intro h'
      have : ((-iQ : KZ.Qbar) : ℂ) = 0 := by rw [h']; rfl
      simp [iQ] at this
    simp at this
    exact hi (by simpa using this)

/-! ## Segments on the line `w = 0` -/

/-- The segment from `0` to `a r` on the curve `w = 0`. -/
def segL (a : ℝ → ℂ) (r : ℝ) (τ : I) : ℂ × ℂ := (((τ : ℝ) : ℂ) * a r, 0)

/-- The period of `dx` along the segment from `0` to `a` on the curve `w = 0` is `a`. -/
theorem per_segL (a : ℝ → ℂ) (r : ℝ) :
    per (spec3 X r) (Rfun 1 1 r) (segL a r) = a r := by
  have hR : ∀ x w, Rfun 1 1 r x w = 1 := fun x w => by simp [Rfun, ev3_one]
  have hder : ∀ τ : ℝ, HasDerivAt (fun τ : ℝ => (τ : ℂ) * a r) (a r) τ := fun τ => by
    have := ((hasDerivAt_id τ).ofReal_comp).mul_const (a r)
    simpa using this
  have hdf : deriv (fun τ : ℝ => (τ : ℂ) * a r) = fun _ => a r :=
    funext fun τ => (hder τ).deriv
  rw [per_eq_integral (fun τ : ℝ => (τ : ℂ) * a r) (fun _ => 0) (segL a r) (fun t => rfl)
    (by unfold segL; fun_prop)
    (fun t => ⟨regular_X r _, by simp [segL, spec3, spec]⟩)
    (fun t => by simp only [hR]; exact analyticAt_const) ∅
    (fun τ _ _ => by rw [hdf]; exact hder τ)
    (by rw [hdf]; simp only [hR]; exact intervalIntegrable_const)]
  rw [hdf]
  simp only [hR, one_mul, intervalIntegral.integral_const]
  simp

theorem famOK_line (r₂ : ℝ) : FamOK X 1 1 r₂ := by
  intro r _
  refine ⟨?_, fun x _ => ⟨regular_X r x, fun w _ => by rw [ev3_one]; exact one_ne_zero⟩⟩
  simp [specR]

theorem chainOK_segL {a : ℝ → ℂ} {E₁ : KZ.Qbar[X][X]} {r₂ : ℝ} (ha : ContinuousOn a (Ioc 0 r₂))
    (hE₁ : E₁ ≠ 0) (hroot : ∀ r ∈ Ioc (0 : ℝ) r₂, bev E₁ (r : ℂ) (a r) = 0) :
    ChainOK X 1 X E₁ r₂ (segL a) := by
  refine ⟨?_, fun r _ τ => ⟨by simp [segL, ev3_X], by rw [bev_one]; exact one_ne_zero⟩,
    X_ne_zero, hE₁, fun r hr => ⟨by simp [segL, bev_X], by simpa [segL] using hroot r hr⟩⟩
  unfold segL
  refine ContinuousOn.prodMk ?_ continuousOn_const
  refine ContinuousOn.mul (by fun_prop) ?_
  exact ha.comp continuousOn_fst fun q hq => hq.1

/-! ## `2πi ℐ_0` satisfies the conclusion of `Leray2` -/

/-- **Every `Δ ∈ 2πi ℐ_0` satisfies the conclusion of `Leray2`.** -/
theorem leray2Concl_of_inTwoPiI_one {Δ : ℝ → ℂ} (h : InTwoPiI 1 Δ) : Leray2Concl Δ := by
  obtain ⟨P, hP, hΔ⟩ := h
  obtain ⟨k, hk, hPk⟩ := (inI_zero_iff P).1 hP
  set u : ℝ → ℝ := fun r => (k r).re with hudef
  set v : ℝ → ℝ := fun r => (k r).im with hvdef
  have hu : Geo.SA ∅ u := by rw [hudef]; sadef
  have hv : Geo.SA ∅ v := by rw [hvdef]; sadef
  obtain ⟨Qu, hQu0, hQu⟩ := exists_alg_qbar_real hu
  obtain ⟨Qv, hQv0, hQv⟩ := exists_alg_qbar_real hv
  obtain ⟨ε, hε, hεe⟩ := eventually_Ioo_of_nhdsGT (hΔ.and hPk)
  obtain ⟨ε', hε', hε'ε, hav⟩ := exists_Ioo_avoid
    ((sa_continuousAt_finite hu).union (sa_continuousAt_finite hv)) hε
  set r₂ := ε' / 2 with hr₂
  have hr₂0 : 0 < r₂ := by positivity
  have hsub : ∀ r ∈ Ioc (0 : ℝ) r₂, r ∈ Ioo 0 ε' := fun r hr => ⟨hr.1, by linarith [hr.2]⟩
  have hcu : ∀ r ∈ Ioc (0 : ℝ) r₂, ContinuousAt u r ∧ ContinuousAt v r := fun r hr => by
    have := hav r (hsub r hr)
    simp only [mem_union, mem_ofPred_eq, not_or, not_not] at this
    exact this
  set a₀ : ℝ → ℂ := fun r => (u r : ℂ) with ha₀
  set a₁ : ℝ → ℂ := fun r => Complex.I * (v r : ℂ) with ha₁
  have hc₀ : ContinuousOn a₀ (Ioc 0 r₂) := fun r hr =>
    (Complex.continuous_ofReal.continuousAt.comp (hcu r hr).1).continuousWithinAt
  have hc₁ : ContinuousOn a₁ (Ioc 0 r₂) := fun r hr =>
    (continuousAt_const.mul
      (Complex.continuous_ofReal.continuousAt.comp (hcu r hr).2)).continuousWithinAt
  refine ⟨X, 1, 1, 1, 2, fun _ => 1, ![segL a₀, segL a₁], fun _ => X, ![Qu, rotI Qv], r₂, hr₂0,
    famOK_line r₂, ?_, ?_⟩
  · intro j
    fin_cases j
    · exact chainOK_segL hc₀ hQu0 fun r _ => hQu r
    · refine chainOK_segL hc₁ (rotI_ne_zero hQv0) fun r _ => ?_
      change bev (rotI Qv) (r : ℂ) (a₁ r) = 0
      rw [bev_rotI]
      have : -Complex.I * a₁ r = (v r : ℂ) := by
        simp only [ha₁, ← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]
      rw [this]
      exact hQv r
  · intro r hr
    obtain ⟨h1, h2⟩ := hεe r ⟨hr.1, by linarith [hr.2, hε'ε, (hsub r hr).2]⟩
    rw [h1, h2]
    simp only [perSum, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Int.cast_one, one_mul, per_segL, ha₀, ha₁]
    congr 1
    rw [mul_comm Complex.I]
    exact (Complex.re_add_im (k r)).symm

/-! ## Restrictions of `Leray2` -/

/-- **`Leray2` restricted to `𝒱_1`** (`𝒱_1 ⊆ 𝒱_2`): unconditional. -/
theorem leray2_restrict_inV_one (Δ : ℝ → ℂ) (h : InV 1 Δ) : Leray2Concl Δ :=
  leray2Concl_of_inTwoPiI_one (varInclusion_one Δ h)

/-- **`Leray2` restricted to the polytope class in `≤ 2` variables**: unconditional. -/
theorem leray2_restrict_polytopeClass (Δ : ℝ → ℂ)
    (h : ∃ P : SemialgPair, (∀ i, P.N i ≤ 2) ∧
      (∀ i, P.N i ≤ 1 ∨ Planar.PlanarTerm (P.f i) (P.g i) ∨
        Polytope.PolytopeTerm (P.f i) (P.g i)) ∧ VarOf P.moment Δ) :
    Leray2Concl Δ := by
  obtain ⟨P, -, hcl, hV⟩ := h
  exact leray2Concl_of_inTwoPiI_one (inTwoPiI_one_of_polytopeClass P hcl hV)

end SemialgMoments.ArithVar.Two
