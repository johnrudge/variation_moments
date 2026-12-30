module

public import SemialgMoments.New.ArithVarArcPerAlg
public import SemialgMoments.New.ArithVarLeraySys
public import SemialgMoments.New.ArithVarTwoPer
public import SemialgMoments.New.OneVarStructure
public import SemialgMoments.New.PolytopeGreen

/-!
# Arc–period decompositions for one-variable pairs (cross-check of `ArcPerDecomp`)

An arc decomposition with algebraic jumps (`OneVar.ArcDecompQ`, produced for every pair in
`≤ 1` variables by `OneVar.exists_arcDecompQ`) is an arc–period decomposition: an algebraic jump
`h(u)` (a root of `p_k(u, ·)`, `p_k` over `ℚ̄`) gives the germ `t ↦ t⁻¹ h(1/t)`, which is the
period of the form `dx / t` on the line `w = 0` along the segment from `x = 0` to `x = h(1/t)`;
the end points are roots of one squarefree polynomial `E(t, x)` over `ℚ̄` (the squarefree part of
`x · t^N ∏_k p_k(1/t, x)`, `exists_sqfree`), which has simple roots for all but finitely many `t`.

* `lineDatum c E`: the curve `w = 0`, the form `dx/t`, the points to avoid `c(t) = 0`, the end
  points `E(t, x) = 0`; `good_lineDatum`;
* `arcPer_lineDatum`: an `ArcData` arc with jumps in `p` is an `ArcPer` arc for `lineDatum c E`
  as soon as the zeros of `p(1/t, ·)` and `x = 0` are zeros of `E(t, ·)` where `c(t) ≠ 0`;
* `arcPerDecomp_of_arcDecompQ`: `ArcDecompQ → ArcPerDecomp` (same arcs, `R`, `S₀`, radius);
* `arcPerDecomp_of_le_one`: **every semialgebraic pair in `≤ 1` variables has an arc–period
  decomposition**;
* `arcPerDecomp_of_polytopeClass`: the same for pairs whose terms are of dimension `≤ 1`, planar
  terms `F(αx + βy)` (including complex observables with two-dimensional image such as `x + iy`),
  or polytope terms (via the Green reductions `Polytope.exists_oneVar_of_polytope`).
-/

@[expose] public section
noncomputable section

open Filter Topology Set Polynomial MeasureTheory unitInterval Problem26
open OAI.NumberTheory.Transcendence

namespace SemialgMoments.ArithVar.ArcPer

open SemialgMoments.OneVar SemialgMoments.Monodromy SemialgMoments.ArithVar.Leray
open SemialgMoments.ArithVar.Two

/-- The datum: the line `w = 0`, the form `dx/t`, points to avoid `c(t) = 0` (no point in the
`x`-line; `c` only removes parameters), end points `E(t, x) = 0`. -/
def lineDatum (c : KZ.Qbar[X]) (E : KZ.Qbar[X][X]) : PerDatum where
  P := X
  N := 1
  D := C (C X)
  B := C c
  E := E
  F := X

section Datum

variable (c : KZ.Qbar[X]) (E : KZ.Qbar[X][X])

/-- `c(z)`. -/
abbrev cev (z : ℂ) : ℂ := c.eval₂ (algebraMap KZ.Qbar ℂ) z

theorem lineP_eval (z x w : ℂ) : Two.evC (lineDatum c E).P ((z, x), w) = w := by
  simp [lineDatum, Two.evC, spec3C, spec]

theorem lineN_eval (z x w : ℂ) : Two.evC (lineDatum c E).N ((z, x), w) = 1 := by
  simp [lineDatum, Two.evC, spec3C, spec]

theorem lineD_eval (z x w : ℂ) : Two.evC (lineDatum c E).D ((z, x), w) = z := by
  simp [lineDatum, Two.evC, spec3C, spec]

theorem lineB_eval (z x : ℂ) : bev (lineDatum c E).B z x = cev c z := by
  simp [lineDatum, bev]

theorem lineF_eval (z x : ℂ) : bev (lineDatum c E).F z x = x := by simp [lineDatum, bev]

theorem line_spec3C_P (z : ℂ) : spec3C (lineDatum c E).P z = X := by simp [lineDatum, spec3C]

theorem rfun_line (z x w : ℂ) : RfunC (lineDatum c E).N (lineDatum c E).D z x w = 1 / z := by
  simp only [RfunC, lineN_eval, lineD_eval]

theorem regular_X_C' (x : ℂ) : x ∈ Regular (X : ℂ[X][X]) := by
  refine ⟨by simp, ?_⟩
  simpa [spec] using separable_X

theorem toC_X' : toC (X : KZ.Qbar[X][X]) = X := by simp [toC]

theorem cev_ne_zero_of_regular {z : ℂ} (h : z ∈ Regular (toC (C c))) : cev c z ≠ 0 := by
  have := h.1
  simpa [toC, eval_map] using this

theorem regular_toC_C {z : ℂ} (h : cev c z ≠ 0) : z ∈ Regular (toC (C c)) := by
  refine ⟨by simpa [toC, eval_map] using h, ?_⟩
  have e : spec (toC (C c)) z = C (cev c z) := by simp [toC, spec, eval_map]
  rw [e]
  exact (separable_C _).2 (Ne.isUnit h)

theorem good_lineDatum {z : ℂ} (hz : z ≠ 0) (hc : cev c z ≠ 0) (hE : z ∈ Regular (toC E)) :
    (lineDatum c E).Good z where
  regB := regular_toC_C c hc
  regE := hE
  disj := fun x hx => by rw [lineB_eval] at hx; exact absurd hx hc
  curve := fun x _ => by rw [line_spec3C_P]; exact regular_X_C' x
  pole := fun x w _ _ => by rw [lineD_eval]; exact hz
  regF := by simp only [lineDatum]; rw [toC_X']; exact regular_X_C' z
  endF := fun x w _ hP => by rw [lineP_eval] at hP; rw [lineF_eval, hP]

/-- The segment from `x = 0` to `x = e` on the line `w = 0`. -/
def seg0 (e : ℂ) (τ : I) : ℂ × ℂ := (((τ : ℝ) : ℂ) * e, 0)

/-- The period of `dx/z` along the segment from `0` to `e` is `e/z`. -/
theorem perC_seg0 (z e : ℂ) : perC (lineDatum c E) z (seg0 e) = e / z := by
  have hγ : Continuous (seg0 e) := by unfold seg0; fun_prop
  set Φ : I → ℂ → ℂ := fun _ x => x / z
  have hΦ : IsPrimAlong (spec3C (lineDatum c E).P z) (RfunC (lineDatum c E).N (lineDatum c E).D z)
      (seg0 e) Φ := by
    refine ⟨⟨fun τ => analyticAt_id.div_const,
      fun τ => Eventually.of_forall fun _ => EventuallyEq.rfl⟩, fun τ => ?_⟩
    refine Eventually.of_forall fun x => ?_
    rw [rfun_line]
    simpa [Φ, one_div] using (hasDerivAt_id x).div_const z
  unfold perC
  rw [per_eq' hγ hΦ]
  simp [Φ, seg0]

end Datum

/-- **An algebraic arc is a period arc.**  Let `(φ, ρ)` be an analytic arc whose jumps
`ρ/φ'` are roots of `p(φ, ·)`, `p = q` over `ℚ̄`.  If every root of `q(1/t, ·)` and the point
`x = 0` are roots of `E(t, ·)` whenever `t ≠ 0`, `c(t) ≠ 0`, then `(φ, ρ)` is an `ArcPer` arc for
`lineDatum c E`. -/
theorem arcPer_lineDatum {φ ρ : ℂ → ℂ} {a b : ℝ} {p : ℂ[X][X]} (H : ArcData φ ρ a b p)
    (hcrit : {x : ℝ | x ∈ Icc a b ∧ deriv φ (x : ℂ) = 0}.Finite)
    {q : KZ.Qbar[X][X]} (hq : ∀ z w, bev q z w = (spec p z).eval w)
    {c : KZ.Qbar[X]} {E : KZ.Qbar[X][X]}
    (hzero : ∀ z w, z ≠ 0 → cev c z ≠ 0 → bev q z⁻¹ w = 0 → bev E z w = 0)
    (hzero0 : ∀ z, z ≠ 0 → cev c z ≠ 0 → bev E z 0 = 0) :
    ArcPer (lineDatum c E) φ ρ a b where
  le := H.le
  analytic_φ := H.analytic_φ
  analytic_ρ := fun x hx => H.analytic_ρ x (Ioo_subset_Icc_self hx)
  int_ρ := (H.continuousOn_ρ le_rfl le_rfl).intervalIntegrable_of_Icc H.le
  crit := hcrit
  jump := by
    intro x hx hd hφ0 hgood
    have hxI : x ∈ Icc a b := Ioo_subset_Icc_self hx
    set t₀ : ℂ := (φ (x : ℂ))⁻¹ with ht₀
    have hc₀ : cev c t₀ ≠ 0 := cev_ne_zero_of_regular c hgood.regB
    have ht₀0 : t₀ ≠ 0 := inv_ne_zero hφ0
    -- the local inverse of `φ`
    have hs : HasStrictDerivAt φ (deriv φ (x : ℂ)) (x : ℂ) := (H.analytic_φ x hxI).hasStrictDerivAt
    set e := (hs.hasStrictFDerivAt_equiv hd).toOpenPartialHomeomorph φ with he
    have he_coe : (e : ℂ → ℂ) = φ := HasStrictFDerivAt.toOpenPartialHomeomorph_coe _
    have hxs : (x : ℂ) ∈ e.source := HasStrictFDerivAt.mem_toOpenPartialHomeomorph_source _
    -- a neighbourhood of `x` where everything is regular
    have hW : ∀ᶠ y in 𝓝 (x : ℂ), y ∈ e.source ∧ AnalyticAt ℂ ρ y ∧ AnalyticAt ℂ φ y ∧
        deriv φ y ≠ 0 ∧ (spec p (φ y)).eval (ρ y / deriv φ y) = 0 := by
      have h1 : ∀ᶠ y in 𝓝 (x : ℂ), y ∈ e.source := e.open_source.mem_nhds hxs
      have h4 : ∀ᶠ y in 𝓝 (x : ℂ), deriv φ y ≠ 0 :=
        (H.analytic_φ x hxI).deriv.continuousAt.eventually_ne hd
      exact h1.and ((H.analytic_ρ x hxI).eventually_analyticAt.and
        ((H.analytic_φ x hxI).eventually_analyticAt.and (h4.and (H.alg x hxI hd))))
    obtain ⟨W, hWsub, hWo, hxW⟩ := mem_nhds_iff.1 hW
    set V : Set ℂ := e.target ∩ e.symm ⁻¹' W with hV
    have hVo : IsOpen V := e.continuousOn_symm.isOpen_inter_preimage e.open_target hWo
    have hφx : φ (x : ℂ) ∈ V := by
      refine ⟨he_coe ▸ e.map_source hxs, ?_⟩
      change e.symm (φ (x : ℂ)) ∈ W
      rw [← he_coe, e.left_inv hxs]; exact hxW
    set ψ := e.symm
    set h : ℂ → ℂ := fun u => ρ (ψ u) / deriv φ (ψ u) with hh
    have hVinv : ∀ u ∈ V, φ (ψ u) = u := fun u hu => he_coe ▸ e.right_inv hu.1
    have hVW : ∀ u ∈ V, ψ u ∈ W := fun u hu => hu.2
    have hhc : ContinuousOn h V := by
      intro u hu
      have hψ : ContinuousAt ψ u := e.continuousOn_symm.continuousAt (e.open_target.mem_nhds hu.1)
      obtain ⟨-, hρ, hφa, hd', -⟩ := hWsub (hVW u hu)
      exact ((hρ.continuousAt.comp hψ).div (hφa.deriv.continuousAt.comp hψ) hd').continuousWithinAt
    have hroot : ∀ u ∈ V, bev q u (h u) = 0 := fun u hu => by
      obtain ⟨-, -, -, -, hal⟩ := hWsub (hVW u hu)
      rw [hq]
      simpa only [hh, hVinv u hu] using hal
    -- the parameter neighbourhood
    set U : Set ℂ := {z | z ≠ 0 ∧ z⁻¹ ∈ V ∧ cev c z ≠ 0} with hU
    have hcc : Continuous (cev c) := by
      have : (cev c) = fun z => (c.map (algebraMap KZ.Qbar ℂ)).eval z := by
        funext z; simp [cev, eval_map]
      rw [this]; exact Polynomial.continuous _
    have hUn : U ∈ 𝓝 t₀ := by
      refine inter_mem (isOpen_ne.mem_nhds ht₀0) (inter_mem ?_ (hcc.continuousAt.eventually_ne hc₀))
      refine (continuousAt_inv₀ ht₀0).preimage_mem_nhds ?_
      rw [ht₀, inv_inv]; exact hVo.mem_nhds hφx
    set γ : ℂ → I → ℂ × ℂ := fun z => seg0 (h z⁻¹) with hγ
    have hfam : IsFam (lineDatum c E) U γ := {
      cont := by
        have hhi : ContinuousOn (fun z => h z⁻¹) U :=
          hhc.comp (continuousOn_inv₀.mono fun z hz => hz.1) fun z hz => hz.2.1
        simp only [hγ, seg0]
        refine ContinuousOn.prodMk ?_ continuousOn_const
        exact (by fun_prop : Continuous fun q : ℂ × I => (((q.2 : ℝ) : ℂ))).continuousOn.mul
          (hhi.comp continuousOn_fst fun q hq => hq.1),
      curve := fun z _ τ => by rw [lineP_eval]; rfl,
      avoid := fun z hz τ => by rw [lineB_eval]; exact hz.2.2,
      end0 := fun z hz => by
        show bev E z ((((0 : I) : ℝ) : ℂ) * h z⁻¹) = 0
        simpa using hzero0 z hz.1 hz.2.2,
      end1 := fun z hz => by
        show bev E z ((((1 : I) : ℝ) : ℂ) * h z⁻¹) = 0
        simp only [Set.Icc.coe_one, Complex.ofReal_one, one_mul]
        exact hzero z _ hz.1 hz.2.2 (hroot _ hz.2.1) }
    refine ⟨fun u => twoPiI * h u, ?_, ?_⟩
    · refine (perSys_of_fam hUn hfam).congr ?_
      filter_upwards [hUn] with z hz
      simp only [hγ, perC_seg0]
      field_simp
    · have hleft : ∀ᶠ y in 𝓝 (x : ℂ), ψ (φ y) = y := by
        filter_upwards [e.open_source.mem_nhds hxs] with y hy
        rw [← he_coe]; exact e.left_inv hy
      filter_upwards [hleft] with y hy
      simp only [hh, hy]

/-- **One line datum for finitely many algebraic jump curves.**  For nonzero `p_k` over `ℚ̄`
there is a line datum, good off a finite set, for which every analytic arc with jumps in some
`p_k` is a period arc. -/
theorem exists_lineDatum {K : ℕ} {p : Fin K → ℂ[X][X]} (hp0 : ∀ k, p k ≠ 0)
    (hpq : ∀ k, QPoly2 (p k)) :
    ∃ (c : KZ.Qbar[X]) (E : KZ.Qbar[X][X]), {z | ¬ (lineDatum c E).Good z}.Finite ∧
      ∀ k {φ ρ : ℂ → ℂ} {a b : ℝ}, ArcData φ ρ a b (p k) →
        {x : ℝ | x ∈ Icc a b ∧ deriv φ (x : ℂ) = 0}.Finite → ArcPer (lineDatum c E) φ ρ a b := by
  classical
  have hq : ∀ k, ∃ q : KZ.Qbar[X][X], q ≠ 0 ∧ ∀ z w : ℂ, bev q z w = (spec (p k) z).eval w :=
    fun k => exists_qbar_of_qpoly2 (hp0 k) (hpq k)
  choose q hq0 hqe using hq
  set P₁ : KZ.Qbar[X][X] := ∏ k, q k with hP₁
  have hP₁0 : P₁ ≠ 0 := Finset.prod_ne_zero_iff.2 fun k _ => hq0 k
  set N := degT P₁
  set P₀ : KZ.Qbar[X][X] := X * reflW N P₁ with hP₀
  have hP₀0 : P₀ ≠ 0 := mul_ne_zero X_ne_zero (reflW_ne_zero hP₁0)
  obtain ⟨E, c, -, hc0, ⟨A, B, Dd, hDd, hbez⟩, n, A', hrel⟩ := exists_sqfree P₀ hP₀0
  have hP₀ev : ∀ z w, z ≠ 0 → bev P₀ z w = w * (z ^ N * bev P₁ z⁻¹ w) := fun z w hz => by
    rw [hP₀, bev_mul, bev_reflW (natDegree_coeff_le_degT P₁) hz, show bev X z w = w by simp [bev]]
  have hzero : ∀ k z w, z ≠ 0 → cev c z ≠ 0 → bev (q k) z⁻¹ w = 0 → bev E z w = 0 := by
    intro k z w hz hc h0
    refine bev_eq_zero_of_rel hrel ?_ hc
    rw [hP₀ev z w hz]
    have : bev P₁ z⁻¹ w = 0 := by
      rw [hP₁]
      have e : ∀ s : Finset (Fin K), bev (∏ k ∈ s, q k) z⁻¹ w = ∏ k ∈ s, bev (q k) z⁻¹ w := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp [bev]
        | insert j s hj ih => rw [Finset.prod_insert hj, Finset.prod_insert hj, bev_mul, ih]
      rw [e]
      exact Finset.prod_eq_zero (Finset.mem_univ k) h0
    rw [this]; ring
  have hzero0 : ∀ z, z ≠ 0 → cev c z ≠ 0 → bev E z 0 = 0 := fun z hz hc =>
    bev_eq_zero_of_rel hrel (by rw [hP₀ev z 0 hz]; ring) hc
  refine ⟨c, E, ?_, fun k φ ρ a b H hcrit => arcPer_lineDatum H hcrit (hqe k) (hzero k) hzero0⟩
  have hcf : {z : ℂ | cev c z = 0}.Finite := by
    have hcm : c.map (algebraMap KZ.Qbar ℂ) ≠ 0 :=
      (Polynomial.map_ne_zero_iff (algebraMap KZ.Qbar ℂ).injective).2 hc0
    refine (Polynomial.finite_setOfPred_isRoot hcm).subset fun z hz => ?_
    simpa [cev, IsRoot, eval_map] using hz
  refine (((Set.finite_singleton (0 : ℂ)).union (finite_compl_regular_toC hDd hbez)).union
    hcf).subset fun z hz => ?_
  by_contra hz'
  simp only [mem_union, mem_singleton_iff, mem_compl_iff, mem_ofPred_eq, not_or, not_not] at hz'
  exact hz (good_lineDatum c E hz'.1.1 hz'.2 hz'.1.2)

/-- **Arc–period decomposition from analytic arcs with algebraic jumps** (no regularity of the
jump curves beyond `p_k ≠ 0` is needed). -/
theorem arcPerDecomp_of_arcs {M : ℕ → ℂ} {r : ℝ} {K : ℕ} {φ ρ : Fin K → ℂ → ℂ}
    {a b : Fin K → ℝ} {p : Fin K → ℂ[X][X]} {R : ℂ → ℂ} {S₀ : Set ℂ} (hr : 0 < r)
    (hA : ∀ k, ArcData (φ k) (ρ k) (a k) (b k) (p k)) (hp0 : ∀ k, p k ≠ 0)
    (hpq : ∀ k, QPoly2 (p k))
    (hcrit : ∀ k, {x : ℝ | x ∈ Icc (a k) (b k) ∧ deriv (φ k) (x : ℂ) = 0}.Finite)
    (hS₀ : S₀.Finite) (hR : ∀ t, t ∉ S₀ → AnalyticAt ℂ R t)
    (hsum : ∀ t : ℂ, ‖t‖ < r →
      HasSum (fun m => M m * t ^ m) (R t + ∑ k, momGen (φ k) (ρ k) (a k) (b k) t)) :
    ∃ 𝒟 : PerDatum, ArcPerDecomp M 𝒟 r φ ρ a b R S₀ := by
  obtain ⟨c, E, hgood, harc⟩ := exists_lineDatum hp0 hpq
  exact ⟨lineDatum c E, hr, fun k => harc k (hA k) (hcrit k), hgood, hS₀, hR, hsum⟩

/-- **From algebraic arc decompositions to arc–period decompositions.** -/
theorem arcPerDecomp_of_arcDecompQ {M : ℕ → ℂ} {r : ℝ} {K : ℕ} {φ ρ : Fin K → ℂ → ℂ}
    {a b : Fin K → ℝ} {p : Fin K → ℂ[X][X]} {R : ℂ → ℂ} {S₀ : Set ℂ}
    (D : ArcDecompQ M r φ ρ a b p R S₀) : ∃ 𝒟 : PerDatum, ArcPerDecomp M 𝒟 r φ ρ a b R S₀ := by
  have hp0 : ∀ k, p k ≠ 0 := fun k h0 => by
    obtain ⟨z, hz⟩ := (D.decomp.reg k).infinite_compl.nonempty
    rw [compl_compl] at hz
    have := hz.1
    simp [h0] at this
  refine arcPerDecomp_of_arcs D.decomp.pos D.decomp.arcData hp0 D.qbar D.decomp.crit D.decomp.fin
    D.decomp.analytic_R fun t ht => ?_
  have := (D.decomp.summable t ht).hasSum
  rw [← D.decomp.sum_eq t ht]
  exact this

/-- **Every semialgebraic pair in `≤ 1` variables has an arc–period decomposition.** -/
theorem arcPerDecomp_of_le_one (P : SemialgPair) (h : ∀ i, P.N i ≤ 1) :
    ∃ (𝒟 : PerDatum) (r : ℝ) (K : ℕ) (φ ρ : Fin K → ℂ → ℂ) (a b : Fin K → ℝ) (R : ℂ → ℂ)
      (S₀ : Set ℂ), ArcPerDecomp P.moment 𝒟 r φ ρ a b R S₀ := by
  obtain ⟨r, K, φ, ρ, a, b, p, R, S₀, D⟩ := OneVar.exists_arcDecompQ P h
  obtain ⟨𝒟, h𝒟⟩ := arcPerDecomp_of_arcDecompQ D
  exact ⟨𝒟, r, K, φ, ρ, a, b, R, S₀, h𝒟⟩

/-- **`ArcPerDecomp2` restricted to the polytope class**: pairs in `≤ 2` variables (or any
dimension) whose terms are of dimension `≤ 1`, planar terms `F(αx + βy) · 1_Ω P` (e.g. the
complex observable `x + iy` on a planar domain, with two-dimensional image), or polytope terms. -/
theorem arcPerDecomp_of_polytopeClass (P : SemialgPair)
    (h : ∀ i, P.N i ≤ 1 ∨ Planar.PlanarTerm (P.f i) (P.g i) ∨
      Polytope.PolytopeTerm (P.f i) (P.g i)) :
    ∃ (𝒟 : PerDatum) (r : ℝ) (K : ℕ) (φ ρ : Fin K → ℂ → ℂ) (a b : Fin K → ℝ) (R : ℂ → ℂ)
      (S₀ : Set ℂ), ArcPerDecomp P.moment 𝒟 r φ ρ a b R S₀ := by
  obtain ⟨P₁, hN, hmom⟩ := Polytope.exists_oneVar_of_polytope P h
  rw [← hmom]
  exact arcPerDecomp_of_le_one P₁ hN

end SemialgMoments.ArithVar.ArcPer
