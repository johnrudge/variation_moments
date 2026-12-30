module

public import SemialgMoments.New.ArithVarNRayOneTriv
public import SemialgMoments.New.ArithVarNTransportMain

/-!
# `RayFibHyp` for `q = 1` from a plane model of the fibre periods

**Hypothesis `PlaneRepHyp 𝔇`** (pointwise, one fibre at a time): there are an algebraic family
of plane curves `P(r, x, w) = 0` over `ℚ̄` with a form `R = N/D` and a discriminant-type
polynomial `B` (`FamOK P D B r₂`), an end-point polynomial `E` (regular, i.e. with simple roots
and nonvanishing leading coefficient, on `(0, r₂]`) and an algebraic base point `x₀` (off the
zeros of `B`), such that for each `r ∈ (0, r₂]` **every** fibre period at `s = 1/r` is, after
multiplication by `r⁻¹`, an integral combination of periods `∫_c R_r dx` over paths `c` at `r`
on the curve, avoiding the zeros of `B(r, ·)`, from `x₀` to zeros of `E(r, ·)`.

No continuity in `r` of the paths or of the combination is assumed: the paths at different `r`
are related here, by the trivialisation of the configuration (`exists_config_triv`), the
transport of a path to a coded polygon at a base point (`transport_point`), the countability of
the codes, the Baire category theorem (`exists_eventually_zero`), and the real-analyticity of
the periods of the transported families (`per_analytic`) with the identity theorem
(`eq_zero_of_local`).

* `rayFibHyp_of_planeRep : 𝔇.q = 1 → FibLocSysHyp 𝔇 → PlaneRepHyp 𝔇 → RayFibHyp 𝔇`;
* `transportHyp_two_of_planeRep`: `TransportHyp 2` from `FibLocSysHyp` for `q ≤ 1` and
  `PlaneRepHyp` for `q = 1`.
-/

@[expose] public section
noncomputable section

open Filter Topology Set Metric MeasureTheory Polynomial unitInterval
open OAI.NumberTheory.Transcendence Problem26

namespace SemialgMoments.ArithVar.VarN.RayOne

open SemialgMoments.OneVar SemialgMoments.Monodromy SemialgMoments.ArithVar.Incl
open SemialgMoments.ArithVar.Two CubeDatum

/-! ## The identity theorem on an interval -/

/-- A function on an open interval which is near every point the restriction of a holomorphic
function, and vanishes near one point, vanishes on the interval. -/
theorem eq_zero_of_local {F : ℝ → ℂ} {a b : ℝ}
    (hloc : ∀ r ∈ Ioo a b, ∃ Q : ℂ → ℂ, AnalyticAt ℂ Q r ∧ ∀ᶠ r' : ℝ in 𝓝 r, F r' = Q r')
    {r₀ : ℝ} (hr₀ : r₀ ∈ Ioo a b) (h0 : ∀ᶠ r in 𝓝 r₀, F r = 0) : ∀ r ∈ Ioo a b, F r = 0 := by
  set u : Set ℝ := {r | ∀ᶠ r' in 𝓝 r, F r' = 0} with hu
  have huo : IsOpen u := isOpen_setOfPred_eventually_nhds
  have hsub : Ioo a b ⊆ u := by
    refine isPreconnected_Ioo.subset_of_closure_inter_subset huo ⟨r₀, hr₀, h0⟩ ?_
    rintro r ⟨hrc, hr⟩
    by_contra hru
    obtain ⟨Q, hQ, hFQ⟩ := hloc r hr
    rcases hQ.eventually_eq_zero_or_eventually_ne_zero with hz | hne
    · apply hru
      have hz' : ∀ᶠ x : ℝ in 𝓝 r, Q x = 0 := (Complex.continuous_ofReal.tendsto r).eventually hz
      filter_upwards [hz', hFQ] with x h1 h2
      rw [h2, h1]
    · have ht : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[≠] r) (𝓝[≠] (r : ℂ)) :=
        Complex.continuous_ofReal.continuousWithinAt.tendsto_nhdsWithin
          fun x hx => fun h => hx (Complex.ofReal_injective h)
      have hne' : ∀ᶠ x : ℝ in 𝓝[≠] r, F x ≠ 0 := by
        filter_upwards [ht.eventually hne, nhdsWithin_le_nhds hFQ] with x h1 h2
        rw [h2]; exact h1
      have hfreq : ∃ᶠ x in 𝓝 r, x ∈ u := mem_closure_iff_frequently.1 hrc
      have hfreq' : ∃ᶠ x : ℝ in 𝓝[≠] r, F x = 0 := by
        rw [frequently_nhdsWithin_iff]
        refine hfreq.mono fun x hx => ⟨hx.self_of_nhds, fun h => hru ?_⟩
        rw [mem_singleton_iff] at h
        rwa [← h]
      obtain ⟨x, h1, h2⟩ := (hne'.and_frequently hfreq').exists
      exact h1 h2
  exact fun r hr => (hsub hr).self_of_nhds

/-! ## Baire -/

/-- **Baire.**  If countably many continuous functions on `[a, b]` have, at each point, one of
them vanishing there, then one of them vanishes near some point of `(a, b)`. -/
theorem exists_eventually_zero {ι : Type*} [Countable ι] {F : ι → ℝ → ℂ} {a b : ℝ} (hab : a < b)
    (hc : ∀ i, ContinuousOn (F i) (Icc a b)) (hcov : ∀ r ∈ Icc a b, ∃ i, F i r = 0) :
    ∃ i, ∃ r₀ ∈ Ioo a b, ∀ᶠ r in 𝓝 r₀, F i r = 0 := by
  set S : Option (Option ι) → Set ℝ := fun o => match o with
    | none => Iic a
    | some none => Ici b
    | some (some i) => Icc a b ∩ F i ⁻¹' {0} with hS
  have hSc : ∀ o, IsClosed (S o) := by
    rintro (_ | _ | i)
    · exact isClosed_Iic
    · exact isClosed_Ici
    · exact (hc i).preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  have hU : ⋃ o, S o = univ := by
    refine eq_univ_of_forall fun r => mem_iUnion.2 ?_
    rcases le_or_gt r a with h | h
    · exact ⟨none, h⟩
    rcases le_or_gt b r with h' | h'
    · exact ⟨some none, h'⟩
    obtain ⟨i, hi⟩ := hcov r ⟨h.le, h'.le⟩
    exact ⟨some (some i), ⟨h.le, h'.le⟩, hi⟩
  have hd := dense_iUnion_interior_of_closed hSc hU
  obtain ⟨x, hx2, hx1⟩ := hd.inter_open_nonempty (Ioo a b) isOpen_Ioo (nonempty_Ioo.2 hab)
  obtain ⟨o, ho⟩ := mem_iUnion.1 hx1
  rcases o with _ | _ | i
  · have h' : x ≤ a := interior_subset (s := S none) ho
    exact absurd h' (not_le.2 hx2.1)
  · have h' : b ≤ x := interior_subset (s := S (some none)) ho
    exact absurd h' (not_le.2 hx2.2)
  · refine ⟨i, x, hx2, ?_⟩
    filter_upwards [mem_interior_iff_mem_nhds.1 ho] with r hr using hr.2


/-! ## The hypothesis -/

/-- `E ∈ ℚ̄[r][x]` as a polynomial `ℂ[X][X]`. -/
def Ec (E : KZ.Qbar[X][X]) : ℂ[X][X] := E.map (Polynomial.mapRingHom (algebraMap KZ.Qbar ℂ))

theorem specR_ne_zero_of_regular {E : KZ.Qbar[X][X]} {r : ℝ} (h : (r : ℂ) ∈ Regular (Ec E)) :
    specR E r ≠ 0 := by
  intro h0
  apply spec_ne_zero h.1
  refine Polynomial.funext fun w => ?_
  rw [Ec, Two.spec_map_eval, ← eval_specR, h0]

/-- **Hypothesis: a plane model of the fibre periods along the ray** (for `q = 1`).  See the
module docstring. -/
def PlaneRepHyp (𝔇 : CubeDatum) : Prop :=
  ∃ (P N D : KZ.Qbar[X][X][X]) (B E : KZ.Qbar[X][X]) (x₀ : KZ.Qbar) (r₂ : ℝ),
    0 < r₂ ∧ FamOK P D B r₂ ∧
    (∀ r ∈ Ioc (0 : ℝ) r₂, bev B (r : ℂ) (x₀ : ℂ) ≠ 0 ∧ (r : ℂ) ∈ Regular (Ec E)) ∧
    ∀ r ∈ Ioc (0 : ℝ) r₂, ∀ Φ : 𝔇.FibFam ((r : ℂ)⁻¹),
      ∃ (m : ℕ) (n : Fin m → ℤ) (c : Fin m → I → ℂ × ℂ),
        (∀ j, Continuous (c j) ∧
          (∀ τ, ev3 P r (c j τ).1 (c j τ).2 = 0 ∧ bev B (r : ℂ) (c j τ).1 ≠ 0) ∧
          (c j 0).1 = x₀ ∧ bev E (r : ℂ) (c j 1).1 = 0) ∧
        (r : ℂ)⁻¹ * 𝔇.fibPer Φ (r : ℂ)⁻¹ =
          ∑ j, (n j : ℂ) * per (spec3 P r) (Rfun N D r) (c j)

/-! ## Values of the continued germ along the ray -/

/-- Under `FibLocSysHyp`, a germ `g` as in `RayFibHyp` is at every point `x` of `(0, x₁]` equal to
`x⁻¹ · 2πi` times a fibre period at `1/x`. -/
theorem ray_values {𝔇 : CubeDatum} {EL : Set ℂ} (hELf : EL.Finite) (hBL : BranchSys ELᶜ 𝔇.Afib)
    {x₁ : ℝ} {g a : ℂ → ℂ} (hx₁ : 0 < x₁) (hE : ∀ x : ℝ, 0 < x → x ≤ x₁ → (x : ℂ)⁻¹ ∉ EL)
    (ha : 𝔇.Afib (x₁ : ℂ)⁻¹ a) (hg : g =ᶠ[𝓝 (x₁ : ℂ)] (fun z => z⁻¹ * a z⁻¹))
    (han : ∀ x : ℝ, 0 < x → x ≤ x₁ → AnalyticAt ℂ g x) :
    ∀ x : ℝ, 0 < x → x ≤ x₁ → ∃ Φ : 𝔇.FibFam ((x : ℂ)⁻¹),
      g x = (x : ℂ)⁻¹ * (2 * Real.pi * Complex.I * 𝔇.fibPer Φ (x : ℂ)⁻¹) := by
  set Ω : Set ℂ := {t | t ≠ 0 ∧ t⁻¹ ∉ EL} with hΩ
  have hΩfin : Ωᶜ.Finite := by
    refine ((finite_singleton (0 : ℂ)).union (finite_inv_preimage hELf)).subset ?_
    intro t ht
    simp only [hΩ, mem_compl_iff, Set.mem_ofPred_eq, not_and_or, not_not] at ht
    rcases ht with h | h
    · exact Or.inl h
    · exact Or.inr h
  have hBt : BranchSys Ω (tA1 𝔇) :=
    tA1_branchSys hBL (isOpen_of_finite_compl hΩfin) fun t ht => ⟨ht.1, ht.2⟩
  have hmem : ∀ x : ℝ, 0 < x → x ≤ x₁ → (x : ℂ) ∈ Ω := fun x hx hx' =>
    ⟨Complex.ofReal_ne_zero.2 hx.ne', hE x hx hx'⟩
  intro x hx hx'
  have h1 : tA1 𝔇 x₁ g := ⟨a, ha, hg⟩
  obtain ⟨a', ⟨Φ, hΦ⟩, hga⟩ := branch_of_segment hBt hΩfin hx' (hmem x₁ hx₁ le_rfl)
    (hmem x hx hx') (fun y hy hy' => han y (hx.trans_le hy) hy') h1
  exact ⟨Φ, by rw [hga.self_of_nhds]; simp only; rw [hΦ.self_of_nhds]⟩


/-! ## The main theorem -/

/-- Codes of transported polygons: (sheet `m` over `x₀`, end-point index `k`, inner Gaussian
rational vertices `l`). -/
abbrev Code := ℕ × ℕ × List (ℚ × ℚ)

theorem bev_X_sub_C_C (x₀ : KZ.Qbar) (z : ℂ) : bev (X - C (C x₀)) z (x₀ : ℂ) = 0 := by
  simp [bev]

/-- **`RayFibHyp` for `q = 1`** from `FibLocSysHyp` and the plane model `PlaneRepHyp`. -/
theorem rayFibHyp_of_planeRep (𝔇 : CubeDatum) (hq : 𝔇.q = 1) (hL : FibLocSysHyp 𝔇)
    (hP : PlaneRepHyp 𝔇) : RayFibHyp 𝔇 := by
  classical
  obtain ⟨EL, hELf, hBL⟩ := hL
  refine ⟨EL, hELf, fun x₁ g a hx₁ hE ha hg han => ?_⟩
  have hval := ray_values hELf hBL hx₁ hE ha hg han
  obtain ⟨P, N, D, B, E, x₀, r₂, hr₂, hfam, hBE, hrep⟩ := hP
  set r₃ := min r₂ x₁ with hr₃
  have hr₃0 : 0 < r₃ := lt_min hr₂ hx₁
  have hr₃2 : r₃ ≤ r₂ := min_le_left _ _
  have hr₃1 : r₃ ≤ x₁ := min_le_right _ _
  have hmono : ∀ r ∈ Ioc (0 : ℝ) r₃, r ∈ Ioc 0 r₂ := fun r hr => ⟨hr.1, hr.2.trans hr₃2⟩
  have hfam₃ : FamOK P D B r₃ := fun r hr => hfam r (hmono r hr)
  obtain ⟨ε, rs, h, hinv, ME, M₀, hε, hεr, hrs, hrsε, hhc, hinvc, hhinv, -, hfix, hB, hrootE,
    hEc, hsigE, hroot0, h0c⟩ := exists_config_triv hr₃0 hfam₃
      (fun r hr => specR_ne_zero_of_regular (hBE r (hmono r hr)).2)
      (fun r hr => (hBE r (hmono r hr)).1)
  have hrsI : rs ∈ Ioo 0 ε := ⟨hrs, hrsε⟩
  have hIoc : ∀ r ∈ Ioo 0 ε, r ∈ Ioc 0 r₃ := fun r hr => ⟨hr.1, (hr.2.trans_le hεr).le⟩
  -- the codes and their families
  set poly : Code → ℝ → ℂ := fun κ =>
    polyPath (κ.2.2.length + 1) (vtx x₀ (sigma E κ.2.1 rs) κ.2.2) with hpoly
  set Adm : Code → Prop := fun κ => κ.1 < M₀ ∧ κ.2.1 < ME ∧
    ∀ τ ∈ Icc (0 : ℝ) 1, bev B (rs : ℂ) (poly κ τ) ≠ 0 with hAdm
  have hpoly0 : ∀ κ, poly κ 0 = x₀ := fun κ => by simp [hpoly, polyPath_zero, vtx]
  have hpoly1 : ∀ κ, poly κ 1 = sigma E κ.2.1 rs := fun κ => by
    simp only [hpoly]; rw [polyPath_one _ _ (Nat.succ_pos _)]; simp [vtx]
  have hpolyc : ∀ κ, Continuous (poly κ) := fun κ => continuous_polyPath _ _
  have hfamex : ∀ κ, Adm κ → ∃ c : ℝ → I → ℂ × ℂ,
      ContinuousOn (fun q : ℝ × I => c q.1 q.2) (Ioo 0 ε ×ˢ univ) ∧
      (∀ r ∈ Ioo 0 ε, ∀ τ : I, (c r τ).1 = h r (poly κ τ) ∧ ev3 P r (c r τ).1 (c r τ).2 = 0) ∧
      ∀ r ∈ Ioo 0 ε, (c r 0).2 = sigma (Pat P x₀) κ.1 r := fun κ hκ =>
    exists_family hfam₃ hεr hhc hfix hB (hpolyc κ) (hpoly0 κ) hκ.2.2 (h0c κ.1 hκ.1)
      (fun r hr => (hroot0 r hr _).2 ⟨κ.1, hκ.1, rfl⟩)
  choose! cf hcfc hcf1 hcf0 using hfamex
  set perT : Code → ℝ → ℂ := fun κ r =>
    if Adm κ then per (spec3 P r) (Rfun N D r) (cf κ r) else 0 with hperT
  have hBne : ∀ κ, Adm κ → ∀ r ∈ Ioo 0 ε, ∀ τ : I, bev B (r : ℂ) (cf κ r τ).1 ≠ 0 := by
    intro κ hA r hr τ
    rw [(hcf1 κ hA r hr τ).1, Ne, hB r hr]; exact hA.2.2 τ τ.2
  have hend0 : ∀ κ, Adm κ → ∀ r ∈ Ioo 0 ε, (cf κ r 0).1 = x₀ := by
    intro κ hA r hr
    rw [(hcf1 κ hA r hr 0).1, Set.Icc.coe_zero, hpoly0, hfix r hr]
  have hend1 : ∀ κ, Adm κ → ∀ r ∈ Ioo 0 ε, (cf κ r 1).1 = sigma E κ.2.1 r := by
    intro κ hA r hr
    rw [(hcf1 κ hA r hr 1).1, Set.Icc.coe_one, hpoly1, hsigE r hr _ hA.2.1]
  -- (1) every path at `r` has the period of a coded family
  have hF1 : ∀ r ∈ Ioo 0 ε, ∀ γ : I → ℂ × ℂ, Continuous γ →
      (∀ τ, ev3 P r (γ τ).1 (γ τ).2 = 0 ∧ bev B (r : ℂ) (γ τ).1 ≠ 0) →
      (γ 0).1 = x₀ → bev E (r : ℂ) (γ 1).1 = 0 →
      ∃ κ, per (spec3 P r) (Rfun N D r) γ = perT κ r := by
    intro r hr γ hγ hon h0 h1
    obtain ⟨k, l, hk, hlB, hper⟩ := transport_point (N := N) hfam₃ hεr hrsI hhc hinvc hhinv hfix
      hB hrootE hsigE hr hγ hon h0 h1
    have hw : ev3 P r (x₀ : ℂ) (γ 0).2 = 0 := by rw [← h0]; exact (hon 0).1
    obtain ⟨m, hm, hme⟩ := (hroot0 r hr _).1 hw
    have hA : Adm (m, k, l) := ⟨hm, hk, hlB⟩
    refine ⟨(m, k, l), ?_⟩
    have hcr : Continuous (cf (m, k, l) r) :=
      (hcfc _ hA).comp_continuous (f := fun t : I => (r, t)) (by fun_prop)
        fun _ => ⟨hr, mem_univ _⟩
    have e : (fun t : I => (h r (polyPath (l.length + 1) (vtx x₀ (sigma E k rs) l) t),
        (cf (m, k, l) r t).2)) = cf (m, k, l) r := by
      funext t; exact Prod.ext (hcf1 _ hA r hr t).1.symm rfl
    have hθr : ∀ t : I, ev3 P r (h r (polyPath (l.length + 1) (vtx x₀ (sigma E k rs) l) t))
        (cf (m, k, l) r t).2 = 0 := fun t => by
      have := (hcf1 _ hA r hr t).2
      rw [(hcf1 _ hA r hr t).1] at this
      exact this
    have hθ0 : (cf (m, k, l) r 0).2 = (γ 0).2 := by rw [hcf0 _ hA r hr, hme]
    simp only [hperT, ite_eq_left hA]
    rw [hper (fun t => (cf (m, k, l) r t).2) hcr.snd hθr hθ0, e]
  -- (2) the periods of the coded families are real-analytic
  have hF2 : ∀ κ, ∀ r₀ ∈ Ioo 0 ε, ∃ Q : ℂ → ℂ, AnalyticAt ℂ Q r₀ ∧
      ∀ᶠ r : ℝ in 𝓝 r₀, perT κ r = Q r := by
    intro κ r₀ hr₀
    by_cases hA : Adm κ
    swap
    · exact ⟨fun _ => 0, analyticAt_const, Eventually.of_forall fun r => by
        simp [hperT, ite_eq_right hA]⟩
    have hon : ∀ r ∈ Ioo 0 ε, ∀ τ, (cf κ r τ).1 ∈ Regular (spec3 P r) ∧
        ev3 P r (cf κ r τ).1 (cf κ r τ).2 = 0 := fun r hr τ =>
      ⟨((hfam₃ r (hIoc r hr)).2 _ (hBne κ hA r hr τ)).1, (hcf1 κ hA r hr τ).2⟩
    have hD : ∀ r ∈ Ioo 0 ε, ∀ τ, ev3 D r (cf κ r τ).1 (cf κ r τ).2 ≠ 0 := fun r hr τ =>
      ((hfam₃ r (hIoc r hr)).2 _ (hBne κ hA r hr τ)).2 _ (hcf1 κ hA r hr τ).2
    have hk : κ.2.1 < ME := hA.2.1
    obtain ⟨φ, hφ, hφe⟩ := root_analytic (p := Ec E) (k := sigma E κ.2.1)
      (hBE r₀ (hmono r₀ (hIoc r₀ hr₀))).2
      ((hEc _ hk).continuousAt (isOpen_Ioo.mem_nhds hr₀))
      (by
        filter_upwards [isOpen_Ioo.mem_nhds hr₀] with r hr
        rw [Ec, Two.spec_map_eval]; exact (hrootE r hr _).2 ⟨_, hk, rfl⟩)
    have he : ∀ᶠ r : ℝ in 𝓝 r₀, (cf κ r 0).1 = (fun _ : ℂ => (x₀ : ℂ)) r ∧
        (cf κ r 1).1 = φ r := by
      filter_upwards [isOpen_Ioo.mem_nhds hr₀, hφe] with r hr hφr
      exact ⟨hend0 κ hA r hr, by rw [hend1 κ hA r hr, hφr]⟩
    obtain ⟨Q, hQ, hQe⟩ := per_analytic (N := N) isOpen_Ioo (hcfc κ hA) hon hD hr₀
      analyticAt_const hφ he
    refine ⟨Q, hQ, ?_⟩
    filter_upwards [hQe] with r hr
    simp only [hperT, ite_eq_left hA]; exact hr
  -- (3) the periods of the coded families lie in `ℐ_1`
  have hEne : E ≠ 0 := fun h0 => specR_ne_zero_of_regular (hBE rs (hmono rs (hIoc rs hrsI))).2
    (by rw [h0, specR, Polynomial.map_zero])
  have hF3 : ∀ κ, InI 1 (perT κ) := by
    intro κ
    by_cases hA : Adm κ
    swap
    · exact (inI_zero' 1).congr (Eventually.of_forall fun r => by simp [hperT, ite_eq_right hA])
    have hε2 : 0 < ε / 2 := half_pos hε
    have hsub : ∀ r ∈ Ioc 0 (ε / 2), r ∈ Ioo 0 ε :=
      fun r hr => ⟨hr.1, hr.2.trans_lt (half_lt_self hε)⟩
    have hfamε : FamOK P D B (ε / 2) := fun r hr => hfam₃ r (hIoc r (hsub r hr))
    have hchain : ChainOK P B (X - C (C x₀)) E (ε / 2) (cf κ) := by
      refine ⟨(hcfc κ hA).mono (prod_mono (fun r hr => hsub r hr) subset_rfl),
        fun r hr τ => ⟨(hcf1 κ hA r (hsub r hr) τ).2, hBne κ hA r (hsub r hr) τ⟩,
        X_sub_C_ne_zero _, hEne, fun r hr => ⟨?_, ?_⟩⟩
      · rw [hend0 κ hA r (hsub r hr)]; exact bev_X_sub_C_C x₀ _
      · rw [hend1 κ hA r (hsub r hr)]; exact (hrootE r (hsub r hr) _).2 ⟨_, hA.2.1, rfl⟩
    refine (inI_per (N := N) hε2 hfamε hchain).congr (Eventually.of_forall fun r => ?_)
    simp only [hperT, ite_eq_left hA]
  -- (4) Baire and the identity theorem
  set SL : (Σ m : ℕ, Fin m → ℤ × Code) → ℝ → ℂ := fun L r =>
    ∑ j, ((L.2 j).1 : ℂ) * perT (L.2 j).2 r with hSL
  have hcov : ∀ r ∈ Ioo 0 ε, ∃ L, g r = 2 * Real.pi * Complex.I * SL L r := by
    intro r hr
    have hr3 := hIoc r hr
    obtain ⟨Φ, hΦ⟩ := hval r hr3.1 (hr3.2.trans hr₃1)
    obtain ⟨m, n, c, hc, hsum⟩ := hrep r (hmono r hr3) Φ
    have := fun j => hF1 r hr (c j) (hc j).1 (hc j).2.1 (hc j).2.2.1 (hc j).2.2.2
    choose κ hκ using this
    refine ⟨⟨m, fun j => (n j, κ j)⟩, ?_⟩
    rw [hΦ, mul_left_comm, hsum]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by rw [hκ j]
  have hlocL : ∀ L : (Σ m : ℕ, Fin m → ℤ × Code), ∀ r ∈ Ioo 0 ε, ∃ Q : ℂ → ℂ,
      AnalyticAt ℂ Q r ∧
        ∀ᶠ r' : ℝ in 𝓝 r, g r' - 2 * Real.pi * Complex.I * SL L r' = Q r' := by
    intro L r hr
    choose Q hQ hQe using fun j => hF2 (L.2 j).2 r hr
    have hr3 := hIoc r hr
    refine ⟨fun z => g z - 2 * Real.pi * Complex.I * ∑ j, ((L.2 j).1 : ℂ) * Q j z, ?_, ?_⟩
    · exact (han r hr3.1 (hr3.2.trans hr₃1)).sub (analyticAt_const.mul
        (Finset.analyticAt_fun_sum _ fun j _ => analyticAt_const.mul (hQ j)))
    · filter_upwards [Filter.eventually_all.2 hQe] with r' hr'
      simp only [hSL]
      congr 2
      exact Finset.sum_congr rfl fun j _ => by rw [hr' j]
  have hIcc : ∀ r ∈ Icc (ε / 4) (ε / 2), r ∈ Ioo 0 ε :=
    fun r hr => ⟨by linarith [hr.1], by linarith [hr.2]⟩
  obtain ⟨L, r₀, hr₀, hL0⟩ := exists_eventually_zero
    (F := fun L r => g r - 2 * Real.pi * Complex.I * SL L r) (by linarith : ε / 4 < ε / 2)
    (fun L r hr => by
      obtain ⟨Q, hQ, hQe⟩ := hlocL L r (hIcc r hr)
      exact ((hQ.continuousAt.comp Complex.continuous_ofReal.continuousAt).congr
        (hQe.mono fun _ h => h.symm)).continuousWithinAt)
    (fun r hr => by
      obtain ⟨L, hL⟩ := hcov r (hIcc r hr)
      exact ⟨L, by rw [hL, sub_self]⟩)
  have hzero := eq_zero_of_local (hlocL L) (hIcc r₀ (Ioo_subset_Icc_self hr₀)) hL0
  rw [hq]
  refine ⟨SL L, InI.sum Finset.univ fun j _ => (hF3 (L.2 j).2).zsmul (L.2 j).1, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT hε] with r hr
  exact sub_eq_zero.1 (hzero r hr)


/-- **`TransportHyp 2`** from `FibLocSysHyp` for the cube data with `q ≤ 1` and the plane model
`PlaneRepHyp` for those with `q = 1` (`q = 0`: `rayFibHyp_of_q_zero`, unconditional). -/
theorem transportHyp_two_of_planeRep
    (hL : ∀ 𝔇 : CubeDatum, 𝔇.q + 1 ≤ 2 → FibLocSysHyp 𝔇)
    (hP : ∀ 𝔇 : CubeDatum, 𝔇.q = 1 → PlaneRepHyp 𝔇) : TransportHyp 2 := by
  refine transportHyp_of_fib hL fun 𝔇 h𝔇 hq => ?_
  rcases Nat.lt_or_ge 𝔇.q 1 with h | h
  · exact rayFibHyp_of_q_zero 𝔇 h𝔇 (by omega)
  · have h1 : 𝔇.q = 1 := by omega
    exact rayFibHyp_of_planeRep 𝔇 h1 (hL 𝔇 hq) (hP 𝔇 h1)

end SemialgMoments.ArithVar.VarN.RayOne
