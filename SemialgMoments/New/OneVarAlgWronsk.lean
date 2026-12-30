module

public import SemialgMoments.New.OneVarAlgSemi
public import SemialgMoments.New.OneVarAlgWronskian

/-!
# `WronskGen` for curves over `ℚ̄`

`wronskGen_of_qbar`: let the curves `p k` have coefficients in `ℚ̄`, and let `S` be a finite set
containing `0` and the inverses of the non-regular points of the curves.  Then every subspace `U`
of germs at `t₀ ∉ S` which is stable under continuation along loops avoiding `S` and spanned by
rational combinations of the acquired terms `A_i` is the kernel, on `span {A_i}`, of an operator
with coefficients in `ℚ̄[t]`.

Proof: `u_1, …, u_r` a basis of `U` made of rational combinations.  The operator is
`B · Wr(u_1, …, u_r, y) / Wr(u_1, …, u_r)`; its coefficients are `B` times the ratios of the
cofactors `wronskCoef u i` to the Wronskian.  Along a loop `u ↦ u G`, so numerator and
denominator are multiplied by `det G`: `exists_qbar_ratio_of_semi_invariant` gives the ratios in
`ℚ̄(t)`.  The kernel is `U` by `exists_linear_relation_of_wronskian_eq_zero`.

`wronskGen_singSet`, `qbarHyp_arcDecompQ`: the two inputs for an `ArcDecompQ`.
-/

@[expose] public section
noncomputable section

open Filter Topology unitInterval Polynomial Problem26

namespace SemialgMoments.OneVar

open Monodromy BranchClaim Submodule

/-! ### Auxiliary lemmas on `wronskCoef` -/

theorem wronskCoef_congr {n : ℕ} {f f' : Fin n → ℂ → ℂ} {z : ℂ}
    (h : ∀ j, f j =ᶠ[𝓝 z] f' j) (i : Fin (n + 1)) :
    wronskCoef f i =ᶠ[𝓝 z] wronskCoef f' i := by
  have := eventually_all.2 fun j => (h j).eventually_nhds
  filter_upwards [this] with y hy
  unfold wronskCoef
  congr 2
  ext a b
  simp only [Matrix.of_apply]
  exact Filter.EventuallyEq.iteratedDeriv_eq _ (hy b)

theorem isContinuation_wronskCoef {n : ℕ} {γ : I → ℂ} {F : Fin n → I → ℂ → ℂ}
    (hF : ∀ j, IsContinuation γ (F j)) (i : Fin (n + 1)) :
    IsContinuation γ (fun s => wronskCoef (fun j => F j s) i) where
  analyticAt t := wronsk_analyticAt_coef (fun j => (hF j).analyticAt t) i
  locally_eq t := by
    filter_upwards [eventually_all.2 fun j => (hF j).locally_eq t] with s hs
    exact wronskCoef_congr hs i

theorem isContinuation_combo {ι : Type} [Fintype ι] {γ : I → ℂ} {FA : ι → I → ℂ → ℂ}
    (h : ∀ i, IsContinuation γ (FA i)) (c : ι → ℂ) :
    IsContinuation γ (fun s y => ∑ i, c i * FA i s y) where
  analyticAt t := Finset.analyticAt_fun_sum _ fun i _ => analyticAt_const.mul ((h i).analyticAt t)
  locally_eq t := by
    filter_upwards [eventually_all.2 fun i => (h i).locally_eq t] with s hs
    filter_upwards [eventually_all.2 hs] with y hy
    exact Finset.sum_congr rfl fun i _ => by rw [hy i]

theorem iteratedDeriv_combo {ι : Type} [Fintype ι] {f : ι → ℂ → ℂ} {z : ℂ}
    (hf : ∀ i, AnalyticAt ℂ (f i) z) (c : ι → ℂ) (k : ℕ) :
    ∀ᶠ y in 𝓝 z, iteratedDeriv k (fun w => ∑ i, c i * f i w) y =
      ∑ i, c i * iteratedDeriv k (f i) y := by
  induction k with
  | zero => exact Eventually.of_forall fun y => by simp
  | succ k ih =>
    filter_upwards [ih.eventually_nhds, eventually_all.2 fun i => (hf i).eventually_analyticAt]
      with y hy han
    rw [iteratedDeriv_succ, Filter.EventuallyEq.deriv_eq hy]
    have h1 : HasDerivAt (fun w => ∑ i, c i * iteratedDeriv k (f i) w)
        (∑ i, c i * deriv (iteratedDeriv k (f i)) y) y :=
      HasDerivAt.fun_sum fun i _ =>
        ((wronsk_analyticAt_iteratedDeriv (han i) k).differentiableAt.hasDerivAt).const_mul (c i)
    rw [h1.deriv]
    exact Finset.sum_congr rfl fun i _ => by rw [iteratedDeriv_succ]

theorem wronskCoef_mul {n : ℕ} {f : Fin n → ℂ → ℂ} {z : ℂ} (hf : ∀ j, AnalyticAt ℂ (f j) z)
    (G : Fin n → Fin n → ℂ) (i : Fin (n + 1)) :
    wronskCoef (fun j y => ∑ l, G j l * f l y) i =ᶠ[𝓝 z]
      fun y => (Matrix.of fun l j => G j l).det * wronskCoef f i y := by
  have h1 : ∀ᶠ y in 𝓝 z, ∀ (k : Fin (n + 1)) (j : Fin n),
      iteratedDeriv (k : ℕ) (fun w => ∑ l, G j l * f l w) y =
        ∑ l, G j l * iteratedDeriv (k : ℕ) (f l) y :=
    eventually_all.2 fun k => eventually_all.2 fun j => iteratedDeriv_combo hf (G j) k
  filter_upwards [h1] with y hy
  unfold wronskCoef
  have e : (Matrix.of fun a b : Fin n =>
      iteratedDeriv ((i.succAbove a : Fin (n + 1)) : ℕ) (fun w => ∑ l, G b l * f l w) y) =
      (Matrix.of fun a b : Fin n => iteratedDeriv ((i.succAbove a : Fin (n + 1)) : ℕ) (f b) y) *
        (Matrix.of fun l j => G j l) := by
    ext a b
    simp only [Matrix.of_apply, Matrix.mul_apply, hy]
    exact Finset.sum_congr rfl fun l _ => mul_comm _ _
  rw [e, Matrix.det_mul]
  ring

theorem intCast_mem_qbar (k : ℤ) : ((k : ℤ) : ℂ) ∈ KZ.Qbar := by
  have := ratCast_mem_qbar (k : ℚ)
  rwa [Rat.cast_intCast] at this

theorem algAt_wronskCoef {n : ℕ} {f : Fin n → ℂ → ℂ} {z₀ : ℂ} (hf : ∀ j, AlgAt z₀ (f j))
    (han : ∀ j, AnalyticAt ℂ (f j) z₀) (i : Fin (n + 1)) : AlgAt z₀ (wronskCoef f i) := by
  have e : wronskCoef f i = fun z => (-1) ^ ((i : ℕ) + n) *
      ∑ sg : Equiv.Perm (Fin n), ((Equiv.Perm.sign sg : ℤ) : ℂ) *
        ∏ a, iteratedDeriv ((i.succAbove (sg a) : Fin (n + 1)) : ℕ) (f a) z := by
    funext z
    simp only [wronskCoef, Matrix.det_apply', Matrix.of_apply]
  rw [e]
  refine (algAt_const z₀ ?_).fun_mul (AlgAt.fun_sum _ fun sg _ =>
    (algAt_const z₀ (intCast_mem_qbar _)).fun_mul
      (AlgAt.fun_prod _ fun a _ => (hf a).iteratedDeriv (han a) _))
  have := intCast_mem_qbar ((-1) ^ ((i : ℕ) + n))
  simpa using this

/-! ### Continuation of the acquired terms -/

section Acq

variable {K : ℕ} {p : Fin K → ℂ[X][X]} {S : Set ℂ} {t₀ : ℂ}

/-- The acquired terms continue along every path avoiding `S`. -/
theorem exists_continuation_acqFun (h0 : (0 : ℂ) ∈ S)
    (hSreg : ∀ k z, z ∉ S → z⁻¹ ∈ Regular (p k)) (hreg : ∀ k, t₀⁻¹ ∈ Regular (p k))
    {z : ℂ} (γ : Path t₀ z) (hγ : ∀ s, γ s ∉ S) (i : Sheet p) :
    ∃ F : I → ℂ → ℂ, IsContinuation γ F ∧ F 0 =ᶠ[𝓝 t₀] acqFun p hreg i := by
  obtain ⟨k, j⟩ := i
  have hne : ∀ s, γ s ≠ 0 := fun s h => hγ s (h ▸ h0)
  have ht0 : t₀ ≠ 0 := γ.source ▸ hne 0
  have hinv : Tendsto (fun t : ℂ => t⁻¹) (𝓝 t₀) (𝓝 t₀⁻¹) := (continuousAt_inv₀ ht0).tendsto
  set B := localBranches (hreg k) with hB
  let γR : C(I, Regular (p k)) :=
    ⟨fun s => ⟨(γ s)⁻¹, hSreg k _ (hγ s)⟩, by
      refine Continuous.subtype_mk ?_ _
      exact γ.continuous.inv₀ hne⟩
  let e : Curve (p k) := ⟨(t₀⁻¹, B.φ j t₀⁻¹), hreg k, B.root _ B.center_mem j⟩
  have h : γR 0 = e.proj := Subtype.ext (by simp [γR, Curve.proj, e])
  obtain ⟨F, hF, hF0, -⟩ := Monodromy.exists_continuation γR e h
  have hF' : IsContinuation (fun s => (γ s)⁻¹) F := hF
  have hstart : e.branch =ᶠ[𝓝 t₀⁻¹] B.φ j :=
    Curve.branch_eventuallyEq_of_mem_sheet B (e := e) ⟨B.center_mem, rfl⟩
  refine ⟨fun s z => z⁻¹ * F s z⁻¹, isContinuation_inv hne hF', ?_⟩
  rw [← hF0] at hstart
  exact (hinv.eventually hstart).mono fun z hz => by simp only [acqFun]; rw [hz]

/-- Along a loop avoiding `S` the acquired terms are permuted. -/
theorem exists_perm_acqFun (h0 : (0 : ℂ) ∈ S)
    (hSreg : ∀ k z, z ∉ S → z⁻¹ ∈ Regular (p k)) (hreg : ∀ k, t₀⁻¹ ∈ Regular (p k))
    (γ : Loop S t₀) :
    ∃ π : Equiv.Perm (Sheet p), ∀ i, ∃ F : I → ℂ → ℂ, IsContinuation γ.1 F ∧
      F 0 =ᶠ[𝓝 t₀] acqFun p hreg i ∧ F 1 =ᶠ[𝓝 t₀] acqFun p hreg (π i) := by
  have hne : ∀ s, γ.1 s ≠ 0 := fun s h => γ.2 s (h ▸ h0)
  have ht0 : t₀ ≠ 0 := γ.1.source ▸ hne 0
  have hinv : Tendsto (fun t : ℂ => t⁻¹) (𝓝 t₀) (𝓝 t₀⁻¹) := (continuousAt_inv₀ ht0).tendsto
  have hperm : ∀ k, ∃ πk : Equiv.Perm (Fin (p k).natDegree), ∀ j, ∃ F : I → ℂ → ℂ,
      IsContinuation γ.1 F ∧ F 0 =ᶠ[𝓝 t₀] acqFun p hreg ⟨k, j⟩ ∧
        F 1 =ᶠ[𝓝 t₀] acqFun p hreg ⟨k, πk j⟩ := by
    intro k
    let γk : Path t₀⁻¹ t₀⁻¹ :=
      { toFun := fun s => (γ.1 s)⁻¹
        continuous_toFun := γ.1.continuous.inv₀ hne
        source' := by simp
        target' := by simp }
    have hregk : ∀ s, γk s ∈ Regular (p k) := fun s => hSreg k _ (γ.2 s)
    obtain ⟨πk, hπk⟩ := BranchClaim.exists_perm_continuation (hreg k) γk hregk
    refine ⟨πk, fun j => ?_⟩
    obtain ⟨F, hF, hF0, hF1, -⟩ := hπk j
    have hF' : IsContinuation (fun s => (γ.1 s)⁻¹) F := hF
    refine ⟨fun s z => z⁻¹ * F s z⁻¹, isContinuation_inv hne hF', ?_, ?_⟩
    · exact (hinv.eventually hF0).mono fun z hz => by simp only [acqFun]; rw [hz]
    · exact (hinv.eventually hF1).mono fun z hz => by simp only [acqFun]; rw [hz]
  choose πk hπk using hperm
  refine ⟨Equiv.sigmaCongrRight πk, fun i => ?_⟩
  obtain ⟨k, j⟩ := i
  exact hπk k j

end Acq

/-! ### The main theorem -/

section Main

variable {K : ℕ} {p : Fin K → ℂ[X][X]} {S : Set ℂ} {t₀ : ℂ}

theorem qcoeff_iff {P : ℂ[X]} :
    (∀ i, P.coeff i ∈ KZ.Qbar) ↔ P ∈ Polynomial.lifts (algebraMap KZ.Qbar ℂ) := by
  rw [Polynomial.lifts_iff_coeff_lifts]
  refine forall_congr' fun i => ⟨fun h => ⟨⟨_, h⟩, rfl⟩, ?_⟩
  rintro ⟨x, hx⟩
  rw [← hx]
  exact x.2

theorem eventually_eval_ne_zero {B : ℂ[X]} (hB : B ≠ 0) (z₀ : ℂ) :
    ∀ᶠ z in 𝓝[≠] z₀, B.eval z ≠ 0 := by
  have han : AnalyticAt ℂ (fun z => B.eval z) z₀ := B.differentiable.analyticAt z₀
  rcases han.eventually_eq_zero_or_eventually_ne_zero with h | h
  · exact absurd (Polynomial.eq_zero_of_infinite_isRoot _ (infinite_of_mem_nhds z₀ h)) hB
  · exact h

/-- **`WronskGen` for curves over `ℚ̄`.** -/
theorem wronskGen_of_qbar (hq : ∀ k i j, ((p k).coeff i).coeff j ∈ KZ.Qbar) (hS : S.Finite)
    (h0 : (0 : ℂ) ∈ S) (hSreg : ∀ k z, z ∉ S → z⁻¹ ∈ Regular (p k)) (ht₀ : t₀ ∉ S)
    (hreg : ∀ k, t₀⁻¹ ∈ Regular (p k)) : WronskGen S p hreg := by
  classical
  rintro U hU ⟨T, hT⟩
  have ht0 : t₀ ≠ 0 := fun h => ht₀ (h ▸ h0)
  set A : Sheet p → ℂ → ℂ := acqFun p hreg with hA
  have hAan : ∀ i, AnalyticAt ℂ (A i) t₀ := analyticAt_acqFun ht0 hreg
  have hAalg : ∀ i, AlgAt t₀ (A i) := algAt_acqFun hq ht0 hreg
  have hgerm : ∀ y : Sheet p → ℂ, ((fun z => ∑ i, y i * A i z : ℂ → ℂ) : GermAt t₀) =
      ∑ i, y i • acqGerm p hreg i := by
    intro y
    rw [germ_finsetSum]
    exact Finset.sum_congr rfl fun i _ => rfl
  -- a basis of `U` made of rational combinations
  let Φ : (Sheet p → ℚ) → GermAt t₀ := fun x => ∑ i, ((x i : ℚ) : ℂ) • acqGerm p hreg i
  obtain ⟨b, hbT, hbspan, hbli⟩ := exists_linearIndependent ℂ (Φ '' T)
  have hUb : U = span ℂ b := by rw [hT, hbspan]
  have hbA : b ⊆ span ℂ (Set.range (acqGerm p hreg)) := by
    intro v hv
    obtain ⟨x, -, rfl⟩ := hbT hv
    exact sum_mem fun i _ => smul_mem _ _ (subset_span ⟨i, rfl⟩)
  have hbfin : Finite b := by
    have : Finite (Set.range (acqGerm p hreg)) := (Set.finite_range _).to_subtype
    refine LinearIndependent.finite_of_le_span_finite _ hbli (Set.range (acqGerm p hreg)) ?_
    rw [Subtype.range_coe]
    exact hbA
  set r := Nat.card b with hr
  let e : Fin r ≃ b := (Finite.equivFin b).symm
  let uG : Fin r → GermAt t₀ := fun j => (e j : GermAt t₀)
  have huli : LinearIndependent ℂ uG := hbli.comp e e.injective
  have hUu : U = span ℂ (Set.range uG) := by
    rw [hUb]
    congr 1
    ext v
    constructor
    · intro hv
      exact ⟨e.symm ⟨v, hv⟩, by simp [uG]⟩
    · rintro ⟨j, rfl⟩
      exact (e j).2
  have hx : ∀ j, ∃ x : Sheet p → ℚ, Φ x = uG j := fun j => by
    obtain ⟨x, -, hx⟩ := hbT (e j).2
    exact ⟨x, hx⟩
  choose x hx using hx
  let uF : Fin r → ℂ → ℂ := fun j z => ∑ i, ((x j i : ℚ) : ℂ) * A i z
  have huF : ∀ j, ((uF j : ℂ → ℂ) : GermAt t₀) = uG j := fun j => by
    rw [← hx j]
    exact hgerm _
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1
    (eventually_all.2 fun i => (hAan i).eventually_analyticAt)
  have hvan : ∀ y : Sheet p → ℂ,
      AnalyticOnNhd ℂ (fun z => ∑ i, y i * A i z) (Metric.ball t₀ ε) := fun y z hz =>
    Finset.analyticAt_fun_sum _ fun i _ => analyticAt_const.mul (hball z hz i)
  have huan : ∀ j, AnalyticOnNhd ℂ (uF j) (Metric.ball t₀ ε) := fun j => hvan _
  have huan0 : ∀ j, AnalyticAt ℂ (uF j) t₀ := fun j => huan j t₀ (Metric.mem_ball_self hε)
  have hualg : ∀ j, AlgAt t₀ (uF j) := fun j => AlgAt.fun_sum _ fun i _ =>
    (algAt_const t₀ (ratCast_mem_qbar _)).fun_mul (hAalg i)
  have hgermU : ∀ c : Fin r → ℂ, ((fun z => ∑ j, c j * uF j z : ℂ → ℂ) : GermAt t₀) =
      ∑ j, c j • uG j := by
    intro c
    rw [germ_finsetSum]
    exact Finset.sum_congr rfl fun j _ => by rw [← huF j]; rfl
  have hLI : ∀ c : Fin r → ℂ, (∀ᶠ z in 𝓝 t₀, ∑ j, c j * uF j z = 0) → c = 0 := by
    intro c hc
    have h1 : ∑ j, c j • uG j = 0 := by
      rw [← hgermU]
      exact Germ.coe_eq.2 hc
    funext j
    exact linearIndependent_iff'.1 huli Finset.univ c h1 j (Finset.mem_univ j)
  -- the Wronskian
  set m : ℂ → ℂ := wronskCoef uF (Fin.last r) with hm
  have hmW : ∀ z, m z = (wronskMat uF z).det := wronskCoef_last uF
  have hman : AnalyticAt ℂ m t₀ := wronsk_analyticAt_coef huan0 _
  have hm0 : ¬ ∀ᶠ z in 𝓝 t₀, m z = 0 := by
    intro h
    obtain ⟨c, hc, hrel⟩ := exists_linear_relation_of_wronskian_eq_zero hε huan
      (h.mono fun z hz => by rw [← hmW]; exact hz)
    exact hc (hLI c (mem_of_superset (Metric.ball_mem_nhds _ hε) hrel))
  have hmne : ∀ᶠ z in 𝓝[≠] t₀, m z ≠ 0 := by
    rcases hman.eventually_eq_zero_or_eventually_ne_zero with h | h
    · exact absurd h hm0
    · exact h
  -- the coefficients are in `ℚ̄(t)`
  have hcoef : ∀ i : Fin (r + 1), ∃ E B : ℂ[X], (∀ k, E.coeff k ∈ KZ.Qbar) ∧
      (∀ k, B.coeff k ∈ KZ.Qbar) ∧ B ≠ 0 ∧
      ∀ᶠ z in 𝓝 t₀, E.eval z * m z = B.eval z * wronskCoef uF i z := by
    intro i
    refine exists_qbar_ratio_of_semi_invariant hS ht₀ (wronsk_analyticAt_coef huan0 i) hman hm0
      (algAt_wronskCoef hualg huan0 i) (algAt_wronskCoef hualg huan0 _) ?_ ?_
    · intro z γ hγ
      choose FA hFA hFA0 using fun i' => exists_continuation_acqFun h0 hSreg hreg γ hγ i'
      let Fu : Fin r → I → ℂ → ℂ := fun j s y => ∑ i', ((x j i' : ℚ) : ℂ) * FA i' s y
      have hFu : ∀ j, IsContinuation γ (Fu j) := fun j => isContinuation_combo hFA _
      have hFu0 : ∀ j, Fu j 0 =ᶠ[𝓝 t₀] uF j := fun j => by
        filter_upwards [eventually_all.2 hFA0] with y hy
        exact Finset.sum_congr rfl fun i' _ => by rw [hy i']
      exact ⟨_, _, isContinuation_wronskCoef hFu i, isContinuation_wronskCoef hFu _,
        wronskCoef_congr hFu0 i, wronskCoef_congr hFu0 _⟩
    · intro γ
      obtain ⟨π, hπ⟩ := exists_perm_acqFun h0 hSreg hreg γ
      choose FA hFA hFA0 hFA1 using hπ
      let Fu : Fin r → I → ℂ → ℂ := fun j s y => ∑ i', ((x j i' : ℚ) : ℂ) * FA i' s y
      have hFu : ∀ j, IsContinuation γ.1 (Fu j) := fun j => isContinuation_combo hFA _
      have hFu0 : ∀ j, Fu j 0 =ᶠ[𝓝 t₀] uF j := fun j => by
        filter_upwards [eventually_all.2 hFA0] with y hy
        exact Finset.sum_congr rfl fun i' _ => by rw [hy i']
      let uT : Fin r → ℂ → ℂ := fun j z => ∑ i', ((x j i' : ℚ) : ℂ) * A (π i') z
      have hFu1 : ∀ j, Fu j 1 =ᶠ[𝓝 t₀] uT j := fun j => by
        filter_upwards [eventually_all.2 hFA1] with y hy
        exact Finset.sum_congr rfl fun i' _ => by rw [hy i']
      have hmem : ∀ j, ((uT j : ℂ → ℂ) : GermAt t₀) ∈ U := fun j =>
        hU γ (uG j) _ (by rw [hUu]; exact subset_span ⟨j, rfl⟩)
          ⟨Fu j, hFu j, by rw [← huF j]; exact Germ.coe_eq.2 (hFu0 j), Germ.coe_eq.2 (hFu1 j)⟩
      have hG : ∀ j, ∃ G : Fin r → ℂ, ∑ l, G l • uG l = ((uT j : ℂ → ℂ) : GermAt t₀) :=
        fun j => by
          have := hmem j
          rw [hUu] at this
          exact (Submodule.mem_span_range_iff_exists_fun ℂ).1 this
      choose G hG using hG
      have huT : ∀ j, uT j =ᶠ[𝓝 t₀] fun y => ∑ l, G j l * uF l y := fun j => by
        refine (Germ.coe_eq.1 ?_).symm
        rw [hgermU, hG j]
      set χ := (Matrix.of fun l j => G j l).det with hχ
      have hfinal : ∀ i' : Fin (r + 1), Cont γ.1 ((wronskCoef uF i' : ℂ → ℂ) : GermAt t₀)
          (χ • ((wronskCoef uF i' : ℂ → ℂ) : GermAt t₀)) := fun i' => by
        refine ⟨_, isContinuation_wronskCoef hFu i', Germ.coe_eq.2 (wronskCoef_congr hFu0 i'), ?_⟩
        have h1 := (wronskCoef_congr hFu1 i').trans
          ((wronskCoef_congr huT i').trans (wronskCoef_mul huan0 G i'))
        exact Germ.coe_eq.2 h1
      exact ⟨χ, hfinal i, hfinal _⟩
  choose E B hE hB hB0 hEB using hcoef
  -- the operator
  let Bp : ℂ[X] := ∏ i, B i
  have hBp0 : Bp ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => hB0 i
  let a : ℕ → ℂ[X] := fun k =>
    if h : k < r + 1 then E ⟨k, h⟩ * ∏ l ∈ Finset.univ.erase (⟨k, h⟩ : Fin (r + 1)), B l else 0
  refine ⟨⟨r, a⟩, ?_, ?_⟩
  · intro k i
    change (a k).coeff i ∈ KZ.Qbar
    simp only [a]
    split_ifs with h
    · exact qcoeff_iff.2 (mul_mem (qcoeff_iff.1 (hE _))
        (prod_mem fun l _ => qcoeff_iff.1 (hB l))) i
    · rw [coeff_zero]
      exact zero_mem _
  · intro v hv
    obtain ⟨y, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hv
    let vF : ℂ → ℂ := fun z => ∑ i, y i * A i z
    have hvG : ∑ i, y i • acqGerm p hreg i = ((vF : ℂ → ℂ) : GermAt t₀) := (hgerm y).symm
    rw [hvG, DiffOp.appGerm_coe]
    have hvFan : AnalyticOnNhd ℂ vF (Metric.ball t₀ ε) := hvan y
    let fS : Fin (r + 1) → ℂ → ℂ := Fin.snoc (α := fun _ => ℂ → ℂ) uF vF
    have hfS1 : (fun j : Fin r => fS j.castSucc) = uF := by
      funext j
      simp [fS]
    have hfS2 : fS (Fin.last r) = vF := by simp [fS]
    have hfSan : ∀ j, AnalyticOnNhd ℂ (fS j) (Metric.ball t₀ ε) := by
      intro j
      refine Fin.lastCases ?_ (fun j => ?_) j
      · rw [hfS2]; exact hvFan
      · change AnalyticOnNhd ℂ ((fun j : Fin r => fS j.castSucc) j) _
        rw [hfS1]
        exact huan j
    have hkey : ∀ᶠ z in 𝓝 t₀,
        m z * DiffOp.app ⟨r, a⟩ vF z = Bp.eval z * (wronskMat fS z).det := by
      filter_upwards [eventually_all.2 hEB] with z hz
      rw [wronsk_det_succ, hfS1, hfS2, Finset.mul_sum]
      change m z * ∑ k ∈ Finset.range (r + 1), (a k).eval z * iteratedDeriv k vF z = _
      rw [Finset.mul_sum, Finset.sum_range]
      refine Finset.sum_congr rfl fun i _ => ?_
      have ha : a i = E i * ∏ l ∈ Finset.univ.erase i, B l := by
        simp only [a, i.2, dite_true, Fin.eta]
      have hBp : Bp = B i * ∏ l ∈ Finset.univ.erase i, B l :=
        (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm
      rw [ha, hBp, eval_mul, eval_mul]
      linear_combination
        (eval z (∏ l ∈ Finset.univ.erase i, B l) * iteratedDeriv (i : ℕ) vF z) * hz i
    have hBpne : ∀ᶠ z in 𝓝[≠] t₀, Bp.eval z ≠ 0 := eventually_eval_ne_zero hBp0 t₀
    have hDan : AnalyticAt ℂ (DiffOp.app ⟨r, a⟩ vF) t₀ :=
      DiffOp.analyticAt_app _ (hvFan t₀ (Metric.mem_ball_self hε))
    have hWan : AnalyticAt ℂ (fun z => (wronskMat fS z).det) t₀ :=
      wronsk_analyticAt_det fun j => hfSan j t₀ (Metric.mem_ball_self hε)
    have step1 : ((DiffOp.app ⟨r, a⟩ vF : ℂ → ℂ) : GermAt t₀) = 0 ↔
        ∀ᶠ z in 𝓝 t₀, (wronskMat fS z).det = 0 := by
      constructor
      · intro h
        have h' : ∀ᶠ z in 𝓝 t₀, DiffOp.app ⟨r, a⟩ vF z = 0 := Germ.coe_eq.1 h
        refine eventually_of_punctured hWan ?_
        filter_upwards [hkey.filter_mono nhdsWithin_le_nhds, h'.filter_mono nhdsWithin_le_nhds,
          hBpne] with z h1 h2 h3
        rw [h2, mul_zero] at h1
        exact (mul_eq_zero.1 h1.symm).resolve_left h3
      · intro h
        refine Germ.coe_eq.2 (eventually_of_punctured hDan ?_)
        filter_upwards [hkey.filter_mono nhdsWithin_le_nhds, h.filter_mono nhdsWithin_le_nhds,
          hmne] with z h1 h2 h3
        rw [h2, mul_zero] at h1
        exact (mul_eq_zero.1 h1).resolve_left h3
    rw [step1, hUu]
    constructor
    · intro h
      obtain ⟨c, hc, hrel⟩ := exists_linear_relation_of_wronskian_eq_zero hε hfSan h
      have hrel' : ∀ z ∈ Metric.ball t₀ ε,
          ∑ j : Fin r, c j.castSucc * uF j z + c (Fin.last r) * vF z = 0 := by
        intro z hz
        have := hrel z hz
        rw [Fin.sum_univ_castSucc, hfS2] at this
        rw [← this]
        congr 1
        exact Finset.sum_congr rfl fun j _ => by rw [← hfS1]
      by_cases hl : c (Fin.last r) = 0
      · exfalso
        apply hc
        have h1 := hLI (fun j => c j.castSucc)
          (mem_of_superset (Metric.ball_mem_nhds _ hε) fun z hz => by
            have := hrel' z hz
            rw [hl, zero_mul, add_zero] at this
            exact this)
        funext j
        exact Fin.lastCases hl (fun j => congrFun h1 j) j
      · have h2 : vF =ᶠ[𝓝 t₀] fun z => ∑ j, (-(c j.castSucc) / c (Fin.last r)) * uF j z := by
          filter_upwards [Metric.ball_mem_nhds _ hε] with z hz
          have := hrel' z hz
          have e' : ∑ j, (-(c j.castSucc) / c (Fin.last r)) * uF j z =
              -(∑ j : Fin r, c j.castSucc * uF j z) / c (Fin.last r) := by
            rw [neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
            exact Finset.sum_congr rfl fun j _ => by ring
          rw [e']
          field_simp
          linear_combination this
        rw [Germ.coe_eq.2 h2, hgermU]
        exact sum_mem fun j _ => smul_mem _ _ (subset_span ⟨j, rfl⟩)
    · intro h
      obtain ⟨lam, hlam⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 h
      have h2 : (fun z => ∑ j, lam j * uF j z) =ᶠ[𝓝 t₀] vF := by
        refine Germ.coe_eq.1 ?_
        rw [hgermU, hlam]
      have h3 : Set.EqOn (fun z => ∑ j, lam j * uF j z) vF (Metric.ball t₀ ε) :=
        AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
          (fun z hz => Finset.analyticAt_fun_sum _ fun j _ => analyticAt_const.mul (huan j z hz))
          hvFan (convex_ball _ _).isPreconnected (Metric.mem_ball_self hε) h2
      let c : Fin (r + 1) → ℂ := Fin.snoc (α := fun _ => ℂ) lam (-1)
      have hc : c ≠ 0 := fun h0 => by
        have := congrFun h0 (Fin.last r)
        simp [c] at this
      have hrel : ∀ z ∈ Metric.ball t₀ ε, ∑ j, c j * fS j z = 0 := by
        intro z hz
        rw [Fin.sum_univ_castSucc]
        simp only [c, fS, Fin.snoc_castSucc, Fin.snoc_last]
        have := h3 hz
        simp only at this
        rw [this]
        ring
      exact mem_of_superset (Metric.ball_mem_nhds _ hε)
        (wronskian_eq_zero_of_linear_relation hfSan hc hrel)

end Main

/-! ### The two inputs for an `ArcDecompQ` -/

section Arc

variable {M : ℕ → ℂ} {r : ℝ} {K : ℕ} {φ ρ : Fin K → ℂ → ℂ} {a b : Fin K → ℝ}
  {p : Fin K → ℂ[X][X]} {R : ℂ → ℂ} {S₀ : Set ℂ}

/-- **`WronskGen` holds for every `ArcDecompQ`**, at every base point off the singular set. -/
theorem wronskGen_arcDecompQ (D : ArcDecompQ M r φ ρ a b p R S₀) {t₀ : ℂ}
    (ht₀ : t₀ ∉ ArcDecomp.singSet φ a b p S₀) (hreg : ∀ k, t₀⁻¹ ∈ Regular (p k)) :
    WronskGen (ArcDecomp.singSet φ a b p S₀) p hreg :=
  wronskGen_of_qbar D.qbar D.decomp.singSet_finite (Or.inl (Or.inl rfl))
    (fun k _ hz => regular_of_notMem_singSet hz k) ht₀ hreg

/-- **`QbarHyp` holds for every `ArcDecompQ`**, at every real base point `t₀ > 0`. -/
theorem qbarHyp_arcDecompQ (D : ArcDecompQ M r φ ρ a b p R S₀) {t₀ : ℝ} (ht₀ : 0 < t₀)
    (hreg : ∀ k, (t₀ : ℂ)⁻¹ ∈ Regular (p k)) (q : Sheet p → ℚ) : QbarHyp p hreg q :=
  qbarHyp_of_qbar D.qbar ht₀ hreg q

/-- **The branch space claim for an arc decomposition over `ℚ̄`, from `RegHyp` alone.** -/
theorem claimFor_of_arcDecompQ_reg (D : ArcDecompQ M r φ ρ a b p R S₀)
    (hM : ∀ m, M m ∈ KZ.Qbar) (hne : ∃ m, M m ≠ 0)
    (H : ∀ t₀ : ℝ, 0 < t₀ → t₀ < r →
      (∀ t : ℝ, 0 < t → t ≤ t₀ → (t : ℂ) ∉ ArcDecomp.singSet φ a b p S₀) →
      ∀ (hreg : ∀ k, (t₀ : ℂ)⁻¹ ∈ Regular (p k)) (q : Sheet p → ℚ),
        RegHyp (ArcDecomp.singSet φ a b p S₀) M p hreg q) :
    ClaimFor M :=
  claimFor_of_arcDecompQ_gen D hM hne fun t₀ h1 h2 h3 hreg =>
    ⟨wronskGen_arcDecompQ D (h3 t₀ h1 le_rfl) hreg, fun q =>
      ⟨H t₀ h1 h2 h3 hreg q, qbarHyp_arcDecompQ D h1 hreg q⟩⟩

end Arc

end SemialgMoments.OneVar

end
end

#print axioms SemialgMoments.OneVar.wronskGen_of_qbar
#print axioms SemialgMoments.OneVar.wronskGen_arcDecompQ
#print axioms SemialgMoments.OneVar.qbarHyp_arcDecompQ
#print axioms SemialgMoments.OneVar.claimFor_of_arcDecompQ_reg
