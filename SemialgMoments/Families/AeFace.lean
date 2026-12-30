module

public import SemialgMoments.Families.FaceRetr3
public import Mathlib.MeasureTheory.Measure.Haar.Disintegration
public import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-!
# Smooth chains in `D` have fibre period zero

* `ae_fderiv_single_eq_zero`: if `f` vanishes on a measurable set `A`, then at almost every point
  of `A` where `f` is differentiable, its partial derivatives vanish (Fubini along lines: the
  right-isolated points of each line section are countable).
* `resDens_eq_zero_of_deriv`: the residue density vanishes where `z_i ∘ c` has zero derivative and
  `F_s` is transversal to `{z_i = const}`.
* **`integral_resDens_D`**: for `s ∉ K₀`, a smooth cube in `D ∩ F_s` (not necessarily in a single
  face) has `∫ resDens = 0`.
* **`fibPerC_eq_of_homologous_D`**: `fibPerC Z = fibPerC Z'` whenever `Z - Z' = ∂e + R` with `e`
  smooth in `F_s` and `R` any smooth chain in `D ∩ F_s`.
-/

@[expose] public section
noncomputable section

open Set Filter Topology Metric MeasureTheory Matrix
open scoped ContDiff

namespace SemialgMoments.ArithVar.VarN

open CubeDatum LerayCalc ExplLift

/-- **Partial derivatives vanish almost everywhere on a zero set.** -/
theorem ae_fderiv_single_eq_zero {q : ℕ} {f : (Fin q → ℝ) → ℂ} {A : Set (Fin q → ℝ)}
    (hA : MeasurableSet A) (hf : ∀ x ∈ A, f x = 0) (j : Fin q) :
    ∀ᵐ x, x ∈ A → DifferentiableAt ℝ f x → fderiv ℝ f x (Pi.single j 1) = 0 := by
  set v : Fin q → ℝ := Pi.single j 1 with hv
  set P : Set (Fin q → ℝ) :=
    {x | x ∈ A → DifferentiableAt ℝ f x → fderiv ℝ f x v = 0} with hPdef
  have hP : MeasurableSet P := by
    have h1 : MeasurableSet {x | fderiv ℝ f x v = 0} :=
      measurable_fderiv_apply_const ℝ f v (measurableSet_singleton 0)
    have : P = (Aᶜ ∪ {x | DifferentiableAt ℝ f x}ᶜ) ∪ {x | fderiv ℝ f x v = 0} := by
      ext x; simp only [hPdef, Set.mem_ofPred_eq, mem_union, mem_compl_iff]; tauto
    rw [this]
    exact (hA.compl.union (measurableSet_of_differentiableAt ℝ f).compl).union h1
  set L : ℝ →ₗ[ℝ] (Fin q → ℝ) := LinearMap.toSpanSingleton ℝ _ v with hL
  refine ae_mem_of_ae_add_linearMap_mem L volume volume hP fun y => ?_
  set S : Set ℝ := {t | y + t • v ∈ A} with hS
  have hC := countable_setOfPred_isolated_right_within (s := S)
  filter_upwards [hC.ae_notMem volume] with t ht
  intro hA' hd
  have htS : t ∈ S := by
    show y + t • v ∈ A
    simpa [hL] using hA'
  have hne : (𝓝[S ∩ Ioi t] t).NeBot := ⟨fun h => ht ⟨htS, h⟩⟩
  set g : ℝ → ℂ := fun τ => f (y + τ • v) with hg
  have hlin : HasDerivAt (fun τ : ℝ => y + τ • v) v t := by
    simpa using ((hasDerivAt_id t).smul_const v).const_add y
  have hd' : DifferentiableAt ℝ f (y + t • v) := by simpa [hL] using hd
  have hD : HasDerivAt g (fderiv ℝ f (y + t • v) v) t :=
    hd'.hasFDerivAt.comp_hasDerivAt t hlin
  have h0 : HasDerivWithinAt g 0 (S ∩ Ioi t) t :=
    (hasDerivWithinAt_const t _ 0).congr (fun τ hτ => hf _ hτ.1) (hf _ htS)
  have hU : UniqueDiffWithinAt ℝ (S ∩ Ioi t) t := by
    rw [uniqueDiffWithinAt_iff_accPt, accPt_principal_iff_nhdsWithin]
    have : (S ∩ Ioi t) \ {t} = S ∩ Ioi t := by
      ext τ; simp only [Set.mem_sdiff, mem_inter_iff, mem_Ioi, mem_singleton_iff]
      constructor
      · exact fun h => h.1
      · exact fun h => ⟨h, h.2.ne'⟩
    rw [this]; exact hne
  have := hU.eq_deriv _ hD.hasDerivWithinAt h0
  simpa [hL] using this

variable (𝔇 : CubeDatum)

/-- The residue density vanishes where `z_i ∘ c` has zero derivative, transversally. -/
theorem resDens_eq_zero_of_deriv {c : Cub 𝔇.q 𝔇.N} {x : Fin 𝔇.q → ℝ} {s : ℂ}
    (hcd : DifferentiableAt ℝ c x)
    (hF : ∀ᶠ x' in 𝓝 x, c x' ∈ 𝔇.Y ∧ MvPolynomial.eval (c x') 𝔇.U = s)
    (i : Fin (𝔇.q + 1)) (hi : ∀ j : Fin 𝔇.q,
      fderiv ℝ (fun x' => 𝔇.z (c x') i) x (Pi.single j 1) = 0)
    {m : Fin (𝔇.q + 1)} (hmi : m ≠ i) (hm : grad 𝔇 (c x) m ≠ 0) : resDens 𝔇 c x = 0 := by
  have hg0 : grad 𝔇 (c x) ≠ 0 := fun h => hm (congrFun h m)
  have hgs : gradSq 𝔇 (c x) ≠ 0 := (grad_ne_zero_iff 𝔇 _).1 hg0
  unfold resDens
  refine mul_eq_zero.2 (Or.inr ?_)
  set v₀ : Fin (𝔇.q + 1) → ℂ := Pi.single m (grad 𝔇 (c x) m)⁻¹
  have hv₀ : ∑ k, grad 𝔇 (c x) k * v₀ k = 1 := by
    simp [v₀, Pi.single_apply, hm]
  have hcol : ∀ k j, fderiv ℝ (fun x' => 𝔇.z (c x') k) x (Pi.single j 1) =
      fderiv ℝ c x (Pi.single j 1) (Fin.castAdd 𝔇.k k) := fun k j => fderiv_coord hcd _ _
  have hC : ∀ j : Fin 𝔇.q, ∑ k, grad 𝔇 (c x) k *
      fderiv ℝ (fun x' => 𝔇.z (c x') k) x (Pi.single j 1) = 0 := by
    intro j
    have h1 := polyD_U_of_mem_Y 𝔇 hcd (hF.mono fun _ h => h.1) (Pi.single j 1)
    have h2 : polyD 𝔇.U (c x) (fderiv ℝ c x (Pi.single j 1)) = 0 := by
      rw [← fderiv_eval_comp _ hcd]
      have : (fun x' => MvPolynomial.eval (c x') 𝔇.U) =ᶠ[𝓝 x] fun _ => s := hF.mono fun _ h => h.2
      rw [this.fderiv_eq]; simp
    rw [h2] at h1
    simp_rw [hcol]
    rw [h1]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  rw [det_cases_scale (grad 𝔇 (c x)) hg0 _ v₀ _ hv₀ hC, sum_grad_vres 𝔇 hgs, one_mul]
  refine Matrix.det_eq_zero_of_row_eq_zero i fun j => ?_
  refine Fin.cases ?_ (fun j => ?_) j
  · simp [v₀, Pi.single_apply, hmi.symm]
  · simp only [Matrix.of_apply, Fin.cases_succ]
    exact hi j

/-- Off `K₀`, at a point of a face `{z_i = ε}`, `F_s` is transversal to that face. -/
theorem exists_grad_ne_of_face {y : Fin 𝔇.N → ℂ} (hy : y ∈ 𝔇.Y)
    (hU : MvPolynomial.eval y 𝔇.U ∉ K₀ 𝔇) {i : Fin (𝔇.q + 1)}
    (hi : 𝔇.z y i = 0 ∨ 𝔇.z y i = 1) : ∃ m, m ≠ i ∧ grad 𝔇 y m ≠ 0 := by
  have hΦ := phi_ne_zero_off 𝔇 hy hU
  by_contra hcon
  push Not at hcon
  apply hΦ
  refine Finset.sum_eq_zero fun m _ => ?_
  by_cases hm : m = i
  · subst hm
    have : wt 𝔇 y m = 0 := by
      simp only [wt]; rcases hi with h | h <;> simp [h]
    simp [this]
  · simp [hcon m hm]

/-- **A smooth cube in `D ∩ F_s` has zero residue integral** (`s ∉ K₀`). -/
theorem integral_resDens_D {s : ℂ} (hs : s ∉ K₀ 𝔇) {c : Cub 𝔇.q 𝔇.N} (hc : ContDiff ℝ 2 c)
    (hcD : ∀ x ∈ cube 𝔇.q, c x ∈ 𝔇.D ∧ MvPolynomial.eval (c x) 𝔇.U = s) :
    ∫ x in cube 𝔇.q, resDens 𝔇 c x = 0 := by
  set B : Set (Fin 𝔇.q → ℝ) :=
    Set.pi univ fun j => Ioo ((0 : Fin 𝔇.q → ℝ) j) ((1 : Fin 𝔇.q → ℝ) j)
  have hBo : IsOpen B := isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo
  have hBc : B ⊆ cube 𝔇.q := fun x hx =>
    ⟨fun j => (hx j (mem_univ _)).1.le, fun j => (hx j (mem_univ _)).2.le⟩
  have hset : B =ᵐ[volume] Icc (0 : Fin 𝔇.q → ℝ) 1 := Measure.univ_pi_Ioo_ae_eq_Icc
  have hcd : Differentiable ℝ c := hc.differentiable (by simp)
  have hcc : Continuous c := hc.continuous
  -- the face sets
  set A : Fin (𝔇.q + 1) × Bool → Set (Fin 𝔇.q → ℝ) := fun p =>
    {x | 𝔇.z (c x) p.1 = if p.2 then 1 else 0} with hA
  have hAm : ∀ p, MeasurableSet (A p) := fun p =>
    (isClosed_eq ((continuous_apply _).comp hcc) continuous_const).measurableSet
  have hae : ∀ᵐ x, ∀ p : Fin (𝔇.q + 1) × Bool, ∀ j : Fin 𝔇.q, x ∈ A p →
      DifferentiableAt ℝ (fun x' => 𝔇.z (c x') p.1 - if p.2 then 1 else 0) x →
      fderiv ℝ (fun x' => 𝔇.z (c x') p.1 - if p.2 then 1 else 0) x (Pi.single j 1) = 0 := by
    rw [ae_all_iff]; intro p; rw [ae_all_iff]; intro j
    refine ae_fderiv_single_eq_zero (hAm p) (fun x hx => ?_) j
    simp only [hA, Set.mem_ofPred_eq] at hx
    rw [hx, sub_self]
  have hz : ∀ᵐ x, x ∈ B → resDens 𝔇 c x = 0 := by
    filter_upwards [hae] with x hx hxB
    have hev : ∀ᶠ x' in 𝓝 x, x' ∈ cube 𝔇.q := Filter.eventually_of_mem (hBo.mem_nhds hxB) hBc
    obtain ⟨hDx, hUx⟩ := hcD x (hBc hxB)
    obtain ⟨hYx, i, hi⟩ := hDx
    obtain ⟨m, hmi, hm⟩ := exists_grad_ne_of_face 𝔇 hYx (by rw [hUx]; exact hs) hi
    set b : Bool := decide (𝔇.z (c x) i = 1) with hb
    have hxA : x ∈ A (i, b) := by
      simp only [hA, Set.mem_ofPred_eq, hb]
      rcases hi with h | h
      · have : ¬ 𝔇.z (c x) i = 1 := by rw [h]; norm_num
        simp [this, h]
      · simp [h]
    have hdz : DifferentiableAt ℝ (fun x' => 𝔇.z (c x') i) x :=
      (differentiableAt_apply (𝕜 := ℝ) (Fin.castAdd 𝔇.k i) (c x)).comp x (hcd x)
    refine resDens_eq_zero_of_deriv 𝔇 (hcd x)
      (hev.mono fun x' hx' => ⟨(hcD x' hx').1.1, (hcD x' hx').2⟩) i (fun j => ?_) hmi hm
    have := hx (i, b) j hxA (hdz.sub_const _)
    rwa [fderiv_sub_const] at this
  rw [show cube 𝔇.q = Icc 0 1 from rfl, ← setIntegral_congr_set hset]
  refine setIntegral_eq_zero_of_ae_eq_zero ?_
  filter_upwards [hz] with x hx hxB
  exact hx hxB

theorem fibPerC_eq_zero_of_D {s : ℂ} (hs : s ∉ K₀ 𝔇) (R : Chain 𝔇.q 𝔇.N)
    (hR : ∀ c ∈ R.support, ContDiff ℝ 2 c ∧
      ∀ x ∈ cube 𝔇.q, c x ∈ 𝔇.D ∧ MvPolynomial.eval (c x) 𝔇.U = s) : fibPerC 𝔇 R = 0 := by
  unfold fibPerC Finsupp.sum
  exact Finset.sum_eq_zero fun c hc => by
    show (R c : ℂ) * ∫ x in cube 𝔇.q, resDens 𝔇 c x = 0
    rw [integral_resDens_D 𝔇 hs (hR c hc).1 (hR c hc).2, mul_zero]

/-- **Homologous smooth relative cycles have the same fibre period**, with any smooth chain in
`D ∩ F_s` as the relative term. -/
theorem fibPerC_eq_of_homologous_D {s : ℂ} (hs : s ∉ K₀ 𝔇) (Z Z' : Chain 𝔇.q 𝔇.N)
    (e : Chain (𝔇.q + 1) 𝔇.N) (R : Chain 𝔇.q 𝔇.N) (hZ : Z - Z' = bdry e + R)
    (he : ∀ c ∈ e.support, ContDiff ℝ 2 c ∧ ∀ x ∈ cube (𝔇.q + 1),
      c x ∈ 𝔇.Y ∧ MvPolynomial.eval (c x) 𝔇.U = s ∧ gradSq 𝔇 (c x) ≠ 0)
    (hR : ∀ c ∈ R.support, ContDiff ℝ 2 c ∧
      ∀ x ∈ cube 𝔇.q, c x ∈ 𝔇.D ∧ MvPolynomial.eval (c x) 𝔇.U = s) :
    fibPerC 𝔇 Z = fibPerC 𝔇 Z' := by
  have h := congrArg (fibPerC 𝔇) hZ
  rw [fibPerC_add, fibPerC_bdry_eq_zero 𝔇 s e he, fibPerC_eq_zero_of_D 𝔇 hs R hR, add_zero,
    sub_eq_add_neg, fibPerC_add, fibPerC_neg] at h
  linear_combination h

end SemialgMoments.ArithVar.VarN
