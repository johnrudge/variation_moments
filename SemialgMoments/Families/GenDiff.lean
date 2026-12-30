module

public import SemialgMoments.Families.HardtLocal
public import Mathlib.Analysis.Calculus.FDeriv.Partial

/-!
# Generic differentiability of semialgebraic functions

* `exists_interior_of_cover`: a finite semialgebraic cover of a nonempty open set has a member
  with interior in it.
* `exists_open_continuousOn`: finitely many semialgebraic functions are continuous on a nonempty
  open subset of any nonempty open set.
* `diffAt_iff`, `sa_diffAt`: differentiability is a semialgebraic condition.
* **`interior_nondiff`**: a semialgebraic function on `ℝ^q` is differentiable off a set with empty
  interior (and the set is semialgebraic, `sa_nondiff`).
-/

@[expose] public section
noncomputable section

open Set Topology Filter

namespace SemialgMoments.Families.OMin

open OAI.NumberTheory.Transcendence.Geo

local notation "U" => (Set.univ : Set ℝ)

variable {n : ℕ}

/-- A semialgebraic set with empty interior is nowhere dense. -/
theorem interior_closure_eq_empty {S : Set (Fin n → ℝ)} (hS : SA U fun x => x ∈ S)
    (hi : interior S = ∅) : interior (closure S) = ∅ := by
  rw [closure_eq_interior_union_frontier, hi, empty_union]
  exact interior_frontier_eq_empty hS

/-- A finite semialgebraic cover of a nonempty open set has a member with interior in it. -/
theorem exists_interior_of_cover (F : Finset (Set (Fin n → ℝ)))
    (hF : ∀ D ∈ F, SA U fun x => x ∈ D) :
    ∀ V : Set (Fin n → ℝ), IsOpen V → V.Nonempty → V ⊆ ⋃ D ∈ F, D →
      ∃ D ∈ F, (interior D ∩ V).Nonempty := by
  classical
  induction F using Finset.induction_on with
  | empty => intro V _ ⟨x, hx⟩ hV; simpa using hV hx
  | insert D₀ F hD₀ ih =>
    intro V hV hne hcov
    by_cases h : (interior D₀ ∩ V).Nonempty
    · exact ⟨D₀, Finset.mem_insert_self _ _, h⟩
    have hfr := interior_frontier_eq_empty (hF D₀ (Finset.mem_insert_self _ _))
    have hV' : IsOpen (V \ frontier D₀) := hV.sdiff isClosed_frontier
    have hne' : (V \ frontier D₀).Nonempty := by
      by_contra h'
      rw [not_nonempty_iff_eq_empty, sdiff_eq_empty] at h'
      obtain ⟨x, hx⟩ := hne
      have : x ∈ interior (frontier D₀) := interior_maximal h' hV hx
      rw [hfr] at this; exact this
    have hcov' : V \ frontier D₀ ⊆ ⋃ D ∈ F, D := by
      intro x ⟨hxV, hxf⟩
      obtain ⟨D, hD, hxD⟩ := mem_iUnion₂.1 (hcov hxV)
      rcases Finset.mem_insert.1 hD with rfl | hD
      · exfalso
        have : x ∈ interior D := by
          by_contra hni
          exact hxf ⟨subset_closure hxD, hni⟩
        exact h ⟨x, this, hxV⟩
      · exact mem_iUnion₂.2 ⟨D, hD, hxD⟩
    obtain ⟨D, hD, hDV⟩ := ih (fun D hD => hF D (Finset.mem_insert_of_mem hD)) _ hV' hne' hcov'
    exact ⟨D, Finset.mem_insert_of_mem hD, hDV.mono (inter_subset_inter_right _ Set.sdiff_subset)⟩

/-- **Generic continuity.** -/
theorem exists_open_continuousOn (ℱ : Set ((Fin n → ℝ) → ℝ)) (hℱ : ℱ.Finite)
    (hsa : ∀ f ∈ ℱ, SA U f) (V : Set (Fin n → ℝ)) (hV : IsOpen V) (hne : V.Nonempty) :
    ∃ W ⊆ V, IsOpen W ∧ W.Nonempty ∧ ∀ f ∈ ℱ, ContinuousOn f W := by
  obtain ⟨𝒟, h𝒟, -, hcont⟩ := pc_all n ∅ ℱ finite_empty hℱ (by simp) hsa
  set F := h𝒟.finite.toFinset
  have hF : ∀ D ∈ F, SA U fun x => x ∈ D := fun D hD => by
    obtain ⟨d, hd⟩ := h𝒟.cell D ((Set.Finite.mem_toFinset _).1 hD); exact hd.sa
  have hcov : V ⊆ ⋃ D ∈ F, D := fun x _ => by
    obtain ⟨D, hD, hx⟩ := h𝒟.cover x
    exact mem_iUnion₂.2 ⟨D, (Set.Finite.mem_toFinset _).2 hD, hx⟩
  obtain ⟨D, hD, hDV⟩ := exists_interior_of_cover F hF V hV hne hcov
  refine ⟨interior D ∩ V, inter_subset_right, isOpen_interior.inter hV, hDV, fun f hf => ?_⟩
  exact (hcont D ((Set.Finite.mem_toFinset _).1 hD) f hf).mono
    (inter_subset_left.trans interior_subset)

/-! ## Differentiability is semialgebraic -/

/-- The linear form `w ↦ Σ lᵢ wᵢ`. -/
def Lof {q : ℕ} (l : Fin q → ℝ) : (Fin q → ℝ) →L[ℝ] ℝ := ∑ i, l i • ContinuousLinearMap.proj i

theorem Lof_apply {q : ℕ} (l w : Fin q → ℝ) : Lof l w = ∑ i, l i * w i := by
  simp [Lof, sum_apply]

theorem clm_eq_Lof {q : ℕ} (L : (Fin q → ℝ) →L[ℝ] ℝ) : L = Lof fun i => L (Pi.single i 1) := by
  ext1 w
  rw [Lof_apply]
  have hw : w = ∑ j, w j • Pi.single j (1 : ℝ) := by
    ext i; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hw]
  rw [map_sum]
  simp only [map_smul, smul_eq_mul, mul_comm]

/-- The derivative formula. -/
def DForm {q : ℕ} (h : (Fin q → ℝ) → ℝ) (v l : Fin q → ℝ) : Prop :=
  ∀ ε : ℝ, ε > 0 → ∃ δ : ℝ, δ > 0 ∧ ∀ w : Fin q → ℝ, ∀ c : ℝ, 0 ≤ c → c < δ →
    (∀ i, |w i| ≤ c) → |h (v + w) - h v - ∑ i, l i * w i| ≤ ε * c

theorem hasFDerivAt_of_DForm {q : ℕ} {h : (Fin q → ℝ) → ℝ} {v l : Fin q → ℝ}
    (hl : DForm h v l) : HasFDerivAt h (Lof l) v := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨δ, hδ, hD⟩ := hl ε hε
  filter_upwards [Metric.ball_mem_nhds (0 : Fin q → ℝ) hδ] with w hw
  rw [Metric.mem_ball, dist_zero_right] at hw
  rw [Real.norm_eq_abs, Lof_apply]
  exact hD w ‖w‖ (norm_nonneg _) hw fun i => by
    rw [← Real.norm_eq_abs]; exact norm_le_pi_norm w i

theorem DForm_of_hasFDerivAt {q : ℕ} {h : (Fin q → ℝ) → ℝ} {v : Fin q → ℝ}
    {L : (Fin q → ℝ) →L[ℝ] ℝ} (hL : HasFDerivAt h L v) :
    DForm h v fun i => L (Pi.single i 1) := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff] at hL
  intro ε hε
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (hL hε)
  refine ⟨δ, hδ, fun w c hc hcδ hw => ?_⟩
  have hwn : ‖w‖ ≤ c := (pi_norm_le_iff_of_nonneg hc).2 fun i => by
    rw [Real.norm_eq_abs]; exact hw i
  have := hball (y := w) (by rw [dist_zero_right]; exact hwn.trans_lt hcδ)
  rw [Real.norm_eq_abs] at this
  have hLw : L w = ∑ i, L (Pi.single i 1) * w i := by
    conv_lhs => rw [clm_eq_Lof L]
    rw [Lof_apply]
  rw [← hLw]
  exact this.trans (mul_le_mul_of_nonneg_left hwn hε.le)

theorem diffAt_iff {q : ℕ} (h : (Fin q → ℝ) → ℝ) (v : Fin q → ℝ) :
    DifferentiableAt ℝ h v ↔ ∃ l, DForm h v l :=
  ⟨fun hd => ⟨_, DForm_of_hasFDerivAt hd.hasFDerivAt⟩,
    fun ⟨_, hl⟩ => (hasFDerivAt_of_DForm hl).differentiableAt⟩

theorem fderiv_single_of_DForm {q : ℕ} {h : (Fin q → ℝ) → ℝ} {v l : Fin q → ℝ}
    (hl : DForm h v l) (j : Fin q) : fderiv ℝ h v (Pi.single j 1) = l j := by
  rw [(hasFDerivAt_of_DForm hl).fderiv, Lof_apply]
  simp [Pi.single_apply]

/-! ## Partial derivatives -/

variable {q : ℕ}

/-- Points where the partial derivative in `x₀` fails to exist. -/
def N1 (f : (Fin (q + 1) → ℝ) → ℝ) : Set (Fin (q + 1) → ℝ) :=
  {y | ¬ DifferentiableAt ℝ (fun a => f (Fin.cons a (Fin.tail y))) (y 0)}

/-- Points where the derivative in the other coordinates fails to exist. -/
def N2 (f : (Fin (q + 1) → ℝ) → ℝ) : Set (Fin (q + 1) → ℝ) :=
  {y | ¬ DifferentiableAt ℝ (fun v => f (Fin.cons (y 0) v)) (Fin.tail y)}

/-- The partial derivative in `x₀`. -/
def d1 (f : (Fin (q + 1) → ℝ) → ℝ) (y : Fin (q + 1) → ℝ) : ℝ :=
  deriv (fun a => f (Fin.cons a (Fin.tail y))) (y 0)

/-- The partial derivative in `x_{j+1}`. -/
def d2 (f : (Fin (q + 1) → ℝ) → ℝ) (j : Fin q) (y : Fin (q + 1) → ℝ) : ℝ :=
  fderiv ℝ (fun v => f (Fin.cons (y 0) v)) (Fin.tail y) (Pi.single j 1)

theorem diffAt_iff_HD (h : ℝ → ℝ) (a : ℝ) : DifferentiableAt ℝ h a ↔ ∃ L, HD h a L :=
  ⟨fun hd => ⟨_, hasDerivAt_iff_HD.1 hd.hasDerivAt⟩,
    fun ⟨_, hL⟩ => (hasDerivAt_iff_HD.2 hL).differentiableAt⟩

theorem sa_N1 {f : (Fin (q + 1) → ℝ) → ℝ} (hf : SA U f) : SA U fun y => y ∈ N1 f := by
  simp only [N1, Set.mem_ofPred_eq, diffAt_iff_HD, HD, Fin.tail]
  sadef

theorem sa_N2 {f : (Fin (q + 1) → ℝ) → ℝ} (hf : SA U f) : SA U fun y => y ∈ N2 f := by
  simp only [N2, Set.mem_ofPred_eq, diffAt_iff, DForm, Fin.tail]
  sadef

theorem sa_d1 {f : (Fin (q + 1) → ℝ) → ℝ} (hf : SA U f) : SA U (d1 f) := by
  refine SA.of_iff (fun y L => HD (fun a => f (Fin.cons a (Fin.tail y))) (y 0) L ∨
    (¬ ∃ L', HD (fun a => f (Fin.cons a (Fin.tail y))) (y 0) L') ∧ L = 0)
    (by simp only [HD, Fin.tail]; sadef) fun y L => ?_
  constructor
  · rintro rfl
    by_cases hd : DifferentiableAt ℝ (fun a => f (Fin.cons a (Fin.tail y))) (y 0)
    · exact Or.inl (hasDerivAt_iff_HD.1 hd.hasDerivAt)
    · exact Or.inr ⟨fun ⟨L', h⟩ => hd (hasDerivAt_iff_HD.2 h).differentiableAt,
        deriv_zero_of_not_differentiableAt hd⟩
  · rintro (h | ⟨h, rfl⟩)
    · exact (hasDerivAt_iff_HD.2 h).deriv
    · exact deriv_zero_of_not_differentiableAt fun hd =>
        h ⟨_, hasDerivAt_iff_HD.1 hd.hasDerivAt⟩

theorem sa_d2 {f : (Fin (q + 1) → ℝ) → ℝ} (hf : SA U f) (j : Fin q) : SA U (d2 f j) := by
  refine SA.of_iff (fun y L => (∃ l, DForm (fun v => f (Fin.cons (y 0) v)) (Fin.tail y) l ∧
      l j = L) ∨ (¬ ∃ l, DForm (fun v => f (Fin.cons (y 0) v)) (Fin.tail y) l) ∧ L = 0)
    (by simp only [DForm, Fin.tail]; sadef) fun y L => ?_
  constructor
  · rintro rfl
    by_cases hd : ∃ l, DForm (fun v => f (Fin.cons (y 0) v)) (Fin.tail y) l
    · obtain ⟨l, hl⟩ := hd
      exact Or.inl ⟨l, hl, (fderiv_single_of_DForm hl j).symm⟩
    · refine Or.inr ⟨hd, ?_⟩
      have : ¬ DifferentiableAt ℝ (fun v => f (Fin.cons (y 0) v)) (Fin.tail y) := by
        rw [diffAt_iff]; exact hd
      simp [d2, fderiv_zero_of_not_differentiableAt this]
  · rintro (⟨l, hl, rfl⟩ | ⟨h, rfl⟩)
    · exact fderiv_single_of_DForm hl j
    · have : ¬ DifferentiableAt ℝ (fun v => f (Fin.cons (y 0) v)) (Fin.tail y) := by
        rw [diffAt_iff]; exact h
      simp [d2, fderiv_zero_of_not_differentiableAt this]

theorem continuous_cons_pair :
    Continuous fun u : ℝ × (Fin q → ℝ) => (Fin.cons u.1 u.2 : Fin (q + 1) → ℝ) := by
  refine continuous_pi fun j => ?_
  cases j using Fin.cases with
  | zero => simp only [Fin.cons_zero]; fun_prop
  | succ i => simp only [Fin.cons_succ]; fun_prop

/-- Continuous partial derivatives give differentiability. -/
theorem diffAt_of_partials {f : (Fin (q + 1) → ℝ) → ℝ} {W : Set (Fin (q + 1) → ℝ)}
    (hW : IsOpen W) (h1 : ∀ y ∈ W, y ∉ N1 f) (h2 : ∀ y ∈ W, y ∉ N2 f)
    (hc1 : ContinuousOn (d1 f) W) (hc2 : ∀ j, ContinuousOn (d2 f j) W) {x : Fin (q + 1) → ℝ}
    (hx : x ∈ W) : DifferentiableAt ℝ f x := by
  set G : ℝ → (Fin q → ℝ) → ℝ := fun a v => f (Fin.cons a v)
  set p : ℝ × (Fin q → ℝ) := (x 0, Fin.tail x)
  have hp : (Fin.cons p.1 p.2 : Fin (q + 1) → ℝ) = x := Fin.cons_self_tail x
  have hW' : ∀ᶠ u in 𝓝 p, (Fin.cons u.1 u.2 : Fin (q + 1) → ℝ) ∈ W :=
    continuous_cons_pair.continuousAt.preimage_mem_nhds (by rw [hp]; exact hW.mem_nhds hx)
  set f₁ : ℝ → (Fin q → ℝ) → (ℝ →L[ℝ] ℝ) :=
    fun a v => (1 : ℝ →L[ℝ] ℝ).smulRight (d1 f (Fin.cons a v))
  set f₂ : ℝ → (Fin q → ℝ) → ((Fin q → ℝ) →L[ℝ] ℝ) :=
    fun a v => fderiv ℝ (fun v' => G a v') v
  have df₁ : ∀ᶠ u in 𝓝 p, HasFDerivAt (G · u.2) (Function.uncurry f₁ u) u.1 := by
    filter_upwards [hW'] with u hu
    have := h1 _ hu
    simp only [N1, Set.mem_ofPred_eq, not_not, Fin.tail_cons, Fin.cons_zero] at this
    have he : d1 f (Fin.cons u.1 u.2) = deriv (fun a => f (Fin.cons a u.2)) u.1 := by
      simp [d1]
    show HasFDerivAt (fun a => f (Fin.cons a u.2))
      ((1 : ℝ →L[ℝ] ℝ).smulRight (d1 f (Fin.cons u.1 u.2))) u.1
    rw [he]; exact this.hasDerivAt.hasFDerivAt
  have df₂ : ∀ᶠ u in 𝓝 p, HasFDerivAt (G u.1 ·) (Function.uncurry f₂ u) u.2 := by
    filter_upwards [hW'] with u hu
    have := h2 _ hu
    simp only [N2, Set.mem_ofPred_eq, not_not, Fin.tail_cons, Fin.cons_zero] at this
    exact this.hasFDerivAt
  have hcx : ∀ g : (Fin (q + 1) → ℝ) → ℝ, ContinuousOn g W →
      ContinuousAt (fun u : ℝ × (Fin q → ℝ) => g (Fin.cons u.1 u.2)) p := fun g hg =>
    ContinuousAt.comp_of_eq (hg.continuousAt (hW.mem_nhds hx)) continuous_cons_pair.continuousAt hp
  have cf₁ : ContinuousAt (Function.uncurry f₁) p := by
    rw [continuousAt_clm_apply]
    intro y
    have : (fun u => Function.uncurry f₁ u y) = fun u => y • d1 f (Fin.cons u.1 u.2) := by
      funext u; simp [f₁, Function.uncurry]
    rw [this]
    exact (hcx _ hc1).const_smul y
  have cf₂ : ContinuousAt (Function.uncurry f₂) p := by
    rw [continuousAt_clm_apply]
    intro w
    have : (fun u => Function.uncurry f₂ u w) =
        fun u => ∑ j, d2 f j (Fin.cons u.1 u.2) * w j := by
      funext u
      simp only [Function.uncurry, f₂, G]
      conv_lhs => rw [clm_eq_Lof (fderiv ℝ (fun v' => f (Fin.cons u.1 v')) u.2)]
      rw [Lof_apply]
      simp [d2]
    rw [this]
    exact tendsto_finsetSum _ fun j _ => ((hcx _ (hc2 j)).mul continuousAt_const)
  have hs := hasStrictFDerivAt_uncurry_coprod (𝕜 := ℝ) (f := G) (f₁ := f₁) (f₂ := f₂) df₁ df₂ cf₁ cf₂
  have hG : DifferentiableAt ℝ (Function.uncurry G) p := hs.hasFDerivAt.differentiableAt
  have he : DifferentiableAt ℝ
      (fun y : Fin (q + 1) → ℝ => ((y 0, Fin.tail y) : ℝ × (Fin q → ℝ))) x := by
    unfold Fin.tail; fun_prop
  have hf : f = Function.uncurry G ∘ fun y : Fin (q + 1) → ℝ => ((y 0, Fin.tail y) : ℝ × _) := by
    funext y; simp [G, Function.uncurry, Fin.cons_self_tail]
  rw [hf]; exact hG.comp x he

theorem interior_N1 {f : (Fin (q + 1) → ℝ) → ℝ} (hf : SA U f) : interior (N1 f) = ∅ := by
  refine eq_empty_iff_forall_notMem.2 fun x hx => ?_
  have hc : Continuous fun a : ℝ => (Fin.cons a (Fin.tail x) : Fin (q + 1) → ℝ) :=
    continuous_cons_pair.comp (continuous_id.prodMk continuous_const)
  have hO : IsOpen {a : ℝ | (Fin.cons a (Fin.tail x) : Fin (q + 1) → ℝ) ∈ interior (N1 f)} :=
    isOpen_interior.preimage hc
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hO (x 0) (by
    show (Fin.cons (x 0) (Fin.tail x) : Fin (q + 1) → ℝ) ∈ interior (N1 f)
    rw [Fin.cons_self_tail]; exact hx)
  have hsa : SA U fun a : ℝ => f (Fin.cons a (Fin.tail x)) := by unfold Fin.tail; sadef
  refine Ioo_infinite (show x 0 - δ < x 0 + δ by linarith)
    ((nondiff_finite hsa (x 0 - δ) (x 0 + δ)).subset fun a ha => ⟨ha, ?_⟩)
  have := interior_subset (hball (by rw [Real.ball_eq_Ioo]; exact ha))
  simpa [N1, Fin.tail_cons, Fin.cons_zero] using this

theorem interior_N2 {f : (Fin (q + 1) → ℝ) → ℝ}
    (ih : ∀ g : (Fin q → ℝ) → ℝ, SA U g → interior {v | ¬ DifferentiableAt ℝ g v} = ∅)
    (hf : SA U f) : interior (N2 f) = ∅ := by
  refine eq_empty_iff_forall_notMem.2 fun x hx => ?_
  have hc : Continuous fun v : Fin q → ℝ => (Fin.cons (x 0) v : Fin (q + 1) → ℝ) :=
    continuous_cons_pair.comp (continuous_const.prodMk continuous_id)
  set O := {v : Fin q → ℝ | (Fin.cons (x 0) v : Fin (q + 1) → ℝ) ∈ interior (N2 f)}
  have hO : IsOpen O := isOpen_interior.preimage hc
  have hsa : SA U fun v : Fin q → ℝ => f (Fin.cons (x 0) v) := by sadef
  have hsub : O ⊆ {v | ¬ DifferentiableAt ℝ (fun v => f (Fin.cons (x 0) v)) v} := fun v hv => by
    have := interior_subset hv
    simpa [N2, Fin.tail_cons, Fin.cons_zero] using this
  have hmem : Fin.tail x ∈ O := by
    show (Fin.cons (x 0) (Fin.tail x) : Fin (q + 1) → ℝ) ∈ interior (N2 f)
    rw [Fin.cons_self_tail]; exact hx
  have := interior_maximal hsub hO hmem
  rw [ih _ hsa] at this; exact this

theorem exists_diff {f : (Fin (q + 1) → ℝ) → ℝ} (hf : SA U f)
    (ih : ∀ g : (Fin q → ℝ) → ℝ, SA U g → interior {v | ¬ DifferentiableAt ℝ g v} = ∅)
    (V : Set (Fin (q + 1) → ℝ)) (hV : IsOpen V) (hne : V.Nonempty) :
    ∃ x ∈ V, DifferentiableAt ℝ f x := by
  set C := closure (N1 f) ∪ closure (N2 f)
  have hC : interior C = ∅ := by
    rw [interior_union_isClosed_of_interior_empty isClosed_closure
      (interior_closure_eq_empty (sa_N2 hf) (interior_N2 ih hf))]
    exact interior_closure_eq_empty (sa_N1 hf) (interior_N1 hf)
  have hV₁ : IsOpen (V \ C) := hV.sdiff (isClosed_closure.union isClosed_closure)
  have hne₁ : (V \ C).Nonempty := by
    by_contra h'
    rw [not_nonempty_iff_eq_empty, sdiff_eq_empty] at h'
    obtain ⟨x, hx⟩ := hne
    have : x ∈ interior C := interior_maximal h' hV hx
    rw [hC] at this; exact this
  set ℱ : Set ((Fin (q + 1) → ℝ) → ℝ) := insert (d1 f) (range fun j => d2 f j)
  have hℱ : ℱ.Finite := (finite_range _).insert _
  have hℱsa : ∀ g ∈ ℱ, SA U g := by
    rintro g (rfl | ⟨j, rfl⟩)
    · exact sa_d1 hf
    · exact sa_d2 hf j
  obtain ⟨W, hWV, hW, ⟨x, hx⟩, hcont⟩ := exists_open_continuousOn ℱ hℱ hℱsa _ hV₁ hne₁
  refine ⟨x, (hWV hx).1, diffAt_of_partials hW (fun y hy hN => (hWV hy).2 (Or.inl
    (subset_closure hN))) (fun y hy hN => (hWV hy).2 (Or.inr (subset_closure hN)))
    (hcont _ (mem_insert _ _)) (fun j => hcont _ (mem_insert_of_mem _ ⟨j, rfl⟩)) hx⟩

/-- **Generic differentiability**: a semialgebraic function on `ℝ^q` is differentiable off a
set with empty interior. -/
theorem interior_nondiff : ∀ (q : ℕ) {f : (Fin q → ℝ) → ℝ}, SA U f →
    interior {x | ¬ DifferentiableAt ℝ f x} = ∅
  | 0, f, _ => by
    have : ∀ x, DifferentiableAt ℝ f x := fun x => by
      have hf : f = fun _ => f x := funext fun y => congrArg f (Subsingleton.elim y x)
      rw [hf]; exact differentiableAt_const _
    simp [this]
  | q + 1, f, hf => by
    refine eq_empty_iff_forall_notMem.2 fun x₀ hx₀ => ?_
    obtain ⟨x, hxV, hdx⟩ := exists_diff hf (fun g hg => interior_nondiff q hg) _
      isOpen_interior ⟨x₀, hx₀⟩
    exact (interior_subset hxV) hdx

/-- The non-differentiability set is semialgebraic. -/
theorem sa_nondiff {f : (Fin q → ℝ) → ℝ} (hf : SA U f) :
    SA U fun x => x ∈ {x | ¬ DifferentiableAt ℝ f x} := by
  simp only [Set.mem_ofPred_eq, diffAt_iff, DForm]
  sadef

/-- The non-differentiability set is nowhere dense. -/
theorem interior_closure_nondiff {f : (Fin q → ℝ) → ℝ} (hf : SA U f) :
    interior (closure {x | ¬ DifferentiableAt ℝ f x}) = ∅ :=
  interior_closure_eq_empty (sa_nondiff hf) (interior_nondiff q hf)

end SemialgMoments.Families.OMin
