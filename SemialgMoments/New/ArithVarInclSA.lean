module

public import SemialgMoments.New.OneVarAlgGerm
public import SemialgMoments.New.OneVarStructureSA
public import SemialgMoments.Region

/-!
# Continuous roots of algebraic equations are semialgebraic

`exists_sa_of_root`: let `Q ∈ ℚ̄[x][w]`, `Q ≠ 0`, and let `h` be continuous on `(0, x₀)` with
`Q(x, h(x)) = 0` there.  Then `h` coincides near `0+` with a function `ℝ → ℂ` that is
semialgebraic over the real algebraic numbers.

The proof is first-order: for each `j` the `j`-th root of `Q(x, ·)` in the lexicographic order of
`(Re, Im)` (`kth`, `sigma`) is a semialgebraic function of `x`, defined by counting the roots
below it with a tuple `Fin j → ℂ`.  Semialgebraic functions `ℝ → ℝ` are continuous off a finite
set (`sa_continuousAt_finite`), so on a short interval `(0, ε)` the number of roots is constant and
the ordered roots are continuous and pairwise distinct; a continuous root then coincides with one
of them on all of `(0, ε)` (connectedness).
-/

@[expose] public section
noncomputable section

open Filter Topology Set Polynomial Problem26
open OAI.NumberTheory.Transcendence

namespace SemialgMoments.ArithVar.Incl

open SemialgMoments.OneVar

/-! ## The lexicographic order on `ℂ` -/

/-- Lexicographic strict order of `(Re, Im)`. -/
def lexLt (u w : ℂ) : Prop := u.re < w.re ∨ (u.re = w.re ∧ u.im < w.im)

theorem lexLt_irrefl (u : ℂ) : ¬ lexLt u u := by
  rintro (h | ⟨-, h⟩) <;> exact lt_irrefl _ h

theorem lexLt_trans {u v w : ℂ} (h1 : lexLt u v) (h2 : lexLt v w) : lexLt u w := by
  rcases h1 with h1 | ⟨e1, h1⟩ <;> rcases h2 with h2 | ⟨e2, h2⟩
  · exact Or.inl (h1.trans h2)
  · exact Or.inl (h1.trans_le e2.le)
  · exact Or.inl (e1.le.trans_lt h2)
  · exact Or.inr ⟨e1.trans e2, h1.trans h2⟩

theorem lexLt_total {u w : ℂ} (h : u ≠ w) : lexLt u w ∨ lexLt w u := by
  rcases lt_trichotomy u.re w.re with h1 | h1 | h1
  · exact Or.inl (Or.inl h1)
  · rcases lt_trichotomy u.im w.im with h2 | h2 | h2
    · exact Or.inl (Or.inr ⟨h1, h2⟩)
    · exact absurd (Complex.ext h1 h2) h
    · exact Or.inr (Or.inr ⟨h1.symm, h2⟩)
  · exact Or.inr (Or.inl h1)

/-! ## The `j`-th root -/

variable (Q : KZ.Qbar[X][X])

/-- The roots of `Q(x, ·)` lexicographically below `w`. -/
def below (x : ℝ) (w : ℂ) : Set ℂ := {u | bev Q (x : ℂ) u = 0 ∧ lexLt u w}

/-- `w` is the `j`-th root (from `0`) of `Q(x, ·)`: exactly `j` roots lie below it.  Stated in
first-order form, with a tuple enumerating the roots below `w`. -/
def Kth (j : ℕ) (x : ℝ) (w : ℂ) : Prop :=
  bev Q (x : ℂ) w = 0 ∧ ∃ v : Fin j → ℂ, (∀ i i', v i = v i' → i = i') ∧
    (∀ i, bev Q (x : ℂ) (v i) = 0 ∧ lexLt (v i) w) ∧
      ∀ u, bev Q (x : ℂ) u = 0 → lexLt u w → ∃ i, v i = u

variable {Q}

theorem kth_iff {j : ℕ} {x : ℝ} {w : ℂ} :
    Kth Q j x w ↔ bev Q (x : ℂ) w = 0 ∧ (below Q x w).Finite ∧ (below Q x w).ncard = j := by
  constructor
  · rintro ⟨hw, v, hinj, hv, hall⟩
    have hrange : below Q x w = range v := by
      ext u
      constructor
      · rintro ⟨h1, h2⟩
        obtain ⟨i, hi⟩ := hall u h1 h2
        exact ⟨i, hi⟩
      · rintro ⟨i, rfl⟩
        exact hv i
    refine ⟨hw, hrange ▸ finite_range v, ?_⟩
    rw [hrange, ncard_range_of_injective (fun i i' h => hinj i i' h), Nat.card_eq_fintype_card,
      Fintype.card_fin]
  · rintro ⟨hw, hfin, hcard⟩
    have := hfin.to_subtype
    have hc : Nat.card (below Q x w) = j := by rw [Nat.card_coe_set_eq, hcard]
    set e := (Finite.equivFin (below Q x w)).trans (finCongr hc) with he
    refine ⟨hw, fun i => (e.symm i).1, fun i i' h => e.symm.injective (Subtype.ext h),
      fun i => (e.symm i).2, fun u h1 h2 => ⟨e ⟨u, h1, h2⟩, by simp⟩⟩

theorem kth_unique {j : ℕ} {x : ℝ} {w w' : ℂ} (h : Kth Q j x w) (h' : Kth Q j x w') : w = w' := by
  by_contra hne
  have key : ∀ {w w' : ℂ}, Kth Q j x w → Kth Q j x w' → lexLt w w' → False := by
    intro w w' h h' hlt
    obtain ⟨hw, hf, hc⟩ := kth_iff.1 h
    obtain ⟨hw', hf', hc'⟩ := kth_iff.1 h'
    have hss : below Q x w ⊂ below Q x w' := by
      refine ssubset_iff_subset_ne.2 ⟨fun u hu => ⟨hu.1, lexLt_trans hu.2 hlt⟩, fun e => ?_⟩
      have : w ∈ below Q x w' := ⟨hw, hlt⟩
      rw [← e] at this
      exact lexLt_irrefl _ this.2
    have := ncard_lt_ncard hss hf'
    omega
  rcases lexLt_total hne with hlt | hlt
  · exact key h h' hlt
  · exact key h' h hlt

theorem kth_inj {j j' : ℕ} {x : ℝ} {w : ℂ} (h : Kth Q j x w) (h' : Kth Q j' x w) : j = j' := by
  rw [← (kth_iff.1 h).2.2, ← (kth_iff.1 h').2.2]

/-- The roots of `Q(x, ·)`. -/
def rootsAt (Q : KZ.Qbar[X][X]) (x : ℝ) : Set ℂ := {u | bev Q (x : ℂ) u = 0}

theorem below_subset (x : ℝ) (w : ℂ) : below Q x w ⊆ rootsAt Q x := fun _ h => h.1

/-- Every root is the `j`-th root for `j` the number of roots below it. -/
theorem kth_of_root {x : ℝ} (hZ : (rootsAt Q x).Finite) {w : ℂ} (hw : bev Q (x : ℂ) w = 0) :
    Kth Q (below Q x w).ncard x w ∧ (below Q x w).ncard < (rootsAt Q x).ncard := by
  refine ⟨kth_iff.2 ⟨hw, hZ.subset (below_subset x w), rfl⟩, ?_⟩
  refine ncard_lt_ncard (ssubset_iff_subset_ne.2 ⟨below_subset x w, fun e => ?_⟩) hZ
  have : w ∈ below Q x w := by rw [e]; exact hw
  exact lexLt_irrefl _ this.2

/-- For `j` below the number of roots, the `j`-th root exists. -/
theorem exists_kth {x : ℝ} (hZ : (rootsAt Q x).Finite) {j : ℕ} (hj : j < (rootsAt Q x).ncard) :
    ∃ w, Kth Q j x w := by
  have hsurj := surj_on_of_inj_on_of_ncard_le (s := rootsAt Q x)
    (t := ((Finset.range (rootsAt Q x).ncard : Finset ℕ) : Set ℕ))
    (fun w _ => (below Q x w).ncard)
    (fun w hw => by
      simp only [Finset.coe_range, mem_Iio]
      exact (kth_of_root hZ hw).2)
    (fun w w' hw hw' e => kth_unique (kth_of_root hZ hw).1 (e ▸ (kth_of_root hZ hw').1))
    (by rw [ncard_coe_finset, Finset.card_range]) (Finset.finite_toSet _)
  obtain ⟨w, hw, e⟩ := hsurj j (by simpa using hj)
  exact ⟨w, e ▸ (kth_of_root hZ hw).1⟩

open Classical in
/-- The `j`-th root, `0` if there is none. -/
def sigma (Q : KZ.Qbar[X][X]) (j : ℕ) (x : ℝ) : ℂ :=
  if h : ∃ w, Kth Q j x w then h.choose else 0

theorem sigma_spec {j : ℕ} {x : ℝ} {w : ℂ} (h : Kth Q j x w) : sigma Q j x = w := by
  have h' : ∃ w, Kth Q j x w := ⟨w, h⟩
  rw [sigma, dite_eq_left h']
  exact kth_unique h'.choose_spec h

theorem kth_sigma {j : ℕ} {x : ℝ} (h : ∃ w, Kth Q j x w) : Kth Q j x (sigma Q j x) := by
  obtain ⟨w, hw⟩ := h
  rwa [sigma_spec hw]

/-! ## Definability -/

theorem sa_bev (Q : KZ.Qbar[X][X]) {X : Type*} [Geo.SACoord X] {f g : X → ℂ}
    (hf : Geo.SA ∅ f) (hg : Geo.SA ∅ g) : Geo.SA ∅ (fun x => bev Q (f x) (g x)) := by
  have e : (fun x => bev Q (f x) (g x)) = fun x => ∑ i ∈ Finset.range (Q.natDegree + 1),
      (∑ k ∈ Finset.range ((Q.coeff i).natDegree + 1),
        (algebraMap KZ.Qbar ℂ ((Q.coeff i).coeff k)) * f x ^ k) * g x ^ i := by
    funext x
    rw [bev_eq_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [eval₂_eq_sum_range]
  rw [e]
  have hc : ∀ i k, Geo.SA ∅ (fun _ : X => (algebraMap KZ.Qbar ℂ ((Q.coeff i).coeff k))) :=
    fun i k => sa_qbar ((Q.coeff i).coeff k).2
  refine Geo.SA.sum fun i _ => Geo.SA.mul (Geo.SA.sum fun k _ => Geo.SA.mul (hc i k)
    (Geo.SA.pow hf k)) (Geo.SA.pow hg i)

theorem sa_kth (Q : KZ.Qbar[X][X]) (j : ℕ) :
    Geo.SA ∅ (fun t : ℝ × ℂ => Kth Q j t.1 t.2) := by
  have hb : ∀ {X : Type} [Geo.SACoord X] {f g : X → ℂ}, Geo.SA ∅ f → Geo.SA ∅ g →
      Geo.SA ∅ (fun x => bev Q (f x) (g x) = 0) := fun hf hg =>
    Geo.SA.eq (sa_bev Q hf hg) Geo.SA.zero
  unfold Kth lexLt
  refine Geo.SA.and (hb (by sadef) (by sadef)) ?_
  refine Geo.SA.ex ?_
  refine Geo.SA.and ?_ (Geo.SA.and ?_ ?_)
  · sadef
  · refine Geo.SA.forall_finite fun i => Geo.SA.and (hb (by sadef) (by sadef)) (by sadef)
  · refine Geo.SA.all ?_
    refine Geo.SA.imp (hb (by sadef) (by sadef)) (Geo.SA.imp (by sadef) (by sadef))

theorem sa_sigma (Q : KZ.Qbar[X][X]) (j : ℕ) : Geo.SA ∅ (sigma Q j) := by
  have hk := sa_kth Q j
  refine Geo.SA.of_iff (fun x w => Kth Q j x w ∨ ((¬ ∃ w', Kth Q j x w') ∧ w = 0)) ?_ ?_
  · sadef
  · intro x w
    constructor
    · rintro rfl
      by_cases h : ∃ w', Kth Q j x w'
      · exact Or.inl (kth_sigma h)
      · refine Or.inr ⟨h, ?_⟩
        rw [sigma, dite_eq_right h]
    · rintro (h | ⟨h, rfl⟩)
      · exact sigma_spec h
      · rw [sigma, dite_eq_right h]

open Classical in
theorem sa_ind (Q : KZ.Qbar[X][X]) (j : ℕ) :
    Geo.SA ∅ (fun x : ℝ => if ∃ w, Kth Q j x w then (1 : ℝ) else 0) := by
  have hk := sa_kth Q j
  sadef

/-! ## Finiteness of the roots -/

/-- The specialisation `Q(x, ·) ∈ ℂ[w]`. -/
def specR (Q : KZ.Qbar[X][X]) (x : ℝ) : ℂ[X] := Q.map (eval₂RingHom (algebraMap KZ.Qbar ℂ) x)

theorem eval_specR (x : ℝ) (w : ℂ) : (specR Q x).eval w = bev Q (x : ℂ) w := by
  rw [specR, eval_map]; rfl

theorem specR_ne_zero {x : ℝ} (hx : Q.leadingCoeff.eval₂ (algebraMap KZ.Qbar ℂ) (x : ℂ) ≠ 0) :
    specR Q x ≠ 0 := by
  intro h
  have := congrArg (fun P : ℂ[X] => P.coeff Q.natDegree) h
  simp only [specR, coeff_map, coeff_zero] at this
  exact hx this

theorem rootsAt_finite {x : ℝ} (hx : specR Q x ≠ 0) :
    (rootsAt Q x).Finite ∧ (rootsAt Q x).ncard ≤ Q.natDegree := by
  have e : rootsAt Q x = ((specR Q x).roots.toFinset : Set ℂ) := by
    ext w
    simp only [rootsAt, mem_ofPred_eq, Finset.mem_coe, Multiset.mem_toFinset,
      mem_roots hx, IsRoot.def, eval_specR]
  refine ⟨e ▸ Finset.finite_toSet _, ?_⟩
  rw [e, ncard_coe_finset]
  calc (specR Q x).roots.toFinset.card ≤ Multiset.card (specR Q x).roots :=
        Multiset.toFinset_card_le _
    _ ≤ (specR Q x).natDegree := card_roots' _
    _ ≤ Q.natDegree := natDegree_map_le

theorem finite_lead_zero (hQ : Q ≠ 0) :
    {x : ℝ | Q.leadingCoeff.eval₂ (algebraMap KZ.Qbar ℂ) (x : ℂ) = 0}.Finite := by
  set L : ℂ[X] := Q.leadingCoeff.map (algebraMap KZ.Qbar ℂ) with hL
  have hL0 : L ≠ 0 := by
    rw [hL, Ne, Polynomial.map_eq_zero_iff (algebraMap KZ.Qbar ℂ).injective]
    exact leadingCoeff_ne_zero.2 hQ
  have hfin : {z : ℂ | L.eval z = 0}.Finite := by
    have : {z : ℂ | L.eval z = 0} = (L.roots.toFinset : Set ℂ) := by
      ext z; simp [mem_roots hL0]
    rw [this]; exact Finset.finite_toSet _
  refine (hfin.preimage Complex.ofReal_injective.injOn).subset fun x hx => ?_
  simp only [mem_preimage, mem_ofPred_eq, hL, eval_map]
  exact hx

/-! ## Topology on a short interval -/

theorem exists_Ioo_avoid {B : Set ℝ} (hB : B.Finite) {x₀ : ℝ} (hx₀ : 0 < x₀) :
    ∃ ε, 0 < ε ∧ ε ≤ x₀ ∧ ∀ x ∈ Ioo 0 ε, x ∉ B := by
  have h : ∀ᶠ x in 𝓝[>] (0 : ℝ), ∀ y ∈ B, x ≠ y := by
    refine (eventually_all_finite hB).2 fun y _ => ?_
    rcases le_or_gt y 0 with hy | hy
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact (lt_of_le_of_lt hy hx).ne'
    · exact (eventually_lt_nhds hy).filter_mono nhdsWithin_le_nhds |>.mono fun x hx => hx.ne
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h
  refine ⟨min u x₀, lt_min hu hx₀, min_le_right _ _, fun x hx hxB => ?_⟩
  exact hsub ⟨hx.1, hx.2.trans_le (min_le_left _ _)⟩ x hxB rfl

/-- A locally constant property on `(0, ε)` is constant. -/
theorem Ioo_const {ε : ℝ} {P : ℝ → Prop} (hP : ∀ x ∈ Ioo 0 ε, ∀ᶠ y in 𝓝 x, (P y ↔ P x))
    {x y : ℝ} (hx : x ∈ Ioo 0 ε) (hy : y ∈ Ioo 0 ε) (h : P x) : P y := by
  set U := {z | z ∈ Ioo 0 ε ∧ P z}
  set V := {z | z ∈ Ioo 0 ε ∧ ¬ P z}
  have hU : IsOpen U := isOpen_iff_mem_nhds.2 fun z hz => by
    filter_upwards [Ioo_mem_nhds hz.1.1 hz.1.2, hP z hz.1] with w hw e
    exact ⟨hw, e.2 hz.2⟩
  have hV : IsOpen V := isOpen_iff_mem_nhds.2 fun z hz => by
    filter_upwards [Ioo_mem_nhds hz.1.1 hz.1.2, hP z hz.1] with w hw e
    exact ⟨hw, fun h => hz.2 (e.1 h)⟩
  have hsub := isPreconnected_Ioo.subset_left_of_subset_union hU hV
    (Set.disjoint_left.2 fun z hz hz' => hz'.2 hz.2)
    (fun z hz => (em (P z)).elim (fun h => Or.inl ⟨hz, h⟩) (fun h => Or.inr ⟨hz, h⟩))
    ⟨x, hx, hx, h⟩
  exact (hsub hy).2

theorem continuousAt_of_re_im {f : ℝ → ℂ} {x : ℝ} (h1 : ContinuousAt (fun y => (f y).re) x)
    (h2 : ContinuousAt (fun y => (f y).im) x) : ContinuousAt f x := by
  have e : f = fun y => ((f y).re : ℂ) + ((f y).im : ℂ) * Complex.I :=
    funext fun y => (Complex.re_add_im (f y)).symm
  rw [e]
  exact ((Complex.continuous_ofReal.continuousAt.comp h1).add
    ((Complex.continuous_ofReal.continuousAt.comp h2).mul continuousAt_const))

/-! ## The theorem -/

open Classical in
/-- **A continuous root of an algebraic equation over `ℚ̄` is semialgebraic near `0+`.** -/
theorem exists_sa_of_root (hQ : Q ≠ 0) {h : ℝ → ℂ} {x₀ : ℝ} (hx₀ : 0 < x₀)
    (hc : ∀ x ∈ Ioo 0 x₀, ContinuousAt h x) (hr : ∀ x ∈ Ioo 0 x₀, bev Q (x : ℂ) (h x) = 0) :
    ∃ k : ℝ → ℂ, Geo.SA ∅ k ∧ ∀ᶠ x in 𝓝[>] (0 : ℝ), h x = k x := by
  set d := Q.natDegree with hd
  set ind : ℕ → ℝ → ℝ := fun j x => if ∃ w, Kth Q j x w then (1 : ℝ) else 0 with hind
  set B : Set ℝ := {x : ℝ | Q.leadingCoeff.eval₂ (algebraMap KZ.Qbar ℂ) (x : ℂ) = 0} ∪
    ⋃ j ∈ Finset.range (d + 1), ({x | ¬ ContinuousAt (fun y => (sigma Q j y).re) x} ∪
      {x | ¬ ContinuousAt (fun y => (sigma Q j y).im) x} ∪ {x | ¬ ContinuousAt (ind j) x})
    with hB
  have hBfin : B.Finite := by
    refine (finite_lead_zero hQ).union (Finite.biUnion (Finset.finite_toSet _) fun j _ => ?_)
    refine ((sa_continuousAt_finite ?_).union (sa_continuousAt_finite ?_)).union
      (sa_continuousAt_finite (sa_ind Q j))
    · have := sa_sigma Q j; sadef
    · have := sa_sigma Q j; sadef
  obtain ⟨ε, hε, hεx₀, hεB⟩ := exists_Ioo_avoid hBfin hx₀
  have hI : ∀ x ∈ Ioo 0 ε, x ∈ Ioo 0 x₀ := fun x hx => ⟨hx.1, hx.2.trans_le hεx₀⟩
  -- facts at the points of `(0, ε)`
  have hspec : ∀ x ∈ Ioo 0 ε, specR Q x ≠ 0 := fun x hx =>
    specR_ne_zero fun h0 => hεB x hx (Or.inl h0)
  have hcont : ∀ x ∈ Ioo 0 ε, ∀ j ≤ d, ContinuousAt (sigma Q j) x ∧ ContinuousAt (ind j) x := by
    intro x hx j hj
    have hj' : j ∈ Finset.range (d + 1) := Finset.mem_range.2 (Nat.lt_succ_of_le hj)
    have hnot := hεB x hx
    simp only [hB, mem_union, mem_iUnion, mem_ofPred_eq, not_or, not_exists] at hnot
    have h3 := hnot.2 j hj'
    exact ⟨continuousAt_of_re_im (not_not.1 h3.1.1) (not_not.1 h3.1.2), not_not.1 h3.2⟩
  -- the number of roots is locally constant
  have hindc : ∀ x ∈ Ioo 0 ε, ∀ j ≤ d, ∀ᶠ y in 𝓝 x, ((∃ w, Kth Q j y w) ↔ ∃ w, Kth Q j x w) := by
    intro x hx j hj
    have hca := (hcont x hx j hj).2
    have := hca.eventually (Metric.ball_mem_nhds (ind j x) (by norm_num : (0 : ℝ) < 1 / 2))
    filter_upwards [this] with y hy
    rw [Real.dist_eq] at hy
    by_cases h1 : ∃ w, Kth Q j y w <;> by_cases h2 : ∃ w, Kth Q j x w <;>
      simp only [hind, h1, h2, ite_true, ite_false] at hy <;> norm_num at hy <;> tauto
  have hconst : ∀ j ≤ d, ∀ x ∈ Ioo 0 ε, ∀ y ∈ Ioo 0 ε,
      (∃ w, Kth Q j x w) → ∃ w, Kth Q j y w := fun j hj x hx y hy =>
    Ioo_const (P := fun z => ∃ w, Kth Q j z w) (fun z hz => hindc z hz j hj) hx hy
  -- the index at the midpoint
  set x₁ := ε / 2 with hx₁
  have hx₁I : x₁ ∈ Ioo 0 ε := ⟨by positivity, by linarith⟩
  obtain ⟨hZ₁, hZ₁d⟩ := rootsAt_finite (hspec x₁ hx₁I)
  set j₀ := (below Q x₁ (h x₁)).ncard with hj₀
  obtain ⟨hk₀, hlt₀⟩ := kth_of_root hZ₁ (hr x₁ (hI x₁ hx₁I))
  have hj₀d : j₀ ≤ d := by omega
  -- `h = σ_{j₀}` is locally constant
  have hloc : ∀ x ∈ Ioo 0 ε, ∀ᶠ y in 𝓝 x, (h y = sigma Q j₀ y ↔ h x = sigma Q j₀ x) := by
    intro x hx
    by_cases hxe : h x = sigma Q j₀ x
    · have hsep : ∀ j ∈ Finset.range (d + 1), ∀ᶠ y in 𝓝 x,
          (j ≠ j₀ → (∃ w, Kth Q j x w) → sigma Q j y ≠ h y) := by
        intro j hj
        by_cases hjj : j ≠ j₀
        · by_cases hE : ∃ w, Kth Q j x w
          · have hne : sigma Q j x ≠ h x := by
              intro e
              have h1 := kth_sigma hE
              have h2 : Kth Q j₀ x (sigma Q j₀ x) := by
                refine kth_sigma (hconst j₀ hj₀d x₁ hx₁I x hx ⟨_, hk₀⟩)
              rw [e, hxe] at h1
              exact hjj (kth_inj h1 h2)
            have hjd : j ≤ d := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
            filter_upwards [((hcont x hx j hjd).1.sub (hc x (hI x hx))).eventually_ne
              (sub_ne_zero.2 hne)] with y hy _ _
            exact sub_ne_zero.1 hy
          · exact Eventually.of_forall fun y _ h' => absurd h' hE
        · exact Eventually.of_forall fun y h' => absurd h' hjj
      have hind' : ∀ j ∈ Finset.range (d + 1), ∀ᶠ y in 𝓝 x,
          ((∃ w, Kth Q j y w) ↔ ∃ w, Kth Q j x w) := fun j hj =>
        hindc x hx j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))
      filter_upwards [(eventually_all_finset _).2 hsep, (eventually_all_finset _).2 hind',
        Ioo_mem_nhds hx.1 hx.2] with y hy1 hy2 hyI
      refine iff_of_true ?_ hxe
      obtain ⟨hZy, hZyd⟩ := rootsAt_finite (hspec y hyI)
      obtain ⟨hky, hlty⟩ := kth_of_root hZy (hr y (hI y hyI))
      set j := (below Q y (h y)).ncard with hj
      have hjr : j ∈ Finset.range (d + 1) := Finset.mem_range.2 (by omega)
      by_cases hjj : j = j₀
      · rw [← hjj]; exact (sigma_spec hky).symm
      · exact absurd (sigma_spec hky) (hy1 j hjr hjj ((hy2 j hjr).1 ⟨_, hky⟩))
    · filter_upwards [((hc x (hI x hx)).sub (hcont x hx j₀ hj₀d).1).eventually_ne
        (sub_ne_zero.2 hxe)] with y hy
      exact iff_of_false (fun e => hy (sub_eq_zero.2 e)) hxe
  have hall : ∀ y ∈ Ioo 0 ε, h y = sigma Q j₀ y := fun y hy =>
    Ioo_const (P := fun z => h z = sigma Q j₀ z) hloc hx₁I hy (sigma_spec hk₀).symm
  refine ⟨sigma Q j₀, sa_sigma Q j₀, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT hε] with y hy using hall y hy

end SemialgMoments.ArithVar.Incl
