module

public import SemialgMoments.New.ArithVarTwoDefs

/-!
# Hardt triviality over a `1`-dimensional base for finitely many points of the plane

`exists_shear`: finitely many semialgebraic points `z a r ∈ ℂ`, continuous and pairwise identical
or everywhere distinct on `(0, ε)`, are moved from a rational base point `rs` to `r` by an explicit
semialgebraic family of homeomorphisms `h r` of `ℂ`: after the rotation `w ↦ lam * w`
(`lam = 1 + k i`, chosen so that the real parts of distinct points are distinct near `0+`),
`h r` is the shear `a + i b ↦ A_r(a) + i (b + B_r(a))` with `A_r`, `B_r` piecewise linear
(`plg`) with nodes at the real parts at `rs`.  BCR-free: o-minimality only enters through
`sa_continuousAt_finite`.
-/

@[expose] public section
noncomputable section

open Filter Topology Set
open OAI.NumberTheory.Transcendence

namespace SemialgMoments.ArithVar.Two

open SemialgMoments.OneVar

/-! ## Piecewise-linear interpolation on the line -/

/-- The piecewise-linear function through `(P i, Q i)`, `i ≤ n`, with slope `c` outside
`[P 0, P n]`. -/
def plg (P Q : ℕ → ℝ) (n : ℕ) (c a : ℝ) : ℝ :=
  Q 0 + c * min (a - P 0) 0 +
    ∑ i ∈ Finset.range n, (Q (i + 1) - Q i) / (P (i + 1) - P i) *
      (max (a - P i) 0 - max (a - P (i + 1)) 0) + c * max (a - P n) 0

section plg

variable {P Q : ℕ → ℝ} {n : ℕ}

theorem plg_mono (hP : ∀ i < n, P i < P (i + 1)) {i j : ℕ} (hij : i ≤ j) (hjn : j ≤ n) :
    P i ≤ P j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ m hm ih => exact (ih (by omega)).trans (hP m (by omega)).le

theorem plg_sum_zero (hP : ∀ i < n, P i < P (i + 1)) {a : ℝ} (ha : a ≤ P 0) :
    ∀ m ≤ n, ∑ i ∈ Finset.range m, (Q (i + 1) - Q i) / (P (i + 1) - P i) *
      (max (a - P i) 0 - max (a - P (i + 1)) 0) = 0 := by
  intro m hm
  refine Finset.sum_eq_zero fun i hi => ?_
  have h1 := plg_mono hP (Nat.zero_le i) (by simp at hi; omega)
  have h2 := plg_mono hP (Nat.zero_le (i + 1)) (by simp at hi; omega)
  rw [max_eq_right (by linarith), max_eq_right (by linarith)]; ring

theorem plg_sum_low (hP : ∀ i < n, P i < P (i + 1)) {a : ℝ} :
    ∀ m ≤ n, P m ≤ a → ∑ i ∈ Finset.range m, (Q (i + 1) - Q i) / (P (i + 1) - P i) *
      (max (a - P i) 0 - max (a - P (i + 1)) 0) = Q m - Q 0 := by
  intro m
  induction m with
  | zero => intros; simp
  | succ m ih =>
    intro hm ha
    have hlt := hP m (by omega)
    rw [Finset.sum_range_succ, ih (by omega) ((hlt.le).trans ha),
      max_eq_left (by linarith), max_eq_left (by linarith)]
    field_simp [(sub_pos.2 hlt).ne']
    ring

theorem plg_sum_mid (hP : ∀ i < n, P i < P (i + 1)) {k : ℕ} (hk : k < n) {a : ℝ}
    (h1 : P k ≤ a) (h2 : a ≤ P (k + 1)) :
    ∀ m, k < m → m ≤ n → ∑ i ∈ Finset.range m, (Q (i + 1) - Q i) / (P (i + 1) - P i) *
      (max (a - P i) 0 - max (a - P (i + 1)) 0) =
        Q k - Q 0 + (Q (k + 1) - Q k) / (P (k + 1) - P k) * (a - P k) := by
  intro m hkm
  induction m, hkm using Nat.le_induction with
  | base =>
    intro _
    rw [Finset.sum_range_succ, plg_sum_low hP k hk.le h1, max_eq_left (by linarith),
      max_eq_right (by linarith)]
    ring
  | succ m hm ih =>
    intro hmn
    have e1 := plg_mono hP (show k + 1 ≤ m by omega) (by omega)
    have e2 := plg_mono hP (show k + 1 ≤ m + 1 by omega) (by omega)
    rw [Finset.sum_range_succ, ih (by omega), max_eq_right (by linarith),
      max_eq_right (by linarith)]
    ring

theorem plg_le (hP : ∀ i < n, P i < P (i + 1)) {c a : ℝ} (ha : a ≤ P 0) :
    plg P Q n c a = Q 0 + c * (a - P 0) := by
  have := plg_mono hP (Nat.zero_le n) le_rfl
  rw [plg, plg_sum_zero hP ha n le_rfl, min_eq_left (by linarith), max_eq_right (by linarith)]
  ring

theorem plg_ge (hP : ∀ i < n, P i < P (i + 1)) {c a : ℝ} (ha : P n ≤ a) :
    plg P Q n c a = Q n + c * (a - P n) := by
  have := plg_mono hP (Nat.zero_le n) le_rfl
  rw [plg, plg_sum_low hP n le_rfl ha, min_eq_right (by linarith), max_eq_left (by linarith)]
  ring

theorem plg_mid (hP : ∀ i < n, P i < P (i + 1)) {c a : ℝ} {k : ℕ} (hk : k < n)
    (h1 : P k ≤ a) (h2 : a ≤ P (k + 1)) :
    plg P Q n c a = Q k + (Q (k + 1) - Q k) / (P (k + 1) - P k) * (a - P k) := by
  have e0 := plg_mono hP (Nat.zero_le k) hk.le
  have e1 := plg_mono hP (show k + 1 ≤ n by omega) le_rfl
  rw [plg, plg_sum_mid hP hk h1 h2 n hk le_rfl, min_eq_right (by linarith),
    max_eq_right (by linarith)]
  ring

theorem plg_cases (hP : ∀ i < n, P i < P (i + 1)) (a : ℝ) :
    a ≤ P 0 ∨ P n ≤ a ∨ ∃ k < n, P k ≤ a ∧ a ≤ P (k + 1) := by
  induction n with
  | zero => rcases le_total a (P 0) with h | h <;> simp [h]
  | succ n ih =>
    rcases ih (fun i hi => hP i (by omega)) with h | h | ⟨k, hk, h1, h2⟩
    · exact Or.inl h
    · rcases le_total a (P (n + 1)) with h' | h'
      · exact Or.inr (Or.inr ⟨n, by omega, h, h'⟩)
      · exact Or.inr (Or.inl h')
    · exact Or.inr (Or.inr ⟨k, by omega, h1, h2⟩)

theorem plg_node (hP : ∀ i < n, P i < P (i + 1)) {c : ℝ} {k : ℕ} (hk : k ≤ n) :
    plg P Q n c (P k) = Q k := by
  rcases hk.lt_or_eq with hk | rfl
  · rw [plg_mid hP hk le_rfl (hP k hk).le]; ring
  · rw [plg_ge hP le_rfl]; ring

theorem plg_self (hP : ∀ i < n, P i < P (i + 1)) (a : ℝ) : plg P P n 1 a = a := by
  rcases plg_cases hP a with h | h | ⟨k, hk, h1, h2⟩
  · rw [plg_le hP h]; ring
  · rw [plg_ge hP h]; ring
  · rw [plg_mid hP hk h1 h2, div_self (sub_pos.2 (hP k hk)).ne']; ring

theorem plg_zero (hQ : ∀ i, Q i = 0) (a : ℝ) : plg P Q n 0 a = 0 := by
  simp [plg, hQ]

theorem plg_inv (hP : ∀ i < n, P i < P (i + 1)) (hQ : ∀ i < n, Q i < Q (i + 1)) (a : ℝ) :
    plg Q P n 1 (plg P Q n 1 a) = a := by
  rcases plg_cases hP a with h | h | ⟨k, hk, h1, h2⟩
  · rw [plg_le hP h, plg_le hQ (by linarith)]; ring
  · rw [plg_ge hP h, plg_ge hQ (by linarith)]; ring
  · have hp := sub_pos.2 (hP k hk)
    have hq := sub_pos.2 (hQ k hk)
    have hs : 0 ≤ (Q (k + 1) - Q k) / (P (k + 1) - P k) * (a - P k) :=
      mul_nonneg (div_nonneg hq.le hp.le) (by linarith)
    have hs' : (Q (k + 1) - Q k) / (P (k + 1) - P k) * (a - P k) ≤ Q (k + 1) - Q k := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hp]; nlinarith
    rw [plg_mid hP hk h1 h2, plg_mid hQ hk (by linarith) (by linarith)]
    field_simp
    ring

end plg

/-- `f` is affine along the segment from `a₁` to `a₂`. -/
def AffSeg (f : ℝ → ℝ) (a₁ a₂ : ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ t → t ≤ 1 → f (a₁ + t * (a₂ - a₁)) = f a₁ + t * (f a₂ - f a₁)

theorem seg_bounds {a₁ a₂ t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    min a₁ a₂ ≤ a₁ + t * (a₂ - a₁) ∧ a₁ + t * (a₂ - a₁) ≤ max a₁ a₂ := by
  rcases le_total a₁ a₂ with h | h
  · rw [min_eq_left h, max_eq_right h]; constructor <;> nlinarith
  · rw [min_eq_right h, max_eq_left h]; constructor <;> nlinarith

theorem affSeg_max {a₁ a₂ p : ℝ} (hno : ¬ (min a₁ a₂ < p ∧ p < max a₁ a₂)) :
    AffSeg (fun a => max (a - p) 0) a₁ a₂ := by
  intro t ht0 ht1
  obtain ⟨hs1, hs2⟩ := seg_bounds (a₁ := a₁) (a₂ := a₂) ht0 ht1
  have m1 := min_le_left a₁ a₂
  have m2 := min_le_right a₁ a₂
  have m3 := le_max_left a₁ a₂
  have m4 := le_max_right a₁ a₂
  by_cases hp : p ≤ min a₁ a₂
  · simp only
    rw [max_eq_left (by linarith), max_eq_left (by linarith), max_eq_left (by linarith)]; ring
  · have : max a₁ a₂ ≤ p := by
      by_contra h; exact hno ⟨lt_of_not_ge hp, lt_of_not_ge h⟩
    simp only
    rw [max_eq_right (by linarith), max_eq_right (by linarith), max_eq_right (by linarith)]; ring

theorem affSeg_min {a₁ a₂ p : ℝ} (hno : ¬ (min a₁ a₂ < p ∧ p < max a₁ a₂)) :
    AffSeg (fun a => min (a - p) 0) a₁ a₂ := by
  intro t ht0 ht1
  obtain ⟨hs1, hs2⟩ := seg_bounds (a₁ := a₁) (a₂ := a₂) ht0 ht1
  have m1 := min_le_left a₁ a₂
  have m2 := min_le_right a₁ a₂
  have m3 := le_max_left a₁ a₂
  have m4 := le_max_right a₁ a₂
  by_cases hp : p ≤ min a₁ a₂
  · simp only
    rw [min_eq_right (by linarith), min_eq_right (by linarith), min_eq_right (by linarith)]; ring
  · have : max a₁ a₂ ≤ p := by
      by_contra h; exact hno ⟨lt_of_not_ge hp, lt_of_not_ge h⟩
    simp only
    rw [min_eq_left (by linarith), min_eq_left (by linarith), min_eq_left (by linarith)]; ring

theorem AffSeg.add {f g : ℝ → ℝ} {a₁ a₂ : ℝ} (hf : AffSeg f a₁ a₂) (hg : AffSeg g a₁ a₂) :
    AffSeg (fun a => f a + g a) a₁ a₂ := by
  intro t ht0 ht1; simp only; rw [hf t ht0 ht1, hg t ht0 ht1]; ring

theorem AffSeg.sub {f g : ℝ → ℝ} {a₁ a₂ : ℝ} (hf : AffSeg f a₁ a₂) (hg : AffSeg g a₁ a₂) :
    AffSeg (fun a => f a - g a) a₁ a₂ := by
  intro t ht0 ht1; simp only; rw [hf t ht0 ht1, hg t ht0 ht1]; ring

theorem AffSeg.const_mul {f : ℝ → ℝ} {a₁ a₂ : ℝ} (c : ℝ) (hf : AffSeg f a₁ a₂) :
    AffSeg (fun a => c * f a) a₁ a₂ := by
  intro t ht0 ht1; simp only; rw [hf t ht0 ht1]; ring

theorem affSeg_const (c a₁ a₂ : ℝ) : AffSeg (fun _ => c) a₁ a₂ := by
  intro t _ _; ring

theorem affSeg_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {a₁ a₂ : ℝ}
    (hf : ∀ i ∈ s, AffSeg (f i) a₁ a₂) : AffSeg (fun a => ∑ i ∈ s, f i a) a₁ a₂ := by
  classical
  induction s using Finset.induction_on with
  | empty => intro t _ _; simp
  | insert j s hj ih =>
    intro t ht0 ht1
    simp only [Finset.sum_insert hj]
    have := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)) t ht0 ht1
    simp only at this
    rw [hf j (Finset.mem_insert_self j s) t ht0 ht1, this]
    ring

theorem plg_aff {P Q : ℕ → ℝ} {n : ℕ} {c a₁ a₂ : ℝ}
    (hno : ∀ i ≤ n, ¬ (min a₁ a₂ < P i ∧ P i < max a₁ a₂)) :
    AffSeg (plg P Q n c) a₁ a₂ := by
  unfold plg
  refine (((affSeg_const _ _ _).add ((affSeg_min (hno 0 (Nat.zero_le n))).const_mul c)).add
    (affSeg_sum _ fun i hi => ?_)).add ((affSeg_max (hno n le_rfl)).const_mul c)
  have hi : i < n := by simpa using hi
  exact ((affSeg_max (hno i hi.le)).sub (affSeg_max (hno (i + 1) hi))).const_mul _

theorem plg_contOn {X : Type*} [TopologicalSpace X] {s : Set X} {P Q : X → ℕ → ℝ} {n : ℕ}
    {a : X → ℝ} (c : ℝ) (hP : ∀ i, ContinuousOn (fun x => P x i) s)
    (hQ : ∀ i, ContinuousOn (fun x => Q x i) s) (ha : ContinuousOn a s)
    (hne : ∀ x ∈ s, ∀ i < n, P x (i + 1) - P x i ≠ 0) :
    ContinuousOn (fun x => plg (P x) (Q x) n c (a x)) s := by
  unfold plg
  have hmax : ∀ i, ContinuousOn (fun x => max (a x - P x i) 0) s := fun i =>
    ContinuousOn.sup (ha.sub (hP i)) continuousOn_const
  refine (((hQ 0).add (continuousOn_const.mul
    (ContinuousOn.inf (ha.sub (hP 0)) continuousOn_const))).add
    (continuousOn_finsetSum _ fun i hi => ?_)).add (continuousOn_const.mul (hmax n))
  have hi : i < n := by simpa using hi
  exact (((hQ (i + 1)).sub (hQ i)).div ((hP (i + 1)).sub (hP i)) fun x hx => hne x hx i hi).mul
    ((hmax i).sub (hmax (i + 1)))

/-! ## The shear of the plane -/

/-- The shear `a + i b ↦ A(a) + i (b + B(a))`, `A` the PL map with `A (P k) = Q k` (slope `1`
outside), `B` the PL interpolation of `V` (constant outside). -/
def shS (P Q V : ℕ → ℝ) (n : ℕ) (u : ℂ) : ℂ :=
  ⟨plg P Q n 1 u.re, u.im + plg P V n 0 u.re⟩

/-- The inverse shear. -/
def shT (P Q V : ℕ → ℝ) (n : ℕ) (v : ℂ) : ℂ :=
  ⟨plg Q P n 1 v.re, v.im - plg P V n 0 (plg Q P n 1 v.re)⟩

section shear

variable {P Q V : ℕ → ℝ} {n : ℕ}

theorem shT_shS (hP : ∀ i < n, P i < P (i + 1)) (hQ : ∀ i < n, Q i < Q (i + 1)) (u : ℂ) :
    shT P Q V n (shS P Q V n u) = u := by
  apply Complex.ext <;> simp [shS, shT, plg_inv hP hQ]

theorem shS_shT (hP : ∀ i < n, P i < P (i + 1)) (hQ : ∀ i < n, Q i < Q (i + 1)) (v : ℂ) :
    shS P Q V n (shT P Q V n v) = v := by
  apply Complex.ext <;> simp [shS, shT, plg_inv hQ hP]

theorem shS_node (hP : ∀ i < n, P i < P (i + 1)) {k : ℕ} (hk : k ≤ n) (w : ℝ) :
    shS P Q V n ⟨P k, w⟩ = ⟨Q k, w + V k⟩ := by
  simp [shS, plg_node hP hk]

theorem shS_self (hP : ∀ i < n, P i < P (i + 1)) (hV : ∀ i, V i = 0) (u : ℂ) :
    shS P P V n u = u := by
  apply Complex.ext <;> simp [shS, plg_self hP, plg_zero hV]

theorem shS_aff {u₁ u₂ : ℂ} (hno : ∀ i ≤ n, ¬ (min u₁.re u₂.re < P i ∧ P i < max u₁.re u₂.re))
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    shS P Q V n (u₁ + t * (u₂ - u₁)) = shS P Q V n u₁ + t * (shS P Q V n u₂ - shS P Q V n u₁) := by
  have hA := plg_aff (Q := Q) (c := 1) hno t ht0 ht1
  have hB := plg_aff (Q := V) (c := 0) hno t ht0 ht1
  apply Complex.ext <;> simp [shS, hA, hB]; ring

end shear

/-! ## Lipschitz bounds -/

theorem lipE_add {X : Type*} [PseudoMetricSpace X] {f g : X → ℝ}
    (hf : ∃ L, LipschitzWith L f) (hg : ∃ L, LipschitzWith L g) :
    ∃ L, LipschitzWith L (fun x => f x + g x) := by
  obtain ⟨L₁, h₁⟩ := hf; obtain ⟨L₂, h₂⟩ := hg; exact ⟨_, h₁.add h₂⟩

theorem lipE_sub {X : Type*} [PseudoMetricSpace X] {f g : X → ℝ}
    (hf : ∃ L, LipschitzWith L f) (hg : ∃ L, LipschitzWith L g) :
    ∃ L, LipschitzWith L (fun x => f x - g x) := by
  obtain ⟨L₁, h₁⟩ := hf; obtain ⟨L₂, h₂⟩ := hg; exact ⟨_, h₁.sub h₂⟩

theorem lipE_cmul {X : Type*} [PseudoMetricSpace X] {f : X → ℝ} (c : ℝ)
    (hf : ∃ L, LipschitzWith L f) : ∃ L, LipschitzWith L (fun x => c * f x) := by
  obtain ⟨L, h⟩ := hf; exact ⟨_, (lipschitzWith_smul c).comp h⟩

theorem lipE_sum {X ι : Type*} [PseudoMetricSpace X] (s : Finset ι) {f : ι → X → ℝ}
    (hf : ∀ i ∈ s, ∃ L, LipschitzWith L (f i)) :
    ∃ L, LipschitzWith L (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp [LipschitzWith.const (0 : ℝ)]⟩
  | insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact lipE_add (hf j (Finset.mem_insert_self j s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

theorem plg_lip (P Q : ℕ → ℝ) (n : ℕ) (c : ℝ) : ∃ L, LipschitzWith L (plg P Q n c) := by
  have hx : ∀ p : ℝ, LipschitzWith (1 + 0) (fun a : ℝ => a - p) := fun p =>
    LipschitzWith.id.sub (LipschitzWith.const p)
  have hmax : ∀ p : ℝ, ∃ L, LipschitzWith L (fun a : ℝ => max (a - p) 0) := fun p =>
    ⟨_, (hx p).max_const 0⟩
  unfold plg
  refine lipE_add (lipE_add (lipE_add ⟨0, LipschitzWith.const _⟩
    (lipE_cmul c ⟨_, (hx _).min_const 0⟩)) (lipE_sum _ fun i _ => ?_)) (lipE_cmul c (hmax _))
  exact lipE_cmul _ (lipE_sub (hmax _) (hmax _))

theorem shS_lip (P Q V : ℕ → ℝ) (n : ℕ) : ∃ L, LipschitzWith L (shS P Q V n) := by
  obtain ⟨LA, hA⟩ := plg_lip P Q n 1
  obtain ⟨LB, hB⟩ := plg_lip P V n 0
  refine ⟨LA + 1 + LB, LipschitzWith.of_dist_le_mul fun u v => ?_⟩
  have h1 := hA.dist_le_mul u.re v.re
  have h2 := hB.dist_le_mul u.re v.re
  have e1 : dist u.re v.re ≤ dist u v := by
    rw [Real.dist_eq, Complex.dist_eq, ← Complex.sub_re]; exact Complex.abs_re_le_norm _
  have e2 : dist u.im v.im ≤ dist u v := by
    rw [Real.dist_eq, Complex.dist_eq, ← Complex.sub_im]; exact Complex.abs_im_le_norm _
  simp only [Real.dist_eq] at h1 h2 e1 e2
  have hd : dist (shS P Q V n u) (shS P Q V n v) ≤
      |plg P Q n 1 u.re - plg P Q n 1 v.re| +
        |(u.im - v.im) + (plg P V n 0 u.re - plg P V n 0 v.re)| := by
    rw [Complex.dist_eq]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans (le_of_eq ?_)
    simp only [shS, Complex.sub_re, Complex.sub_im]
    ring_nf
  have h3 := abs_add_le (u.im - v.im) (plg P V n 0 u.re - plg P V n 0 v.re)
  have hd0 := dist_nonneg (x := u) (y := v)
  push_cast
  have hLA := LA.2
  have hLB := LB.2
  have k1 := mul_le_mul_of_nonneg_left e1 hLA
  have k2 := mul_le_mul_of_nonneg_left e1 hLB
  nlinarith

/-! ## One-variable o-minimality near `0+` -/

/-- A semialgebraic predicate on `ℝ` holds everywhere or nowhere on some `(0, δ)`. -/
theorem sa_dichotomy {p : ℝ → Prop} (hp : Geo.SA ∅ p) :
    ∃ δ > 0, (∀ r ∈ Ioo 0 δ, p r) ∨ (∀ r ∈ Ioo 0 δ, ¬ p r) := by
  classical
  have hp' : Geo.SA ∅ (fun r => p r) := hp
  have hg : Geo.SA ∅ (fun r => if p r then (1 : ℝ) else 0) := by sadef
  have hF := sa_continuousAt_finite hg
  have hev : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      ∀ x ∈ {x : ℝ | ¬ ContinuousAt (fun r => if p r then (1 : ℝ) else 0) x}, r ≠ x := by
    refine (Filter.eventually_all_finite hF).2 fun x _ => ?_
    by_cases hx0 : x = 0
    · subst hx0
      filter_upwards [self_mem_nhdsWithin] with r hr using ne_of_gt hr
    · exact nhdsWithin_le_nhds (eventually_ne_nhds (Ne.symm hx0))
  obtain ⟨δ, hδ, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hev
  refine ⟨δ, hδ, ?_⟩
  have hcont : ContinuousOn (fun r => if p r then (1 : ℝ) else 0) (Ioo 0 δ) := by
    intro r hr
    by_contra h
    exact hsub hr r (fun hc => h hc.continuousWithinAt) rfl
  by_contra hcon
  push Not at hcon
  obtain ⟨⟨r₁, hr₁, hp₁⟩, ⟨r₂, hr₂, hp₂⟩⟩ := hcon
  have hiv := isPreconnected_Ioo.intermediate_value hr₁ hr₂ hcont
  simp only [hp₁, hp₂, ite_true, ite_false] at hiv
  obtain ⟨c, -, hc⟩ := hiv (show (1 / 2 : ℝ) ∈ Icc 0 1 by constructor <;> norm_num)
  simp only at hc
  split_ifs at hc <;> norm_num at hc

/-- A continuous nonvanishing function on `(0, e)` has constant sign. -/
theorem pos_of_ne {f : ℝ → ℝ} {e : ℝ} (hf : ContinuousOn f (Ioo 0 e))
    (hne : ∀ r ∈ Ioo 0 e, f r ≠ 0) {r₀ : ℝ} (hr₀ : r₀ ∈ Ioo 0 e) (h0 : 0 < f r₀) :
    ∀ r ∈ Ioo 0 e, 0 < f r := by
  intro r hr
  by_contra h
  have hlt : f r < 0 := lt_of_le_of_ne (not_lt.1 h) (hne r hr)
  obtain ⟨c, hc, hc0⟩ := isPreconnected_Ioo.intermediate_value hr hr₀ hf
    (show (0 : ℝ) ∈ Icc (f r) (f r₀) from ⟨hlt.le, h0.le⟩)
  exact hne c hc hc0

theorem continuousOn_mk {X : Type*} [TopologicalSpace X] {s : Set X} {f g : X → ℝ}
    (hf : ContinuousOn f s) (hg : ContinuousOn g s) :
    ContinuousOn (fun x => (⟨f x, g x⟩ : ℂ)) s := by
  simp_rw [Complex.mk_eq_add_mul_I]
  exact (Complex.continuous_ofReal.comp_continuousOn hf).add
    ((Complex.continuous_ofReal.comp_continuousOn hg).mul continuousOn_const)

/-! ## The shear family -/

/-- **Hardt triviality over a `1`-dimensional base for finitely many points of the plane.**
A semialgebraic family of finitely many continuous points `z a r`, pairwise identical or
everywhere distinct on `(0, ε)`, is moved from a rational base point `rs` to `r` by a
semialgebraic family of homeomorphisms `h r` of `ℂ`, which are real-affine on the strips between
finitely many lines `Re (lam * w) = ν`, `ν ∈ Nd`, and Lipschitz. -/
theorem exists_shear {K : ℕ} (z : Fin K → ℝ → ℂ) (hz : ∀ a, Geo.SA ∅ (z a)) {ε : ℝ}
    (hε : 0 < ε) (hc : ∀ a, ContinuousOn (z a) (Set.Ioo 0 ε))
    (hd : ∀ a b, (∀ r ∈ Set.Ioo 0 ε, z a r = z b r) ∨ (∀ r ∈ Set.Ioo 0 ε, z a r ≠ z b r)) :
    ∃ (ε' rs : ℝ) (h hinv : ℝ → ℂ → ℂ) (lam : ℂ) (Nd : Finset ℝ),
      0 < ε' ∧ ε' ≤ ε ∧ 0 < rs ∧ rs < ε' ∧ Geo.SA ∅ (fun _ : ℝ => rs) ∧
      Geo.SA ∅ (fun q : ℝ × ℂ => h q.1 q.2) ∧ Geo.SA ∅ (fun q : ℝ × ℂ => hinv q.1 q.2) ∧
      ContinuousOn (fun q : ℝ × ℂ => h q.1 q.2) (Set.Ioo 0 ε' ×ˢ Set.univ) ∧
      ContinuousOn (fun q : ℝ × ℂ => hinv q.1 q.2) (Set.Ioo 0 ε' ×ˢ Set.univ) ∧
      (∀ r ∈ Set.Ioo 0 ε', ∀ w, hinv r (h r w) = w ∧ h r (hinv r w) = w) ∧
      (∀ r ∈ Set.Ioo 0 ε', ∀ a, h r (z a rs) = z a r) ∧
      (∀ w, h rs w = w) ∧
      (∀ r ∈ Set.Ioo 0 ε', ∃ L : NNReal, LipschitzWith L (h r)) ∧ lam ≠ 0 ∧
      ∀ r ∈ Set.Ioo 0 ε', ∀ p q : ℂ,
        (∀ ν ∈ Nd, ¬ (min (lam * p).re (lam * q).re < ν ∧ ν < max (lam * p).re (lam * q).re)) →
        ∀ t : ℝ, 0 ≤ t → t ≤ 1 → h r (p + t * (q - p)) = h r p + t * (h r q - h r p) := by
  classical
  have hz' : ∀ a, Geo.SA ∅ (fun r => z a r) := hz
  rcases Nat.eq_zero_or_pos K with hK | hK
  · subst hK
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
    refine ⟨ε, 1 / ((m : ℝ) + 1), fun _ w => w, fun _ w => w, 1, ∅, hε, le_rfl, by positivity,
      hm, by sadef, by sadef, by sadef, continuous_snd.continuousOn, continuous_snd.continuousOn,
      fun _ _ _ => ⟨rfl, rfl⟩, fun _ _ a => a.elim0, fun _ => rfl,
      fun _ _ => ⟨1, LipschitzWith.id⟩, one_ne_zero, ?_⟩
    intro r _ p q _ t _ _
    ring
  -- Step 1: the rotation `lam = 1 + k i`.
  let D : Fin K → Fin K → Prop := fun a b => ∀ r ∈ Ioo 0 ε, z a r ≠ z b r
  let bad : Fin K → Fin K → ℕ → Prop := fun a b k =>
    ∃ δ > 0, ∀ r ∈ Ioo 0 δ, (((1 : ℂ) + (k : ℂ) * Complex.I) * (z a r - z b r)).re = 0
  have hre : ∀ (k : ℕ) (w : ℂ), (((1 : ℂ) + (k : ℂ) * Complex.I) * w).re = w.re - k * w.im := by
    intro k w; simp [Complex.mul_re]
  have huniq : ∀ a b, D a b → ∀ k₁ k₂, bad a b k₁ → bad a b k₂ → k₁ = k₂ := by
    intro a b hD k₁ k₂ ⟨δ₁, hδ₁, h₁⟩ ⟨δ₂, hδ₂, h₂⟩
    set r := min (min δ₁ δ₂) ε / 2 with hr
    have hr0 : 0 < min (min δ₁ δ₂) ε := lt_min (lt_min hδ₁ hδ₂) hε
    have m1 := min_le_left (min δ₁ δ₂) ε
    have m2 := min_le_right (min δ₁ δ₂) ε
    have m3 := min_le_left δ₁ δ₂
    have m4 := min_le_right δ₁ δ₂
    have e₁ := h₁ r ⟨by positivity, by linarith⟩
    have e₂ := h₂ r ⟨by positivity, by linarith⟩
    rw [hre] at e₁ e₂
    by_contra hne
    have hne' : (k₁ : ℝ) ≠ k₂ := by exact_mod_cast hne
    have him : (z a r - z b r).im = 0 := by
      have : ((k₁ : ℝ) - k₂) * (z a r - z b r).im = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · exact absurd (sub_eq_zero.1 h) hne'
      · exact h
    have hre0 : (z a r - z b r).re = 0 := by rw [him] at e₁; linarith
    exact hD r ⟨by positivity, by linarith⟩ (sub_eq_zero.1 (Complex.ext hre0 him))
  let c : Fin K × Fin K → ℕ := fun pr =>
    if h : ∃ k, D pr.1 pr.2 ∧ bad pr.1 pr.2 k then h.choose else 0
  obtain ⟨k, hk⟩ := Infinite.exists_notMem_finset (Finset.univ.image c)
  have hgood : ∀ a b, D a b → ¬ bad a b k := by
    intro a b hD hb
    apply hk
    have h : ∃ k, D a b ∧ bad a b k := ⟨k, hD, hb⟩
    refine Finset.mem_image.2 ⟨(a, b), Finset.mem_univ _, ?_⟩
    simp only [c, dite_eq_left h]
    exact huniq a b hD _ _ h.choose_spec.2 hb
  obtain ⟨lam, hlamdef⟩ : ∃ lam : ℂ, lam = 1 + (k : ℂ) * Complex.I := ⟨_, rfl⟩
  have hlam : lam ≠ 0 := by
    intro h0; have := congrArg Complex.re h0; simp [hlamdef] at this
  have hlamsa : Geo.SA ∅ (fun _ : ℝ × ℂ => lam) := by rw [hlamdef]; sadef
  have hlamsa' : Geo.SA ∅ (fun _ : ℝ => lam) := by rw [hlamdef]; sadef
  -- Step 2: separation of the real parts near `0+`.
  have hsep : ∀ a b, D a b →
      ∀ᶠ r in 𝓝[>] (0 : ℝ), (lam * z a r).re ≠ (lam * z b r).re := by
    intro a b hD
    obtain ⟨δ, hδ, hor⟩ := sa_dichotomy (p := fun r => (lam * (z a r - z b r)).re = 0)
      (by sadef)
    rcases hor with h | h
    · exact (hgood a b hD ⟨δ, hδ, by rw [← hlamdef]; exact h⟩).elim
    · filter_upwards [Ioo_mem_nhdsGT hδ] with r hr he
      exact h r hr (by rw [mul_sub, Complex.sub_re, he, sub_self])
  have hall : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      (∀ a b, D a b → (lam * z a r).re ≠ (lam * z b r).re) ∧ r < ε := by
    refine Filter.Eventually.and (Filter.eventually_all.2 fun a => Filter.eventually_all.2
      fun b => ?_) (Filter.mem_of_superset (Ioo_mem_nhdsGT hε) fun r hr => hr.2)
    by_cases hD : D a b
    · exact (hsep a b hD).mono fun r hr _ => hr
    · exact Filter.Eventually.of_forall fun r h => (hD h).elim
  obtain ⟨ε₁, hε₁, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hall
  have hε₁' : (0 : ℝ) < ε₁ := hε₁
  obtain ⟨e, hedef⟩ : ∃ e : ℝ, e = min ε₁ ε := ⟨_, rfl⟩
  have he0 : 0 < e := by rw [hedef]; exact lt_min hε₁' hε
  have heε : e ≤ ε := by rw [hedef]; exact min_le_right _ _
  have heε₁ : e ≤ ε₁ := by rw [hedef]; exact min_le_left _ _
  have hIe : Ioo 0 e ⊆ Ioo 0 ε := Ioo_subset_Ioo_right heε
  have hsep' : ∀ r ∈ Ioo 0 e, ∀ a b, D a b → (lam * z a r).re ≠ (lam * z b r).re :=
    fun r hr => (hsub (Ioo_subset_Ioo_right heε₁ hr)).1
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt he0
  obtain ⟨rs, hrsdef⟩ : ∃ rs : ℝ, rs = 1 / ((m : ℝ) + 1) := ⟨_, rfl⟩
  have hrs0 : 0 < rs := by rw [hrsdef]; positivity
  have hrse : rs < e := by rw [hrsdef]; exact hm
  have hrsI : rs ∈ Ioo 0 e := ⟨hrs0, hrse⟩
  have hrssa : Geo.SA ∅ (fun _ : ℝ => rs) := by rw [hrsdef]; sadef
  have hrssa' : Geo.SA ∅ (fun _ : ℝ × ℂ => rs) := by rw [hrsdef]; sadef
  have hid : ∀ a b, ¬ D a b → ∀ r ∈ Ioo 0 ε, z a r = z b r := by
    intro a b hD
    rcases hd a b with h | h
    · exact h
    · exact (hD h).elim
  have hxcont : ∀ a, ContinuousOn (fun r => (lam * z a r).re) (Ioo 0 e) := fun a =>
    Complex.continuous_re.comp_continuousOn (continuousOn_const.mul ((hc a).mono hIe))
  have hycont : ∀ a, ContinuousOn (fun r => (lam * z a r).im) (Ioo 0 e) := fun a =>
    Complex.continuous_im.comp_continuousOn (continuousOn_const.mul ((hc a).mono hIe))
  have horder : ∀ a b, (lam * z a rs).re < (lam * z b rs).re →
      ∀ r ∈ Ioo 0 e, (lam * z a r).re < (lam * z b r).re := by
    intro a b hlt r hr
    have hD : D a b := by
      by_contra hD
      rw [hid a b hD rs (hIe hrsI)] at hlt
      exact lt_irrefl _ hlt
    have := pos_of_ne (f := fun r => (lam * z b r).re - (lam * z a r).re)
      ((hxcont b).sub (hxcont a)) (fun r hr => sub_ne_zero.2 (hsep' r hr a b hD).symm)
      hrsI (sub_pos.2 hlt) r hr
    linarith
  -- Step 3: the ordered representatives.
  let N : Finset ℝ := Finset.univ.image (fun a => (lam * z a rs).re)
  have hNpos : 0 < N.card :=
    Finset.card_pos.2 ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ ⟨0, hK⟩)⟩
  let eo := N.orderEmbOfFin rfl
  have hmem : ∀ j, ∃ a, (lam * z a rs).re = eo j := by
    intro j
    obtain ⟨a, -, ha⟩ := Finset.mem_image.1 (N.orderEmbOfFin_mem rfl j)
    exact ⟨a, ha⟩
  obtain ⟨n, hn⟩ : ∃ n, n = N.card - 1 := ⟨_, rfl⟩
  obtain ⟨rep, hrep⟩ : ∃ rep : ℕ → Fin K,
      rep = fun i => (hmem ⟨min i n, by omega⟩).choose := ⟨_, rfl⟩
  have hrepv : ∀ i (hi : i ≤ n), (lam * z (rep i) rs).re = eo ⟨i, by omega⟩ := by
    intro i hi
    rw [hrep]
    simp only
    rw [(hmem _).choose_spec]
    congr 2
    exact min_eq_left hi
  obtain ⟨X, hX⟩ : ∃ X : ℕ → ℝ → ℝ, X = fun i r => (lam * z (rep i) r).re := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : ℕ → ℝ → ℝ, Y = fun i r => (lam * z (rep i) r).im := ⟨_, rfl⟩
  have hXsa : ∀ i, Geo.SA ∅ (fun r => X i r) := by intro i; rw [hX]; sadef
  have hYsa : ∀ i, Geo.SA ∅ (fun r => Y i r) := by intro i; rw [hY]; sadef
  have hXs : ∀ i < n, X i rs < X (i + 1) rs := by
    intro i hi
    rw [hX]
    simp only
    rw [hrepv i hi.le, hrepv (i + 1) hi]
    exact eo.strictMono (Fin.mk_lt_mk.2 (Nat.lt_succ_self i))
  have hXr : ∀ r ∈ Ioo 0 e, ∀ i < n, X i r < X (i + 1) r := by
    intro r hr i hi
    have := hXs i hi
    rw [hX] at this ⊢
    exact horder _ _ this r hr
  have hzrep : ∀ a, ∃ i ≤ n, ∀ r ∈ Ioo 0 ε, z a r = z (rep i) r := by
    intro a
    have hmemN : (lam * z a rs).re ∈ Set.range eo := by
      rw [Finset.range_orderEmbOfFin]
      exact Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_univ a))
    obtain ⟨j, hj⟩ := hmemN
    have hjn : j.1 ≤ n := by have := j.2; omega
    refine ⟨j.1, hjn, ?_⟩
    have heq : (lam * z (rep j.1) rs).re = (lam * z a rs).re := by
      rw [hrepv j.1 hjn, ← hj]
    by_cases hD : D a (rep j.1)
    · exact (hsep' rs hrsI a (rep j.1) hD heq.symm).elim
    · exact hid a (rep j.1) hD
  have hXc : ∀ i, ContinuousOn (fun q : ℝ × ℂ => X i q.1) (Ioo 0 e ×ˢ univ) := by
    intro i; rw [hX]
    exact (hxcont (rep i)).comp continuousOn_fst fun q hq => hq.1
  have hYc : ∀ i, ContinuousOn (fun q : ℝ × ℂ => Y i q.1) (Ioo 0 e ×ˢ univ) := by
    intro i; rw [hY]
    exact (hycont (rep i)).comp continuousOn_fst fun q hq => hq.1
  have hlz : ∀ i r, lam * z (rep i) r = ⟨X i r, Y i r⟩ := by
    intro i r; rw [hX, hY]
  -- The maps.
  refine ⟨e, rs,
    fun r w => lam⁻¹ * shS (fun i => X i rs) (fun i => X i r) (fun i => Y i r - Y i rs) n (lam * w),
    fun r w => lam⁻¹ * shT (fun i => X i rs) (fun i => X i r) (fun i => Y i r - Y i rs) n (lam * w),
    lam, (Finset.range (n + 1)).image (fun i => X i rs),
    he0, heε, hrs0, hrse, hrssa, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hlam, ?_⟩
  · simp only [shS, plg]; sadef
  · simp only [shT, plg]; sadef
  · refine continuousOn_const.mul ?_
    have hu : ContinuousOn (fun q : ℝ × ℂ => lam * q.2) (Ioo 0 e ×ˢ univ) := by fun_prop
    have hure := Complex.continuous_re.comp_continuousOn hu
    have huim := Complex.continuous_im.comp_continuousOn hu
    refine continuousOn_mk (plg_contOn 1 (fun i => continuousOn_const) hXc hure ?_)
      (huim.add (plg_contOn 0 (fun i => continuousOn_const) (fun i => (hYc i).sub continuousOn_const)
        hure ?_)) <;>
    · intro q _ i hi; exact (sub_pos.2 (hXs i hi)).ne'
  · refine continuousOn_const.mul ?_
    have hu : ContinuousOn (fun q : ℝ × ℂ => lam * q.2) (Ioo 0 e ×ˢ univ) := by fun_prop
    have hure := Complex.continuous_re.comp_continuousOn hu
    have huim := Complex.continuous_im.comp_continuousOn hu
    have hA := plg_contOn (P := fun q i => X i q.1) (Q := fun q i => X i rs) (n := n) 1 hXc
      (fun i => continuousOn_const) hure (fun q hq i hi => (sub_pos.2 (hXr q.1 hq.1 i hi)).ne')
    refine continuousOn_mk hA (huim.sub (plg_contOn 0 (fun i => continuousOn_const)
      (fun i => (hYc i).sub continuousOn_const) hA ?_))
    intro q _ i hi; exact (sub_pos.2 (hXs i hi)).ne'
  · intro r hr w
    constructor
    · simp only
      rw [mul_inv_cancel_left₀ hlam, shT_shS hXs (hXr r hr), inv_mul_cancel_left₀ hlam]
    · simp only
      rw [mul_inv_cancel_left₀ hlam, shS_shT hXs (hXr r hr), inv_mul_cancel_left₀ hlam]
  · intro r hr a
    obtain ⟨i, hi, hza⟩ := hzrep a
    simp only
    rw [hza rs (hIe hrsI), hza r (hIe hr), hlz i rs]
    have := shS_node (P := fun i => X i rs) (Q := fun i => X i r)
      (V := fun i => Y i r - Y i rs) hXs hi (Y i rs)
    rw [this, show Y i rs + (Y i r - Y i rs) = Y i r by ring, ← hlz i r,
      inv_mul_cancel_left₀ hlam]
  · intro w
    simp only
    rw [shS_self hXs (fun i => sub_self _), inv_mul_cancel_left₀ hlam]
  · intro r _
    obtain ⟨L, hL⟩ := shS_lip (fun i => X i rs) (fun i => X i r) (fun i => Y i r - Y i rs) n
    exact ⟨_, (lipschitzWith_smul lam⁻¹).comp (hL.comp (lipschitzWith_smul lam))⟩
  · intro r _ p q hno t ht0 ht1
    simp only
    have hno' : ∀ i ≤ n, ¬ (min (lam * p).re (lam * q).re < X i rs ∧
        X i rs < max (lam * p).re (lam * q).re) := fun i hi =>
      hno _ (Finset.mem_image_of_mem _ (Finset.mem_range.2 (Nat.lt_succ_of_le hi)))
    rw [show lam * (p + t * (q - p)) = lam * p + t * (lam * q - lam * p) by ring,
      shS_aff hno' ht0 ht1]
    ring


end SemialgMoments.ArithVar.Two
