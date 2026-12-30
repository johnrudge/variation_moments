module

public import SemialgMoments.Families.SingStep

/-!
# Every singular class has a smooth representative

For `S ⊆ Y` with face-preserving retractions near every compact subset (`RetrSupply`), every class
of `H_q(S, D ∩ S; ℤ)` (normalised cubical singular homology) is the class of the restriction of a
smooth concrete relative cycle, modulo degenerate chains (**`surj_class`**).

The proof: subdivide (`Sd^[k]`), so that the cubes in `D` are small; pinch (`pinchV`), which makes
them face-adapted (`inFace_pinch`); then smooth by Bernstein polynomials and retract onto `S`
(`homStep_succ` twice). Degenerate cubes are carried along. Compare Appendix A.1 of the
manuscript, where local cones play the role of the pinch.
-/

@[expose] public section
noncomputable section

open Set Filter Topology Metric

namespace SemialgMoments.ArithVar.VarN.RayTop.Sing

open CubeDatum TrivChains SemialgMoments.Families.Bern CubHom

variable {N : ℕ}

/-! ## Bernstein smoothing of degenerate cubes -/

theorem bern_insertNth {m : ℕ} (n : ℕ) (c : Cub (m + 1) N) (j : Fin (m + 1))
    (hc : ∀ y t, c (Function.update y j t) = c y) (e : ℝ) (x' : Fin m → ℝ) :
    bern n c (Fin.insertNth j e x') =
      ∑ k : Fin m → Fin (n + 1), W n k x' • c (Fin.insertNth j 0 (gp n k)) := by
  simp only [bern]
  rw [← (Fin.insertNthEquiv (fun _ => Fin (n + 1)) j).sum_comp, Fintype.sum_prod_type]
  have hE : ∀ p : Fin (n + 1) × (Fin m → Fin (n + 1)),
      (Fin.insertNthEquiv (fun _ => Fin (n + 1)) j) p = Fin.insertNth j p.1 p.2 := fun p => rfl
  have hc' : ∀ (a : ℝ) (y : Fin m → ℝ), c (Fin.insertNth j a y) = c (Fin.insertNth j 0 y) :=
    fun a y => by
      have := Fin.update_insertNth (α := fun _ => ℝ) j (0 : ℝ) a y
      rw [← this, hc]
  simp only [hE, W_insertNth, gp_insertNth, hc']
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.sum_smul, ← Finset.sum_mul, sum_bw, one_mul]

/-- **Bernstein smoothing keeps a degenerate cube degenerate, in the same coordinate.** -/
theorem degenSame_bern {q : ℕ} (n : ℕ) {c : Cub q N} (h : Degen c) : DegenSame c (bern n c) := by
  obtain ⟨j, hj⟩ := h
  cases q with
  | zero => exact j.elim0
  | succ m =>
    refine ⟨j, hj, fun x t => ?_⟩
    rw [← Fin.insertNth_removeNth j t x, bern_insertNth n c j hj]
    conv_rhs => rw [← Fin.insertNth_self_removeNth j x, bern_insertNth n c j hj]

theorem degenSame_comp {q : ℕ} {c : Cub q N} (f : (Fin N → ℂ) → (Fin N → ℂ)) (h : Degen c) :
    DegenSame c (f ∘ c) := by
  obtain ⟨j, hj⟩ := h
  exact ⟨j, hj, fun x t => by simp only [Function.comp_apply, hj]⟩

/-- Uniform Bernstein approximation, for all large degrees. -/
theorem bern_close_ge {q : ℕ} (T : Finset (Cub q N)) (hT : ∀ c ∈ T, ContinuousOn c (cube q))
    {η : ℝ} (hη : 0 < η) : ∃ n₀ : ℕ, 0 < n₀ ∧ ∀ n ≥ n₀, ∀ c ∈ T, ∀ x ∈ cube q,
      ‖bern n c x - c x‖ ≤ η := by
  classical
  choose! n₀ hn₀ hn₀' using fun c (hc : c ∈ T) => bern_tendsto (hT c hc) hη
  refine ⟨T.sup n₀ + 1, Nat.succ_pos _, fun n hn c hc x hx => hn₀' c hc _ ?_ x hx⟩
  exact ((Finset.le_sup hc).trans (Nat.le_succ _)).trans hn

/-! ## Subdivision -/

theorem aff_update {q : ℕ} (ε : Fin q → Bool) (x : Fin q → ℝ) (j : Fin q) (t : ℝ) :
    aff ε (Function.update x j t) = Function.update (aff ε x) j ((t + TrivChains.ev (ε j)) / 2) := by
  funext i
  by_cases hi : i = j
  · subst hi; simp [aff]
  · simp [aff, hi]

theorem degen_comp_aff {q : ℕ} {c : Cub q N} (h : Degen c) (ε : Fin q → Bool) :
    Degen (c ∘ aff ε) := by
  obtain ⟨j, hj⟩ := h
  exact ⟨j, fun x t => by simp only [Function.comp_apply, aff_update, hj]⟩

theorem dgC_Sd {q : ℕ} {S : Set (Fin N → ℂ)} {δ : Chain q N} (h : DgC S δ) : DgC S (Sd δ) := by
  intro c' hc'
  obtain ⟨c, hc, ε, rfl⟩ := mem_support_Sd hc'
  exact ⟨goodS_comp_aff (h c hc).1 ε, degen_comp_aff (h c hc).2 ε⟩

theorem dgC_Sd_iter {q : ℕ} (k : ℕ) {S : Set (Fin N → ℂ)} {δ : Chain q N} (h : DgC S δ) :
    DgC S (Sd^[k] δ) := by
  induction k with
  | zero => exact h
  | succ k ih => rw [Function.iterate_succ_apply']; exact dgC_Sd ih

theorem dgC_suppInC {q : ℕ} {S : Set (Fin N → ℂ)} {δ : Chain q N} (h : DgC S δ) :
    SuppInC δ S := fun c hc => (h c hc).1

theorem dist_cell_le {q : ℕ} (k : ℕ) (j : Fin q → ℕ) {x x' : Fin q → ℝ} (hx : x ∈ cube q)
    (hx' : x' ∈ cube q) : dist (cell k j x) (cell k j x') ≤ (1 / 2) ^ k := by
  refine (dist_pi_le_iff (by positivity)).2 fun i => ?_
  have h2 : (0 : ℝ) < 2 ^ k := by positivity
  rw [Real.dist_eq, cell, cell, show ((j i : ℝ) + x i) / 2 ^ k - ((j i : ℝ) + x' i) / 2 ^ k =
    (x i - x' i) / 2 ^ k by ring, abs_div, abs_of_pos h2, div_le_iff₀ h2, one_div_pow, one_div,
    inv_mul_cancel₀ h2.ne', abs_le]
  have := hx.1 i; have := hx.2 i; have := hx'.1 i; have := hx'.2 i
  simp only [Pi.zero_apply, Pi.one_apply] at *
  constructor <;> linarith

/-- Fine subdivisions have small cubes. -/
theorem exists_k_small {q : ℕ} (T : Finset (Cub q N)) (hT : ∀ c ∈ T, ContinuousOn c (cube q))
    {δ : ℝ} (hδ : 0 < δ) : ∃ k : ℕ, ∀ c ∈ T, ∀ j : Fin q → ℕ, (∀ i, j i < 2 ^ k) →
      ∀ x ∈ cube q, ∀ x' ∈ cube q, dist (c (cell k j x)) (c (cell k j x')) ≤ δ := by
  classical
  have hK : IsCompact (cube q) := isCompact_Icc
  have hρ : ∀ c ∈ T, ∃ ρ > 0, ∀ x ∈ cube q, ∀ x' ∈ cube q, dist x x' < ρ →
      dist (c x) (c x') < δ := fun c hc =>
    Metric.uniformContinuousOn_iff.1 (hK.uniformContinuousOn_of_continuous (hT c hc)) δ hδ
  choose! ρ hρ0 hρc using hρ
  have hk : ∀ c ∈ T, ∃ k : ℕ, (1 / 2 : ℝ) ^ k < ρ c := fun c hc =>
    exists_pow_lt_of_lt_one (hρ0 c hc) (by norm_num)
  choose! kc hkc using hk
  refine ⟨T.sup kc, fun c hc j hj x hx x' hx' => ?_⟩
  refine (hρc c hc _ (cell_mem_cube hj hx) _ (cell_mem_cube hj hx') ?_).le
  calc dist (cell (T.sup kc) j x) (cell (T.sup kc) j x') ≤ (1 / 2) ^ (T.sup kc) :=
        dist_cell_le _ j hx hx'
    _ ≤ (1 / 2) ^ (kc c) := pow_le_pow_of_le_one (by norm_num) (by norm_num) (Finset.le_sup hc)
    _ < ρ c := hkc c hc

/-! ## The main construction -/

variable {𝔇 : CubeDatum} {S V : Set (Fin 𝔇.N → ℂ)}

theorem pinch_mem {K : Set (Fin 𝔇.N → ℂ)} {η δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 8)
    (h2δ : 2 * δ ≤ η) {y : Fin 𝔇.N → ℂ} (hy : y ∈ K) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    pinchV 𝔇 δ t y ∈ cthickening η K :=
  mem_cthickening_of_dist_le _ y _ _ hy ((dist_pinchV_le hδ hδ' ht y).trans h2δ)

theorem seg_eq_pinch (δ t : ℝ) (y : Fin 𝔇.N → ℂ) :
    (1 - t) • y + t • pinchV 𝔇 δ 1 y = pinchV 𝔇 δ t y := (pinchV_eq_segment δ t y).symm

theorem seg_mem_of_close {K : Set (Fin 𝔇.N → ℂ)} {r η : ℝ} (hr0 : 0 ≤ r) {y y' : Fin 𝔇.N → ℂ}
    (hy : y ∈ cthickening r K) (hy' : ‖y' - y‖ ≤ η) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (1 - t) • y + t • y' ∈ cthickening (r + η) K := by
  have hr : (0 : ℝ) ≤ η := (norm_nonneg _).trans hy'
  have hd : dist ((1 - t) • y + t • y') y ≤ η := by
    rw [dist_eq_norm, show (1 - t) • y + t • y' - y = t • (y' - y) by
      simp only [sub_smul, one_smul, smul_sub]; abel, norm_smul, Real.norm_of_nonneg ht.1]
    nlinarith [ht.2, ht.1, norm_nonneg (y' - y)]
  rw [add_comm]
  exact cthickening_cthickening_subset hr hr0 K (mem_cthickening_of_dist_le _ y _ _ hy hd)

/-- Smooth relative cycles of `(S, D ∩ S)` modulo degenerate chains. -/
def SmoothRelD (𝔇 : CubeDatum) : (q : ℕ) → Chain q 𝔇.N → Set (Fin 𝔇.N → ℂ) → Prop
  | 0, W, S => SuppIn W S
  | _ + 1, W, S => SuppIn W S ∧ ∃ d δ, bdry W = d + δ ∧ SuppIn d (𝔇.D ∩ S) ∧ SuppIn δ S ∧
      ∀ c ∈ δ.support, Degen c

theorem suppInC_of_suppIn {q : ℕ} {Z : Chain q 𝔇.N} {T : Set (Fin 𝔇.N → ℂ)} (h : SuppIn Z T) :
    SuppInC Z T := fun c hc => ⟨(h c hc).1.continuous.continuousOn, (h c hc).2⟩

theorem SmoothRelD.relD {q : ℕ} {W : Chain q 𝔇.N} (h : SmoothRelD 𝔇 q W S) : RelD 𝔇 q W S := by
  cases q with
  | zero => exact suppInC_of_suppIn h
  | succ q =>
    obtain ⟨hW, d, δ, hbd, hd, hδ, hδd⟩ := h
    exact ⟨suppInC_of_suppIn hW, d, δ, hbd, suppInC_of_suppIn hd, fun c hc =>
      ⟨suppInC_of_suppIn hδ c hc, hδd c hc⟩⟩

theorem mem_chainImg_of {q : ℕ} {Z : Chain q 𝔇.N} {c : Cub q 𝔇.N} (hc : c ∈ Z.support)
    {x : Fin q → ℝ} (hx : x ∈ cube q) {K : Set (Fin 𝔇.N → ℂ)} (hK : chainImg Z ⊆ K) : c x ∈ K :=
  hK (mem_chainImg hc hx)

/-- **Smooth representatives in positive degree.** -/
theorem surj_succ (R : PRetr 𝔇 S V) (hSY : S ⊆ 𝔇.Y) {p : ℕ} {Z : Chain (p + 1) 𝔇.N}
    {d δ : Chain p 𝔇.N} (hZ : SuppInC Z S) (hbd : bdry Z = d + δ) (hd : SuppInC d (𝔇.D ∩ S))
    (hδ : DgC S δ) (hV : chainImg Z ∪ chainImg d ∪ chainImg δ ⊆ V) :
    ∃ W' : Chain (p + 1) 𝔇.N, SmoothRelD 𝔇 (p + 1) W' S ∧
      ΦS S Z - ΦS S W' ∈ relBnd (Tsub S 𝔇.D) (p + 1) := by
  classical
  set K := chainImg Z ∪ chainImg d ∪ chainImg δ with hKdef
  have hδC := dgC_suppInC hδ
  have hKc : IsCompact K := ((isCompact_chainImg hZ).union (isCompact_chainImg hd)).union
    (isCompact_chainImg hδC)
  have hKS : K ⊆ S := by
    rintro y ((hy | hy) | hy) <;> simp only [chainImg, mem_iUnion] at hy <;>
      obtain ⟨c, hc, x, hx, rfl⟩ := hy
    · exact (hZ c hc).2 x hx
    · exact ((hd c hc).2 x hx).2
    · exact (hδC c hc).2 x hx
  have hZK : chainImg Z ⊆ K := fun y hy => Or.inl (Or.inl hy)
  have hdK : chainImg d ⊆ K := fun y hy => Or.inl (Or.inr hy)
  have hδK : chainImg δ ⊆ K := fun y hy => Or.inr hy
  obtain ⟨η, hη, hηV⟩ := hKc.exists_cthickening_subset_open R.isOpen hV
  have hKη : IsCompact (cthickening η K) := hKc.cthickening
  obtain ⟨δ₁, hδ₁, hδ₁c⟩ := Metric.uniformContinuousOn_iff.1
    (hKη.uniformContinuousOn_of_continuous R.smooth.continuous.continuousOn) (η / 4) (by positivity)
  set δ' : ℝ := min (min (η / 8) (δ₁ / 4)) (1 / 8) with hδ'def
  have hδ'0 : 0 < δ' := lt_min (lt_min (by positivity) (by positivity)) (by norm_num)
  have hδ'8 : δ' ≤ 1 / 8 := min_le_right _ _
  have hδ'η : 2 * δ' ≤ η / 4 := by
    have : δ' ≤ η / 8 := (min_le_left _ (1 / 8 : ℝ)).trans (min_le_left (η / 8) (δ₁ / 4))
    linarith
  have hδ'1 : 2 * δ' < δ₁ := by
    have : δ' ≤ δ₁ / 4 := (min_le_left _ (1 / 8 : ℝ)).trans (min_le_right (η / 8) (δ₁ / 4))
    linarith
  have hth : ∀ {r : ℝ}, 0 ≤ r → r ≤ η → cthickening r K ⊆ V := fun h0 hr =>
    (cthickening_mono hr K).trans hηV
  -- pinched points
  have hpin : ∀ y ∈ K, ∀ t ∈ Icc (0 : ℝ) 1, pinchV 𝔇 δ' t y ∈ cthickening (η / 4) K :=
    fun y hy t ht => pinch_mem hδ'0 hδ'8 hδ'η hy ht
  have hpinV : ∀ y ∈ K, ∀ t ∈ Icc (0 : ℝ) 1, pinchV 𝔇 δ' t y ∈ V :=
    fun y hy t ht => hth (by positivity) (by linarith) (hpin y hy t ht)
  have hpinπ : ∀ y ∈ K, R.π (pinchV 𝔇 δ' 1 y) ∈ cthickening (η / 4) K := by
    intro y hy
    have hI1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    have hyη : y ∈ cthickening η K := self_subset_cthickening _ hy
    have h1 : pinchV 𝔇 δ' 1 y ∈ cthickening η K :=
      cthickening_mono (by linarith) K (hpin y hy 1 hI1)
    have hd1 : dist (pinchV 𝔇 δ' 1 y) y < δ₁ :=
      (dist_pinchV_le hδ'0 hδ'8 hI1 y).trans_lt hδ'1
    have := hδ₁c _ h1 _ hyη hd1
    rw [R.id y (hηV hyη) (hKS hy)] at this
    exact mem_cthickening_of_dist_le _ y _ _ hy this.le
  -- subdivision
  obtain ⟨k, hk⟩ := exists_k_small d.support (fun c hc => (hd c hc).1) hδ'0
  set W := Sd^[k] Z with hWdef
  set dk := Sd^[k] d with hdkdef
  set δk := Sd^[k] δ with hδkdef
  have hW : SuppInC W S := suppInC_Sd_iter k hZ
  have hbdk : bdry W = dk + δk := by rw [hWdef, bdry_Sd_iter, hbd, Sd_iter_add]
  have hdk : SuppInC dk (𝔇.D ∩ S) := suppInC_Sd_iter k hd
  have hδk : DgC S δk := dgC_Sd_iter k hδ
  have hWK : chainImg W ⊆ K := (chainImg_Sd_iter_sub k).trans hZK
  have hdkK : chainImg dk ⊆ K := (chainImg_Sd_iter_sub k).trans hdK
  have hδkK : chainImg δk ⊆ K := (chainImg_Sd_iter_sub k).trans hδK
  have hstep0 : ΦS S Z - ΦS S W ∈ relBnd (Tsub S 𝔇.D) (p + 1) := by
    rw [hWdef, ΦS_Sd_iter k (allGoodS_of_suppInC hZ)]
    exact sd_iter_sub_mem_relBnd k (ΦS_relD ⟨hZ, d, δ, hbd, hd, hδ⟩)
  -- the pinch
  have hI : ∀ {r : ℕ} {c : Cub r 𝔇.N} {x : Fin r → ℝ} (t : ℝ),
      (1 - t) • c x + t • (pinchV 𝔇 δ' 1 ∘ c) x = pinchV 𝔇 δ' t (c x) :=
    fun t => seg_eq_pinch δ' t _
  obtain ⟨hA1, hA2, hA3, hA4, hA5⟩ := homStep_succ R hSY (fun c => pinchV 𝔇 δ' 1 ∘ c)
    (fun c i b => rfl) hW hbdk hdk hδk
    (fun c hc => (contDiff_pinchV_one δ').continuous.comp_continuousOn hc)
    (fun c hc x hx t ht => by rw [hI]; exact hpinV _ (mem_chainImg_of hc hx hWK) t ht)
    (fun c hc x hx t ht => by
      rw [hI]
      refine ⟨hpinV _ (mem_chainImg_of hc hx hdkK) t ht, ?_⟩
      obtain ⟨-, j, hj⟩ := ((hdk c hc).2 x hx).1
      exact ⟨j, 𝔇.z (c x) j, hj, z_pinchV_of_face hδ'0 hδ'8 t hj rfl⟩)
    (fun c hc => ⟨fun x hx t ht => by rw [hI]; exact hpinV _ (mem_chainImg_of hc hx hδkK) t ht,
      degenSame_comp _ (hδk c hc).2⟩)
  set W₁ := TrivChains.push R.π (opC (fun c => pinchV 𝔇 δ' 1 ∘ c) W) with hW₁def
  set d₁ := TrivChains.push R.π (opC (fun c => pinchV 𝔇 δ' 1 ∘ c) dk) with hd₁def
  set δ₁' := TrivChains.push R.π (opC (fun c => pinchV 𝔇 δ' 1 ∘ c) δk) with hδ₁def
  -- face-adapted boundary after the pinch
  have hface₁ : ∀ c' ∈ d₁.support, InFace 𝔇 c' := by
    intro c' hc'
    obtain ⟨c₁, hc₁, rfl⟩ := mem_support_push hc'
    obtain ⟨c, hc, rfl⟩ := mem_support_opC hc₁
    obtain ⟨c₀, hc₀, j, hj, rfl⟩ := mem_support_Sd_iter k hc
    exact inFace_pinch R hδ'0 hδ'8 (fun x hx => ((hdk _ hc).2 x hx).1)
      (fun x hx x' hx' => hk c₀ hc₀ j hj x hx x' hx')
      (fun x hx => hpinV _ (mem_chainImg_of hc hx hdkK) 1 ⟨zero_le_one, le_rfl⟩)
  -- images after the pinch
  have himg₁ : ∀ {r : ℕ} {X : Chain r 𝔇.N}, chainImg X ⊆ K →
      ∀ c' ∈ (TrivChains.push R.π (opC (fun c => pinchV 𝔇 δ' 1 ∘ c) X)).support,
        ∀ x ∈ cube r, c' x ∈ cthickening (η / 4) K := by
    intro r X hX c' hc' x hx
    obtain ⟨c₁, hc₁, rfl⟩ := mem_support_push hc'
    obtain ⟨c, hc, rfl⟩ := mem_support_opC hc₁
    exact hpinπ _ (mem_chainImg_of hc hx hX)
  -- Bernstein smoothing
  have hW₁c : ∀ c ∈ W₁.support, ContinuousOn c (cube (p + 1)) := fun c hc => (hA2 c hc).1
  have hd₁c : ∀ c ∈ d₁.support, ContinuousOn c (cube p) := fun c hc => (hA4 c hc).1
  have hδ₁c' : ∀ c ∈ δ₁'.support, ContinuousOn c (cube p) := fun c hc => (hA5 c hc).1.1
  obtain ⟨n₁, -, hn₁⟩ := bern_close_ge W₁.support hW₁c (show (0 : ℝ) < η / 4 by positivity)
  obtain ⟨n₂, -, hn₂⟩ := bern_close_ge (d₁.support ∪ δ₁'.support)
    (fun c hc => (Finset.mem_union.1 hc).elim (hd₁c c) (hδ₁c' c)) (show (0 : ℝ) < η / 4 by positivity)
  set n := max (max n₁ n₂) 1 with hndef
  have hn : 0 < n := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hnn₁ : n ≥ n₁ := (le_max_left _ _).trans (le_max_left _ _)
  have hnn₂ : n ≥ n₂ := (le_max_right _ _).trans (le_max_left _ _)
  have hsegB : ∀ {r : ℕ} {c : Cub r 𝔇.N} {x : Fin r → ℝ}, c x ∈ cthickening (η / 4) K →
      ‖bern n c x - c x‖ ≤ η / 4 → ∀ t ∈ Icc (0 : ℝ) 1, (1 - t) • c x + t • bern n c x ∈ V :=
    fun h1 h2 t ht => hth (by positivity) (by linarith) (seg_mem_of_close (by positivity) h1 h2 ht)
  obtain ⟨hB1, hB2, hB3, hB4, hB5⟩ := homStep_succ R hSY (fun c => bern n c)
    (fun c i b => face_bern n hn c i b) hA2 hA3 hA4 hA5
    (fun c _ => (contDiff_bern n c).continuous.continuousOn)
    (fun c hc x hx t ht => hsegB (himg₁ hWK c hc x hx) (hn₁ n hnn₁ c hc x hx) t ht)
    (fun c hc x hx t ht => by
      refine ⟨hsegB (himg₁ hdkK c hc x hx) (hn₂ n hnn₂ c (Finset.mem_union_left _ hc) x hx) t ht, ?_⟩
      obtain ⟨j, ε, hε, hc1, hc2⟩ := inFace_bern (hface₁ c hc) n hn
      refine ⟨j, ε, hε, ?_⟩
      simp only [CubeDatum.z, Pi.add_apply, Pi.smul_apply, Complex.real_smul] at hc1 hc2 ⊢
      rw [hc1 x hx, hc2 x]; push_cast; ring)
    (fun c hc => ⟨fun x hx t ht => hsegB (himg₁ hδkK c hc x hx)
      (hn₂ n hnn₂ c (Finset.mem_union_right _ hc) x hx) t ht,
      degenSame_bern n (hA5 c hc).2⟩)
  refine ⟨TrivChains.push R.π (opC (fun c => bern n c) W₁), ⟨?_, _, _, hB3, ?_, ?_, ?_⟩, ?_⟩
  · intro c' hc'
    obtain ⟨c₁, hc₁, rfl⟩ := mem_support_push hc'
    obtain ⟨c, hc, rfl⟩ := mem_support_opC hc₁
    exact ⟨R.smooth.comp (contDiff_bern n c), (hB2 _ hc').2⟩
  · intro c' hc'
    obtain ⟨c₁, hc₁, rfl⟩ := mem_support_push hc'
    obtain ⟨c, hc, rfl⟩ := mem_support_opC hc₁
    exact ⟨R.smooth.comp (contDiff_bern n c), (hB4 _ hc').2⟩
  · intro c' hc'
    obtain ⟨c₁, hc₁, rfl⟩ := mem_support_push hc'
    obtain ⟨c, hc, rfl⟩ := mem_support_opC hc₁
    exact ⟨R.smooth.comp (contDiff_bern n c), (hB5 _ hc').1.2⟩
  · exact fun c hc => (hB5 c hc).2
  · have := Submodule.add_mem _ (Submodule.add_mem _ hstep0 hA1) hB1
    rwa [sub_add_sub_cancel, sub_add_sub_cancel] at this

/-- **Smooth representatives in degree `0`.** -/
theorem surj_zero (R : PRetr 𝔇 S V) {Z : Chain 0 𝔇.N} (hZ : SuppInC Z S)
    (hV : chainImg Z ⊆ V) :
    ∃ W' : Chain 0 𝔇.N, SmoothRelD 𝔇 0 W' S ∧ ΦS S Z - ΦS S W' ∈ relBnd (Tsub S 𝔇.D) 0 := by
  classical
  have hKc := isCompact_chainImg hZ
  obtain ⟨η, hη, hηV⟩ := hKc.exists_cthickening_subset_open R.isOpen hV
  obtain ⟨n₁, -, hn₁⟩ := bern_close_ge Z.support (fun c hc => (hZ c hc).1)
    (show (0 : ℝ) < η / 2 by positivity)
  set n := max n₁ 1
  obtain ⟨hB1, hB2⟩ := homStep_zero R (fun c => bern n c) hZ
    (fun c _ => (contDiff_bern n c).continuous.continuousOn)
    (fun c hc x hx t ht => by
      have h := seg_mem_of_close le_rfl (cthickening_zero (chainImg Z) ▸
        (subset_closure (mem_chainImg hc hx) : c x ∈ closure (chainImg Z)))
        (hn₁ n (le_max_left _ _) c hc x hx) ht
      rw [zero_add] at h
      exact hηV (cthickening_mono (by linarith) _ h))
  refine ⟨TrivChains.push R.π (opC (fun c => bern n c) Z), ?_, hB1⟩
  intro c' hc'
  obtain ⟨c₁, hc₁, rfl⟩ := mem_support_push hc'
  obtain ⟨c, hc, rfl⟩ := mem_support_opC hc₁
  exact ⟨R.smooth.comp (contDiff_bern n c), (hB2 _ hc').2⟩

end SemialgMoments.ArithVar.VarN.RayTop.Sing
