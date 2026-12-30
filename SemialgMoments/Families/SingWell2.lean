module

public import SemialgMoments.Families.SingWell

/-!
# The smoothing operator, and well-definedness on singular homology

For parameters `A : SmPar R` (a compact `K ⊆ S`, a margin `η`, a pinch radius `δ`), a subdivision
level `k` and a Bernstein degree `n`, the operator

  `Tn k n X = π_* bern_n π_* pinch_* Sd^k X`

commutes with `∂`, makes chains smooth, sends chains of `D` (finely subdivided) to chains of `D`,
keeps degenerate chains degenerate, and is blind to values off the cube. A smooth relative cycle
has the same period as its image (`P_Tn`). Hence (`P_wd`) two smooth relative cycles whose singular
classes agree have the same period.
-/

@[expose] public section
noncomputable section

open Set Filter Topology Metric

namespace SemialgMoments.ArithVar.VarN.RayTop.Sing

open CubeDatum TrivChains SemialgMoments.Families.Bern CubHom

variable {N : ℕ}

theorem exists_k_small_ge {q : ℕ} (T : Finset (Cub q N)) (hT : ∀ c ∈ T, ContinuousOn c (cube q))
    {δ : ℝ} (hδ : 0 < δ) : ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ c ∈ T, ∀ j : Fin q → ℕ, (∀ i, j i < 2 ^ k) →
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
  refine ⟨T.sup kc, fun k hk c hc j hj x hx x' hx' => ?_⟩
  refine (hρc c hc _ (cell_mem_cube hj hx) _ (cell_mem_cube hj hx') ?_).le
  calc dist (cell k j x) (cell k j x') ≤ (1 / 2) ^ k := dist_cell_le _ j hx hx'
    _ ≤ (1 / 2) ^ (kc c) := pow_le_pow_of_le_one (by norm_num) (by norm_num)
        ((Finset.le_sup hc).trans hk)
    _ < ρ c := hkc c hc

variable {𝔇 : CubeDatum} {S V : Set (Fin 𝔇.N → ℂ)}

/-- **Smoothing parameters** around a compact `K ⊆ S`. -/
structure SmPar (R : PRetr 𝔇 S V) where
  K : Set (Fin 𝔇.N → ℂ)
  η : ℝ
  δ : ℝ
  hη : 0 < η
  hKS : K ⊆ S
  hV : cthickening η K ⊆ V
  hδ0 : 0 < δ
  hδ8 : δ ≤ 1 / 8
  hδη : 2 * δ ≤ η / 4
  hπ : ∀ y ∈ K, R.π (pinchV 𝔇 δ 1 y) ∈ cthickening (η / 4) K

theorem SmPar.exists (R : PRetr 𝔇 S V) {K : Set (Fin 𝔇.N → ℂ)} (hK : IsCompact K) (hKS : K ⊆ S)
    (hKV : K ⊆ V) : ∃ A : SmPar R, A.K = K := by
  obtain ⟨η, hη, hηV⟩ := hK.exists_cthickening_subset_open R.isOpen hKV
  have hKη : IsCompact (cthickening η K) := hK.cthickening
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
  refine ⟨⟨K, η, δ', hη, hKS, hηV, hδ'0, hδ'8, hδ'η, fun y hy => ?_⟩, rfl⟩
  have hI1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hyη : y ∈ cthickening η K := self_subset_cthickening _ hy
  have h1 : pinchV 𝔇 δ' 1 y ∈ cthickening η K :=
    cthickening_mono (by linarith) K (pinch_mem hδ'0 hδ'8 hδ'η hy hI1)
  have hd1 : dist (pinchV 𝔇 δ' 1 y) y < δ₁ := (dist_pinchV_le hδ'0 hδ'8 hI1 y).trans_lt hδ'1
  have := hδ₁c _ h1 _ hyη hd1
  rw [R.id y (hηV hyη) (hKS hy)] at this
  exact mem_cthickening_of_dist_le _ y _ _ hy this.le

namespace SmPar

variable {R : PRetr 𝔇 S V} (A : SmPar R) {r : ℕ}

/-- Subdivide, pinch, retract. -/
def T1 (k : ℕ) (X : Chain r 𝔇.N) : Chain r 𝔇.N :=
  TrivChains.push R.π (opC (fun c => pinchV 𝔇 A.δ 1 ∘ c) (Sd^[k] X))

/-- Then smooth by Bernstein and retract. -/
def Tn (k n : ℕ) (X : Chain r 𝔇.N) : Chain r 𝔇.N :=
  TrivChains.push R.π (opC (fun c => bern n c) (A.T1 k X))

theorem Tn_add (k n : ℕ) (X Y : Chain r 𝔇.N) : A.Tn k n (X + Y) = A.Tn k n X + A.Tn k n Y := by
  simp only [Tn, T1, Sd_iter_add, map_add]

theorem bdry_T1 (k : ℕ) (X : Chain (r + 1) 𝔇.N) : bdry (A.T1 k X) = A.T1 k (bdry X) := by
  rw [T1, ← push_bdry, bdry_opC (fun c => pinchV 𝔇 A.δ 1 ∘ c) (fun c i b => rfl), bdry_Sd_iter]
  rfl

theorem bdry_Tn (k n : ℕ) (hn : 0 < n) (X : Chain (r + 1) 𝔇.N) :
    bdry (A.Tn k n X) = A.Tn k n (bdry X) := by
  rw [Tn, ← push_bdry, bdry_opC (fun c => bern n c) (fun c i b => face_bern n hn c i b), bdry_T1]
  rfl

theorem Tn_eq_mapDomain (k n : ℕ) (X : Chain r 𝔇.N) :
    A.Tn k n X = Finsupp.mapDomain
      (fun c => R.π ∘ bern n (R.π ∘ (pinchV 𝔇 A.δ 1 ∘ c))) (Sd^[k] X) := by
  simp only [Tn, T1, TrivChains.push, opC, Finsupp.mapDomain.addMonoidHom_apply]
  rw [← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
  rfl

theorem Tn_eq_of_nu (k n : ℕ) (hn : 0 < n) {X₁ X₂ : Chain r 𝔇.N}
    (h : Finsupp.mapDomain nu X₁ = Finsupp.mapDomain nu X₂) : A.Tn k n X₁ = A.Tn k n X₂ := by
  rw [Tn_eq_mapDomain, Tn_eq_mapDomain]
  refine mapDomain_respect (fun c c' hcc => ?_) (mapDomain_nu_Sd_iter k h)
  show R.π ∘ bern n (R.π ∘ (pinchV 𝔇 A.δ 1 ∘ c)) = R.π ∘ bern n (R.π ∘ (pinchV 𝔇 A.δ 1 ∘ c'))
  rw [bern_eq_of_eqOn n hn (c := R.π ∘ (pinchV 𝔇 A.δ 1 ∘ c)) (c' := R.π ∘ (pinchV 𝔇 A.δ 1 ∘ c'))
    fun x hx => by simp only [Function.comp_apply, hcc hx]]

theorem pinV {y : Fin 𝔇.N → ℂ} (hy : y ∈ A.K) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    pinchV 𝔇 A.δ t y ∈ V :=
  A.hV (pinch_mem A.hδ0 A.hδ8 (by linarith [A.hδη, A.hη]) hy ht)

theorem suppInC_T1 (k : ℕ) {X : Chain r 𝔇.N} (hX : SuppInC X A.K) :
    SuppInC (A.T1 k X) (cthickening (A.η / 4) A.K) := by
  intro c' hc'
  obtain ⟨c₁, hc₁, rfl⟩ := mem_support_push hc'
  obtain ⟨c, hc, rfl⟩ := mem_support_opC hc₁
  have h := suppInC_Sd_iter k hX c hc
  exact ⟨R.smooth.continuous.comp_continuousOn
    ((contDiff_pinchV_one A.δ).continuous.comp_continuousOn h.1), fun x hx => A.hπ _ (h.2 x hx)⟩

/-- `n` is fine enough for `X`. -/
def NGood (k n : ℕ) (X : Chain r 𝔇.N) : Prop :=
  0 < n ∧ ∀ c ∈ (A.T1 k X).support, ∀ x ∈ cube r, ‖bern n c x - c x‖ ≤ A.η / 4

/-- `k` is fine enough for `X`. -/
def KGood (k : ℕ) (X : Chain r 𝔇.N) : Prop :=
  ∀ c ∈ X.support, ∀ j : Fin r → ℕ, (∀ i, j i < 2 ^ k) →
    ∀ x ∈ cube r, ∀ x' ∈ cube r, dist (c (cell k j x)) (c (cell k j x')) ≤ A.δ

theorem exists_NGood (k : ℕ) {X : Chain r 𝔇.N} (hX : SuppInC X A.K) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, A.NGood k n X := by
  obtain ⟨n₀, hn₀, h⟩ := bern_close_ge (A.T1 k X).support
    (fun c hc => (A.suppInC_T1 k hX c hc).1) (show (0 : ℝ) < A.η / 4 by linarith [A.hη])
  exact ⟨n₀, fun n hn => ⟨lt_of_lt_of_le hn₀ hn, h n hn⟩⟩

theorem exists_KGood {X : Chain r 𝔇.N} (hX : ∀ c ∈ X.support, ContinuousOn c (cube r)) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, A.KGood k X := by
  obtain ⟨k₀, h⟩ := exists_k_small_ge X.support hX A.hδ0
  exact ⟨k₀, fun k hk => h k hk⟩

theorem segB {k n : ℕ} {X : Chain r 𝔇.N} (hX : SuppInC X A.K) (hN : A.NGood k n X)
    {c : Cub r 𝔇.N} (hc : c ∈ (A.T1 k X).support) {x : Fin r → ℝ} (hx : x ∈ cube r)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : (1 - t) • c x + t • bern n c x ∈ V :=
  A.hV (cthickening_mono (by linarith [A.hη]) _
    (seg_mem_of_close (by linarith [A.hη]) ((A.suppInC_T1 k hX c hc).2 x hx) (hN.2 c hc x hx) ht))

theorem bernV {k n : ℕ} {X : Chain r 𝔇.N} (hX : SuppInC X A.K) (hN : A.NGood k n X)
    {c : Cub r 𝔇.N} (hc : c ∈ (A.T1 k X).support) {x : Fin r → ℝ} (hx : x ∈ cube r) :
    bern n c x ∈ V := by
  have h := A.segB hX hN hc hx (t := 1) ⟨zero_le_one, le_rfl⟩
  rwa [sub_self, zero_smul, zero_add, one_smul] at h

theorem suppIn_Tn {k n : ℕ} {X : Chain r 𝔇.N} (hX : SuppInC X A.K) (hN : A.NGood k n X) :
    SuppIn (A.Tn k n X) S := by
  intro c' hc'
  obtain ⟨c₁, hc₁, rfl⟩ := mem_support_push hc'
  obtain ⟨c, hc, rfl⟩ := mem_support_opC hc₁
  exact ⟨R.smooth.comp (contDiff_bern n c), fun x hx => R.mem _ (A.bernV hX hN hc hx)⟩

theorem inFace_T1 {k : ℕ} {X : Chain r 𝔇.N} (hX : SuppInC X A.K)
    (hXD : ∀ c ∈ X.support, ∀ x ∈ cube r, c x ∈ 𝔇.D) (hk : A.KGood k X) :
    ∀ c ∈ (A.T1 k X).support, InFace 𝔇 c := by
  intro c' hc'
  obtain ⟨c₁, hc₁, rfl⟩ := mem_support_push hc'
  obtain ⟨c, hc, rfl⟩ := mem_support_opC hc₁
  have hK := suppInC_Sd_iter k hX c hc
  obtain ⟨c₀, hc₀, j, hj, rfl⟩ := mem_support_Sd_iter k hc
  exact inFace_pinch R A.hδ0 A.hδ8 (fun x hx => hXD c₀ hc₀ _ (cell_mem_cube hj hx))
    (fun x hx x' hx' => hk c₀ hc₀ j hj x hx x' hx')
    (fun x hx => A.pinV (hK.2 x hx) ⟨zero_le_one, le_rfl⟩)

theorem suppIn_Tn_D (hSY : S ⊆ 𝔇.Y) {k n : ℕ} {X : Chain r 𝔇.N} (hX : SuppInC X A.K)
    (hXD : ∀ c ∈ X.support, ∀ x ∈ cube r, c x ∈ 𝔇.D) (hk : A.KGood k X) (hN : A.NGood k n X) :
    SuppIn (A.Tn k n X) (𝔇.D ∩ S) := by
  intro c' hc'
  obtain ⟨c₁, hc₁, rfl⟩ := mem_support_push hc'
  obtain ⟨c, hc, rfl⟩ := mem_support_opC hc₁
  obtain ⟨j, ε, hε, -, hc2⟩ := inFace_bern (A.inFace_T1 hX hXD hk c hc) n hN.1
  refine ⟨R.smooth.comp (contDiff_bern n c), fun x hx => ?_⟩
  have hV := A.bernV hX hN hc hx
  exact ⟨mem_D_of_face (hSY (R.mem _ hV)) hε (R.face _ hV j ε hε (hc2 x)), R.mem _ hV⟩

theorem degen_Tn {k n : ℕ} {X : Chain r 𝔇.N} (hX : SuppInC X A.K)
    (hd : ∀ c ∈ X.support, Degen c) : ∀ c ∈ (A.Tn k n X).support, Degen c := by
  have hD : DgC A.K (Sd^[k] X) := dgC_Sd_iter k fun c hc => ⟨hX c hc, hd c hc⟩
  intro c' hc'
  obtain ⟨c₁, hc₁, rfl⟩ := mem_support_push hc'
  obtain ⟨c₂, hc₂, rfl⟩ := mem_support_opC hc₁
  obtain ⟨c₃, hc₃, rfl⟩ := mem_support_push hc₂
  obtain ⟨c, hc, rfl⟩ := mem_support_opC hc₃
  exact degen_comp R.π (degenSame_left (degenSame_bern n
    (degen_comp R.π (degen_comp _ (hD c hc).2))))

variable {M : Type*} [AddCommGroup M]

/-- **A smooth relative cycle has the same period as its smoothing.** -/
theorem P_Tn {p : ℕ} (P : PerFun 𝔇 S (p + 1) M) (hSY : S ⊆ 𝔇.Y) {k n : ℕ}
    {W : Chain (p + 1) 𝔇.N} {d δ : Chain p 𝔇.N} (hW : SuppIn W S) (hWK : SuppInC W A.K)
    (hbd : bdry W = d + δ) (hd : SuppIn d (𝔇.D ∩ S)) (hdK : SuppInC d A.K) (hδ : SuppIn δ S)
    (hδK : SuppInC δ A.K) (hδd : ∀ c ∈ δ.support, Degen c) (hk : A.KGood k d)
    (hnW : A.NGood k n W) (hnd : A.NGood k n d) (hnδ : A.NGood k n δ) :
    P.P W = P.P (A.Tn k n W) := by
  classical
  have hW' := suppIn_Sd_iter k hW
  have hd' := suppIn_Sd_iter k hd
  have hδ' := suppIn_Sd_iter k hδ
  have hWK' := suppInC_Sd_iter k hWK
  have hdK' := suppInC_Sd_iter k hdK
  have hδK' := suppInC_Sd_iter k hδK
  have hδD : DgC A.K (Sd^[k] δ) := dgC_Sd_iter k fun c hc => ⟨hδK c hc, hδd c hc⟩
  have hbdk : bdry (Sd^[k] W) = Sd^[k] d + Sd^[k] δ := by
    rw [bdry_Sd_iter, hbd, Sd_iter_add]
  have hI : ∀ {r : ℕ} {c : Cub r 𝔇.N} {x : Fin r → ℝ} (t : ℝ),
      (1 - t) • c x + t • (pinchV 𝔇 A.δ 1 ∘ c) x = pinchV 𝔇 A.δ t (c x) :=
    fun t => seg_eq_pinch A.δ t _
  obtain ⟨hA1, hA2, hA3, hA4, hA5, hA6⟩ := P_homStep P R hSY (fun c => pinchV 𝔇 A.δ 1 ∘ c)
    (fun c i b => rfl) (fun c hc => (contDiff_pinchV_one A.δ).comp hc) hW' hbdk hd' hδ'
    (fun c hc x hx t ht => by rw [hI]; exact A.pinV ((hWK' c hc).2 x hx) ht)
    (fun c hc x hx t ht => by
      rw [hI]
      refine ⟨A.pinV ((hdK' c hc).2 x hx) ht, ?_⟩
      obtain ⟨-, j, hj⟩ := ((hd' c hc).2 x hx).1
      exact ⟨j, 𝔇.z (c x) j, hj, z_pinchV_of_face A.hδ0 A.hδ8 t hj rfl⟩)
    (fun c hc => ⟨fun x hx t ht => by rw [hI]; exact A.pinV ((hδK' c hc).2 x hx) ht,
      degenSame_comp _ (hδD c hc).2⟩)
  have hdD : ∀ c ∈ d.support, ∀ x ∈ cube p, c x ∈ 𝔇.D := fun c hc x hx => ((hd c hc).2 x hx).1
  obtain ⟨hB1, -⟩ := P_homStep P R hSY (fun c => bern n c) (fun c i b => face_bern n hnW.1 c i b)
    (fun c _ => contDiff_bern n c) hA2 hA3 hA4 hA5
    (fun c hc x hx t ht => A.segB hWK hnW hc hx ht)
    (fun c hc x hx t ht => by
      refine ⟨A.segB hdK hnd hc hx ht, ?_⟩
      obtain ⟨j, ε, hε, hc1, hc2⟩ := inFace_bern (A.inFace_T1 hdK hdD hk c hc) n hnW.1
      refine ⟨j, ε, hε, ?_⟩
      simp only [CubeDatum.z, Pi.add_apply, Pi.smul_apply, Complex.real_smul] at hc1 hc2 ⊢
      rw [hc1 x hx, hc2 x]; push_cast; ring)
    (fun c hc => ⟨fun x hx t ht => A.segB hδK hnδ hc hx ht, degenSame_bern n (hA6 c hc)⟩)
  rw [← P.sd_iter k hW, hA1, hB1]
  rfl

end SmPar

end SemialgMoments.ArithVar.VarN.RayTop.Sing
