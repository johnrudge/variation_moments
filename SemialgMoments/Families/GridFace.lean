module

public import SemialgMoments.Families.RayTopS

/-!
# Grid face-adaptedness and homotopies through an auxiliary vector space

* `GridInFace 𝔇 k c`: every dyadic cell `c ∘ cell k j` lies in one face. `HomCFK 𝔇 k` is `HomCF`
  with relative cubes grid face-adapted at level `k` (or smooth on the cube); after `k`
  subdivisions it is a genuine `HomCF` (`HomCFK.toHomCF_Sd`).
* `homCubeW L G Φ c`: the cube `(t, x) ↦ Φ((1 - t) L(c x) + t G(c)(x))`, the straight-line
  homotopy taken in a vector space `V → ℝ` between two maps into it. For `G` commuting with
  faces, `∂ H(Z) = (Φ ∘ L) Z - (Φ ∘ G) Z - H(∂Z)` (`bdry_homChainW`).
-/

@[expose] public section
noncomputable section

open Set Filter Topology Metric

namespace SemialgMoments.ArithVar.VarN.RayTop

open CubeDatum TrivChains TrivHyp

variable {𝔇 : CubeDatum} {q : ℕ}

theorem contDiff_cell (k : ℕ) (j : Fin q → ℕ) : ContDiff ℝ (⊤ : ℕ∞) (cell k j) := by
  unfold cell
  exact contDiff_pi.2 fun i => (contDiff_const.add (contDiff_apply ℝ ℝ i)).div_const _

/-- Every dyadic cell of level `k` lies in one face. -/
def GridInFace (𝔇 : CubeDatum) (k : ℕ) (c : Cub q 𝔇.N) : Prop :=
  ∀ j : Fin q → ℕ, (∀ i, j i < 2 ^ k) → InFace 𝔇 (c ∘ cell k j)

theorem gridInFace_of_inFace (k : ℕ) {c : Cub q 𝔇.N} (h : InFace 𝔇 c) : GridInFace 𝔇 k c := by
  intro j hj
  obtain ⟨i, ε, hε, hc⟩ := h
  exact ⟨i, ε, hε, fun x hx => hc _ (cell_mem_cube hj hx)⟩

/-- A cube is grid face-adapted at level `k` or agrees on the cube with a smooth map. -/
def GoodK (𝔇 : CubeDatum) (k : ℕ) (c : Cub q 𝔇.N) : Prop :=
  GridInFace 𝔇 k c ∨ ∃ c' : Cub q 𝔇.N, ContDiff ℝ (⊤ : ℕ∞) c' ∧ EqOn c c' (cube q)

def AllGoodK (𝔇 : CubeDatum) (k : ℕ) (d : Chain q 𝔇.N) : Prop := ∀ c ∈ d.support, GoodK 𝔇 k c

/-- Face-adapted homology with relative cubes grid face-adapted at level `k`. -/
def HomCFK (𝔇 : CubeDatum) (k : ℕ) (S T : Set (Fin 𝔇.N → ℂ)) (Z Z' : Chain q 𝔇.N) : Prop :=
  ∃ (e : Chain (q + 1) 𝔇.N) (d : Chain q 𝔇.N), SuppInC e S ∧ SuppInC d T ∧ AllGoodK 𝔇 k d ∧
    Z - Z' = bdry e + d

theorem allGoodK_add {k : ℕ} {d d' : Chain q 𝔇.N} (h : AllGoodK 𝔇 k d) (h' : AllGoodK 𝔇 k d') :
    AllGoodK 𝔇 k (d + d') := by
  classical
  intro c hc
  rcases Finset.mem_union.1 (Finsupp.support_add hc) with hc | hc
  · exact h c hc
  · exact h' c hc

theorem allGoodK_neg {k : ℕ} {d : Chain q 𝔇.N} (h : AllGoodK 𝔇 k d) : AllGoodK 𝔇 k (-d) :=
  fun c hc => h c (by rwa [Finsupp.support_neg] at hc)

theorem allGoodK_of_allGood (k : ℕ) {d : Chain q 𝔇.N} (h : AllGood 𝔇 d) : AllGoodK 𝔇 k d :=
  fun c hc => (h c hc).imp (gridInFace_of_inFace k) id

theorem HomCF.toK (k : ℕ) {S T : Set (Fin 𝔇.N → ℂ)} {Z Z' : Chain q 𝔇.N}
    (h : HomCF 𝔇 S T Z Z') : HomCFK 𝔇 k S T Z Z' := by
  obtain ⟨e, d, he, hd, hg, h⟩ := h
  exact ⟨e, d, he, hd, allGoodK_of_allGood k hg, h⟩

theorem HomCFK.symm {k : ℕ} {S T : Set (Fin 𝔇.N → ℂ)} {Z Z' : Chain q 𝔇.N}
    (h : HomCFK 𝔇 k S T Z Z') : HomCFK 𝔇 k S T Z' Z := by
  obtain ⟨e, d, he, hd, hg, h⟩ := h
  refine ⟨-e, -d, suppInC_neg he, suppInC_neg hd, allGoodK_neg hg, ?_⟩
  rw [map_neg, ← neg_add, ← h, neg_sub]

theorem HomCFK.trans {k : ℕ} {S T : Set (Fin 𝔇.N → ℂ)} {Z Z' Z'' : Chain q 𝔇.N}
    (h : HomCFK 𝔇 k S T Z Z') (h' : HomCFK 𝔇 k S T Z' Z'') : HomCFK 𝔇 k S T Z Z'' := by
  obtain ⟨e, d, he, hd, hg, h⟩ := h
  obtain ⟨e', d', he', hd', hg', h'⟩ := h'
  refine ⟨e + e', d + d', suppInC_add he he', suppInC_add hd hd', allGoodK_add hg hg', ?_⟩
  rw [map_add, show Z - Z'' = (Z - Z') + (Z' - Z'') by abel, h, h']; abel

theorem allGood_Sd_iter_of_K (k : ℕ) {d : Chain q 𝔇.N} (h : AllGoodK 𝔇 k d) :
    AllGood 𝔇 (Sd^[k] d) := by
  intro c' hc'
  obtain ⟨c, hc, j, hj, rfl⟩ := mem_support_Sd_iter k hc'
  rcases h c hc with hg | ⟨c₁, hs, he⟩
  · exact Or.inl (hg j hj)
  · exact Or.inr ⟨c₁ ∘ cell k j, hs.comp (contDiff_cell k j), fun x hx => by
      simp [he (cell_mem_cube hj hx)]⟩

/-- **Subdivision makes a grid face-adapted homology face-adapted.** -/
theorem HomCFK.toHomCF_Sd {k : ℕ} {S T : Set (Fin 𝔇.N → ℂ)} {Z Z' : Chain q 𝔇.N}
    (h : HomCFK 𝔇 k S T Z Z') : HomCF 𝔇 S T (Sd^[k] Z) (Sd^[k] Z') := by
  obtain ⟨e, d, he, hd, hg, h⟩ := h
  refine ⟨Sd^[k] e, Sd^[k] d, suppInC_Sd_iter k he, suppInC_Sd_iter k hd,
    allGood_Sd_iter_of_K k hg, ?_⟩
  rw [← Sd_iter_sub, h, Sd_iter_add, bdry_Sd_iter]

/-- Finer grids. -/
theorem GridInFace.mono {k k' : ℕ} (hk : k ≤ k') {c : Cub q 𝔇.N} (h : GridInFace 𝔇 k c) :
    GridInFace 𝔇 k' c := by
  intro j hj
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  set j₀ : Fin q → ℕ := fun i => j i / 2 ^ d with hj₀
  have hj₀k : ∀ i, j₀ i < 2 ^ k := fun i => by
    have := hj i
    rw [pow_add] at this
    exact Nat.div_lt_of_lt_mul (by rwa [mul_comm] at this)
  obtain ⟨i, ε, hε, hc⟩ := h j₀ hj₀k
  refine ⟨i, ε, hε, fun x hx => ?_⟩
  -- the fine cell lies in the coarse cell
  set x' : Fin q → ℝ := fun m => ((j m % 2 ^ d : ℕ) + x m) / 2 ^ d with hx'
  have hx'm : x' ∈ cube q := by
    have h2 : (0 : ℝ) < 2 ^ d := by positivity
    refine ⟨fun m => ?_, fun m => ?_⟩
    · have := hx.1 m
      simp only [hx', Pi.zero_apply] at *
      positivity
    · have h1 := hx.2 m
      have hlt : ((j m % 2 ^ d : ℕ) : ℝ) + 1 ≤ 2 ^ d := by
        exact_mod_cast Nat.mod_lt _ (by positivity)
      simp only [hx', Pi.one_apply] at *
      rw [div_le_one h2]; linarith
  have heq : cell (k + d) j x = cell k j₀ x' := by
    funext m
    simp only [cell, hx', hj₀]
    have hdiv : ((j m : ℕ) : ℝ) = ((j m / 2 ^ d : ℕ) : ℝ) * 2 ^ d + ((j m % 2 ^ d : ℕ) : ℝ) := by
      exact_mod_cast (Nat.div_add_mod' (j m) (2 ^ d)).symm
    rw [hdiv, pow_add]
    field_simp
    ring
  have := hc x' hx'm
  simpa [Function.comp_apply, heq] using this

/-! ## Homotopies through `V → ℝ` -/

variable {N : ℕ} {V : Type*} [Fintype V]

/-- The straight-line homotopy taken in `V → ℝ`. -/
def homCubeW (L : (Fin N → ℂ) → V → ℝ) (G : Cub q N → (Fin q → ℝ) → V → ℝ)
    (Φ : (V → ℝ) → Fin N → ℂ) (c : Cub q N) : Cub (q + 1) N :=
  fun v => Φ ((1 - v 0) • L (c (Fin.tail v)) + v 0 • G c (Fin.tail v))

def homChainW (L : (Fin N → ℂ) → V → ℝ) (G : Cub q N → (Fin q → ℝ) → V → ℝ)
    (Φ : (V → ℝ) → Fin N → ℂ) : Chain q N →+ Chain (q + 1) N :=
  Finsupp.mapDomain.addMonoidHom (homCubeW L G Φ)

theorem homChainW_single (L : (Fin N → ℂ) → V → ℝ) (G : Cub q N → (Fin q → ℝ) → V → ℝ)
    (Φ : (V → ℝ) → Fin N → ℂ) (c : Cub q N) (n : ℤ) :
    homChainW L G Φ (Finsupp.single c n) = Finsupp.single (homCubeW L G Φ c) n := by
  simp [homChainW]

theorem mem_support_homChainW {L : (Fin N → ℂ) → V → ℝ} {G : Cub q N → (Fin q → ℝ) → V → ℝ}
    {Φ : (V → ℝ) → Fin N → ℂ} {Z : Chain q N} {c' : Cub (q + 1) N}
    (h : c' ∈ (homChainW L G Φ Z).support) : ∃ c ∈ Z.support, c' = homCubeW L G Φ c := by
  classical
  obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support h)
  exact ⟨c, hc, rfl⟩

theorem face_zero_homCubeW (L : (Fin N → ℂ) → V → ℝ) (G : Cub q N → (Fin q → ℝ) → V → ℝ)
    (Φ : (V → ℝ) → Fin N → ℂ) (c : Cub q N) :
    face 0 0 (homCubeW L G Φ c) = Φ ∘ L ∘ c ∧ face 0 1 (homCubeW L G Φ c) = Φ ∘ G c := by
  constructor <;> funext x <;> simp [face, homCubeW, Fin.insertNth_zero', Fin.tail]

theorem face_succ_homCubeW (L : (Fin N → ℂ) → V → ℝ)
    (G : ∀ {p : ℕ}, Cub p N → (Fin p → ℝ) → V → ℝ)
    (hG : ∀ {p : ℕ} (c : Cub (p + 1) N) (i : Fin (p + 1)) (b : Bool),
      (fun x => G c (Fin.insertNth i (ev b) x)) = G (face i (ev b) c))
    (Φ : (V → ℝ) → Fin N → ℂ) (c : Cub (q + 1) N) (j : Fin (q + 1)) (b : Bool) :
    face j.succ (ev b) (homCubeW L G Φ c) = homCubeW L G Φ (face j (ev b) c) := by
  funext x
  have h1 : ∀ x', G c (Fin.insertNth j (ev b) x') = G (face j (ev b) c) x' := fun x' => by
    rw [← hG]
  simp only [face, homCubeW]
  rw [← Fin.cons_self_tail x, Fin.insertNth_succ_cons]
  simp only [Fin.cons_zero, Fin.tail_cons]
  rw [h1]

theorem bdryCube_homCubeW (L : (Fin N → ℂ) → V → ℝ)
    (G : ∀ {p : ℕ}, Cub p N → (Fin p → ℝ) → V → ℝ)
    (hG : ∀ {p : ℕ} (c : Cub (p + 1) N) (i : Fin (p + 1)) (b : Bool),
      (fun x => G c (Fin.insertNth i (ev b) x)) = G (face i (ev b) c))
    (Φ : (V → ℝ) → Fin N → ℂ) (c : Cub (q + 1) N) :
    bdryCube (homCubeW L G Φ c) = Finsupp.single (Φ ∘ L ∘ c) 1 -
      Finsupp.single (Φ ∘ G c) 1 - homChainW L G Φ (bdryCube c) := by
  rw [bdryCube, Fin.sum_univ_succ, (face_zero_homCubeW L G Φ c).1, (face_zero_homCubeW L G Φ c).2]
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_succ]
  have hs : ∀ j : Fin (q + 1), ∀ ε : ℝ, ε = 0 ∨ ε = 1 →
      face j.succ ε (homCubeW L G Φ c) = homCubeW L G Φ (face j ε c) := fun j ε hε => by
    rcases hε with rfl | rfl
    · exact face_succ_homCubeW L G hG Φ c j false
    · exact face_succ_homCubeW L G hG Φ c j true
  simp only [hs _ 0 (Or.inl rfl), hs _ 1 (Or.inr rfl)]
  rw [bdryCube, map_sum, sub_eq_add_neg _ (∑ _, _), ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_zsmul, map_sub, homChainW_single, homChainW_single, pow_succ, ← neg_smul]
  congr 1
  ring

/-- **The homotopy formula through `V → ℝ`.** -/
theorem bdry_homChainW (L : (Fin N → ℂ) → V → ℝ)
    (G : ∀ {p : ℕ}, Cub p N → (Fin p → ℝ) → V → ℝ)
    (hG : ∀ {p : ℕ} (c : Cub (p + 1) N) (i : Fin (p + 1)) (b : Bool),
      (fun x => G c (Fin.insertNth i (ev b) x)) = G (face i (ev b) c))
    (Φ : (V → ℝ) → Fin N → ℂ) (Z : Chain (q + 1) N) :
    bdry (homChainW L G Φ Z) = TrivChains.push (Φ ∘ L) Z -
      opC (fun c => Φ ∘ G c) Z - homChainW L G Φ (bdry Z) := by
  induction Z using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]; abel
  | single c n =>
    rw [homChainW_single, bdry_single', bdryCube_homCubeW L G hG, push_single, opC_single,
      bdry_single', map_zsmul]
    simp only [smul_sub, Finsupp.smul_single, smul_eq_mul, mul_one, Function.comp_assoc]

theorem bdry_homChainW0 (L : (Fin N → ℂ) → V → ℝ) (G : Cub 0 N → (Fin 0 → ℝ) → V → ℝ)
    (Φ : (V → ℝ) → Fin N → ℂ) (Z : Chain 0 N) :
    bdry (homChainW L G Φ Z) = TrivChains.push (Φ ∘ L) Z - opC (fun c => Φ ∘ G c) Z := by
  induction Z using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]; abel
  | single c n =>
    rw [homChainW_single, bdry_single', push_single, opC_single, bdryCube,
      Fin.sum_univ_one, (face_zero_homCubeW L G Φ c).1, (face_zero_homCubeW L G Φ c).2]
    simp [smul_sub, Finsupp.smul_single_one, Function.comp_assoc]

end SemialgMoments.ArithVar.VarN.RayTop
