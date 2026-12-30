module

public import SemialgMoments.Families.TubeB

/-!
# Prisms, squares and tube equivalence

* `prism H`: the cube `(t, x) ↦ H t (c x)` over a homotopy `H`; `bdry_prism`.
* `sq F`: the cube `(σ, t, x) ↦ F σ t (c x)` over a two-parameter family; `bdry_sq`.
* `TEq 𝔇 s Z Z'`: `Z = Z' + ∂e' + d' + z` with `e'` off `F_s`, `d'` in `D` and `per z = 0` near `s`
  (an equivalence relation compatible with sums).
* Period-null chains: chains with a vanishing column (`perNull_of_fderiv_zero`) and chains in
  one regular fibre (`perNull_of_fibre`).
-/

@[expose] public section
noncomputable section

open Set Filter Topology Metric MeasureTheory

namespace SemialgMoments.ArithVar.VarN.TubeOps

open CubeDatum TrivChains LerayCalc

variable {p N : ℕ}

/-! ## Prisms -/

/-- The prism cube `(t, x) ↦ H t (c x)`. -/
def prismCube (H : ℝ → (Fin N → ℂ) → Fin N → ℂ) (c : Cub p N) : Cub (p + 1) N :=
  fun v => H (v 0) (c (Fin.tail v))

def prism (H : ℝ → (Fin N → ℂ) → Fin N → ℂ) : Chain p N →+ Chain (p + 1) N :=
  Finsupp.mapDomain.addMonoidHom (prismCube H)

theorem prism_single (H : ℝ → (Fin N → ℂ) → Fin N → ℂ) (c : Cub p N) (n : ℤ) :
    prism H (Finsupp.single c n) = Finsupp.single (prismCube H c) n := by
  simp [prism]

theorem mem_support_prism {H : ℝ → (Fin N → ℂ) → Fin N → ℂ} {Z : Chain p N}
    {c' : Cub (p + 1) N} (h : c' ∈ (prism H Z).support) : ∃ c ∈ Z.support, c' = prismCube H c := by
  classical
  obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support h)
  exact ⟨c, hc, rfl⟩

theorem face_zero_prismCube (H : ℝ → (Fin N → ℂ) → Fin N → ℂ) (c : Cub p N) (ε : ℝ) :
    face 0 ε (prismCube H c) = H ε ∘ c := by
  funext x; simp [face, prismCube, Fin.insertNth_zero', Fin.tail]

theorem face_succ_prismCube (H : ℝ → (Fin N → ℂ) → Fin N → ℂ) (c : Cub (p + 1) N)
    (j : Fin (p + 1)) (ε : ℝ) : face j.succ ε (prismCube H c) = prismCube H (face j ε c) := by
  funext x
  simp only [face, prismCube]
  rw [← Fin.cons_self_tail x, Fin.insertNth_succ_cons]
  simp only [Fin.cons_zero, Fin.tail_cons]

theorem bdryCube_prismCube (H : ℝ → (Fin N → ℂ) → Fin N → ℂ) (c : Cub (p + 1) N) :
    bdryCube (prismCube H c) = Finsupp.single (H 0 ∘ c) 1 - Finsupp.single (H 1 ∘ c) 1 -
      prism H (bdryCube c) := by
  rw [bdryCube, Fin.sum_univ_succ, face_zero_prismCube, face_zero_prismCube]
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_succ, face_succ_prismCube]
  rw [bdryCube, map_sum, sub_eq_add_neg _ (∑ _, _), ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_zsmul, map_sub, prism_single, prism_single, pow_succ, ← neg_smul]
  congr 1
  ring

/-- **The prism formula**: `∂ P(Z) = H₀ Z - H₁ Z - P(∂Z)`. -/
theorem bdry_prism (H : ℝ → (Fin N → ℂ) → Fin N → ℂ) (Z : Chain (p + 1) N) :
    bdry (prism H Z) = push (H 0) Z - push (H 1) Z - prism H (bdry Z) := by
  induction Z using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]; abel
  | single c n =>
    rw [prism_single, bdry_single', bdryCube_prismCube, push_single, push_single, bdry_single',
      map_zsmul, smul_sub, smul_sub, Finsupp.smul_single_one, Finsupp.smul_single_one]

theorem bdry_prism0 (H : ℝ → (Fin N → ℂ) → Fin N → ℂ) (Z : Chain 0 N) :
    bdry (prism H Z) = push (H 0) Z - push (H 1) Z := by
  induction Z using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]; abel
  | single c n =>
    rw [prism_single, bdry_single', push_single, push_single, bdryCube, Fin.sum_univ_one,
      face_zero_prismCube, face_zero_prismCube]
    simp only [Fin.val_zero, pow_zero, one_smul, smul_sub, Finsupp.smul_single_one]

/-! ## Squares -/

/-- The square cube `(σ, t, x) ↦ F σ t (c x)`. -/
def sqCube (F : ℝ → ℝ → (Fin N → ℂ) → Fin N → ℂ) (c : Cub p N) : Cub (p + 2) N :=
  fun v => F (v 0) (v 1) (c (Fin.tail (Fin.tail v)))

def sq (F : ℝ → ℝ → (Fin N → ℂ) → Fin N → ℂ) : Chain p N →+ Chain (p + 2) N :=
  Finsupp.mapDomain.addMonoidHom (sqCube F)

theorem sq_single (F : ℝ → ℝ → (Fin N → ℂ) → Fin N → ℂ) (c : Cub p N) (n : ℤ) :
    sq F (Finsupp.single c n) = Finsupp.single (sqCube F c) n := by
  simp [sq]

theorem mem_support_sq {F : ℝ → ℝ → (Fin N → ℂ) → Fin N → ℂ} {Z : Chain p N}
    {c' : Cub (p + 2) N} (h : c' ∈ (sq F Z).support) : ∃ c ∈ Z.support, c' = sqCube F c := by
  classical
  obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support h)
  exact ⟨c, hc, rfl⟩

theorem face_zero_sqCube (F : ℝ → ℝ → (Fin N → ℂ) → Fin N → ℂ) (c : Cub p N) (ε : ℝ) :
    face 0 ε (sqCube F c) = prismCube (F ε) c := by
  funext x; simp [face, sqCube, prismCube, Fin.insertNth_zero', Fin.tail]

theorem face_one_sqCube (F : ℝ → ℝ → (Fin N → ℂ) → Fin N → ℂ) (c : Cub p N) (ε : ℝ) :
    face 1 ε (sqCube F c) = prismCube (fun t => F t ε) c := by
  funext x
  simp only [face, sqCube, prismCube]
  rw [← Fin.cons_self_tail x, show (1 : Fin (p + 2)) = (0 : Fin (p + 1)).succ from rfl,
    Fin.insertNth_succ_cons]
  simp [Fin.tail]

theorem face_succ_succ_sqCube (F : ℝ → ℝ → (Fin N → ℂ) → Fin N → ℂ) (c : Cub (p + 1) N)
    (j : Fin (p + 1)) (ε : ℝ) : face j.succ.succ ε (sqCube F c) = sqCube F (face j ε c) := by
  funext x
  simp only [face, sqCube]
  rw [← Fin.cons_self_tail x, Fin.insertNth_succ_cons, ← Fin.cons_self_tail (Fin.tail x),
    Fin.insertNth_succ_cons]
  simp only [Fin.cons_zero, Fin.tail_cons, Fin.cons_succ]
  rfl

theorem bdryCube_sqCube (F : ℝ → ℝ → (Fin N → ℂ) → Fin N → ℂ) (c : Cub (p + 1) N) :
    bdryCube (sqCube F c) = Finsupp.single (prismCube (F 0) c) 1 -
      Finsupp.single (prismCube (F 1) c) 1 - Finsupp.single (prismCube (fun t => F t 0) c) 1 +
      Finsupp.single (prismCube (fun t => F t 1) c) 1 + sq F (bdryCube c) := by
  rw [bdryCube, Fin.sum_univ_succ, Fin.sum_univ_succ, face_zero_sqCube, face_zero_sqCube]
  simp only [Fin.succ_zero_eq_one, face_one_sqCube, face_succ_succ_sqCube, Fin.val_zero,
    Fin.val_one, Fin.val_succ, pow_zero, pow_one, one_smul]
  rw [bdryCube, map_sum]
  have : ∀ j : Fin (p + 1), ((-1 : ℤ) ^ ((j : ℕ) + 1 + 1)) •
      (Finsupp.single (sqCube F (face j 0 c)) 1 - Finsupp.single (sqCube F (face j 1 c)) 1) =
      sq F (((-1 : ℤ) ^ (j : ℕ)) •
        (Finsupp.single (face j 0 c) 1 - Finsupp.single (face j 1 c) 1)) := fun j => by
    rw [map_zsmul, map_sub, sq_single, sq_single, pow_succ, pow_succ]
    congr 1; ring
  simp only [this]
  rw [neg_one_smul]
  abel

/-- **The square formula.** -/
theorem bdry_sq (F : ℝ → ℝ → (Fin N → ℂ) → Fin N → ℂ) (Z : Chain (p + 1) N) :
    bdry (sq F Z) = prism (F 0) Z - prism (F 1) Z - prism (fun t => F t 0) Z +
      prism (fun t => F t 1) Z + sq F (bdry Z) := by
  induction Z using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]; abel
  | single c n =>
    rw [sq_single, bdry_single', bdryCube_sqCube, prism_single, prism_single, prism_single,
      prism_single, bdry_single', map_zsmul]
    simp only [smul_add, smul_sub, Finsupp.smul_single_one]

theorem bdry_sq0 (F : ℝ → ℝ → (Fin N → ℂ) → Fin N → ℂ) (Z : Chain 0 N) :
    bdry (sq F Z) = prism (F 0) Z - prism (F 1) Z - prism (fun t => F t 0) Z +
      prism (fun t => F t 1) Z := by
  induction Z using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]; abel
  | single c n =>
    rw [sq_single, bdry_single', prism_single, prism_single, prism_single, prism_single,
      bdryCube, Fin.sum_univ_two, face_zero_sqCube, face_zero_sqCube]
    simp only [Fin.isValue, show (1 : Fin 2) = (0 : Fin 1).succ from rfl, face_one_sqCube,
      Fin.val_zero, Fin.val_succ, pow_zero, pow_one, one_smul, zero_add, neg_one_smul]
    simp only [smul_add, smul_sub, smul_neg, Finsupp.smul_single_one]
    abel

/-! ## Smoothness and supports -/

theorem suppIn_prism {H : ℝ → (Fin N → ℂ) → Fin N → ℂ}
    (hH : ContDiff ℝ (⊤ : ℕ∞) fun w : ℝ × (Fin N → ℂ) => H w.1 w.2) {Z : Chain p N}
    {S : Set (Fin N → ℂ)} (hZ : ∀ c ∈ Z.support, ContDiff ℝ (⊤ : ℕ∞) c)
    (hS : ∀ c ∈ Z.support, ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ cube p, H t (c x) ∈ S) :
    SuppIn (prism H Z) S := by
  intro c' hc'
  obtain ⟨c, hc, rfl⟩ := mem_support_prism hc'
  refine ⟨?_, fun v hv => ?_⟩
  · have h1 : ContDiff ℝ (⊤ : ℕ∞) fun v : Fin (p + 1) → ℝ => (v 0, c (Fin.tail v)) :=
      (contDiff_apply ℝ ℝ (0 : Fin (p + 1))).prodMk ((hZ c hc).comp (by
        unfold Fin.tail; exact contDiff_pi.2 fun i => contDiff_apply ℝ ℝ i.succ))
    exact hH.comp h1
  · exact hS c hc (v 0) ⟨hv.1 0, hv.2 0⟩ (Fin.tail v) ⟨fun i => hv.1 i.succ, fun i => hv.2 i.succ⟩

theorem suppIn_sq {F : ℝ → ℝ → (Fin N → ℂ) → Fin N → ℂ}
    (hF : ContDiff ℝ (⊤ : ℕ∞) fun w : ℝ × ℝ × (Fin N → ℂ) => F w.1 w.2.1 w.2.2) {Z : Chain p N}
    {S : Set (Fin N → ℂ)} (hZ : ∀ c ∈ Z.support, ContDiff ℝ (⊤ : ℕ∞) c)
    (hS : ∀ c ∈ Z.support, ∀ σ ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ cube p,
      F σ t (c x) ∈ S) :
    SuppIn (sq F Z) S := by
  intro c' hc'
  obtain ⟨c, hc, rfl⟩ := mem_support_sq hc'
  refine ⟨?_, fun v hv => ?_⟩
  · have ht : ContDiff ℝ (⊤ : ℕ∞) fun v : Fin (p + 2) → ℝ => Fin.tail (Fin.tail v) := by
      unfold Fin.tail; exact contDiff_pi.2 fun i => contDiff_apply ℝ ℝ i.succ.succ
    have h1 : ContDiff ℝ (⊤ : ℕ∞) fun v : Fin (p + 2) → ℝ =>
        (v 0, v 1, c (Fin.tail (Fin.tail v))) :=
      (contDiff_apply ℝ ℝ (0 : Fin (p + 2))).prodMk
        ((contDiff_apply ℝ ℝ (1 : Fin (p + 2))).prodMk ((hZ c hc).comp ht))
    exact hF.comp h1
  · exact hS c hc (v 0) ⟨hv.1 0, hv.2 0⟩ (v 1) ⟨hv.1 1, hv.2 1⟩ (Fin.tail (Fin.tail v))
      ⟨fun i => hv.1 i.succ.succ, fun i => hv.2 i.succ.succ⟩

/-! ## Tube equivalence -/

variable (𝔇 : CubeDatum) (s : ℂ)

/-- Chains with vanishing period near `s`. -/
def PerNull (z : Chain (𝔇.q + 1) 𝔇.N) : Prop := ∀ᶠ s' in 𝓝 s, 𝔇.per z s' = 0

/-- **Tube equivalence** at `s`. -/
def TEq (Z Z' : Chain (𝔇.q + 1) 𝔇.N) : Prop :=
  ∃ (e' : Chain (𝔇.q + 2) 𝔇.N) (d' z : Chain (𝔇.q + 1) 𝔇.N),
    SuppIn e' (𝔇.Y \ 𝔇.F s) ∧ SuppIn d' 𝔇.D ∧ PerNull 𝔇 s z ∧ Z = Z' + bdry e' + d' + z

variable {𝔇 s}

theorem PerNull.zero : PerNull 𝔇 s 0 := Eventually.of_forall fun s' => per_zero 𝔇 s'

theorem PerNull.add {z z' : Chain (𝔇.q + 1) 𝔇.N} (h : PerNull 𝔇 s z) (h' : PerNull 𝔇 s z') :
    PerNull 𝔇 s (z + z') := by
  filter_upwards [h, h'] with s' a b
  rw [per_add, a, b, add_zero]

theorem PerNull.neg {z : Chain (𝔇.q + 1) 𝔇.N} (h : PerNull 𝔇 s z) : PerNull 𝔇 s (-z) := by
  filter_upwards [h] with s' a
  rw [per_neg, a, neg_zero]

theorem PerNull.sub {z z' : Chain (𝔇.q + 1) 𝔇.N} (h : PerNull 𝔇 s z) (h' : PerNull 𝔇 s z') :
    PerNull 𝔇 s (z - z') := by
  rw [sub_eq_add_neg]; exact h.add h'.neg

theorem PerNull.zsmul {z : Chain (𝔇.q + 1) 𝔇.N} (n : ℤ) (h : PerNull 𝔇 s z) :
    PerNull 𝔇 s (n • z) := by
  filter_upwards [h] with s' a
  rw [per_zsmul, a, mul_zero]

theorem suppIn_neg' {q N : ℕ} {Z : Chain q N} {S : Set (Fin N → ℂ)} (h : SuppIn Z S) :
    SuppIn (-Z) S := fun c hc => h c (by rwa [Finsupp.support_neg] at hc)

theorem TEq.refl (Z : Chain (𝔇.q + 1) 𝔇.N) : TEq 𝔇 s Z Z :=
  ⟨0, 0, 0, LineLS.suppIn_zero _, LineLS.suppIn_zero _, PerNull.zero, by simp⟩

theorem TEq.symm {Z Z' : Chain (𝔇.q + 1) 𝔇.N} (h : TEq 𝔇 s Z Z') : TEq 𝔇 s Z' Z := by
  obtain ⟨e, d, z, he, hd, hz, rfl⟩ := h
  refine ⟨-e, -d, -z, suppIn_neg' he, suppIn_neg' hd, hz.neg, ?_⟩
  rw [map_neg]; abel

theorem TEq.add {Z₁ Z₁' Z₂ Z₂' : Chain (𝔇.q + 1) 𝔇.N} (h₁ : TEq 𝔇 s Z₁ Z₁')
    (h₂ : TEq 𝔇 s Z₂ Z₂') : TEq 𝔇 s (Z₁ + Z₂) (Z₁' + Z₂') := by
  obtain ⟨e, d, z, he, hd, hz, rfl⟩ := h₁
  obtain ⟨e', d', z', he', hd', hz', rfl⟩ := h₂
  refine ⟨e + e', d + d', z + z', TrivHyp.suppIn_add he he', TrivHyp.suppIn_add hd hd',
    hz.add hz', ?_⟩
  rw [map_add]; abel

theorem TEq.trans {Z₁ Z₂ Z₃ : Chain (𝔇.q + 1) 𝔇.N} (h₁ : TEq 𝔇 s Z₁ Z₂)
    (h₂ : TEq 𝔇 s Z₂ Z₃) : TEq 𝔇 s Z₁ Z₃ := by
  obtain ⟨e, d, z, he, hd, hz, rfl⟩ := h₁
  obtain ⟨e', d', z', he', hd', hz', rfl⟩ := h₂
  refine ⟨e' + e, d' + d, z' + z, TrivHyp.suppIn_add he' he, TrivHyp.suppIn_add hd' hd,
    hz'.add hz, ?_⟩
  rw [map_add]; abel

theorem TEq.neg {Z Z' : Chain (𝔇.q + 1) 𝔇.N} (h : TEq 𝔇 s Z Z') : TEq 𝔇 s (-Z) (-Z') := by
  obtain ⟨e, d, z, he, hd, hz, rfl⟩ := h
  refine ⟨-e, -d, -z, suppIn_neg' he, suppIn_neg' hd, hz.neg, ?_⟩
  rw [map_neg]; abel

theorem TEq.sub {Z₁ Z₁' Z₂ Z₂' : Chain (𝔇.q + 1) 𝔇.N} (h₁ : TEq 𝔇 s Z₁ Z₁')
    (h₂ : TEq 𝔇 s Z₂ Z₂') : TEq 𝔇 s (Z₁ - Z₂) (Z₁' - Z₂') := by
  rw [sub_eq_add_neg, sub_eq_add_neg]; exact h₁.add h₂.neg

theorem TEq.of_bdry {e : Chain (𝔇.q + 2) 𝔇.N} (he : SuppIn e (𝔇.Y \ 𝔇.F s))
    (Z : Chain (𝔇.q + 1) 𝔇.N) : TEq 𝔇 s (Z + bdry e) Z :=
  ⟨e, 0, 0, he, LineLS.suppIn_zero _, PerNull.zero, by simp⟩

theorem TEq.of_D {d : Chain (𝔇.q + 1) 𝔇.N} (hd : SuppIn d 𝔇.D) (Z : Chain (𝔇.q + 1) 𝔇.N) :
    TEq 𝔇 s (Z + d) Z :=
  ⟨0, d, 0, LineLS.suppIn_zero _, hd, PerNull.zero, by simp⟩

theorem TEq.of_perNull {z : Chain (𝔇.q + 1) 𝔇.N} (hz : PerNull 𝔇 s z) (Z : Chain (𝔇.q + 1) 𝔇.N) :
    TEq 𝔇 s (Z + z) Z :=
  ⟨0, 0, z, LineLS.suppIn_zero _, LineLS.suppIn_zero _, hz, by simp⟩

theorem TEq.of_bdry_zero {e : Chain (𝔇.q + 2) 𝔇.N} (he : SuppIn e (𝔇.Y \ 𝔇.F s)) :
    TEq 𝔇 s (bdry e) 0 := by
  simpa using TEq.of_bdry he (0 : Chain (𝔇.q + 1) 𝔇.N)

theorem TEq.of_D_zero {d : Chain (𝔇.q + 1) 𝔇.N} (hd : SuppIn d 𝔇.D) : TEq 𝔇 s d 0 := by
  simpa using TEq.of_D (s := s) hd (0 : Chain (𝔇.q + 1) 𝔇.N)

theorem TEq.of_perNull_zero {z : Chain (𝔇.q + 1) 𝔇.N} (hz : PerNull 𝔇 s z) : TEq 𝔇 s z 0 := by
  simpa using TEq.of_perNull hz (0 : Chain (𝔇.q + 1) 𝔇.N)

/-- From a tube equivalence to the weak tube decomposition. -/
theorem TEq.decomp {Z T : Chain (𝔇.q + 1) 𝔇.N} (h : TEq 𝔇 s Z T) :
    ∃ (e' : Chain (𝔇.q + 2) 𝔇.N) (d' z : Chain (𝔇.q + 1) 𝔇.N),
      SuppIn e' (𝔇.Y \ 𝔇.F s) ∧ SuppIn d' 𝔇.D ∧ (∀ᶠ s' in 𝓝 s, 𝔇.per z s' = 0) ∧
      Z = T + bdry e' + d' + z := h

/-! ## Period-null cubes -/

/-- A cube whose period density vanishes on the open cube has period `0`. -/
theorem per_eq_zero_of_dens {Z : Chain (𝔇.q + 1) 𝔇.N} {s' : ℂ}
    (h : ∀ c ∈ Z.support, ∀ x ∈ LerayTube.oCube (𝔇.q + 1), 𝔇.perDens c s' x = 0) :
    𝔇.per Z s' = 0 := by
  unfold CubeDatum.per
  refine Finset.sum_eq_zero fun c hc => ?_
  show (Z c : ℂ) * ∫ x in cube (𝔇.q + 1), 𝔇.perDens c s' x = 0
  rw [LerayTube.setIntegral_cube_congr (g := fun _ => 0) (h c hc)]
  simp

theorem perNull_of_dens {Z : Chain (𝔇.q + 1) 𝔇.N}
    (h : ∀ᶠ s' in 𝓝 s, ∀ c ∈ Z.support, ∀ x ∈ LerayTube.oCube (𝔇.q + 1),
      𝔇.perDens c s' x = 0) : PerNull 𝔇 s Z :=
  h.mono fun _ h' => per_eq_zero_of_dens h'

/-- A vanishing partial derivative kills the period density. -/
theorem perDens_eq_zero_of_fderiv {c : Cub (𝔇.q + 1) 𝔇.N} {x : Fin (𝔇.q + 1) → ℝ}
    (j : Fin (𝔇.q + 1)) (h : fderiv ℝ c x (Pi.single j 1) = 0)
    (hc : DifferentiableAt ℝ c x) (s' : ℂ) : 𝔇.perDens c s' x = 0 := by
  unfold CubeDatum.perDens
  have hcol : ∀ i, fderiv ℝ (fun x' => 𝔇.z (c x') i) x (Pi.single j 1) = 0 := fun i => by
    have : (fun x' => 𝔇.z (c x') i) = (fun y : Fin 𝔇.N → ℂ => y (Fin.castAdd 𝔇.k i)) ∘ c := rfl
    rw [this, fderiv_comp x (by fun_prop) hc]
    simp [h]
  rw [Matrix.det_eq_zero_of_column_eq_zero j fun i => by simp [hcol], mul_zero]

/-- **Chains in one fibre are period-null**, where `U|_Y` has a tangent direction with `DU ≠ 0`. -/
theorem perDens_eq_zero_of_fibre {c : Cub (𝔇.q + 1) 𝔇.N} {x : Fin (𝔇.q + 1) → ℝ} {a : ℂ}
    (hc : DifferentiableAt ℝ c x) (hY : ∀ᶠ x' in 𝓝 x, c x' ∈ 𝔇.Y)
    (hU : ∀ᶠ x' in 𝓝 x, MvPolynomial.eval (c x') 𝔇.U = a)
    (hξ : ∃ ξ : Fin 𝔇.N → ℂ, (∀ i, polyD (𝔇.eqs i) (c x) ξ = 0) ∧ polyD 𝔇.U (c x) ξ ≠ 0)
    (s' : ℂ) : 𝔇.perDens c s' x = 0 := by
  obtain ⟨g, hg⟩ := tangent_factor 𝔇 hY.self_of_nhds
    (fun l => MvPolynomial.eval (c x) (MvPolynomial.pderiv l 𝔇.U))
  have hDU : ∀ w, (∀ i, polyD (𝔇.eqs i) (c x) w = 0) →
      polyD 𝔇.U (c x) w = ∑ k, g k * w (Fin.castAdd 𝔇.k k) := fun w hw => by
    rw [polyD_apply]; exact hg w hw
  obtain ⟨ξ, hξt, hξU⟩ := hξ
  have hg0 : g ≠ 0 := by
    intro h0; apply hξU; rw [hDU ξ hξt, h0]; simp
  unfold CubeDatum.perDens
  rw [det_eq_zero_of_vecMul _ g hg0 fun j => ?_, mul_zero]
  have htan : ∀ i, polyD (𝔇.eqs i) (c x) (fderiv ℝ c x (Pi.single j 1)) = 0 := fun i =>
    tangent_of_eventually_mem 𝔇 hc hY _ i
  have h0 : polyD 𝔇.U (c x) (fderiv ℝ c x (Pi.single j 1)) = 0 := by
    rw [← fderiv_eval_comp _ hc]
    have : (fun x' => MvPolynomial.eval (c x') 𝔇.U) =ᶠ[𝓝 x] fun _ => a := hU
    rw [this.fderiv_eq]; simp
  rw [hDU _ htan] at h0
  rw [← h0]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Matrix.of_apply]
  congr 1
  have : (fun x' => 𝔇.z (c x') k) = (fun y : Fin 𝔇.N → ℂ => y (Fin.castAdd 𝔇.k k)) ∘ c := rfl
  rw [this, fderiv_comp x (by fun_prop) hc]
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply]
  rw [show (fun y : Fin 𝔇.N → ℂ => y (Fin.castAdd 𝔇.k k)) =
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 𝔇.N => ℂ) (Fin.castAdd 𝔇.k k) from rfl,
    ContinuousLinearMap.fderiv]
  rfl

end SemialgMoments.ArithVar.VarN.TubeOps
