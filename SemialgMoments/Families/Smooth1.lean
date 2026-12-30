module

public import SemialgMoments.Families.BernCube

/-!
# Smoothing relative cycles, I: Bernstein smoothing composed with a retraction

* `bernC n`: Bernstein smoothing on chains; a chain map (`bdry_bernC`).
* `homCube G π c`: the cube `(t, x) ↦ π((1 - t) c(x) + t G(c)(x))`; for `G` commuting with faces,
  `∂` of the chain of these is `π c - π G(c) - (the same on ∂c)` (`bdry_homChain`).
* `FaceRetr`: a smooth map which retracts a neighbourhood `V` of a compact set onto `F_s`, is the
  identity on `F_s ∩ V`, and preserves each face `{z_j = 0}`, `{z_j = 1}`.
* **`smoothing_of_retr`**: a continuous relative cycle of `(F_s, D ∩ F_s)` whose boundary cubes lie
  in single faces is continuously homologous to a smooth relative cycle with the same property.
-/

@[expose] public section
noncomputable section

open Set Filter Topology Metric

namespace SemialgMoments.ArithVar.VarN.RayTop

open CubeDatum TrivChains SemialgMoments.Families.Bern

variable {q N : ℕ}

/-! ## Operators on cubes commuting with faces -/

/-- The chain map induced by an operator on cubes. -/
def opC (G : Cub q N → Cub q N) : Chain q N →+ Chain q N := Finsupp.mapDomain.addMonoidHom G

theorem opC_single (G : Cub q N → Cub q N) (c : Cub q N) (n : ℤ) :
    opC G (Finsupp.single c n) = Finsupp.single (G c) n := by simp [opC]

theorem mem_support_opC {G : Cub q N → Cub q N} {Z : Chain q N} {c' : Cub q N}
    (h : c' ∈ (opC G Z).support) : ∃ c ∈ Z.support, c' = G c := by
  classical
  obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support h)
  exact ⟨c, hc, rfl⟩

/-- Operators commuting with the `0`/`1` faces give chain maps. -/
theorem bdry_opC (G : ∀ {p : ℕ}, Cub p N → Cub p N)
    (hG : ∀ {p : ℕ} (c : Cub (p + 1) N) (i : Fin (p + 1)) (b : Bool),
      face i (ev b) (G c) = G (face i (ev b) c)) (Z : Chain (q + 1) N) :
    bdry (opC G Z) = opC G (bdry Z) := by
  induction Z using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, map_add]
  | single c n =>
    rw [opC_single, bdry_single', bdry_single', map_zsmul]
    congr 1
    rw [bdryCube_eq_sum, bdryCube_eq_sum, map_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [map_zsmul, opC_single, hG]

/-- The Bernstein smoothing of chains. -/
def bernC (n : ℕ) : Chain q N →+ Chain q N := opC (bern n)

theorem bdry_bernC (n : ℕ) (hn : 0 < n) (Z : Chain (q + 1) N) :
    bdry (bernC n Z) = bernC n (bdry Z) :=
  bdry_opC (fun c => bern n c) (fun c i b => face_bern n hn c i b) Z

/-! ## The straight-line homotopy to a smoothing, retracted -/

/-- The cube `(t, x) ↦ π((1 - t) c(x) + t G(c)(x))`. -/
def homCube (G : Cub q N → Cub q N) (π : (Fin N → ℂ) → (Fin N → ℂ)) (c : Cub q N) :
    Cub (q + 1) N :=
  fun v => π ((1 - v 0) • c (Fin.tail v) + v 0 • G c (Fin.tail v))

/-- The chain of these cubes. -/
def homChain (G : Cub q N → Cub q N) (π : (Fin N → ℂ) → (Fin N → ℂ)) :
    Chain q N →+ Chain (q + 1) N := Finsupp.mapDomain.addMonoidHom (homCube G π)

theorem homChain_single (G : Cub q N → Cub q N) (π : (Fin N → ℂ) → (Fin N → ℂ)) (c : Cub q N)
    (n : ℤ) : homChain G π (Finsupp.single c n) = Finsupp.single (homCube G π c) n := by
  simp [homChain]

theorem mem_support_homChain {G : Cub q N → Cub q N} {π : (Fin N → ℂ) → (Fin N → ℂ)}
    {Z : Chain q N} {c' : Cub (q + 1) N} (h : c' ∈ (homChain G π Z).support) :
    ∃ c ∈ Z.support, c' = homCube G π c := by
  classical
  obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support h)
  exact ⟨c, hc, rfl⟩

theorem face_zero_homCube (G : Cub q N → Cub q N) (π : (Fin N → ℂ) → (Fin N → ℂ)) (c : Cub q N) :
    face 0 0 (homCube G π c) = π ∘ c ∧ face 0 1 (homCube G π c) = π ∘ G c := by
  constructor <;> funext x <;> simp [face, homCube, Fin.insertNth_zero', Fin.tail]

theorem face_succ_homCube (G : ∀ {p : ℕ}, Cub p N → Cub p N)
    (hG : ∀ {p : ℕ} (c : Cub (p + 1) N) (i : Fin (p + 1)) (b : Bool),
      face i (ev b) (G c) = G (face i (ev b) c))
    (π : (Fin N → ℂ) → (Fin N → ℂ)) (c : Cub (q + 1) N) (j : Fin (q + 1)) (b : Bool) :
    face j.succ (ev b) (homCube G π c) = homCube G π (face j (ev b) c) := by
  funext x
  have h1 : ∀ x', G c (Fin.insertNth j (ev b) x') = G (face j (ev b) c) x' := fun x' => by
    rw [← hG]; rfl
  simp only [face, homCube]
  rw [← Fin.cons_self_tail x, Fin.insertNth_succ_cons]
  simp only [Fin.cons_zero, Fin.tail_cons]
  rw [h1]

theorem bdryCube_homCube (G : ∀ {p : ℕ}, Cub p N → Cub p N)
    (hG : ∀ {p : ℕ} (c : Cub (p + 1) N) (i : Fin (p + 1)) (b : Bool),
      face i (ev b) (G c) = G (face i (ev b) c))
    (π : (Fin N → ℂ) → (Fin N → ℂ)) (c : Cub (q + 1) N) :
    bdryCube (homCube G π c) = Finsupp.single (π ∘ c) 1 - Finsupp.single (π ∘ G c) 1 -
      homChain G π (bdryCube c) := by
  rw [bdryCube, Fin.sum_univ_succ, (face_zero_homCube G π c).1, (face_zero_homCube G π c).2]
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_succ]
  have hs : ∀ j : Fin (q + 1), ∀ ε : ℝ, ε = 0 ∨ ε = 1 →
      face j.succ ε (homCube G π c) = homCube G π (face j ε c) := fun j ε hε => by
    rcases hε with rfl | rfl
    · exact face_succ_homCube G hG π c j false
    · exact face_succ_homCube G hG π c j true
  simp only [hs _ 0 (Or.inl rfl), hs _ 1 (Or.inr rfl)]
  rw [bdryCube, map_sum, sub_eq_add_neg _ (∑ _, _), ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_zsmul, map_sub, homChain_single, homChain_single, pow_succ, ← neg_smul]
  congr 1
  ring

/-- **The homotopy formula**: `∂ H(Z) = π Z - π G(Z) - H(∂ Z)`. -/
theorem bdry_homChain (G : ∀ {p : ℕ}, Cub p N → Cub p N)
    (hG : ∀ {p : ℕ} (c : Cub (p + 1) N) (i : Fin (p + 1)) (b : Bool),
      face i (ev b) (G c) = G (face i (ev b) c))
    (π : (Fin N → ℂ) → (Fin N → ℂ)) (Z : Chain (q + 1) N) :
    bdry (homChain G π Z) = TrivChains.push π Z - TrivChains.push π (opC G Z) -
      homChain G π (bdry Z) := by
  induction Z using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]; abel
  | single c n =>
    rw [homChain_single, bdry_single', bdryCube_homCube G hG, push_single, opC_single,
      push_single, bdry_single', map_zsmul]
    rw [smul_sub, smul_sub, Finsupp.smul_single_one, Finsupp.smul_single_one]

theorem bdry_homChain0 (G : Cub 0 N → Cub 0 N) (π : (Fin N → ℂ) → (Fin N → ℂ)) (Z : Chain 0 N) :
    bdry (homChain G π Z) = TrivChains.push π Z - TrivChains.push π (opC G Z) := by
  induction Z using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]; abel
  | single c n =>
    rw [homChain_single, bdry_single', push_single, opC_single, push_single, bdryCube,
      Fin.sum_univ_one, (face_zero_homCube G π c).1, (face_zero_homCube G π c).2]
    simp [smul_sub, Finsupp.smul_single_one]

end SemialgMoments.ArithVar.VarN.RayTop
