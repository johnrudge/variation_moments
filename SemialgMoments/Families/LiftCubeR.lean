module

public import SemialgMoments.Families.LiftCube
public import SemialgMoments.R.PiecesEt

/-!
# Lemma lift for gate pieces over `ℝ`

The real-parameter version of `LiftCube`: four gates with real coefficients (`R.Rect.Gate`) on
`[0,1]^{q+1}` are the values along a cube of a `CubeDatum` (`GateLiftR.datum`), with
`per σc s = ∫_{[0,1]^{q+1}} b / (s - u)` (`GateLiftR.per_eq`). The equations now have real
coefficients, so the datum is not algebraic; it is used with `k = univ` (complex data).
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Topology Set MvPolynomial
open scoped ContDiff
open OAI.NumberTheory.Transcendence Geo Rect Problem26

namespace SemialgMoments.LiftCube

open SemialgMoments.ArithVar.VarN

/-- The data of a lift of four gates. -/
structure GateLiftR (q : ℕ) (G : Fin 4 → BoxSpace (q + 1) → ℝ) where
  m : ℕ
  p : R.Rect.Eqns (q + 1) m
  reg : ∀ z : Fin (q + 1) ⊕ Fin m → ℂ, (∀ i, aeval z (p i) = 0) → PolyImplicit.jac p z ≠ 0
  w : BoxSpace (q + 1) → BoxSpace m
  smooth : ContDiff ℝ (⊤ : ℕ∞) w
  sol : ∀ x ∈ (tile : Set (BoxSpace (q + 1))), ∀ i, aeval (Sum.elim x (w x)) (p i) = 0
  j : Fin 4 → Fin m
  row : ∀ i, ∀ x ∈ (tile : Set (BoxSpace (q + 1))), w x (j i) = G i x

theorem exists_gateLiftR (q : ℕ) (G : Fin 4 → BoxSpace (q + 1) → ℝ) (hG : ∀ i, R.Rect.Gate (G i)) :
    Nonempty (GateLiftR q G) := by
  obtain ⟨S, hS⟩ := R.PiecesEt.gates_system G hG
  obtain ⟨T, hT, hreg⟩ := R.PiecesEt.regular_system S
  have hr : ∀ i, ∃ j, (fun x => T.y x j) = G i := fun i => hT (hS i)
  choose j hj using hr
  obtain ⟨g, hgy, t, ht, htile, hg, -⟩ :=
    PolyImplicit.exists_extend (K := ℝ) (p := T.p) compact_tile T.cont T.sol
  obtain ⟨L, hL, hsub, hLt⟩ := exists_compact_between compact_tile ht htile
  obtain ⟨χ, hχ, -, hsupp, hone⟩ := exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞))
    isOpen_interior compact_tile.isClosed hsub
  have hcl : closure (interior L) ⊆ t :=
    (closure_minimal interior_subset hL.isClosed).trans hLt
  have hw : ∀ x ∈ (tile : Set (BoxSpace (q + 1))), χ x • g x = T.y x := fun x hx => by
    rw [(hone x).1 hx, one_smul, hgy hx]
  exact ⟨{
    m := T.m
    p := T.p
    reg := hreg
    w := fun x => χ x • g x
    smooth := contDiff_cutoff_smul ht hg hχ hcl hsupp.le
    sol := fun x hx i => by rw [hw x hx]; exact (T.sol x hx).1 i
    j := j
    row := fun i x hx => by rw [hw x hx]; exact congrFun (hj i) x }⟩

namespace GateLiftR

variable {qq : ℕ} {G : Fin 4 → BoxSpace (qq + 1) → ℝ} (L : GateLiftR qq G)

/-- The equations, as complex polynomials in `Fin (qq + 1 + m)`. -/
def eqs (i : Fin L.m) : MvPolynomial (Fin (qq + 1 + L.m)) ℂ :=
  rename finSumFinEquiv (map (algebraMap ℝ ℂ) (L.p i))

/-- The section. -/
def sec (x : Fin (qq + 1) → ℝ) : Fin (qq + 1 + L.m) → ℂ :=
  Fin.append (fun i => (x i : ℂ)) (fun i => (L.w x i : ℂ))

/-- A linear polynomial in two fibre coordinates. -/
def lin (a b : Fin L.m) : MvPolynomial (Fin (qq + 1 + L.m)) ℂ :=
  X (Fin.natAdd (qq + 1) a) + C Complex.I * X (Fin.natAdd (qq + 1) b)

theorem eval_eqs (y : Fin (qq + 1 + L.m) → ℂ) (i : Fin L.m) :
    eval y (L.eqs i) = aeval (y ∘ finSumFinEquiv) (L.p i) := by
  rw [eqs, eval_rename, eval_map, ← aeval_def]

theorem sec_comp (x : Fin (qq + 1) → ℝ) :
    L.sec x ∘ finSumFinEquiv = fun k => algebraMap ℝ ℂ (Sum.elim x (L.w x) k) := by
  funext k
  rcases k with k | k
  · simp [sec]
  · simp [sec]

theorem sec_left (x : Fin (qq + 1) → ℝ) (i : Fin (qq + 1)) :
    L.sec x (Fin.castAdd L.m i) = (x i : ℂ) := by simp [sec]

theorem sec_right (x : Fin (qq + 1) → ℝ) (i : Fin L.m) :
    L.sec x (Fin.natAdd (qq + 1) i) = (L.w x i : ℂ) := by simp [sec]

theorem eval_lin (x : Fin (qq + 1) → ℝ) (a b : Fin L.m) :
    eval (L.sec x) (L.lin a b) = (L.w x a : ℂ) + Complex.I * L.w x b := by
  simp [lin, sec_right]

theorem contDiff_sec : ContDiff ℝ (⊤ : ℕ∞) L.sec := by
  refine contDiff_pi.2 fun i => ?_
  induction i using Fin.addCases with
  | left i =>
    simp only [sec, Fin.append_left]
    exact Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ ℝ i)
  | right i =>
    simp only [sec, Fin.append_right]
    exact Complex.ofRealCLM.contDiff.comp ((contDiff_pi.1 L.smooth) i)

/-- **The cube datum of a gate piece.** -/
def datum : CubeDatum where
  q := qq
  k := L.m
  eqs := L.eqs
  h := 1
  U := L.lin (L.j 0) (L.j 1)
  b := L.lin (L.j 2) (L.j 3)
  etale := fun y hy _ => by
    have hz : ∀ i, aeval (y ∘ finSumFinEquiv) (L.p i) = 0 := fun i => by
      rw [← L.eval_eqs]; exact hy i
    have h := L.reg _ hz
    unfold PolyImplicit.jac at h
    convert h using 2
    ext i k
    simp only [Matrix.of_apply]
    rw [← finSumFinEquiv_apply_right, eqs, pderiv_rename finSumFinEquiv.injective, pderiv_map,
      eval_rename, eval_map, ← aeval_def]
  σ := L.sec
  σ_smooth := L.contDiff_sec
  σ_mem := fun x hx => by
    have hx' : x ∈ (tile : Set (BoxSpace (qq + 1))) := tile_eq ▸ hx
    refine ⟨fun i => ?_, by simp⟩
    rw [L.eval_eqs, L.sec_comp]
    show aeval (algebraMap ℝ ℂ ∘ Sum.elim x (L.w x)) (L.p i) = 0
    rw [MvPolynomial.aeval_algebraMap_apply, L.sol x hx' i, map_zero]
  σ_z := fun x _ i => L.sec_left x i

theorem datum_q : L.datum.q = qq := rfl

theorem det_one (x : Fin (L.datum.q + 1) → ℝ) :
    (Matrix.of fun i k : Fin (L.datum.q + 1) =>
      fderiv ℝ (fun x' => L.datum.z (L.datum.σ x') i) x (Pi.single k 1)).det = 1 := by
  have h : ∀ i : Fin (L.datum.q + 1), (fun x' : Fin (L.datum.q + 1) → ℝ => L.datum.z (L.datum.σ x') i) =
      fun x' => ((x' i : ℝ) : ℂ) := fun i => funext fun x' => L.sec_left x' i
  simp only [h]
  exact det_coord _ x

theorem perDens_eq (s : ℂ) {x : Fin (L.datum.q + 1) → ℝ} (hx : x ∈ cube (L.datum.q + 1)) :
    L.datum.perDens L.datum.σ s x =
      ((G 2 x : ℂ) + Complex.I * G 3 x) / (s - ((G 0 x : ℂ) + Complex.I * G 1 x)) := by
  have hx' : x ∈ (tile : Set (BoxSpace (qq + 1))) := tile_eq ▸ hx
  unfold CubeDatum.perDens
  rw [L.det_one, mul_one]
  have key : ∀ y : Fin (qq + 1) → ℝ, y ∈ (tile : Set (BoxSpace (qq + 1))) →
      eval (L.sec y) (L.lin (L.j 2) (L.j 3)) / (s - eval (L.sec y) (L.lin (L.j 0) (L.j 1))) =
        ((G 2 y : ℂ) + Complex.I * G 3 y) / (s - ((G 0 y : ℂ) + Complex.I * G 1 y)) := by
    intro y hy
    rw [L.eval_lin, L.eval_lin, L.row 0 y hy, L.row 1 y hy, L.row 2 y hy, L.row 3 y hy]
  exact key x hx'

/-- **The period of the gate datum.** -/
theorem per_eq (s : ℂ) :
    L.datum.per L.datum.σc s = ∫ x in cube (qq + 1),
      ((G 2 x : ℂ) + Complex.I * G 3 x) / (s - ((G 0 x : ℂ) + Complex.I * G 1 x)) := by
  rw [CubeDatum.per, CubeDatum.σc, Finsupp.sum_single_index (by simp)]
  simp only [Int.cast_one, one_mul]
  exact setIntegral_congr_fun measurableSet_Icc fun x hx => L.perDens_eq s hx

end GateLiftR

end SemialgMoments.LiftCube
