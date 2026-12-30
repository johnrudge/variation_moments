module

public import SemialgMoments.Families.LiftGate

/-!
# Lemma lift for gate pieces

Four OAI gates `G₀, G₁, G₂, G₃` on `[0,1]^{q+1}` (so `u = G₀ + i G₁`, `b = G₂ + i G₃`) are the
values along a cube of a `CubeDatum`: `GateLift.datum`, with
`per σc s = ∫_{[0,1]^{q+1}} b / (s - u)` (`GateLift.per_eq`).

The variety is the zero set of a square `ℚ`-system whose complex zeros are all regular
(`PiecesEt.regular_system`), so the étale condition holds with `h = 1`. The section is the
analytic extension of the gate values (`PolyImplicit.exists_extend`), cut off smoothly outside a
neighbourhood of the cube. This replaces the normalisation argument of the paper (Lemma lift).
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Topology Set MvPolynomial
open scoped ContDiff
open OAI.NumberTheory.Transcendence Geo Rect Problem26

namespace SemialgMoments.LiftCube

open SemialgMoments.ArithVar.VarN

variable {n : ℕ}

theorem tile_eq : (tile : Set (BoxSpace n)) = Icc 0 1 := Set.pi_univ_Icc _ _

/-- A smooth cut-off of a function smooth on an open set. -/
theorem contDiff_cutoff_smul {m : ℕ} {g : BoxSpace n → BoxSpace m} {t : Set (BoxSpace n)}
    (ht : IsOpen t) (hg : ContDiffOn ℝ ω g t) {χ : BoxSpace n → ℝ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    {s : Set (BoxSpace n)} (hs : closure s ⊆ t) (hsupp : Function.support χ ⊆ s) :
    ContDiff ℝ (⊤ : ℕ∞) fun x => χ x • g x := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ t
  · exact hχ.contDiffAt.smul ((hg.contDiffAt (ht.mem_nhds hx)).of_le le_top)
  · have hx' : x ∉ closure s := fun h => hx (hs h)
    have : ∀ᶠ y in 𝓝 x, χ y • g y = 0 := by
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hx'] with y hy
      have : χ y = 0 := by
        by_contra h; exact hy (subset_closure (hsupp h))
      simp [this]
    exact contDiffAt_const.congr_of_eventuallyEq this

/-- The data of a lift of four gates. -/
structure GateLift (q : ℕ) (G : Fin 4 → BoxSpace (q + 1) → ℝ) where
  m : ℕ
  p : Eqns (q + 1) m
  reg : ∀ z : Fin (q + 1) ⊕ Fin m → ℂ, (∀ i, aeval z (p i) = 0) → PolyImplicit.jac p z ≠ 0
  w : BoxSpace (q + 1) → BoxSpace m
  smooth : ContDiff ℝ (⊤ : ℕ∞) w
  sol : ∀ x ∈ (tile : Set (BoxSpace (q + 1))), ∀ i, aeval (Sum.elim x (w x)) (p i) = 0
  j : Fin 4 → Fin m
  row : ∀ i, ∀ x ∈ (tile : Set (BoxSpace (q + 1))), w x (j i) = G i x

theorem exists_gateLift (q : ℕ) (G : Fin 4 → BoxSpace (q + 1) → ℝ) (hG : ∀ i, Gate (G i)) :
    Nonempty (GateLift q G) := by
  obtain ⟨S, hS⟩ := PiecesEt.gates_system G hG
  obtain ⟨T, hT, hreg⟩ := PiecesEt.regular_system S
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

theorem qbar_rename_map {k : ℕ} {ι : Type} {f : ι → Fin k} (hf : Function.Injective f)
    (P : MvPolynomial ι ℚ) (d : Fin k →₀ ℕ) :
    (rename f (map (algebraMap ℚ ℂ) P)).coeff d ∈ KZ.Qbar := by
  classical
  by_cases h : (rename f (map (algebraMap ℚ ℂ) P)).coeff d = 0
  · rw [h]; exact zero_mem _
  obtain ⟨u, rfl, -⟩ := coeff_rename_ne_zero _ _ _ h
  simp only [MvPolynomial.coeff_rename_mapDomain f hf, MvPolynomial.coeff_map]
  exact IntermediateField.algebraMap_mem _ _

theorem qbar_X {k : ℕ} (i : Fin k) (d : Fin k →₀ ℕ) :
    (X i : MvPolynomial (Fin k) ℂ).coeff d ∈ KZ.Qbar := by
  classical
  by_cases h : Finsupp.single i 1 = d
  · simp [MvPolynomial.coeff_X, h]
  · simp [MvPolynomial.coeff_X, h]

theorem qbar_one {k : ℕ} (d : Fin k →₀ ℕ) : (1 : MvPolynomial (Fin k) ℂ).coeff d ∈ KZ.Qbar := by
  classical
  by_cases h : d = 0
  · subst h; simp
  · simp [MvPolynomial.coeff_one, Ne.symm h]

theorem qbar_lin {k : ℕ} (a b : Fin k) (d : Fin k →₀ ℕ) :
    (X a + C Complex.I * X b : MvPolynomial (Fin k) ℂ).coeff d ∈ KZ.Qbar := by
  have hI : Complex.I ∈ KZ.Qbar := mem_algebraicClosure_iff.mpr
    (.of_pow (n := 2) (by decide) (by rw [Complex.I_sq]; exact isAlgebraic_one.neg))
  simp only [MvPolynomial.coeff_add, MvPolynomial.coeff_C_mul]
  exact add_mem (qbar_X a d) (mul_mem hI (qbar_X b d))

theorem det_coord (n : ℕ) (x : Fin n → ℝ) :
    (Matrix.of fun i k : Fin n =>
      fderiv ℝ (fun x' : Fin n → ℝ => ((x' i : ℝ) : ℂ)) x (Pi.single k 1)).det = 1 := by
  have hM : (Matrix.of fun i k : Fin n =>
      fderiv ℝ (fun x' : Fin n → ℝ => ((x' i : ℝ) : ℂ)) x (Pi.single k 1)) = 1 := by
    ext i k
    have hf : (fun x' : Fin n → ℝ => ((x' i : ℝ) : ℂ)) =
        Complex.ofRealCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i) := by
      funext x'; rfl
    rw [Matrix.of_apply, hf, ContinuousLinearMap.fderiv]
    simp only [Pi.single_apply, Matrix.one_apply, eq_comm, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, Complex.ofRealCLM_apply]
    split_ifs <;> simp
  rw [hM, Matrix.det_one]

namespace GateLift

variable {qq : ℕ} {G : Fin 4 → BoxSpace (qq + 1) → ℝ} (L : GateLift qq G)

/-- The equations, as complex polynomials in `Fin (qq + 1 + m)`. -/
def eqs (i : Fin L.m) : MvPolynomial (Fin (qq + 1 + L.m)) ℂ :=
  rename finSumFinEquiv (map (algebraMap ℚ ℂ) (L.p i))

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

theorem datum_alg : CubeDatum.Alg (datum L) where
  qbar_eqs := fun i d => qbar_rename_map finSumFinEquiv.injective _ d
  qbar_h := qbar_one
  qbar_U := qbar_lin _ _
  qbar_b := qbar_lin _ _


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

end GateLift

end SemialgMoments.LiftCube
