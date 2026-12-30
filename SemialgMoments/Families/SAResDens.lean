module

public import SemialgMoments.Families.ResDens
public import SemialgMoments.New.PolytopeGreen

/-!
# The residue density of a semialgebraic map is semialgebraic over `∅`

Milestone 5 towards `RayFibHyp`.

* `sa_partialC`: partial derivatives of a complex-valued semialgebraic function over `k`;
* `sa_det`: determinants of semialgebraic matrices;
* `qbar_pderiv`, `sa_evalQ`: polynomials with algebraic coefficients;
* `sa_grad`: the étale gradient `∇_z U` is semialgebraic over `∅`;
* **`sa_resDens`**: `φ` semialgebraic over `∅` ⟹ `resDens 𝔇 φ` semialgebraic over `∅`.
-/

@[expose] public section
noncomputable section

open Set Matrix

namespace SemialgMoments.ArithVar.VarN

open OAI.NumberTheory.Transcendence.Geo OAI.NumberTheory.Transcendence.Geo.SA
open SemialgMoments.Families.OMin CubeDatum LerayCalc ExplLift ComplexConjugate
open OAI.NumberTheory.Transcendence Problem26

section general

variable {k : Set ℝ} {q : ℕ}

theorem differentiableAt_iff_re_im {f : (Fin q → ℝ) → ℂ} {x : Fin q → ℝ} :
    DifferentiableAt ℝ f x ↔
      DifferentiableAt ℝ (fun x => (f x).re) x ∧ DifferentiableAt ℝ (fun x => (f x).im) x := by
  refine ⟨fun h => ⟨(Complex.reCLM.differentiableAt.comp x h),
    (Complex.imCLM.differentiableAt.comp x h)⟩, fun ⟨h1, h2⟩ => ?_⟩
  have e : f = fun x => ((f x).re : ℂ) + ((f x).im : ℂ) * Complex.I := by
    funext x; exact (Complex.re_add_im _).symm
  rw [e]
  exact (Complex.ofRealCLM.differentiableAt.comp x h1).add
    ((Complex.ofRealCLM.differentiableAt.comp x h2).mul_const _)

open Classical in
theorem fderiv_eq_re_im {f : (Fin q → ℝ) → ℂ} (x v : Fin q → ℝ) :
    fderiv ℝ f x v = if DifferentiableAt ℝ (fun x => (f x).re) x ∧
        DifferentiableAt ℝ (fun x => (f x).im) x then
      ((fderiv ℝ (fun x => (f x).re) x v : ℝ) : ℂ) +
        ((fderiv ℝ (fun x => (f x).im) x v : ℝ) : ℂ) * Complex.I else 0 := by
  split_ifs with h
  · have hd := differentiableAt_iff_re_im.2 h
    have h1 : fderiv ℝ (fun x => (f x).re) x v = (fderiv ℝ f x v).re := by
      have := (Complex.reCLM.hasFDerivAt.comp x hd.hasFDerivAt).fderiv
      rw [show (fun x => (f x).re) = Complex.reCLM ∘ f from rfl, this]; rfl
    have h2 : fderiv ℝ (fun x => (f x).im) x v = (fderiv ℝ f x v).im := by
      have := (Complex.imCLM.hasFDerivAt.comp x hd.hasFDerivAt).fderiv
      rw [show (fun x => (f x).im) = Complex.imCLM ∘ f from rfl, this]; rfl
    rw [h1, h2, Complex.re_add_im]
  · rw [fderiv_zero_of_not_differentiableAt (mt differentiableAt_iff_re_im.1 h)]; rfl

/-- Partial derivatives of a complex-valued semialgebraic function. -/
theorem sa_partialC {f : (Fin q → ℝ) → ℂ} (hf : SA k f) (j : Fin q) :
    SA k fun x => fderiv ℝ f x (Pi.single j 1) := by
  have g1 : SA k fun x => (f x).re := by sadef
  have g2 : SA k fun x => (f x).im := by sadef
  have d1 := sa_diffAt_k g1
  have d2 := sa_diffAt_k g2
  have p1 := sa_partial_k g1 j
  have p2 := sa_partial_k g2 j
  have e := funext fun x => fderiv_eq_re_im (f := f) x (Pi.single j 1)
  rw [e]; sadef

/-- Determinants of semialgebraic matrices. -/
theorem sa_det {X : Type*} [SACoord X] {n : ℕ} {M : X → Matrix (Fin n) (Fin n) ℂ}
    (h : ∀ i j, SA k fun x => M x i j) : SA k fun x => (M x).det := by
  simp only [Matrix.det_apply']
  refine SA.sum fun σ _ => ?_
  have hc : SA k fun _ : X => ((Equiv.Perm.sign σ : ℤ) : ℂ) := by sadef
  have hp : SA k fun x => ∏ i, M x (σ i) i := SA.prod fun i _ => h (σ i) i
  sadef

theorem sa_adjugate {X : Type*} [SACoord X] {n : ℕ} {M : X → Matrix (Fin n) (Fin n) ℂ}
    (h : ∀ i j, SA k fun x => M x i j) (i j : Fin n) : SA k fun x => (M x).adjugate i j := by
  simp only [Matrix.adjugate_apply]
  refine sa_det fun a b => ?_
  simp only [updateRow_apply, Pi.single_apply]
  have := h a b
  sadef

end general

theorem qbar_pderiv {n : ℕ} {P : MvPolynomial (Fin n) ℂ} (hP : ∀ d, P.coeff d ∈ KZ.Qbar)
    (l : Fin n) : ∀ d, (MvPolynomial.pderiv l P).coeff d ∈ KZ.Qbar := by
  obtain ⟨Q, rfl⟩ := (SemialgMoments.Polytope.qbarCoeffs_iff_mem_range (P := P)).1 hP
  intro d
  rw [MvPolynomial.pderiv_map]
  exact (SemialgMoments.Polytope.qbarCoeffs_iff_mem_range).2 ⟨_, rfl⟩ d

theorem sa_evalQ {X : Type*} [SACoord X] {n : ℕ} {P : MvPolynomial (Fin n) ℂ}
    (hP : ∀ d, P.coeff d ∈ KZ.Qbar) {f : X → Fin n → ℂ} (hf : SA ∅ f) :
    SA ∅ fun x => MvPolynomial.eval (f x) P :=
  SA.mv_eval P hf fun d => sa_qbar (hP d)

/-- A complex polynomial is semialgebraic over `ℝ` (all real parameters allowed). -/
theorem sa_evalU {X : Type*} [SACoord X] {n : ℕ} (P : MvPolynomial (Fin n) ℂ)
    {f : X → Fin n → ℂ} (hf : SA Set.univ f) : SA Set.univ fun x => MvPolynomial.eval (f x) P :=
  SA.mv_eval P hf fun _ => SA.complex_iff.2 ⟨SA.of_mem (mem_univ _), SA.of_mem (mem_univ _)⟩

/-! ## Coefficients which are constants over a set of parameters -/

/-- The complex numbers which are semialgebraic constants over `k`. -/
def constSub (k : Set ℝ) : Subring ℂ where
  carrier := {z | SA.Const k z}
  zero_mem' := by show SA k fun _ : Unit => (0 : ℂ); sadef
  one_mem' := by show SA k fun _ : Unit => (1 : ℂ); sadef
  add_mem' := fun {a b} (ha : SA k fun _ : Unit => a) (hb : SA k fun _ : Unit => b) => by
    show SA k fun _ : Unit => a + b; exact ha.add hb
  mul_mem' := fun {a b} (ha : SA k fun _ : Unit => a) (hb : SA k fun _ : Unit => b) => by
    show SA k fun _ : Unit => a * b; exact ha.mul hb
  neg_mem' := fun {a} (ha : SA k fun _ : Unit => a) => by
    show SA k fun _ : Unit => -a; exact ha.neg

theorem const_pderiv {k : Set ℝ} {n : ℕ} {P : MvPolynomial (Fin n) ℂ}
    (hP : ∀ d, SA.Const k (P.coeff d)) (l : Fin n) :
    ∀ d, SA.Const k ((MvPolynomial.pderiv l P).coeff d) := by
  have h1 : P ∈ (MvPolynomial.map (constSub k).subtype :
      MvPolynomial (Fin n) (constSub k) →+* MvPolynomial (Fin n) ℂ).range := by
    refine RingHom.mem_range.2 (MvPolynomial.mem_range_map_iff_coeffs_subset.2 ?_)
    intro c hc
    obtain ⟨u, -, rfl⟩ := MvPolynomial.mem_coeffs_iff.1 hc
    exact ⟨⟨_, hP u⟩, rfl⟩
  obtain ⟨Q, rfl⟩ := h1
  intro d
  show _ ∈ constSub k
  have hsub := MvPolynomial.mem_range_map_iff_coeffs_subset.1
    (show MvPolynomial.pderiv l (MvPolynomial.map (constSub k).subtype Q) ∈
      Set.range (MvPolynomial.map (constSub k).subtype) from
      ⟨MvPolynomial.pderiv l Q, MvPolynomial.pderiv_map.symm⟩)
  by_cases h0 : MvPolynomial.coeff d
      (MvPolynomial.pderiv l (MvPolynomial.map (constSub k).subtype Q)) = 0
  · convert zero_mem (constSub k) using 1
  · obtain ⟨c, hc⟩ := hsub (MvPolynomial.mem_coeffs_iff.2 ⟨d, MvPolynomial.mem_support_iff.2 h0, rfl⟩)
    convert c.2 using 1
    exact hc.symm

theorem const_of_qbar {z : ℂ} (hz : z ∈ KZ.Qbar) : SA.Const ∅ z := sa_qbar hz

theorem const_univ (z : ℂ) : SA.Const Set.univ z :=
  SA.complex_iff.2 ⟨SA.of_mem (mem_univ _), SA.of_mem (mem_univ _)⟩

/-- The polynomials of a cube datum have coefficients which are constants over `k`. A class, so
that every statement over `k` about `𝔇` carries it automatically; it holds for `k = univ` for
every datum (`CubeDatum.coeffK_univ`), and for `k = ∅` for algebraic data (`CubeDatum.Alg.coeffK`). -/
class CubeDatum.CoeffK (k : Set ℝ) (𝔇 : CubeDatum) : Prop where
  eqs : ∀ i d, SA.Const k ((𝔇.eqs i).coeff d)
  h : ∀ d, SA.Const k (𝔇.h.coeff d)
  U : ∀ d, SA.Const k (𝔇.U.coeff d)
  b : ∀ d, SA.Const k (𝔇.b.coeff d)

theorem CubeDatum.Alg.coeffK {𝔇 : CubeDatum} (h : 𝔇.Alg) : 𝔇.CoeffK ∅ :=
  ⟨fun i d => const_of_qbar (h.qbar_eqs i d), fun d => const_of_qbar (h.qbar_h d),
    fun d => const_of_qbar (h.qbar_U d), fun d => const_of_qbar (h.qbar_b d)⟩

instance CubeDatum.coeffK_univ (𝔇 : CubeDatum) : 𝔇.CoeffK Set.univ :=
  ⟨fun _ _ => const_univ _, fun _ => const_univ _, fun _ => const_univ _, fun _ => const_univ _⟩

theorem sa_evalK {X : Type*} [SACoord X] {k : Set ℝ} {n : ℕ} {P : MvPolynomial (Fin n) ℂ}
    (hP : ∀ d, SA.Const k (P.coeff d)) {f : X → Fin n → ℂ} (hf : SA k f) :
    SA k fun x => MvPolynomial.eval (f x) P :=
  SA.mv_eval P hf hP

section coeffK

variable {X : Type*} [SACoord X] {k : Set ℝ} (𝔇 : CubeDatum) [𝔇.CoeffK k]

theorem CubeDatum.sa_U {f : X → Fin 𝔇.N → ℂ} (hf : SA k f) :
    SA k fun x => MvPolynomial.eval (f x) 𝔇.U := sa_evalK CubeDatum.CoeffK.U hf

theorem CubeDatum.sa_h {f : X → Fin 𝔇.N → ℂ} (hf : SA k f) :
    SA k fun x => MvPolynomial.eval (f x) 𝔇.h := sa_evalK CubeDatum.CoeffK.h hf

theorem CubeDatum.sa_b {f : X → Fin 𝔇.N → ℂ} (hf : SA k f) :
    SA k fun x => MvPolynomial.eval (f x) 𝔇.b := sa_evalK CubeDatum.CoeffK.b hf

theorem CubeDatum.sa_eqs (i : Fin 𝔇.k) {f : X → Fin 𝔇.N → ℂ} (hf : SA k f) :
    SA k fun x => MvPolynomial.eval (f x) (𝔇.eqs i) := sa_evalK (CubeDatum.CoeffK.eqs i) hf

end coeffK

variable (𝔇 : CubeDatum)
variable {kp : Set ℝ} [hk : 𝔇.CoeffK kp]

theorem sa_A (i j : Fin 𝔇.k) :
    SA kp fun y : Fin 𝔇.N → ℂ => ((JwP 𝔇).map (MvPolynomial.eval y)) i j :=
  sa_evalK (const_pderiv (hk.eqs i) _) SA.self

theorem sa_dJ : SA kp fun y => dJ 𝔇 y := by
  rw [show (fun y => dJ 𝔇 y) = fun y => ((JwP 𝔇).map (MvPolynomial.eval y)).det from
    funext (dJ_eq 𝔇)]
  exact sa_det (sa_A 𝔇)

theorem eval_QP (y : Fin 𝔇.N → ℂ) (j : Fin 𝔇.k) (m : Fin (𝔇.q + 1)) :
    MvPolynomial.eval y (QP 𝔇 j m) = ∑ l, ((JwP 𝔇).map (MvPolynomial.eval y)).adjugate j l *
      MvPolynomial.eval y (MvPolynomial.pderiv (zi 𝔇 m) (𝔇.eqs l)) := by
  have hadj : ((JwP 𝔇).map (MvPolynomial.eval y)).adjugate =
      ((JwP 𝔇).adjugate).map (MvPolynomial.eval y) := (RingHom.map_adjugate _ _).symm
  rw [hadj]
  simp [QP, Matrix.mul_apply, JzP]

theorem sa_Mz (j : Fin 𝔇.k) (m : Fin (𝔇.q + 1)) : SA kp fun y => Mz 𝔇 y j m := by
  have h1 := sa_dJ 𝔇 (kp := kp)
  have h2 : ∀ l, SA kp fun y : Fin 𝔇.N → ℂ =>
      ((JwP 𝔇).map (MvPolynomial.eval y)).adjugate j l := fun l => sa_adjugate (sa_A 𝔇) j l
  have h3 : ∀ l, SA kp fun y : Fin 𝔇.N → ℂ =>
      MvPolynomial.eval y (MvPolynomial.pderiv (zi 𝔇 m) (𝔇.eqs l)) := fun l =>
    sa_evalK (const_pderiv (hk.eqs l) _) SA.self
  simp only [Mz, Matrix.of_apply, eval_QP]
  exact SA.mul (SA.inv h1) (SA.sum fun l _ => SA.mul (h2 l) (h3 l))

theorem sa_grad (m : Fin (𝔇.q + 1)) : SA kp fun y => grad 𝔇 y m := by
  have h1 : SA kp fun y : Fin 𝔇.N → ℂ => MvPolynomial.eval y (MvPolynomial.pderiv (zi 𝔇 m) 𝔇.U) :=
    sa_evalK (const_pderiv hk.U _) SA.self
  have h2 : ∀ j, SA kp fun y : Fin 𝔇.N → ℂ =>
      MvPolynomial.eval y (MvPolynomial.pderiv (wi 𝔇 j) 𝔇.U) := fun j =>
    sa_evalK (const_pderiv hk.U _) SA.self
  have h3 := sa_Mz 𝔇 (kp := kp)
  unfold grad
  exact SA.sub h1 (SA.sum fun j _ => SA.mul (h2 j) (h3 j m))

omit 𝔇 hk in
theorem sa_vres_aux {X : Type*} [SACoord X] {n : ℕ} {g : X → Fin n → ℂ}
    (hg : ∀ m, SA kp fun y => g y m) (m : Fin n) :
    SA kp fun y => conj (g y m) / (((∑ m, ((g y m).re ^ 2 + (g y m).im ^ 2) : ℝ)) : ℂ) := by
  sadef

theorem sa_vres (m : Fin (𝔇.q + 1)) : SA kp fun y => vres 𝔇 y m := by
  have e : ∀ y, gradSq 𝔇 y = ∑ m, ((grad 𝔇 y m).re ^ 2 + (grad 𝔇 y m).im ^ 2) := fun y =>
    Finset.sum_congr rfl fun m _ => by rw [← Complex.normSq_add_mul_I, Complex.normSq_eq_norm_sq,
      Complex.re_add_im]
  simp only [vres, e]
  exact sa_vres_aux (sa_grad 𝔇 (kp := kp)) m

/-- **The residue density of a semialgebraic map is semialgebraic over `k`.** -/
theorem sa_resDens {φ : Cub 𝔇.q 𝔇.N} (hφ : SA kp φ) : SA kp (resDens 𝔇 φ) := by
  have hb : SA kp fun x => MvPolynomial.eval (φ x) 𝔇.b := sa_evalK hk.b hφ
  unfold resDens
  refine SA.mul hb (sa_det fun i c => ?_)
  refine Fin.cases ?_ (fun j => ?_) c
  · simp only [Matrix.of_apply, Fin.cases_zero]
    exact (sa_vres 𝔇 i).comp hφ
  · simp only [Matrix.of_apply, Fin.cases_succ]
    exact sa_partialC (by unfold CubeDatum.z; sadef) j


/-! ## Families: joint semialgebraicity in the parameter -/

section fam

omit 𝔇 hk

variable {k : Set ℝ} {q : ℕ} {P : Type*} [SACoord P]

/-- **Derivatives in families.** -/
theorem sa_fderiv_fam' {F : P → (Fin q → ℝ) → ℝ}
    (hF : SA k fun z : P × (Fin q → ℝ) => F z.1 z.2) :
    SA k fun t : (P × (Fin q → ℝ)) × (Fin q → ℝ) => fderiv ℝ (F t.1.1) t.1.2 t.2 := by
  set G : P × (Fin q → ℝ) → ℝ := fun z => F z.1 z.2 with hG
  have hD : SA k fun (zl : (P × (Fin q → ℝ)) × (Fin q → ℝ)) => ∀ ε : ℝ, ε > 0 → ∃ δ : ℝ, δ > 0 ∧
      ∀ w : Fin q → ℝ, ∀ c : ℝ, 0 ≤ c → c < δ → (∀ i, |w i| ≤ c) →
        |G (zl.1.1, zl.1.2 + w) - G zl.1 - ∑ i, zl.2 i * w i| ≤ ε * c := by
    sadef
  have hD' : SA k fun (zl : (P × (Fin q → ℝ)) × (Fin q → ℝ)) => DForm (F zl.1.1) zl.1.2 zl.2 := hD
  refine SA.of_iff (fun t y => (∃ l : Fin q → ℝ, DForm (F t.1.1) t.1.2 l ∧ y = ∑ i, l i * t.2 i) ∨
      ((¬ ∃ l : Fin q → ℝ, DForm (F t.1.1) t.1.2 l) ∧ y = 0)) (by sadef) fun t y => ?_
  constructor
  · rintro rfl
    by_cases h : ∃ l, DForm (F t.1.1) t.1.2 l
    · obtain ⟨l, hl⟩ := h
      exact Or.inl ⟨l, hl, fderiv_apply_eq_of_DForm hl t.2⟩
    · refine Or.inr ⟨h, ?_⟩
      rw [fderiv_zero_of_not_differentiableAt (fun hd => h ((diffAt_iff _ _).1 hd))]; rfl
  · rintro (⟨l, hl, rfl⟩ | ⟨h, rfl⟩)
    · exact fderiv_apply_eq_of_DForm hl t.2
    · rw [fderiv_zero_of_not_differentiableAt (fun hd => h ((diffAt_iff _ _).1 hd))]; rfl

theorem sa_fderiv_fam {F : P → (Fin q → ℝ) → ℝ} (hF : SA k fun z : P × (Fin q → ℝ) => F z.1 z.2)
    (v : Fin q → ℝ) (hv : SA k fun _ : P × (Fin q → ℝ) => v) :
    SA k fun z : P × (Fin q → ℝ) => fderiv ℝ (F z.1) z.2 v :=
  (sa_fderiv_fam' hF).comp (SA.prod_mk SA.self hv)

theorem sa_diffAt_fam {F : P → (Fin q → ℝ) → ℝ} (hF : SA k fun z : P × (Fin q → ℝ) => F z.1 z.2) :
    SA k fun z : P × (Fin q → ℝ) => DifferentiableAt ℝ (F z.1) z.2 := by
  set G : P × (Fin q → ℝ) → ℝ := fun z => F z.1 z.2 with hG
  have hD : SA k fun z : P × (Fin q → ℝ) => ∃ l : Fin q → ℝ, ∀ ε : ℝ, ε > 0 → ∃ δ : ℝ, δ > 0 ∧
      ∀ w : Fin q → ℝ, ∀ c : ℝ, 0 ≤ c → c < δ → (∀ i, |w i| ≤ c) →
        |G (z.1, z.2 + w) - G z - ∑ i, l i * w i| ≤ ε * c := by sadef
  exact SA.congr' hD fun z => (diffAt_iff (F z.1) z.2).symm

theorem sa_single {X : Type*} [SACoord X] (j : Fin q) :
    SA k fun _ : X => (Pi.single j 1 : Fin q → ℝ) := by
  have : (fun _ : X => (Pi.single j 1 : Fin q → ℝ)) = fun _ => fun i => if i = j then 1 else 0 := by
    funext _ i; simp [Pi.single_apply]
  rw [this]; sadef

open Classical in
/-- **Complex partial derivatives in families.** -/
theorem sa_partialC_fam {F : P → (Fin q → ℝ) → ℂ}
    (hF : SA k fun z : P × (Fin q → ℝ) => F z.1 z.2) (j : Fin q) :
    SA k fun z : P × (Fin q → ℝ) => fderiv ℝ (F z.1) z.2 (Pi.single j 1) := by
  have g1 : SA k fun z : P × (Fin q → ℝ) => (fun a x => (F a x).re) z.1 z.2 := by
    show SA k fun z : P × (Fin q → ℝ) => (F z.1 z.2).re; sadef
  have g2 : SA k fun z : P × (Fin q → ℝ) => (fun a x => (F a x).im) z.1 z.2 := by
    show SA k fun z : P × (Fin q → ℝ) => (F z.1 z.2).im; sadef
  have d1 := sa_diffAt_fam (F := fun a x => (F a x).re) g1
  have d2 := sa_diffAt_fam (F := fun a x => (F a x).im) g2
  have p1 := sa_fderiv_fam (F := fun a x => (F a x).re) g1 _ (sa_single j)
  have p2 := sa_fderiv_fam (F := fun a x => (F a x).im) g2 _ (sa_single j)
  have e := funext fun z : P × (Fin q → ℝ) => fderiv_eq_re_im (f := F z.1) z.2 (Pi.single j 1)
  rw [e]
  sadef

end fam

/-- **The residue density in families.** For `Φ : P → Cub q N` jointly semialgebraic over `k`,
`(a, x) ↦ resDens 𝔇 (Φ a) x` is semialgebraic over `k`. -/
theorem sa_resDens_fam {P : Type*} [SACoord P] {Φ : P → Cub 𝔇.q 𝔇.N}
    (hΦ : SA kp fun z : P × (Fin 𝔇.q → ℝ) => Φ z.1 z.2) :
    SA kp fun z : P × (Fin 𝔇.q → ℝ) => resDens 𝔇 (Φ z.1) z.2 := by
  have hb : SA kp fun z : P × (Fin 𝔇.q → ℝ) => MvPolynomial.eval (Φ z.1 z.2) 𝔇.b :=
    sa_evalK hk.b hΦ
  unfold resDens
  refine SA.mul hb (sa_det fun i c => ?_)
  refine Fin.cases ?_ (fun j => ?_) c
  · simp only [Matrix.of_apply, Fin.cases_zero]
    exact (sa_vres 𝔇 i).comp hΦ
  · simp only [Matrix.of_apply, Fin.cases_succ]
    refine sa_partialC_fam (F := fun a x => 𝔇.z (Φ a x) i) ?_ j
    show SA kp fun z : P × (Fin 𝔇.q → ℝ) => Φ z.1 z.2 (Fin.castAdd 𝔇.k i)
    sadef

end SemialgMoments.ArithVar.VarN
