module

public import SemialgMoments.New.ArithVarNLineLocSys
public import SemialgMoments.New.ArithVarNLineLeray
public import SemialgMoments.New.ArithVarNLerayTube

/-!
# Explicit chains in `ℂ ∖ {s'}`: every `1`-cycle is a multiple of a circle up to boundaries

For the line datum (`Y = ℂ`, `D = {0, 1}`) this file proves the chain-level statement behind
`TubeHyp lineDatum`: if `Z` is a `1`-chain of smooth cubes whose restrictions to `[0,1]` avoid
`s'`, and `∂Z = 0`, then for every `ε > 0`
`Z = n • [θ ↦ s' + ε e^{2πiθ}] + ∂e' + d'`
with `e'` a `2`-chain avoiding `s'` on `[0,1]²` and `d'` a chain in `D` (`decomp`).

All `2`-cubes are explicit.  Write `Ex w = s' + ε e^w` ("log coordinates"); `Ex` never takes the
value `s'`, so `Ex ∘ h` is admissible for every smooth `h : ℝ² → ℂ`.
* reparametrisation: `γ ≃ γ ∘ ρ`, `ρ t = (1 - cos πt)/2` (now `γ ∘ ρ` avoids `s'` on all of `ℝ`);
* global smooth logarithmic lift `L` of `γ ∘ ρ` (`exists_lift`);
* cone in log coordinates `(u, t) ↦ Ex (u L(t))`;
* change of branch `S (a + 2πiw) ≃ S a + C_w` (cone + parallelogram), and `C_w ≃ w • C_1`
  (induction on `w`).
Degenerate (constant) cubes are not boundaries in unnormalised cubical chains (the sum of the
coefficients is a cycle invariant killing boundaries); they are absorbed by a constant cube at a
point of `D = {0, 1}` different from `s'`.  The endpoint terms cancel because `∂Z = 0`
(`chiE_eq_zero`).
-/

@[expose] public section
noncomputable section

open Filter Topology Metric Set MeasureTheory

namespace SemialgMoments.ArithVar.VarN

namespace LineTube

open CubeDatum LineLS

/-! ## Paths and squares -/

/-- The `1`-chain of a path. -/
def pc (f : ℝ → ℂ) : Chain 1 1 := Finsupp.single (cubOf f) 1

/-- The `2`-cube of a map of two real variables. -/
def sq (h : ℝ → ℝ → ℂ) : Cub 2 1 := fun x _ => h (x 0) (x 1)

theorem bdry_sq (h : ℝ → ℝ → ℂ) : bdry (Finsupp.single (sq h) (1 : ℤ)) =
    pc (h 0) - pc (h 1) - pc (fun u => h u 0) + pc (fun u => h u 1) := by
  rw [LineLS.bdry_single, one_smul, bdryCube_two]
  abel

theorem cubOf_gam (c : Cub 1 1) : cubOf (gam c) = c := by
  funext x i
  have hi : i = 0 := Fin.fin_one_eq_zero i
  subst hi
  have hx : (fun _ : Fin 1 => x 0) = x := by
    funext j; rw [Fin.fin_one_eq_zero j]
  simp only [cubOf, gam, hx]

theorem sq_contDiff {h : ℝ → ℝ → ℂ} (hh : ContDiff ℝ (⊤ : ℕ∞) fun p : ℝ × ℝ => h p.1 p.2) :
    ContDiff ℝ (⊤ : ℕ∞) (sq h) :=
  contDiff_pi.2 fun _ =>
    hh.comp ((contDiff_apply ℝ ℝ (0 : Fin 2)).prodMk (contDiff_apply ℝ ℝ (1 : Fin 2)))

/-- Points other than `s'`. -/
def AvS (s' : ℂ) : Set (Fin 1 → ℂ) := {y | y 0 ≠ s'}

theorem suppIn_sq {s' : ℂ} {h : ℝ → ℝ → ℂ}
    (hh : ContDiff ℝ (⊤ : ℕ∞) fun p : ℝ × ℝ => h p.1 p.2)
    (hav : ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1, h u v ≠ s') (n : ℤ) :
    SuppIn (Finsupp.single (sq h) n) (AvS s') :=
  suppIn_single n (sq_contDiff hh) fun _ hx => hav _ ⟨hx.1 0, hx.2 0⟩ _ ⟨hx.1 1, hx.2 1⟩

/-! ## Log coordinates -/

variable (s' : ℂ) (ε : ℝ)

/-- Log coordinates around `s'`: `Ex w = s' + ε e^w`. -/
def Ex (w : ℂ) : ℂ := s' + (ε : ℂ) * Complex.exp w

/-- A logarithm: `Ex (lam p) = p` for `p ≠ s'`. -/
def lam (p : ℂ) : ℂ := Complex.log ((p - s') / ε)

variable {s' ε}

theorem Ex_ne (hε : ε ≠ 0) (w : ℂ) : Ex s' ε w ≠ s' := by
  intro h
  unfold Ex at h
  have h0 : (ε : ℂ) * Complex.exp w = 0 := by linear_combination h
  rcases mul_eq_zero.1 h0 with h1 | h1
  · exact hε (by exact_mod_cast h1)
  · exact Complex.exp_ne_zero w h1

theorem Ex_add_int (w : ℂ) (m : ℤ) :
    Ex s' ε (w + m * (2 * Real.pi * Complex.I)) = Ex s' ε w := by
  simp only [Ex, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

theorem Ex_lam (hε : ε ≠ 0) {p : ℂ} (hp : p ≠ s') : Ex s' ε (lam s' ε p) = p := by
  have hε' : (ε : ℂ) ≠ 0 := by exact_mod_cast hε
  unfold Ex lam
  rw [Complex.exp_log (div_ne_zero (sub_ne_zero.2 hp) hε')]
  field_simp
  ring

theorem contDiff_Ex : ContDiff ℝ (⊤ : ℕ∞) (Ex s' ε) :=
  contDiff_const.add (contDiff_const.mul (Complex.contDiff_exp (𝕜 := ℝ)))

theorem contDiff_ofReal : ContDiff ℝ (⊤ : ℕ∞) fun t : ℝ => (t : ℂ) :=
  Complex.ofRealCLM.contDiff

/-! ## Smooth logarithmic lifts -/

theorem exists_lift (hε : ε ≠ 0) {g : ℝ → ℂ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) (hav : ∀ t, g t ≠ s') :
    ∃ L : ℝ → ℂ, ContDiff ℝ (⊤ : ℕ∞) L ∧ L 0 = lam s' ε (g 0) ∧ ∀ t, Ex s' ε (L t) = g t := by
  set φ : ℝ → ℂ := fun t => deriv g t / (g t - s') with hφdef
  have hdg : ContDiff ℝ (⊤ : ℕ∞) (deriv g) := (contDiff_infty_iff_deriv.1 hg).2
  have hφ : ContDiff ℝ (⊤ : ℕ∞) φ := by
    convert hdg.mul ((hg.sub (contDiff_const (c := s'))).inv fun t => sub_ne_zero.2 (hav t))
      using 1
    funext t
    simp [hφdef, div_eq_mul_inv]
  set L : ℝ → ℂ := fun t => lam s' ε (g 0) + ∫ τ in (0 : ℝ)..t, φ τ with hLdef
  have hL : ∀ t, HasDerivAt L (φ t) t := fun t =>
    ((hφ.continuous.integral_hasStrictDerivAt 0 t).hasDerivAt).const_add _
  refine ⟨L, ?_, by simp [hLdef], ?_⟩
  · rw [contDiff_infty_iff_deriv]
    refine ⟨fun t => (hL t).differentiableAt, ?_⟩
    have : deriv L = φ := funext fun t => (hL t).deriv
    rw [this]; exact hφ
  · have hgd : ∀ t, HasDerivAt g (deriv g t) t := fun t =>
      ((hg.differentiable (by simp)) t).hasDerivAt
    set k : ℝ → ℂ := fun t => (g t - s') * Complex.exp (-L t) with hkdef
    have hk : ∀ t, HasDerivAt k 0 t := by
      intro t
      have h1 := ((hgd t).sub_const s').mul ((hL t).neg.cexp)
      convert h1 using 1
      have hne : g t - s' ≠ 0 := sub_ne_zero.2 (hav t)
      simp only [hφdef]
      field_simp
      ring
    have hkc : ∀ t, k t = k 0 := fun t =>
      is_const_of_deriv_eq_zero (fun x => (hk x).differentiableAt) (fun x => (hk x).deriv) t 0
    intro t
    have h1 := hkc t
    have hL0 : L 0 = lam s' ε (g 0) := by simp [hLdef]
    have hε' : (ε : ℂ) ≠ 0 := by exact_mod_cast hε
    have hne0 : (g 0 - s') / ε ≠ 0 := div_ne_zero (sub_ne_zero.2 (hav 0)) hε'
    have hexp0 : Complex.exp (L 0) = (g 0 - s') / ε := by
      rw [hL0, lam, Complex.exp_log hne0]
    simp only [hkdef, Complex.exp_neg] at h1
    rw [hexp0] at h1
    have hEt : Complex.exp (L t) ≠ 0 := Complex.exp_ne_zero _
    have h0ne : g 0 - s' ≠ 0 := sub_ne_zero.2 (hav 0)
    have h2 : (g 0 - s') * ((g 0 - s') / ε)⁻¹ = ε := by field_simp
    rw [h2] at h1
    have : g t - s' = ε * Complex.exp (L t) := by
      rw [← h1, inv_mul_cancel_right₀ hEt]
    unfold Ex
    linear_combination -this

/-! ## The subgroup `n • C₁ + k • [base] + ∂e` -/

variable (s' ε)

/-- The circle `C_w (t) = s' + ε e^{2πiwt}` (`w` turns). -/
def Cw (w : ℤ) : ℝ → ℂ := fun t => Ex s' ε (2 * Real.pi * Complex.I * ((w : ℂ) * (t : ℂ)))

/-- The constant path at the base point `s' + ε`. -/
def base : ℝ → ℂ := fun _ => Ex s' ε 0

/-- `S a (u) = Ex (u a)`: the image of the segment `[0, a]`. -/
def S (a : ℂ) : ℝ → ℂ := fun u => Ex s' ε ((u : ℂ) * a)

/-- Chains of the form `n • C₁ + k • [base] + ∂e` with `e` avoiding `s'` on `[0,1]²`. -/
def good : AddSubgroup (Chain 1 1) where
  carrier := {X | ∃ (n k : ℤ) (e : Chain 2 1), SuppIn e (AvS s') ∧
    X = n • pc (Cw s' ε 1) + k • pc (base s' ε) + bdry e}
  add_mem' := by
    rintro _ _ ⟨n, k, e, he, rfl⟩ ⟨n', k', e', he', rfl⟩
    refine ⟨n + n', k + k', e + e', SuppIn.add he he', ?_⟩
    rw [map_add, add_smul, add_smul]; abel
  zero_mem' := ⟨0, 0, 0, suppIn_zero _, by simp⟩
  neg_mem' := by
    rintro _ ⟨n, k, e, he, rfl⟩
    refine ⟨-n, -k, -e, SuppIn.neg he, ?_⟩
    rw [map_neg, neg_smul, neg_smul]; abel

variable {s' ε}

theorem bdry_mem_good {e : Chain 2 1} (he : SuppIn e (AvS s')) : bdry e ∈ good s' ε :=
  ⟨0, 0, e, he, by simp⟩

theorem base_mem_good : pc (base s' ε) ∈ good s' ε := ⟨0, 1, 0, suppIn_zero _, by simp⟩

theorem C1_mem_good : pc (Cw s' ε 1) ∈ good s' ε := ⟨1, 0, 0, suppIn_zero _, by simp⟩

/-- The boundary of an admissible square, with its faces named. -/
theorem sq_mem {h : ℝ → ℝ → ℂ} (hh : ContDiff ℝ (⊤ : ℕ∞) fun p : ℝ × ℝ => h p.1 p.2)
    (hav : ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1, h u v ≠ s')
    {f0 f1 g0 g1 : ℝ → ℂ} (h0 : ∀ v, h 0 v = f0 v) (h1 : ∀ v, h 1 v = f1 v)
    (h2 : ∀ u, h u 0 = g0 u) (h3 : ∀ u, h u 1 = g1 u) :
    pc f0 - pc f1 - pc g0 + pc g1 ∈ good s' ε := by
  have e0 : f0 = h 0 := funext fun v => (h0 v).symm
  have e1 : f1 = h 1 := funext fun v => (h1 v).symm
  have e2 : g0 = fun u => h u 0 := funext fun u => (h2 u).symm
  have e3 : g1 = fun u => h u 1 := funext fun u => (h3 u).symm
  rw [e0, e1, e2, e3, ← bdry_sq]
  exact bdry_mem_good (suppIn_sq hh hav 1)

/-- The boundary of a square in log coordinates. -/
theorem sqEx_mem (hε : ε ≠ 0) {F : ℝ → ℝ → ℂ}
    (hF : ContDiff ℝ (⊤ : ℕ∞) fun p : ℝ × ℝ => F p.1 p.2)
    {f0 f1 g0 g1 : ℝ → ℂ} (h0 : ∀ v, Ex s' ε (F 0 v) = f0 v) (h1 : ∀ v, Ex s' ε (F 1 v) = f1 v)
    (h2 : ∀ u, Ex s' ε (F u 0) = g0 u) (h3 : ∀ u, Ex s' ε (F u 1) = g1 u) :
    pc f0 - pc f1 - pc g0 + pc g1 ∈ good s' ε :=
  sq_mem (h := fun u v => Ex s' ε (F u v)) (contDiff_Ex.comp hF)
    (fun _ _ _ _ => Ex_ne hε _) h0 h1 h2 h3

theorem cfst : ContDiff ℝ (⊤ : ℕ∞) fun p : ℝ × ℝ => (p.1 : ℂ) := contDiff_ofReal.comp contDiff_fst

theorem csnd : ContDiff ℝ (⊤ : ℕ∞) fun p : ℝ × ℝ => (p.2 : ℂ) := contDiff_ofReal.comp contDiff_snd

/-! ## Multiple circles -/

theorem Cw_step (hε : ε ≠ 0) (m : ℤ) :
    pc (base s' ε) - pc (Cw s' ε 1) - pc (Cw s' ε m) + pc (Cw s' ε (m + 1)) ∈ good s' ε := by
  refine sqEx_mem hε (F := fun u v => 2 * Real.pi * Complex.I * ((u : ℂ) * ((m : ℂ) + v)))
    (contDiff_const.mul (cfst.mul (contDiff_const.add csnd))) (fun v => ?_) (fun v => ?_)
    (fun u => ?_) (fun u => ?_)
  · simp [base]
  · have := Ex_add_int (s' := s') (ε := ε) (2 * Real.pi * Complex.I * ((1 : ℤ) * (v : ℂ))) m
    simp only [Cw]
    rw [← this]
    congr 1
    push_cast
    ring
  · simp only [Cw]
    congr 1
    push_cast
    ring
  · simp only [Cw]
    congr 1
    push_cast
    ring

theorem Cw_mem (hε : ε ≠ 0) (m : ℤ) : pc (Cw s' ε m) ∈ good s' ε := by
  induction m using Int.induction_on with
  | zero =>
    have : Cw s' ε 0 = base s' ε := by funext t; simp [Cw, base]
    rw [this]; exact base_mem_good
  | succ i ih =>
    have h := Cw_step (s' := s') hε (i : ℤ)
    have e : pc (Cw s' ε ((i : ℤ) + 1)) = (pc (base s' ε) - pc (Cw s' ε 1) - pc (Cw s' ε i) +
        pc (Cw s' ε ((i : ℤ) + 1))) - pc (base s' ε) + pc (Cw s' ε 1) + pc (Cw s' ε i) := by abel
    rw [e]
    exact add_mem (add_mem (sub_mem h base_mem_good) C1_mem_good) ih
  | pred i ih =>
    have h := Cw_step (s' := s') hε (-(i : ℤ) - 1)
    rw [sub_add_cancel] at h
    have e : pc (Cw s' ε (-(i : ℤ) - 1)) = -((pc (base s' ε) - pc (Cw s' ε 1) -
        pc (Cw s' ε (-(i : ℤ) - 1)) + pc (Cw s' ε (-(i : ℤ)))) - pc (base s' ε) +
        pc (Cw s' ε 1) - pc (Cw s' ε (-(i : ℤ)))) := by abel
    rw [e]
    exact neg_mem (sub_mem (add_mem (sub_mem h base_mem_good) C1_mem_good) ih)

/-! ## Change of branch -/

theorem shift_mem (hε : ε ≠ 0) (a : ℂ) (w : ℤ) :
    pc (S s' ε (a + w * (2 * Real.pi * Complex.I))) - pc (S s' ε a) ∈ good s' ε := by
  set R : ℝ → ℂ := fun v => Ex s' ε (a + (v : ℂ) * (w * (2 * Real.pi * Complex.I))) with hR
  have X1 : pc (base s' ε) - pc R - pc (S s' ε a) +
      pc (S s' ε (a + w * (2 * Real.pi * Complex.I))) ∈ good s' ε := by
    refine sqEx_mem hε (F := fun u v => (u : ℂ) * (a + (v : ℂ) * (w * (2 * Real.pi * Complex.I))))
      (cfst.mul (contDiff_const.add (csnd.mul contDiff_const))) (fun v => ?_) (fun v => ?_)
      (fun u => ?_) (fun u => ?_)
    · simp [base]
    · simp [hR]
    · simp [S]
    · simp [S]
  have X2 : pc (Cw s' ε w) - pc R - pc (S s' ε a) + pc (S s' ε a) ∈ good s' ε := by
    refine sqEx_mem hε (F := fun u v => (u : ℂ) * a + (v : ℂ) * (w * (2 * Real.pi * Complex.I)))
      ((cfst.mul contDiff_const).add (csnd.mul contDiff_const)) (fun v => ?_) (fun v => ?_)
      (fun u => ?_) (fun u => ?_)
    · simp only [Cw]; congr 1; push_cast; ring
    · simp only [hR]; congr 1; push_cast; ring
    · simp [S]
    · simp only [S]
      push_cast
      rw [one_mul]
      exact Ex_add_int _ w
  have e : pc (S s' ε (a + w * (2 * Real.pi * Complex.I))) - pc (S s' ε a) =
      (pc (base s' ε) - pc R - pc (S s' ε a) + pc (S s' ε (a + w * (2 * Real.pi * Complex.I)))) -
      (pc (Cw s' ε w) - pc R - pc (S s' ε a) + pc (S s' ε a)) - pc (base s' ε) +
      pc (Cw s' ε w) := by abel
  rw [e]
  exact add_mem (sub_mem (sub_mem X1 X2) base_mem_good) (Cw_mem hε w)

/-! ## One path -/

/-- A smooth reparametrisation `ℝ → [0,1]` fixing `0` and `1`. -/
def rho (t : ℝ) : ℝ := (1 - Real.cos (Real.pi * t)) / 2

theorem rho_mem (t : ℝ) : rho t ∈ Icc (0 : ℝ) 1 := by
  unfold rho
  constructor <;> linarith [Real.neg_one_le_cos (Real.pi * t), Real.cos_le_one (Real.pi * t)]

theorem rho_zero : rho 0 = 0 := by simp [rho]

theorem rho_one : rho 1 = 1 := by simp [rho]

theorem rho_contDiff : ContDiff ℝ (⊤ : ℕ∞) rho :=
  (contDiff_const.sub (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))).div_const 2

variable (s' ε)

/-- The endpoint correction: `[p] - [S (lam p)]`. -/
def Gp (p : ℂ) : Chain 1 1 := pc (fun _ => p) - pc (S s' ε (lam s' ε p))

variable {s' ε}

/-- **One path**: `[γ] ≡ Gp (γ 0) - Gp (γ 1)` modulo `good`. -/
theorem path_mem (hε : ε ≠ 0) {γ : ℝ → ℂ} (hγ : ContDiff ℝ (⊤ : ℕ∞) γ)
    (hav : ∀ t ∈ Icc (0 : ℝ) 1, γ t ≠ s') :
    pc γ - (Gp s' ε (γ 0) - Gp s' ε (γ 1)) ∈ good s' ε := by
  set g : ℝ → ℂ := fun t => γ (rho t) with hg
  have hgc : ContDiff ℝ (⊤ : ℕ∞) g := hγ.comp rho_contDiff
  have hgav : ∀ t, g t ≠ s' := fun t => hav _ (rho_mem t)
  -- reparametrisation
  have XA : pc γ - pc g - pc (fun _ => γ 0) + pc (fun _ => γ 1) ∈ good s' ε := by
    refine sq_mem (h := fun u t => γ ((1 - u) * t + u * rho t))
      (hγ.comp (((contDiff_const.sub contDiff_fst).mul contDiff_snd).add
        (contDiff_fst.mul (rho_contDiff.comp contDiff_snd)))) ?_ (fun v => ?_) (fun v => ?_)
      (fun u => ?_) (fun u => ?_)
    · intro u hu v hv
      refine hav _ ⟨?_, ?_⟩
      · have := (rho_mem v).1
        nlinarith [hu.1, hu.2, hv.1, hv.2]
      · have := (rho_mem v).2
        nlinarith [hu.1, hu.2, hv.1, hv.2]
    · simp
    · simp [hg]
    · simp [rho_zero]
    · simp only [rho_one]; congr 1; ring
  -- lift and cone
  obtain ⟨L, hLc, hL0, hL⟩ := exists_lift hε hgc hgav
  have hg0 : g 0 = γ 0 := by simp [hg, rho_zero]
  have hg1 : g 1 = γ 1 := by simp [hg, rho_one]
  have XB : pc (base s' ε) - pc g - pc (S s' ε (lam s' ε (γ 0))) + pc (S s' ε (L 1)) ∈
      good s' ε := by
    refine sqEx_mem hε (F := fun u t => (u : ℂ) * L t) (cfst.mul (hLc.comp contDiff_snd))
      (fun v => ?_) (fun v => ?_) (fun u => ?_) (fun u => ?_)
    · simp [base]
    · simp [hL]
    · simp [S, hL0, hg0]
    · simp [S]
  -- change of branch at the end point
  have hex : Complex.exp (L 1) = Complex.exp (lam s' ε (γ 1)) := by
    have h1 : Ex s' ε (L 1) = Ex s' ε (lam s' ε (γ 1)) := by
      rw [hL, Ex_lam hε (hav 1 ⟨zero_le_one, le_rfl⟩), hg1]
    have hε' : (ε : ℂ) ≠ 0 := by exact_mod_cast hε
    unfold Ex at h1
    exact mul_left_cancel₀ hε' (add_left_cancel h1)
  obtain ⟨w, hw⟩ := Complex.exp_eq_exp_iff_exists_int.1 hex
  rw [hw] at XB
  have XC := shift_mem (s' := s') hε (lam s' ε (γ 1)) w
  have e : pc γ - (Gp s' ε (γ 0) - Gp s' ε (γ 1)) =
      (pc γ - pc g - pc (fun _ => γ 0) + pc (fun _ => γ 1)) -
      (pc (base s' ε) - pc g - pc (S s' ε (lam s' ε (γ 0))) +
        pc (S s' ε (lam s' ε (γ 1) + w * (2 * Real.pi * Complex.I)))) +
      (pc (S s' ε (lam s' ε (γ 1) + w * (2 * Real.pi * Complex.I))) -
        pc (S s' ε (lam s' ε (γ 1)))) + pc (base s' ε) := by
    simp only [Gp]; abel
  rw [e]
  exact add_mem (add_mem (sub_mem XA XB) XC) base_mem_good

/-! ## Cycles -/

/-- The endpoint character of a cycle vanishes. -/
theorem chiE_eq_zero {A : Type*} [AddCommGroup A] (G : (Fin 1 → ℂ) → A) {Z : Chain 1 1}
    (hb : bdry Z = 0) : chiE G Z = 0 := by
  set Gh : Chain 0 1 →+ A :=
    Finsupp.liftAddHom fun a => zmultiplesHom A (G (a fun i => Fin.elim0 i)) with hGh
  have key : chiE G = Gh.comp (bdry : Chain (0 + 1) 1 →+ Chain 0 1) := by
    refine Finsupp.addHom_ext fun c n => ?_
    rw [chiE_single, AddMonoidHom.comp_apply, LineLS.bdry_single, map_zsmul]
    congr 1
    have hbc : bdryCube c = Finsupp.single (fun _ => c fun _ => 0) 1 -
        Finsupp.single (fun _ => c fun _ => 1) 1 := by
      simp [bdryCube, LineLeray.face_one]
    rw [hbc, map_sub, hGh, Finsupp.liftAddHom_apply_single, Finsupp.liftAddHom_apply_single,
      zmultiplesHom_apply, zmultiplesHom_apply, one_smul, one_smul]
  rw [key, AddMonoidHom.comp_apply]
  exact (congrArg Gh hb).trans (map_zero Gh)

/-- **Every admissible cycle lies in `good`.** -/
theorem cycle_mem (hε : ε ≠ 0) {Z : Chain 1 1}
    (hZ : ∀ c ∈ Z.support, ContDiff ℝ (⊤ : ℕ∞) c ∧ ∀ x ∈ cube 1, c x 0 ≠ s')
    (hb : bdry Z = 0) : Z ∈ good s' ε := by
  set G : (Fin 1 → ℂ) → Chain 1 1 := fun y => Gp s' ε (y 0) with hG
  have hchi : chiE G Z = ∑ c ∈ Z.support, Z c • (G (c fun _ => 0) - G (c fun _ => 1)) := by
    rw [chiE, Finsupp.liftAddHom_apply, Finsupp.sum]
    rfl
  have hZs : Z = ∑ c ∈ Z.support, Z c • Finsupp.single c (1 : ℤ) := by
    conv_lhs => rw [← Finsupp.sum_single Z]
    rw [Finsupp.sum]
    exact Finset.sum_congr rfl fun c _ => (Finsupp.smul_single_one c (Z c)).symm
  have key : Z = Z - chiE G Z := by rw [chiE_eq_zero G hb, sub_zero]
  have h2 : Z - chiE G Z = ∑ c ∈ Z.support,
      Z c • (Finsupp.single c (1 : ℤ) - (G (c fun _ => 0) - G (c fun _ => 1))) := by
    rw [hchi]
    simp only [smul_sub, Finset.sum_sub_distrib]
    rw [← hZs]
  rw [key, h2]
  refine AddSubgroup.sum_mem _ fun c hc => ?_
  refine AddSubgroup.zsmul_mem _ ?_ _
  have h := path_mem hε (gam_contDiff (hZ c hc).1)
    (fun t ht => (hZ c hc).2 (fun _ => t) (const_mem_cube ht))
  rwa [pc, cubOf_gam] at h

theorem Cw_one : Cw s' ε 1 = LerayTube.circ s' ε := by
  funext t
  simp [Cw, Ex, LerayTube.circ]

/-- **Decomposition of a cycle in `ℂ ∖ {s'}`**: `Z = n • [circle of radius ε around s'] + ∂e' + d'`
with `e'` avoiding `s'` and `d'` a multiple of a constant cube at `0` or `1`. -/
theorem decomp (hε : ε ≠ 0) {Z : Chain 1 1}
    (hZ : ∀ c ∈ Z.support, ContDiff ℝ (⊤ : ℕ∞) c ∧ ∀ x ∈ cube 1, c x 0 ≠ s')
    (hb : bdry Z = 0) : ∃ (n : ℤ) (e' : Chain 2 1) (d' : Chain 1 1), SuppIn e' (AvS s') ∧
      SuppIn d' lineDatum.D ∧ Z = n • pc (LerayTube.circ s' ε) + bdry e' + d' := by
  obtain ⟨n, k, e, he, hZe⟩ := cycle_mem hε hZ hb
  obtain ⟨p, hp01, hps⟩ : ∃ p : ℂ, (p = 0 ∨ p = 1) ∧ p ≠ s' := by
    by_cases h : s' = 0
    · exact ⟨1, Or.inr rfl, by rw [h]; exact one_ne_zero⟩
    · exact ⟨0, Or.inl rfl, Ne.symm h⟩
  set h : ℝ → ℝ → ℂ := fun _ v => Ex s' ε ((v : ℂ) * lam s' ε p) with hh
  have hhc : ContDiff ℝ (⊤ : ℕ∞) fun q : ℝ × ℝ => h q.1 q.2 :=
    contDiff_Ex.comp (csnd.mul contDiff_const)
  have hsq : SuppIn (Finsupp.single (sq h) (1 : ℤ)) (AvS s') :=
    suppIn_sq hhc (fun _ _ _ _ => Ex_ne hε _) 1
  have hbd : bdry (Finsupp.single (sq h) (1 : ℤ)) = pc (fun _ => p) - pc (base s' ε) := by
    rw [bdry_sq]
    have e2 : (fun u : ℝ => h u 0) = base s' ε := by funext u; simp [hh, base]
    have e3 : (fun u : ℝ => h u 1) = fun _ => p := by
      funext u; simp only [hh]; push_cast; rw [one_mul]; exact Ex_lam hε hps
    rw [e2, e3]
    simp only [hh, sub_self, zero_sub]
    abel
  refine ⟨n, e - k • Finsupp.single (sq h) 1, k • pc (fun _ => p),
    SuppIn.sub he (SuppIn.zsmul hsq k), ?_, ?_⟩
  · exact SuppIn.zsmul (suppIn_single 1 (cubOf_contDiff contDiff_const)
      fun _ _ => (mem_D_iff _).2 hp01) k
  · rw [hZe, Cw_one, map_sub, map_zsmul, hbd]
    simp only [smul_sub]
    abel

end LineTube

end SemialgMoments.ArithVar.VarN
