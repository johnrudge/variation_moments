module

public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Complex.Exponential

/-!
# Nilsson functions in the logarithmic coordinate

In the coordinate `w` with `z = e^w` on the universal cover of a punctured disc, a function of
the class (nilsson) of the paper is, for `Re w` small,
`u(w) = e^{-(N/e) w} Σ_j w^j h_j(e^{w/e})` with `h_j` holomorphic at `0`. We write the sum as a
polynomial `P` in `w` whose coefficients are the functions `h_j`, evaluated at `q = e^{w/e}`
(`ev`). `Nils u` says that `u` has this form for `Re w < c`. The class is closed under sums,
products and constants.
-/

@[expose] public section
noncomputable section

open Complex Polynomial Filter Topology Metric

namespace SemialgMoments.ThmE.Analytic

/-- Evaluate the coefficients of `P` at `q` and the polynomial at `w`. -/
def ev (P : (ℂ → ℂ)[X]) (q w : ℂ) : ℂ := (P.map (Pi.evalRingHom (fun _ : ℂ => ℂ) q)).eval w

theorem ev_add (P Q : (ℂ → ℂ)[X]) (q w : ℂ) : ev (P + Q) q w = ev P q w + ev Q q w := by
  simp [ev]

theorem ev_mul (P Q : (ℂ → ℂ)[X]) (q w : ℂ) : ev (P * Q) q w = ev P q w * ev Q q w := by
  simp [ev]

theorem ev_C (a : ℂ → ℂ) (q w : ℂ) : ev (Polynomial.C a) q w = a q := by
  simp [ev]

theorem ev_eq_sum (P : (ℂ → ℂ)[X]) (q w : ℂ) :
    ev P q w = ∑ j ∈ Finset.range (P.natDegree + 1), P.coeff j q * w ^ j := by
  rw [ev, eval_eq_sum_range' (n := P.natDegree + 1)]
  · simp
  · exact lt_of_le_of_lt (natDegree_map_le) (Nat.lt_succ_self _)

/-- Precomposition of every coefficient with `g`. -/
def precomp (g : ℂ → ℂ) : (ℂ → ℂ) →+* (ℂ → ℂ) := RingHom.pi fun x => Pi.evalRingHom _ (g x)

theorem precomp_apply (g : ℂ → ℂ) (f : ℂ → ℂ) (x : ℂ) : precomp g f x = f (g x) := rfl

theorem ev_precomp (P : (ℂ → ℂ)[X]) (g : ℂ → ℂ) (q w : ℂ) :
    ev (P.map (precomp g)) q w = ev P (g q) w := by
  simp only [ev, Polynomial.map_map]
  rfl

/-- Multiply every coefficient by a function. -/
theorem ev_smul (a : ℂ → ℂ) (P : (ℂ → ℂ)[X]) (q w : ℂ) :
    ev (Polynomial.C a * P) q w = a q * ev P q w := by
  rw [ev_mul, ev_C]

/-- The coefficients are holomorphic on the disc of radius `r`. -/
def CoeffAn (P : (ℂ → ℂ)[X]) (r : ℝ) : Prop := ∀ j, AnalyticOnNhd ℂ (P.coeff j) (ball 0 r)

theorem CoeffAn.mono {P : (ℂ → ℂ)[X]} {r r' : ℝ} (h : CoeffAn P r) (hr : r' ≤ r) : CoeffAn P r' :=
  fun j => (h j).mono (ball_subset_ball hr)

theorem CoeffAn.add {P Q : (ℂ → ℂ)[X]} {r : ℝ} (hP : CoeffAn P r) (hQ : CoeffAn Q r) :
    CoeffAn (P + Q) r := fun j => by
  rw [coeff_add]; exact (hP j).add (hQ j)

theorem CoeffAn.mul {P Q : (ℂ → ℂ)[X]} {r : ℝ} (hP : CoeffAn P r) (hQ : CoeffAn Q r) :
    CoeffAn (P * Q) r := fun j => by
  rw [coeff_mul]
  intro x hx
  exact Finset.analyticAt_sum _ fun p _ => (hP p.1 x hx).mul (hQ p.2 x hx)

theorem CoeffAn.C {a : ℂ → ℂ} {r : ℝ} (ha : AnalyticOnNhd ℂ a (ball 0 r)) :
    CoeffAn (Polynomial.C a) r := fun j => by
  rw [coeff_C]
  split_ifs
  · exact ha
  · exact analyticOnNhd_const

theorem CoeffAn.X {r : ℝ} : CoeffAn (Polynomial.X : (ℂ → ℂ)[X]) r := fun j => by
  rw [coeff_X]
  split_ifs
  · exact analyticOnNhd_const
  · exact analyticOnNhd_const

theorem CoeffAn.precomp_pow {P : (ℂ → ℂ)[X]} {r : ℝ} (hP : CoeffAn P r) (hr : r ≤ 1) (k : ℕ)
    (hk : 0 < k) : CoeffAn (P.map (precomp (· ^ k))) r := fun j => by
  rw [coeff_map]
  intro x hx
  have hx' : x ^ k ∈ ball (0 : ℂ) r := by
    rw [mem_ball_zero_iff] at hx ⊢
    rw [norm_pow]
    calc ‖x‖ ^ k ≤ ‖x‖ := pow_le_of_le_one (norm_nonneg _) (by linarith [hx]) hk.ne'
      _ < r := hx
  show AnalyticAt ℂ (fun y => P.coeff j (y ^ k)) x
  exact AnalyticAt.comp (g := P.coeff j) (f := fun y : ℂ => y ^ k) (hP j _ hx')
    ((analyticAt_id).pow k)

/-- A Nilsson representation: `u w = e^{-(N/e) w} ev P (e^{w/e}) w` for `Re w < c`. -/
structure NRep (u : ℂ → ℂ) where
  ex : ℕ
  ex_pos : 0 < ex
  NN : ℕ
  PP : (ℂ → ℂ)[X]
  rad : ℝ
  rad_pos : 0 < rad
  rad_le : rad ≤ 1
  an : CoeffAn PP rad
  cut : ℝ
  spec : ∀ w : ℂ, w.re < cut → u w = cexp (-((NN : ℂ) / ex) * w) * ev PP (cexp (w / ex)) w

/-- `u` is a Nilsson function near `Re w = -∞`. -/
def Nils (u : ℂ → ℂ) : Prop := Nonempty (NRep u)

theorem Nils.congr {u v : ℂ → ℂ} (hu : Nils u) {c : ℝ} (h : ∀ w : ℂ, w.re < c → u w = v w) :
    Nils v := by
  obtain ⟨R⟩ := hu
  refine ⟨⟨R.ex, R.ex_pos, R.NN, R.PP, R.rad, R.rad_pos, R.rad_le, R.an, min R.cut c,
    fun w hw => ?_⟩⟩
  rw [← h w (lt_of_lt_of_le hw (min_le_right _ _))]
  exact R.spec w (lt_of_lt_of_le hw (min_le_left _ _))

/-- Change of `e` to `e * k` and of `N` to `N * k + M`. -/
theorem NRep.rescale_eq {u : ℂ → ℂ} (R : NRep u) (k M : ℕ) (hk : 0 < k) (w : ℂ) (hw : w.re < R.cut) :
    u w = cexp (-(((R.NN * k + M : ℕ) : ℂ) / ((R.ex * k : ℕ) : ℂ)) * w) *
      ev (Polynomial.C (fun q => q ^ M) * R.PP.map (precomp (· ^ k)))
        (cexp (w / ((R.ex * k : ℕ) : ℂ))) w := by
  rw [R.spec w hw, ev_smul, ev_precomp, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← mul_assoc,
    ← Complex.exp_add]
  have he : (R.ex : ℂ) ≠ 0 := by exact_mod_cast R.ex_pos.ne'
  have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  congr 2
  · congr 1
    push_cast
    field_simp
    ring
  · congr 1
    push_cast
    field_simp

theorem Nils.add {u v : ℂ → ℂ} (hu : Nils u) (hv : Nils v) : Nils (u + v) := by
  obtain ⟨R⟩ := hu
  obtain ⟨S⟩ := hv
  have hr : min R.rad S.rad ≤ 1 := le_trans (min_le_left _ _) R.rad_le
  refine ⟨⟨R.ex * S.ex, Nat.mul_pos R.ex_pos S.ex_pos, R.NN * S.ex + S.NN * R.ex,
    Polynomial.C (fun q => q ^ (S.NN * R.ex)) * R.PP.map (precomp (· ^ S.ex)) +
      Polynomial.C (fun q => q ^ (R.NN * S.ex)) * S.PP.map (precomp (· ^ R.ex)),
    min R.rad S.rad, lt_min R.rad_pos S.rad_pos, hr, ?_, min R.cut S.cut, fun w hw => ?_⟩⟩
  · refine CoeffAn.add (CoeffAn.mul (CoeffAn.C ?_) ((R.an.mono (min_le_left _ _)).precomp_pow hr _
      S.ex_pos)) (CoeffAn.mul (CoeffAn.C ?_) ((S.an.mono (min_le_right _ _)).precomp_pow hr _
      R.ex_pos))
    · exact fun x _ => analyticAt_id.pow _
    · exact fun x _ => analyticAt_id.pow _
  · have h1 := R.rescale_eq S.ex (S.NN * R.ex) S.ex_pos w (lt_of_lt_of_le hw (min_le_left _ _))
    have h2 := S.rescale_eq R.ex (R.NN * S.ex) R.ex_pos w (lt_of_lt_of_le hw (min_le_right _ _))
    rw [Pi.add_apply, h1, h2, ev_add, mul_add]
    rw [show S.ex * R.ex = R.ex * S.ex from mul_comm _ _,
      show S.NN * R.ex + R.NN * S.ex = R.NN * S.ex + S.NN * R.ex from add_comm _ _]

theorem Nils.mul {u v : ℂ → ℂ} (hu : Nils u) (hv : Nils v) : Nils (u * v) := by
  obtain ⟨R⟩ := hu
  obtain ⟨S⟩ := hv
  have hr : min R.rad S.rad ≤ 1 := le_trans (min_le_left _ _) R.rad_le
  refine ⟨⟨R.ex * S.ex, Nat.mul_pos R.ex_pos S.ex_pos, R.NN * S.ex + S.NN * R.ex,
    R.PP.map (precomp (· ^ S.ex)) * S.PP.map (precomp (· ^ R.ex)),
    min R.rad S.rad, lt_min R.rad_pos S.rad_pos, hr,
    CoeffAn.mul ((R.an.mono (min_le_left _ _)).precomp_pow hr _ S.ex_pos)
      ((S.an.mono (min_le_right _ _)).precomp_pow hr _ R.ex_pos),
    min R.cut S.cut, fun w hw => ?_⟩⟩
  have h1 := R.rescale_eq S.ex 0 S.ex_pos w (lt_of_lt_of_le hw (min_le_left _ _))
  have h2 := S.rescale_eq R.ex 0 R.ex_pos w (lt_of_lt_of_le hw (min_le_right _ _))
  have hQ : ((S.ex * R.ex : ℕ) : ℂ) = ((R.ex * S.ex : ℕ) : ℂ) := by rw [mul_comm]
  rw [Pi.mul_apply, h1, h2, ev_smul, ev_smul, ev_mul, hQ]
  have hexp : cexp (-(((R.NN * S.ex + S.NN * R.ex : ℕ) : ℂ) / ((R.ex * S.ex : ℕ) : ℂ)) * w) =
      cexp (-(((R.NN * S.ex + 0 : ℕ) : ℂ) / ((R.ex * S.ex : ℕ) : ℂ)) * w) *
      cexp (-(((S.NN * R.ex + 0 : ℕ) : ℂ) / ((R.ex * S.ex : ℕ) : ℂ)) * w) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]
  simp only [pow_zero]
  ring

theorem Nils.const (a : ℂ) : Nils (fun _ => a) :=
  ⟨⟨1, one_pos, 0, Polynomial.C (fun _ => a), 1, one_pos, le_rfl, CoeffAn.C analyticOnNhd_const, 0,
    fun w _ => by simp [ev_C]⟩⟩

theorem Nils.id : Nils (fun w => w) :=
  ⟨⟨1, one_pos, 0, Polynomial.X, 1, one_pos, le_rfl, CoeffAn.X, 0, fun w _ => by simp [ev]⟩⟩

theorem Nils.exp : Nils (fun w => cexp w) :=
  ⟨⟨1, one_pos, 0, Polynomial.C (fun q => q), 1, one_pos, le_rfl,
    CoeffAn.C analyticOnNhd_id, 0, fun w _ => by simp [ev]⟩⟩

theorem Nils.exp_neg : Nils (fun w => cexp (-w)) :=
  ⟨⟨1, one_pos, 1, Polynomial.C (fun _ => 1), 1, one_pos, le_rfl,
    CoeffAn.C analyticOnNhd_const, 0, fun w _ => by simp [ev]⟩⟩

theorem Nils.comp_poly {g : ℂ → ℂ} (hg : Nils g) (P : Polynomial ℂ) :
    Nils (fun w => P.eval (g w)) := by
  induction P using Polynomial.induction_on with
  | C a => simpa using Nils.const a
  | add p q hp hq =>
    have := hp.add hq
    simp only [Polynomial.eval_add]
    exact this
  | monomial n a ih =>
    have := ih.mul hg
    refine this.congr (c := 0) fun w _ => ?_
    simp [pow_succ, mul_assoc]

end SemialgMoments.ThmE.Analytic
