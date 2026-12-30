module

public import SemialgMoments.Families.WKOS1

/-!
# The weighted KOS theorem, II: good points and the speed along a curve

Real coordinates `x : ι → ℝ`, `ι = (Fin N × Bool) ⊕ Bool`: the real and imaginary parts of `y`,
plus two auxiliary coordinates carrying `1/h(y)`. `Good` collects the conditions on a good
point. Along a curve of good points (`speed_le`):
`|F'| ≤ (ε/R) Σ_p Γ_p'(γ_p) |γ_p'|`, where `F = Lκ(U ∘ y)` and `Γ_p` is `ΓRe`/`ΓIm` on the `z`
coordinates and the identity elsewhere.
-/

@[expose] public section
noncomputable section

open Set Filter Topology ComplexConjugate

namespace SemialgMoments.ArithVar.VarN.WKOS

open OAI.NumberTheory.Transcendence.Geo OAI.NumberTheory.Transcendence.Geo.SA
open CubeDatum LerayCalc ExplLift QLin QLift SemialgMoments.Families.OMin
open OAI.NumberTheory.Transcendence Problem26

variable (𝔇 : CubeDatum)

/-- The real coordinates. -/
abbrev ι := (Fin 𝔇.N × Bool) ⊕ Bool

/-- Decoding `y`. -/
def dec (x : ι 𝔇 → ℝ) : Fin 𝔇.N → ℂ := fun l => ⟨x (Sum.inl (l, false)), x (Sum.inl (l, true))⟩

/-- `1/h`. -/
def hinv (y : Fin 𝔇.N → ℂ) : ℂ := (MvPolynomial.eval y 𝔇.h)⁻¹

/-- Encoding `y` with the auxiliary coordinates. -/
def enc (y : Fin 𝔇.N → ℂ) : ι 𝔇 → ℝ :=
  Sum.elim (fun lb => if lb.2 then (y lb.1).im else (y lb.1).re)
    (fun b => if b then (hinv 𝔇 y).im else (hinv 𝔇 y).re)

theorem dec_enc (y : Fin 𝔇.N → ℂ) : dec 𝔇 (enc 𝔇 y) = y := funext fun l => by simp [dec, enc]

/-- Good points. -/
def Good (κ : ℂ) (σ : Strat 𝔇) (k : ℕ) (ε R c : ℝ) (x : ι 𝔇 → ℝ) : Prop :=
  dec 𝔇 x ∈ 𝔇.Y ∧ inStrat 𝔇 σ (dec 𝔇 x) ∧ ρ 𝔇 (dec 𝔇 x) ≤ R ∧
    R * Real.sqrt (NQy 𝔇 (dec 𝔇 x)) < ε ∧ |Lκ κ (MvPolynomial.eval (dec 𝔇 x) 𝔇.U) - c| < ε ∧
    φσ 𝔇 σ (dec 𝔇 x) ≤ R ^ k ∧ x (Sum.inr false) = (hinv 𝔇 (dec 𝔇 x)).re ∧
    x (Sum.inr true) = (hinv 𝔇 (dec 𝔇 x)).im ∧ 1 ≤ R

local notation "Uℝ" => (Set.univ : Set ℝ)

theorem sa_point_facts :
    SA Uℝ (fun y : Fin 𝔇.N → ℂ => MvPolynomial.eval y 𝔇.U) ∧
    SA Uℝ (fun y : Fin 𝔇.N → ℂ => MvPolynomial.eval y 𝔇.h) ∧
    (∀ i, SA Uℝ (fun y : Fin 𝔇.N → ℂ => MvPolynomial.eval y (𝔇.eqs i))) ∧
    SA Uℝ (NQy 𝔇) := by
  exact ⟨sa_evalU 𝔇.U SA.self, sa_evalU 𝔇.h SA.self, fun i => sa_evalU (𝔇.eqs i) SA.self,
    SANQ.sa_NQy (𝔇 := 𝔇) (kp := Uℝ)⟩

theorem sa_pointPred (κ : ℂ) (σ : Strat 𝔇) :
    SA Uℝ fun y : Fin 𝔇.N → ℂ => y ∈ 𝔇.Y ∧ inStrat 𝔇 σ y := by
  obtain ⟨-, h2, h3, -⟩ := sa_point_facts 𝔇
  simp only [CubeDatum.Y, inStrat, CubeDatum.z, Set.mem_ofPred_eq]
  sadef

theorem sa_φσ (σ : Strat 𝔇) : SA Uℝ (φσ 𝔇 σ) := by
  classical
  unfold φσ
  refine SA.sum fun j _ => ?_
  by_cases hj : σ j = none
  · simp only [hj, ite_true, CubeDatum.z]; sadef
  · simp only [hj, ite_false]; sadef

theorem sa_ρ : SA Uℝ (ρ 𝔇) := by
  obtain ⟨-, h2, -, -⟩ := sa_point_facts 𝔇
  unfold ρ; sadef

theorem sa_Good (κ : ℂ) (σ : Strat 𝔇) (k : ℕ) :
    SA Uℝ fun p : ((ℝ × ℝ) × ℝ) × (ι 𝔇 → ℝ) => Good 𝔇 κ σ k p.1.1.1 p.1.1.2 p.1.2 p.2 := by
  obtain ⟨h1, h2, -, h4⟩ := sa_point_facts 𝔇
  have h5 := sa_pointPred 𝔇 κ σ
  have h6 := sa_φσ 𝔇 σ
  have h7 := sa_ρ 𝔇
  simp only [Good, dec, hinv, Lκ]
  sadef

/-! ## The antiderivatives on all coordinates -/

/-- `Γ_p`. -/
def Γp (m : ℝ) : ι 𝔇 → ℝ → ℝ :=
  Sum.elim (fun lb => if (lb.1 : ℕ) < 𝔇.q + 1 then (if lb.2 then ΓIm m else ΓRe m) else fun x => x)
    (fun _ x => x)

/-- `Γ_p'`. -/
def Γp' (m : ℝ) : ι 𝔇 → ℝ → ℝ :=
  Sum.elim (fun lb => if (lb.1 : ℕ) < 𝔇.q + 1 then (if lb.2 then ΓIm' m else ΓRe' m) else fun _ => 1)
    (fun _ _ => 1)

theorem hasDerivAt_Γp {m : ℝ} (hm : 0 < m) (p : ι 𝔇) (x : ℝ) :
    HasDerivAt (Γp 𝔇 m p) (Γp' 𝔇 m p x) x := by
  rcases p with ⟨l, b⟩ | b
  · simp only [Γp, Γp', Sum.elim_inl]
    split_ifs
    · exact hasDerivAt_ΓIm hm x
    · exact hasDerivAt_ΓRe hm x
    · exact hasDerivAt_id' x
  · exact hasDerivAt_id' x

theorem Γp'_nonneg (m : ℝ) (p : ι 𝔇) (x : ℝ) : 0 ≤ Γp' 𝔇 m p x := by
  rcases p with ⟨l, b⟩ | b
  · simp only [Γp', Sum.elim_inl]
    split_ifs
    · exact ΓIm'_nonneg m x
    · exact ΓRe'_nonneg m x
    · exact zero_le_one
  · exact zero_le_one

theorem sum_ι (f : ι 𝔇 → ℝ) : ∑ p, f p =
    ∑ j : Fin (𝔇.q + 1), (f (Sum.inl (Fin.castAdd 𝔇.k j, true)) + f (Sum.inl (Fin.castAdd 𝔇.k j, false))) +
    ∑ i : Fin 𝔇.k, (f (Sum.inl (Fin.natAdd (𝔇.q + 1) i, true)) +
      f (Sum.inl (Fin.natAdd (𝔇.q + 1) i, false))) +
    (f (Sum.inr true) + f (Sum.inr false)) := by
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  rw [Fin.sum_univ_add]

/-! ## The speed along a curve of good points -/

theorem hasDerivAt_dec {γ : ℝ → ι 𝔇 → ℝ} {t : ℝ} {γ' : ι 𝔇 → ℝ}
    (hγ : ∀ p, HasDerivAt (fun s => γ s p) (γ' p) t) :
    HasDerivAt (fun s => dec 𝔇 (γ s)) (dec 𝔇 γ') t := by
  refine hasDerivAt_pi.2 fun l => ?_
  have h := ((hγ (Sum.inl (l, false))).ofReal_comp).add
    ((hγ (Sum.inl (l, true))).ofReal_comp.mul_const Complex.I)
  have e1 : (fun s => dec 𝔇 (γ s) l) = fun s => ((γ s (Sum.inl (l, false)) : ℝ) : ℂ) +
      ((γ s (Sum.inl (l, true)) : ℝ) : ℂ) * Complex.I := funext fun s => by
    simp only [dec]; exact Complex.mk_eq_add_mul_I _ _
  have e2 : dec 𝔇 γ' l = ((γ' (Sum.inl (l, false)) : ℝ) : ℂ) +
      ((γ' (Sum.inl (l, true)) : ℝ) : ℂ) * Complex.I := by
    simp only [dec]; exact Complex.mk_eq_add_mul_I _ _
  rw [e1, e2]; exact h

/-- **The speed bound along a curve of good points.** -/
theorem speed_le {κ : ℂ} (hκ : ‖κ‖ = 1) {σ : Strat 𝔇} {k : ℕ} {ε R u v t : ℝ}
    {γ : ℝ → ι 𝔇 → ℝ} (ht : t ∈ Ioo u v)
    (hG : ∀ s ∈ Icc u v, Good 𝔇 κ σ k ε R s (γ s))
    (hγd : ∀ p, DifferentiableAt ℝ (fun s => γ s p) t) :
    |deriv (fun s => Lκ κ (MvPolynomial.eval (dec 𝔇 (γ s)) 𝔇.U)) t| ≤
      ε / R * ∑ p, Γp' 𝔇 (R ^ k)⁻¹ p (γ t p) * |deriv (fun s => γ s p) t| := by
  set γ' : ι 𝔇 → ℝ := fun p => deriv (fun s => γ s p) t
  set y : ℝ → Fin 𝔇.N → ℂ := fun s => dec 𝔇 (γ s)
  have hγp : ∀ p, HasDerivAt (fun s => γ s p) (γ' p) t := fun p => (hγd p).hasDerivAt
  have hy : HasDerivAt y (dec 𝔇 γ') t := hasDerivAt_dec 𝔇 hγp
  have hnhds : Icc u v ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
  have hGt := hG t (Ioo_subset_Icc_self ht)
  obtain ⟨hYt, hσt, hρt, hNQt, -, hφt, -, -, hR1⟩ := hGt
  have hY : ∀ᶠ s in 𝓝 t, y s ∈ 𝔇.Y := Filter.mem_of_superset hnhds fun s hs => (hG s hs).1
  -- the fixed face coordinates do not move
  have hconst : ∀ j, σ j ≠ none → dec 𝔇 γ' (Fin.castAdd 𝔇.k j) = 0 := fun j hj => by
    obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1 hj
    have hval : ∀ s ∈ Icc u v, y s (Fin.castAdd 𝔇.k j) = if b then 1 else 0 := fun s hs => by
      have := ((hG s hs).2.1 j)
      cases b
      · exact this.2.1 hb
      · exact this.2.2 hb
    have h1 := hasDerivAt_pi.1 hy (Fin.castAdd 𝔇.k j)
    have h0 : (fun s => y s (Fin.castAdd 𝔇.k j)) =ᶠ[𝓝 t] fun _ => (if b then (1 : ℂ) else 0) :=
      Filter.mem_of_superset hnhds fun s hs => hval s hs
    exact h1.unique ((hasDerivAt_const t _).congr_of_eventuallyEq h0)
  have hfix : ∀ j, (𝔇.z (y t) j = 0 ∨ 𝔇.z (y t) j = 1) → deriv y t (Fin.castAdd 𝔇.k j) = 0 :=
    fun j hj => by
      rw [hy.deriv]
      refine hconst j fun hn => ?_
      have := ((hσt j).1 hn)
      rcases hj with h | h
      · exact this.1 h
      · exact this.2 h
  have sb := speed_bound 𝔇 hy.differentiableAt hY hfix
  rw [hy.deriv] at sb
  -- the derivative of `F`
  have hF : HasDerivAt (fun s => Lκ κ (MvPolynomial.eval (y s) 𝔇.U))
      ((κ * polyD 𝔇.U (y t) (dec 𝔇 γ')).re) t := by
    have h1 := hasDerivAt_eval_curve 𝔇 𝔇.U hy.differentiableAt
    rw [hy.deriv] at h1
    have h2 := (Complex.reCLM.hasFDerivAt).comp_hasDerivAt t (h1.const_mul κ)
    exact h2
  rw [hF.deriv]
  have hP : |(κ * polyD 𝔇.U (y t) (dec 𝔇 γ')).re| ≤ ‖polyD 𝔇.U (y t) (dec 𝔇 γ')‖ :=
    (Complex.abs_re_le_norm _).trans (by rw [norm_mul, hκ, one_mul])
  have hR : 0 < R := by linarith
  have hsq : Real.sqrt (NQy 𝔇 (y t)) ≤ ε / R := by
    rw [le_div_iff₀ hR, mul_comm]; exact hNQt.le
  -- the bracket
  set m : ℝ := (R ^ k)⁻¹
  have hm : 0 < m := by positivity
  set B := ∑ j, ‖dec 𝔇 γ' (Fin.castAdd 𝔇.k j)‖ *
          (5 * (1 + ‖𝔇.z (y t) j‖⁻¹ + ‖𝔇.z (y t) j - 1‖⁻¹)) +
        ∑ i, ‖dec 𝔇 γ' (Fin.natAdd (𝔇.q + 1) i)‖ +
        ‖deriv (fun s => (MvPolynomial.eval (y s) 𝔇.h)⁻¹) t‖ with hB
  have hB0 : 0 ≤ B := by positivity
  -- the `1/h` coordinates
  have hhinv : HasDerivAt (fun s => (MvPolynomial.eval (y s) 𝔇.h)⁻¹)
      (((γ' (Sum.inr false) : ℝ) : ℂ) + ((γ' (Sum.inr true) : ℝ) : ℂ) * Complex.I) t := by
    have h := ((hγp (Sum.inr false)).ofReal_comp).add
      ((hγp (Sum.inr true)).ofReal_comp.mul_const Complex.I)
    refine h.congr_of_eventuallyEq (Filter.mem_of_superset hnhds fun s hs => ?_)
    obtain ⟨-, -, -, -, -, -, h1, h2, -⟩ := hG s hs
    simp only [Set.mem_ofPred_eq, Pi.add_apply]
    rw [h1, h2]
    exact (Complex.re_add_im _).symm
  have hC : ‖deriv (fun s => (MvPolynomial.eval (y s) 𝔇.h)⁻¹) t‖ ≤
      |γ' (Sum.inr true)| + |γ' (Sum.inr false)| := by
    rw [hhinv.deriv]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs]
    linarith
  have hz : ∀ j, (𝔇.z (y t) j).re = γ t (Sum.inl (Fin.castAdd 𝔇.k j, false)) ∧
      (𝔇.z (y t) j).im = γ t (Sum.inl (Fin.castAdd 𝔇.k j, true)) := fun j => ⟨rfl, rfl⟩
  have hA : ∀ j, ‖dec 𝔇 γ' (Fin.castAdd 𝔇.k j)‖ * (5 * (1 + ‖𝔇.z (y t) j‖⁻¹ + ‖𝔇.z (y t) j - 1‖⁻¹)) ≤
      Γp' 𝔇 m (Sum.inl (Fin.castAdd 𝔇.k j, true)) (γ t (Sum.inl (Fin.castAdd 𝔇.k j, true))) *
          |γ' (Sum.inl (Fin.castAdd 𝔇.k j, true))| +
        Γp' 𝔇 m (Sum.inl (Fin.castAdd 𝔇.k j, false)) (γ t (Sum.inl (Fin.castAdd 𝔇.k j, false))) *
          |γ' (Sum.inl (Fin.castAdd 𝔇.k j, false))| := fun j => by
    have hlt : ((Fin.castAdd 𝔇.k j : Fin 𝔇.N) : ℕ) < 𝔇.q + 1 := by
      simp only [Fin.val_castAdd]; exact j.isLt
    simp only [Γp', Sum.elim_inl, ite_eq_left hlt, ite_true, Bool.false_eq_true, ite_false]
    by_cases hj : σ j = none
    · obtain ⟨hz0, hz1⟩ := (hσt j).1 hj
      have hterm : ‖𝔇.z (y t) j‖⁻¹ + ‖𝔇.z (y t) j - 1‖⁻¹ ≤ R ^ k := by
        refine le_trans ?_ hφt
        classical
        have := Finset.single_le_sum (f := fun j => if σ j = none then
          ‖𝔇.z (dec 𝔇 (γ t)) j‖⁻¹ + ‖𝔇.z (dec 𝔇 (γ t)) j - 1‖⁻¹ else 0)
          (fun j _ => by split_ifs <;> positivity) (Finset.mem_univ j)
        simp only [hj, ite_true] at this
        unfold φσ
        convert this using 1
      have hRk : 0 < R ^ k := by positivity
      have hm1 : m ≤ ‖𝔇.z (y t) j‖ := by
        rw [← inv_le_comm₀ (norm_pos_iff.2 hz0) hRk]
        linarith [inv_nonneg.2 (norm_nonneg (𝔇.z (y t) j - 1))]
      have hm2 : m ≤ ‖𝔇.z (y t) j - 1‖ := by
        rw [← inv_le_comm₀ (norm_pos_iff.2 (sub_ne_zero.2 hz1)) hRk]
        linarith [inv_nonneg.2 (norm_nonneg (𝔇.z (y t) j))]
      have := face_term_le (z' := dec 𝔇 γ' (Fin.castAdd 𝔇.k j)) hm hm1 hm2
      rw [(hz j).1, (hz j).2] at this
      have e1 : (dec 𝔇 γ' (Fin.castAdd 𝔇.k j)).re = γ' (Sum.inl (Fin.castAdd 𝔇.k j, false)) := rfl
      have e2 : (dec 𝔇 γ' (Fin.castAdd 𝔇.k j)).im = γ' (Sum.inl (Fin.castAdd 𝔇.k j, true)) := rfl
      rw [e1, e2] at this
      linarith
    · rw [hconst j hj, norm_zero, zero_mul]
      have := ΓIm'_nonneg m (γ t (Sum.inl (Fin.castAdd 𝔇.k j, true)))
      have := ΓRe'_nonneg m (γ t (Sum.inl (Fin.castAdd 𝔇.k j, false)))
      positivity
  have hBw : ∀ i, ‖dec 𝔇 γ' (Fin.natAdd (𝔇.q + 1) i)‖ ≤
      Γp' 𝔇 m (Sum.inl (Fin.natAdd (𝔇.q + 1) i, true)) (γ t (Sum.inl (Fin.natAdd (𝔇.q + 1) i, true))) *
          |γ' (Sum.inl (Fin.natAdd (𝔇.q + 1) i, true))| +
        Γp' 𝔇 m (Sum.inl (Fin.natAdd (𝔇.q + 1) i, false))
            (γ t (Sum.inl (Fin.natAdd (𝔇.q + 1) i, false))) *
          |γ' (Sum.inl (Fin.natAdd (𝔇.q + 1) i, false))| := fun i => by
    have hlt : ¬ ((Fin.natAdd (𝔇.q + 1) i : Fin 𝔇.N) : ℕ) < 𝔇.q + 1 := by
      simp only [Fin.val_natAdd]; omega
    simp only [Γp', Sum.elim_inl, ite_eq_right hlt, one_mul]
    have := Complex.norm_le_abs_re_add_abs_im (dec 𝔇 γ' (Fin.natAdd (𝔇.q + 1) i))
    have e1 : (dec 𝔇 γ' (Fin.natAdd (𝔇.q + 1) i)).re = γ' (Sum.inl (Fin.natAdd (𝔇.q + 1) i, false)) :=
      rfl
    have e2 : (dec 𝔇 γ' (Fin.natAdd (𝔇.q + 1) i)).im = γ' (Sum.inl (Fin.natAdd (𝔇.q + 1) i, true)) :=
      rfl
    rw [e1, e2] at this
    linarith
  have hBS : B ≤ ∑ p, Γp' 𝔇 m p (γ t p) * |γ' p| := by
    rw [sum_ι, hB]
    have hinr : Γp' 𝔇 m (Sum.inr true) (γ t (Sum.inr true)) * |γ' (Sum.inr true)| +
        Γp' 𝔇 m (Sum.inr false) (γ t (Sum.inr false)) * |γ' (Sum.inr false)| =
        |γ' (Sum.inr true)| + |γ' (Sum.inr false)| := by simp [Γp']
    rw [hinr]
    exact add_le_add (add_le_add (Finset.sum_le_sum fun j _ => hA j)
      (Finset.sum_le_sum fun i _ => hBw i)) hC
  calc |(κ * polyD 𝔇.U (y t) (dec 𝔇 γ')).re| ≤ ‖polyD 𝔇.U (y t) (dec 𝔇 γ')‖ := hP
    _ ≤ Real.sqrt (NQy 𝔇 (y t)) * B := sb
    _ ≤ ε / R * ∑ p, Γp' 𝔇 m p (γ t p) * |γ' p| :=
        mul_le_mul hsq hBS hB0 (div_nonneg (lt_of_le_of_lt (by positivity) hNQt).le hR.le)

end SemialgMoments.ArithVar.VarN.WKOS
