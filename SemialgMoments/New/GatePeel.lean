module

public import Problem26.ThmZ.Main
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Hadamard's division lemma for Gate functions

For a Gate (Nash) function `f` on the closed cube and a coordinate `j`, the divided difference
`(f(y) - f(y|_{y_j = 0})) / y_j` extends to a Gate function on the closed cube (`gate_peel`).
This is the regularity input of the variable count in the filtered principal parts lemma: it lets a
Taylor monomial be split off in one variable without leaving the class of units.
-/

@[expose] public section
noncomputable section

namespace SemialgMoments

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Rect
open OAI.NumberTheory.Transcendence.PolyImplicit
open Set Filter Topology MvPolynomial
open scoped ContDiff

variable {N : ℕ}

/-- The divided difference of a Gate function in one variable extends continuously to the
closed cube. -/
theorem gate_slope {f : BoxSpace N → ℝ} (hf : Gate f) (j : Fin N) :
    ∃ ψ : BoxSpace N → ℝ, ContinuousOn ψ tile ∧
      ∀ y ∈ tile, f y = f (Function.update y j 0) + y j * ψ y := by
  classical
  obtain ⟨S, i, rfl⟩ := hf.system
  obtain ⟨G, he, t, ht, hst, hG, _⟩ := exists_extend compact_tile S.cont S.sol
  set g : BoxSpace N → ℝ := fun x => G x i with hg_def
  have hg : ContDiffOn ℝ ω g t := contDiffOn_pi.mp hG i
  have hfg : ∀ x ∈ tile, S.y x i = g x := fun x hx => congrFun (he hx) i
  set D : BoxSpace N → ℝ := fun x => fderiv ℝ g x (Pi.single j 1) with hD_def
  have hD : ContinuousOn D t :=
    (hg.continuousOn_fderiv_of_isOpen ht (by simp)).clm_apply continuousOn_const
  have hupd : ∀ y ∈ (tile : Set (BoxSpace N)), ∀ s ∈ Icc (0:ℝ) 1, Function.update y j s ∈ tile := by
    intro y hy s hs
    rw [mem_tile] at hy ⊢
    intro k
    by_cases hk : k = j
    · subst hk; simpa using hs
    · simpa [Function.update_of_ne hk] using hy k
  have hgc : ContinuousOn g tile := hg.continuousOn.mono hst
  refine ⟨fun y => if y j = 0 then D y else (g y - g (Function.update y j 0)) / y j, ?_, ?_⟩
  · intro p hp
    by_cases hpj : p j = 0
    · rw [Metric.continuousWithinAt_iff]
      intro ε hε
      have hDp : ContinuousAt D p := hD.continuousAt (ht.mem_nhds (hst hp))
      obtain ⟨δ, hδ, hδD⟩ := Metric.continuousAt_iff.mp hDp ε hε
      refine ⟨δ, hδ, fun y hy hyp => ?_⟩
      simp only [hpj, ite_true]
      by_cases hyj : y j = 0
      · simp only [hyj, ite_true]; exact hδD hyp
      · simp only [hyj, ite_false]
        have hy0 : 0 < y j := lt_of_le_of_ne ((mem_tile.mp hy j).1) (Ne.symm hyj)
        have hy1 : y j ≤ 1 := (mem_tile.mp hy j).2
        have hder : ∀ s ∈ Icc (0:ℝ) (y j),
            HasDerivAt (fun s => g (Function.update y j s)) (D (Function.update y j s)) s := by
          intro s hs
          have hmem := hupd y hy s ⟨hs.1, hs.2.trans hy1⟩
          have hd : DifferentiableAt ℝ g (Function.update y j s) :=
            (hg.contDiffAt (ht.mem_nhds (hst hmem))).differentiableAt (by simp)
          exact hd.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_update y j s)
        obtain ⟨c, hc, hce⟩ := exists_hasDerivAt_eq_slope
          (fun s => g (Function.update y j s)) (fun s => D (Function.update y j s)) hy0
          (fun s hs => (hder s hs).continuousAt.continuousWithinAt)
          (fun s hs => hder s (Ioo_subset_Icc_self hs))
        simp only [Function.update_eq_self, sub_zero] at hce
        rw [← hce]
        apply hδD
        refine lt_of_le_of_lt ?_ hyp
        rw [dist_pi_le_iff dist_nonneg]
        intro k
        by_cases hk : k = j
        · subst hk
          have h1 : dist (y k) (p k) ≤ dist y p := dist_le_pi_dist y p k
          rw [Function.update_self, Real.dist_eq, hpj, sub_zero, abs_of_pos hc.1]
          rw [Real.dist_eq, hpj, sub_zero, abs_of_pos hy0] at h1
          exact hc.2.le.trans h1
        · rw [Function.update_of_ne hk]; exact dist_le_pi_dist y p k
    · have hq : ContinuousWithinAt
          (fun y : BoxSpace N => (g y - g (Function.update y j 0)) / y j) tile p := by
        refine ContinuousWithinAt.div ((hgc p hp).sub ?_)
          (continuous_apply j).continuousWithinAt hpj
        have hcu : Continuous (fun y : BoxSpace N => Function.update y j (0:ℝ)) :=
          continuous_id.update j continuous_const
        exact (hgc.comp hcu.continuousOn
          (fun y hy => hupd y hy 0 ⟨le_rfl, zero_le_one⟩)) p hp
      refine hq.congr_of_eventuallyEq ?_ (by simp [hpj])
      have : ∀ᶠ y in 𝓝[tile] p, y j ≠ 0 :=
        ((continuous_apply j).continuousAt.eventually_ne hpj).filter_mono nhdsWithin_le_nhds
      filter_upwards [this] with y hy
      simp [hy]
  · intro y hy
    by_cases hyj : y j = 0
    · have : Function.update y j 0 = y := by rw [← hyj, Function.update_eq_self]
      simp [hyj, this]
    · simp only [hyj, ite_false]
      rw [hfg y hy, hfg _ (hupd y hy 0 ⟨le_rfl, zero_le_one⟩)]
      field_simp
      ring

/-- If two substitutions agree modulo `T`, so do the substituted polynomials. -/
theorem dvd_bind₁_sub {σ τ : Type*} (T : MvPolynomial τ ℚ) (u v : σ → MvPolynomial τ ℚ)
    (h : ∀ o, T ∣ u o - v o) (P : MvPolynomial σ ℚ) : T ∣ bind₁ u P - bind₁ v P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq =>
    have : bind₁ u (p + q) - bind₁ v (p + q) =
        (bind₁ u p - bind₁ v p) + (bind₁ u q - bind₁ v q) := by
      simp only [map_add]; ring
    rw [this]; exact dvd_add hp hq
  | mul_X p o hp =>
    have : bind₁ u (p * X o) - bind₁ v (p * X o) =
        (bind₁ u p - bind₁ v p) * u o + bind₁ v p * (u o - v o) := by
      simp only [map_mul, bind₁_X_right]; ring
    rw [this]; exact dvd_add (hp.mul_right _) ((h o).mul_left _)

/-- A polynomial in continuous functions is continuous. -/
theorem continuousOn_aeval {κ X : Type*} [TopologicalSpace X] (p : MvPolynomial κ ℚ)
    {v : X → κ → ℝ} {s : Set X} (h : ∀ k, ContinuousOn (fun x => v x k) s) :
    ContinuousOn (fun x => aeval (v x) p) s := by
  induction p using MvPolynomial.induction_on with
  | C c => simpa using continuousOn_const
  | add p q hp hq =>
    simp only [map_add]; exact hp.add hq
  | mul_X p o hp =>
    simp only [map_mul, aeval_X]; exact hp.mul (h o)

/-- **Hadamard's lemma on the closed cube for Gate (Nash) functions.** -/
theorem gate_peel {f : BoxSpace N → ℝ} (hf : Gate f) (j : Fin N) :
    ∃ ψ : BoxSpace N → ℝ, Gate ψ ∧
      ∀ y ∈ tile, f y = f (Function.update y j 0) + y j * ψ y := by
  classical
  induction hf with
  | coord i =>
    by_cases h : i = j
    · subst h; exact ⟨fun _ => 1, Gate.one, fun y _ => by simp⟩
    · exact ⟨fun _ => 0, Gate.zero, fun y _ => by simp [Function.update_of_ne h]⟩
  | @root f ι _ a ha hc P hs ih =>
    choose α hα hαe using ih
    have hfG : Gate f := Gate.root a ha hc P hs
    obtain ⟨ψ, hψc, hψ⟩ := gate_slope hfG j
    set σ₀ : BoxSpace N → BoxSpace N := fun y => Function.update y j 0 with hσ₀
    have hσt : MapsTo σ₀ (tile : Set (BoxSpace N)) tile := by
      intro y hy
      rw [mem_tile] at hy ⊢
      intro k
      by_cases hk : k = j
      · subst hk; simp [σ₀]
      · simpa [σ₀, Function.update_of_ne hk] using hy k
    have hσg : ∀ k, Gate (fun x : BoxSpace N => σ₀ x k) := by
      intro k
      by_cases hk : k = j
      · subst hk
        have : (fun x : BoxSpace N => σ₀ x k) = fun _ => 0 := by funext x; simp [σ₀]
        rw [this]; exact Gate.zero
      · have : (fun x : BoxSpace N => σ₀ x k) = fun x => x k := by
          funext x; simp [σ₀, Function.update_of_ne hk]
        rw [this]; exact Gate.coord k
    let b : Bool ⊕ (ι ⊕ ι) → BoxSpace N → ℝ := fun k =>
      match k with
      | .inl false => fun y => y j
      | .inl true => f ∘ σ₀
      | .inr (.inl i) => a i ∘ σ₀
      | .inr (.inr i) => α i
    have hb : ∀ k, Gate (b k) := by
      rintro ((_ | _) | (i | i))
      · exact Gate.coord j
      · exact hfG.comp hσg hσt
      · exact (ha i).comp hσg hσt
      · exact hα i
    let T : MvPolynomial (Option (Bool ⊕ (ι ⊕ ι))) ℚ := X (some (.inl false))
    let u : Option ι → MvPolynomial (Option (Bool ⊕ (ι ⊕ ι))) ℚ := fun o =>
      o.elim (X (some (.inl true)) + T * X none)
        (fun i => X (some (.inr (.inl i))) + T * X (some (.inr (.inr i))))
    let v : Option ι → MvPolynomial (Option (Bool ⊕ (ι ⊕ ι))) ℚ := fun o =>
      o.elim (X (some (.inl true))) (fun i => X (some (.inr (.inl i))))
    obtain ⟨Q, hQ⟩ := dvd_bind₁_sub T u v (by rintro (_ | i) <;> simp [u, v]) P
    let val : BoxSpace N → ℝ → Option (Bool ⊕ (ι ⊕ ι)) → ℝ :=
      fun x z o => o.elim z (fun k => b k x)
    let g : BoxSpace N → ℝ → ℝ := fun x y => aeval (fun o : Option ι => o.elim y (fun i => a i x)) P
    let gP : BoxSpace N → ℝ → ℝ := fun x y =>
      aeval (fun o : Option ι => o.elim y (fun i => a i x)) (pderiv none P)
    have key1 : ∀ x ∈ (tile : Set (BoxSpace N)), ∀ z : ℝ,
        x j * aeval (val x z) Q = g x (f (σ₀ x) + x j * z) := by
      intro x hx z
      have h := congrArg (aeval (val x z)) hQ
      rw [map_sub, map_mul, aeval_bind₁, aeval_bind₁] at h
      have e1 : (fun o => aeval (val x z) (u o)) =
          fun o : Option ι => o.elim (f (σ₀ x) + x j * z) (fun i => a i x) := by
        funext o
        cases o with
        | none => simp [u, val, T, b]
        | some i => simp [u, val, T, b, hαe i x hx, σ₀]
      have e2 : (fun o => aeval (val x z) (v o)) =
          fun o : Option ι => o.elim (f (σ₀ x)) (fun i => a i (σ₀ x)) := by
        funext o
        cases o with
        | none => simp [v, val, b]
        | some i => simp [v, val, b]
      have h0 : aeval (fun o : Option ι => o.elim (f (σ₀ x)) (fun i => a i (σ₀ x))) P = 0 :=
        (hs (σ₀ x) (hσt hx)).1
      rw [e1, e2, h0, sub_zero] at h
      simpa [T, val, b, g] using h.symm
    have hdQ : ∀ (x : BoxSpace N) (z : ℝ),
        HasDerivAt (fun z => aeval (val x z) Q) (aeval (val x z) (pderiv none Q)) z := by
      intro x z
      have h := hasDerivAt_aeval_update (K := ℝ) Q (val x z) none
      have e : ∀ y : ℝ, Function.update (val x z) none y = val x y := by
        intro y; funext o; cases o <;> simp [val]
      simpa [e, val] using h
    have hdP : ∀ (x : BoxSpace N) (y : ℝ), HasDerivAt (g x) (gP x y) y := by
      intro x y
      have h := hasDerivAt_aeval_update (K := ℝ) P
        (fun o : Option ι => o.elim y (fun i => a i x)) none
      have e : ∀ y' : ℝ, Function.update (fun o : Option ι => o.elim y (fun i => a i x)) none y' =
          fun o : Option ι => o.elim y' (fun i => a i x) := by
        intro y'; funext o; cases o <;> simp
      simpa [e, g, gP] using h
    have key2 : ∀ x ∈ (tile : Set (BoxSpace N)), ∀ z : ℝ,
        x j * aeval (val x z) (pderiv none Q) = gP x (f (σ₀ x) + x j * z) * x j := by
      intro x hx z
      have h1 : HasDerivAt (fun z => x j * aeval (val x z) Q)
          (x j * aeval (val x z) (pderiv none Q)) z := (hdQ x z).const_mul _
      have h2 : HasDerivAt (fun z : ℝ => f (σ₀ x) + x j * z) (x j) z := by
        simpa using ((hasDerivAt_id z).const_mul (x j)).const_add (f (σ₀ x))
      have h3 : HasDerivAt (fun z => g x (f (σ₀ x) + x j * z))
          (gP x (f (σ₀ x) + x j * z) * x j) z :=
        (hdP x _).comp z h2
      have : (fun z => x j * aeval (val x z) Q) = fun z => g x (f (σ₀ x) + x j * z) :=
        funext (key1 x hx)
      rw [this] at h1
      exact h1.unique h3
    have hvalc : ∀ o, ContinuousOn (fun x => val x (ψ x) o) tile := by
      intro o
      cases o with
      | none => simpa [val] using hψc
      | some k => simpa [val] using (hb k).cont
    have hac : ∀ o : Option ι, ContinuousOn
        (fun x => (fun o : Option ι => o.elim (f x) (fun i => a i x)) o) tile := by
      intro o
      cases o with
      | none => simpa using hc
      | some i => simpa using (ha i).cont
    have E1 : ∀ x ∈ (tile : Set (BoxSpace N)), aeval (val x (ψ x)) Q = 0 := by
      refine from_box (p := fun r : ℝ => r = 0) (continuousOn_aeval Q hvalc)
        isClosed_singleton ?_
      intro x hx
      have hxt := box_tile hx
      have h := key1 x hxt (ψ x)
      rw [← hψ x hxt] at h
      have h0 : g x (f x) = 0 := (hs x hxt).1
      rw [h0] at h
      exact (mul_eq_zero.mp h).resolve_left (box_pos hx j).ne'
    have E2 : ∀ x ∈ (tile : Set (BoxSpace N)),
        aeval (val x (ψ x)) (pderiv none Q) - gP x (f x) = 0 := by
      refine from_box (p := fun r : ℝ => r = 0)
        ((continuousOn_aeval (pderiv none Q) hvalc).sub
          (continuousOn_aeval (pderiv none P) hac)) isClosed_singleton ?_
      intro x hx
      have hxt := box_tile hx
      have h := key2 x hxt (ψ x)
      rw [← hψ x hxt, mul_comm (gP x (f x))] at h
      have := mul_left_cancel₀ (box_pos hx j).ne' h
      simp only [this, sub_self]
    refine ⟨ψ, Gate.root b hb hψc Q fun x hx => ⟨E1 x hx, ?_⟩, hψ⟩
    have hd : deriv (fun y : ℝ => aeval (fun i : Option (Bool ⊕ (ι ⊕ ι)) =>
        i.elim y (fun k => b k x)) Q) (ψ x) = gP x (f x) := by
      rw [← sub_eq_zero.mp (E2 x hx)]
      exact (hdQ x (ψ x)).deriv
    rw [hd, ← (hdP x (f x)).deriv]
    exact (hs x hx).2

end SemialgMoments

end
end
