module

public import SemialgMoments.New.ArithVarNTrivHyp
public import SemialgMoments.New.ArithVarNLerayTube

/-!
# Homotopies of tubes with a pointwise cycle condition

A `FibFam` is a family of relative cycles of `(F_s, F_s ∩ D)` whose cycle condition is imposed
**separately for every `s`** (`FibFam.cycle`): the boundary faces of the cubes `Ψ_j(s, ·)` cancel
in pairs, or lie in `D`, but which faces cancel may depend on `s`.  So the faces of a chain swept
out by such a family need not cancel at the chain level.  This file shows that they still cancel
**in the period**, which is what is needed to compare tubes:

* `sum_integral_perDens_eq_zero` (the density lemma): if finitely many smooth cubes `Γ_λ` with
  coefficients `c_λ` cancel pointwise outside `D` (for every parameter `v`, the points `Γ_λ(v)`
  which are not in `D` carry total coefficient `0`), then `Σ c_λ ∫ Γ_λ^* ω_s = 0`.  Proof: on the
  dense open set of parameters `v` at which each of the finitely many closed sets
  `{Γ_λ = Γ_μ}`, `{z_i ∘ Γ_λ = 0}`, `{z_i ∘ Γ_λ = 1}` is either avoided or a neighbourhood, equal
  points have equal Jacobians and points of `D` have a Jacobian with a zero row, so the integrand
  vanishes there; by continuity it vanishes on the open cube.
* `faces_cancel`: the pointwise cancellation of the side faces of a `(q+2)`-chain from the
  chain-level cycle condition of each of its `q`-dimensional slices.
* `per_homotopy`: Stokes for a `(q+2)`-chain in `Y ∖ F_s`, periodic in its second variable, whose
  slices are relative cycles: the periods at `s` of its two ends agree.
-/

@[expose] public section
noncomputable section

open Filter Topology Metric Set MeasureTheory

namespace SemialgMoments.ArithVar.VarN

namespace FibLoc

open CubeDatum TrivChains LerayCalc

/-! ## The density lemma -/

section dense

variable (𝔇 : CubeDatum)

theorem perDens_congr {c c' : Cub (𝔇.q + 1) 𝔇.N} {x : Fin (𝔇.q + 1) → ℝ} (h : c =ᶠ[𝓝 x] c')
    (s : ℂ) : 𝔇.perDens c s x = 𝔇.perDens c' s x := by
  have hx : c x = c' x := h.self_of_nhds
  have hj : ∀ i, fderiv ℝ (fun x' => 𝔇.z (c x') i) x = fderiv ℝ (fun x' => 𝔇.z (c' x') i) x :=
    fun i => (h.fun_comp fun y => 𝔇.z y i).fderiv_eq
  simp only [CubeDatum.perDens, hx, hj]

theorem perDens_eq_zero_of_const {c : Cub (𝔇.q + 1) 𝔇.N} {x : Fin (𝔇.q + 1) → ℝ} (i : Fin (𝔇.q + 1))
    (a : ℂ) (h : ∀ᶠ x' in 𝓝 x, 𝔇.z (c x') i = a) (s : ℂ) : 𝔇.perDens c s x = 0 := by
  have hf : fderiv ℝ (fun x' => 𝔇.z (c x') i) x = 0 := by
    have h' : (fun x' => 𝔇.z (c x') i) =ᶠ[𝓝 x] fun _ => a := h
    rw [h'.fderiv_eq]
    exact fderiv_const_apply a
  unfold CubeDatum.perDens
  rw [Matrix.det_eq_zero_of_row_eq_zero i fun j => by simp [hf], mul_zero]

theorem continuousOn_perDens {c : Cub (𝔇.q + 1) 𝔇.N} (hc : ContDiff ℝ (⊤ : ℕ∞) c) (s : ℂ) :
    ContinuousOn (fun x => 𝔇.perDens c s x) {x | MvPolynomial.eval (c x) 𝔇.U ≠ s} := by
  have e : (fun x => 𝔇.perDens c s x) = fun x => (s - TrivPer.uc 𝔇 c x)⁻¹ * TrivPer.Ac 𝔇 c x :=
    funext fun x => TrivPer.perDens_eq c s x
  rw [e]
  refine ContinuousOn.mul ?_ (TrivPer.continuous_Ac hc).continuousOn
  refine (continuous_const.sub (TrivPer.continuous_uc hc)).continuousOn.inv₀ fun x hx => ?_
  exact sub_ne_zero.2 (Ne.symm hx)

/-- **The density lemma.** -/
theorem sum_integral_perDens_eq_zero {Λ : Type*} [Fintype Λ] (c : Λ → ℤ)
    (Γ : Λ → Cub (𝔇.q + 1) 𝔇.N) (hΓ : ∀ l, ContDiff ℝ (⊤ : ℕ∞) (Γ l)) (s : ℂ)
    (hU : ∀ l, ∀ x ∈ cube (𝔇.q + 1), MvPolynomial.eval (Γ l x) 𝔇.U ≠ s)
    (hcan : ∀ x ∈ cube (𝔇.q + 1), ∀ y ∉ 𝔇.D, ∑ l, (if Γ l x = y then c l else 0) = 0) :
    ∑ l, (c l : ℂ) * ∫ x in cube (𝔇.q + 1), 𝔇.perDens (Γ l) s x = 0 := by
  classical
  set O : Set (Fin (𝔇.q + 1) → ℝ) := {x | ∀ l, MvPolynomial.eval (Γ l x) 𝔇.U ≠ s} with hO
  have hcO : cube (𝔇.q + 1) ⊆ O := fun x hx l => hU l x hx
  have hOo : IsOpen O := by
    have : O = ⋂ l, {x | MvPolynomial.eval (Γ l x) 𝔇.U ≠ s} := by ext; simp [hO]
    rw [this]
    exact isOpen_iInter_of_finite fun l =>
      isOpen_ne_fun ((MvPolynomial.continuous_eval _).comp (hΓ l).continuous) continuous_const
  set h : (Fin (𝔇.q + 1) → ℝ) → ℂ := fun x => ∑ l, (c l : ℂ) * 𝔇.perDens (Γ l) s x with hh
  have hcont : ContinuousOn h O := by
    refine continuousOn_finsetSum _ fun l _ => continuousOn_const.mul ?_
    exact (continuousOn_perDens 𝔇 (hΓ l) s).mono fun x hx => hx l
  have hint : ∀ l, IntegrableOn (fun x => 𝔇.perDens (Γ l) s x) (cube (𝔇.q + 1)) := fun l =>
    ((continuousOn_perDens 𝔇 (hΓ l) s).mono fun x hx => hU l x hx).integrableOn_compact
      isCompact_Icc
  have hsum : ∑ l, (c l : ℂ) * ∫ x in cube (𝔇.q + 1), 𝔇.perDens (Γ l) s x =
      ∫ x in cube (𝔇.q + 1), h x := by
    rw [integral_finsetSum _ fun l _ => (hint l).const_mul _]
    refine Finset.sum_congr rfl fun l _ => (integral_const_mul _ _).symm
  rw [hsum]
  -- the good set
  set A : Λ × Λ → Set (Fin (𝔇.q + 1) → ℝ) := fun p => {x | Γ p.1 x = Γ p.2 x} with hA
  set B : Λ × Fin (𝔇.q + 1) × Bool → Set (Fin (𝔇.q + 1) → ℝ) :=
    fun p => {x | 𝔇.z (Γ p.1 x) p.2.1 = ev p.2.2} with hB
  have hAc : ∀ p, IsClosed (A p) := fun p => isClosed_eq (hΓ p.1).continuous (hΓ p.2).continuous
  have hBc : ∀ p, IsClosed (B p) := fun p =>
    isClosed_eq ((continuous_apply _).comp (hΓ p.1).continuous) continuous_const
  set G : Set (Fin (𝔇.q + 1) → ℝ) :=
    (⋂ p, (frontier (A p))ᶜ) ∩ ⋂ p, (frontier (B p))ᶜ with hG
  have hdense : ∀ {S : Set (Fin (𝔇.q + 1) → ℝ)}, IsClosed S → Dense (frontier S)ᶜ := fun hS =>
    interior_eq_empty_iff_dense_compl.1 (interior_frontier hS)
  have hGd : Dense G := by
    have h1 : Dense (⋂ p, (frontier (A p))ᶜ) :=
      dense_iInter_of_isOpen (fun p => isClosed_frontier.isOpen_compl) fun p => hdense (hAc p)
    have h2 : Dense (⋂ p, (frontier (B p))ᶜ) :=
      dense_iInter_of_isOpen (fun p => isClosed_frontier.isOpen_compl) fun p => hdense (hBc p)
    exact h1.inter_of_isOpen_left h2
      (isOpen_iInter_of_finite fun p => isClosed_frontier.isOpen_compl)
  have hint_of : ∀ {S : Set (Fin (𝔇.q + 1) → ℝ)} {x}, x ∈ S → x ∉ frontier S → S ∈ 𝓝 x := by
    intro S x hxS hxf
    rw [← mem_interior_iff_mem_nhds]
    by_contra hni
    exact hxf ⟨subset_closure hxS, hni⟩
  -- the integrand vanishes on the good set
  have hzero : ∀ x ∈ G ∩ LerayTube.oCube (𝔇.q + 1), h x = 0 := by
    rintro x ⟨⟨hxA, hxB⟩, hxo⟩
    have hxA' : ∀ p, x ∈ A p → A p ∈ 𝓝 x := fun p hp => hint_of hp (mem_iInter.1 hxA p)
    have hxB' : ∀ p, x ∈ B p → B p ∈ 𝓝 x := fun p hp => hint_of hp (mem_iInter.1 hxB p)
    -- equal points have equal densities
    have heq : ∀ l l', Γ l x = Γ l' x → 𝔇.perDens (Γ l) s x = 𝔇.perDens (Γ l') s x :=
      fun l l' he => perDens_congr 𝔇 (hxA' (l, l') he) s
    -- points of `D` have density zero
    have hD : ∀ l, Γ l x ∈ 𝔇.D → 𝔇.perDens (Γ l) s x = 0 := by
      rintro l ⟨-, i, hi⟩
      have hb : ∃ b : Bool, 𝔇.z (Γ l x) i = ev b := by
        rcases hi with hi | hi
        · exact ⟨false, by simp [ev, hi]⟩
        · exact ⟨true, by simp [ev, hi]⟩
      obtain ⟨b, hb⟩ := hb
      exact perDens_eq_zero_of_const 𝔇 i (ev b) (hxB' (l, i, b) hb) s
    simp only [hh]
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ.image fun l => Γ l x)
      (g := fun l => Γ l x) (fun l _ => Finset.mem_image_of_mem _ (Finset.mem_univ l))]
    refine Finset.sum_eq_zero fun y hy => ?_
    by_cases hyD : y ∈ 𝔇.D
    · refine Finset.sum_eq_zero fun l hl => ?_
      have hl' : Γ l x = y := (Finset.mem_filter.1 hl).2
      rw [hD l (by rw [hl']; exact hyD), mul_zero]
    · obtain ⟨l₀, -, hl₀⟩ := Finset.mem_image.1 hy
      have hc : ∑ l ∈ Finset.univ.filter (fun l => Γ l x = y), (c l : ℂ) = 0 := by
        have := hcan x (LerayTube.oCube_subset _ hxo) y hyD
        rw [← Finset.sum_filter] at this
        exact_mod_cast this
      calc ∑ l ∈ Finset.univ.filter (fun l => Γ l x = y), (c l : ℂ) * 𝔇.perDens (Γ l) s x
          = ∑ l ∈ Finset.univ.filter (fun l => Γ l x = y),
              (c l : ℂ) * 𝔇.perDens (Γ l₀) s x := by
            refine Finset.sum_congr rfl fun l hl => ?_
            rw [heq l l₀ ((Finset.mem_filter.1 hl).2.trans hl₀.symm)]
        _ = 0 := by rw [← Finset.sum_mul, hc, zero_mul]
  -- hence on the open cube
  have hoO : LerayTube.oCube (𝔇.q + 1) ⊆ O := (LerayTube.oCube_subset _).trans hcO
  have hEq : EqOn h 0 (LerayTube.oCube (𝔇.q + 1)) := by
    refine Set.EqOn.of_subset_closure (s := G ∩ LerayTube.oCube (𝔇.q + 1)) hzero
      (hcont.mono hoO) continuousOn_const inter_subset_right ?_
    have := hGd.open_subset_closure_inter (LerayTube.isOpen_oCube (𝔇.q + 1))
    refine this.trans (closure_mono ?_)
    rintro x ⟨h1, h2⟩
    exact ⟨h2, h1⟩
  rw [LerayTube.setIntegral_cube_congr (g := fun _ => (0 : ℂ)) fun v hv => hEq hv]
  simp

end dense

/-! ## Pointwise cancellation of the side faces -/

/-- Counting the cubes of a chain through a point `y` at the parameter `x`. -/
def evPt {q N : ℕ} (x : Fin q → ℝ) (y : Fin N → ℂ) : Chain q N →+ ℤ :=
  Finsupp.liftAddHom fun c => if c x = y then AddMonoidHom.id ℤ else 0

theorem evPt_single {q N : ℕ} (x : Fin q → ℝ) (y : Fin N → ℂ) (c : Cub q N) (n : ℤ) :
    evPt x y (Finsupp.single c n) = if c x = y then n else 0 := by
  simp only [evPt, Finsupp.liftAddHom_apply_single]
  split_ifs <;> rfl

theorem evPt_eq_zero {q N : ℕ} {Z : Chain q N} {S : Set (Fin N → ℂ)} (hZ : SuppIn Z S)
    {x : Fin q → ℝ} (hx : x ∈ cube q) {y : Fin N → ℂ} (hy : y ∉ S) : evPt x y Z = 0 := by
  rw [evPt, Finsupp.liftAddHom_apply, Finsupp.sum]
  refine Finset.sum_eq_zero fun c hc => ?_
  have : c x ≠ y := fun h => hy (h ▸ (hZ c hc).2 x hx)
  simp [this]

/-- The slice of a `(q+2)`-cube at the first two parameters `(t, θ)`. -/
def slice2 {q N : ℕ} (G : Cub (q + 2) N) (t θ : ℝ) : Cub q N :=
  fun x => G (Fin.cons t (Fin.cons θ x))

theorem face_slice2 {q N : ℕ} (G : Cub (q + 3) N) (i : Fin (q + 1)) (e : ℝ)
    (v : Fin (q + 2) → ℝ) :
    face i.succ.succ e G v = face i e (slice2 G (v 0) (Fin.tail v 0)) (Fin.tail (Fin.tail v)) := by
  simp only [face, slice2]
  conv_lhs => rw [← Fin.cons_self_tail v, ← Fin.cons_self_tail (Fin.tail v)]
  rw [Fin.insertNth_succ_cons, Fin.insertNth_succ_cons]

/-- **Pointwise cancellation of the side faces** from the cycle condition of every slice. -/
theorem faces_cancel {q N m : ℕ} (n : Fin m → ℤ) (G : Fin m → Cub (q + 2) N)
    (S : Set (Fin N → ℂ))
    (hcyc : ∀ t ∈ Icc (0 : ℝ) 1, ∀ θ ∈ Icc (0 : ℝ) 1,
      RelCycle q (∑ j, n j • Finsupp.single (slice2 (G j) t θ) 1) S) :
    ∀ v ∈ cube (q + 1), ∀ y ∉ S, ∑ l : Fin m × Fin q × Bool,
      (if face l.2.1.succ.succ (ev l.2.2) (G l.1) v = y then
        n l.1 * ((-1) ^ (l.2.1 : ℕ) * sg l.2.2) else 0) = 0 := by
  cases q with
  | zero => intro v _ y _; simp
  | succ q =>
    intro v hv y hy
    have hv0 : v 0 ∈ Icc (0 : ℝ) 1 := ⟨hv.1 0, hv.2 0⟩
    have hv1 : Fin.tail v 0 ∈ Icc (0 : ℝ) 1 := ⟨hv.1 _, hv.2 _⟩
    have hx : Fin.tail (Fin.tail v) ∈ cube q := ⟨fun i => hv.1 _, fun i => hv.2 _⟩
    have hc : SuppIn (bdry (∑ j, n j • Finsupp.single (slice2 (G j) (v 0) (Fin.tail v 0)) 1)) S :=
      hcyc _ hv0 _ hv1
    have key := evPt_eq_zero hc hx hy
    rw [map_sum, map_sum] at key
    rw [Fintype.sum_prod_type]
    refine (Finset.sum_congr rfl fun j _ => ?_).trans key
    simp only [map_zsmul, bdry_single', one_smul, bdryCube_eq_sum, map_sum, evPt_single,
      smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [face_slice2]
    split_ifs <;> ring

/-! ## Homotopies -/

section homotopy

variable (𝔇 : CubeDatum)

theorem per_chain {m : ℕ} (n : Fin m → ℤ) (c : Fin m → Cub (𝔇.q + 1) 𝔇.N) (s : ℂ) :
    𝔇.per (∑ j, n j • Finsupp.single (c j) 1) s =
      ∑ j, (n j : ℂ) * ∫ x in cube (𝔇.q + 1), 𝔇.perDens (c j) s x := by
  rw [per_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [per_zsmul, per_single, Int.cast_one, one_mul]

theorem support_chain_subset {q N m : ℕ} (n : Fin m → ℤ) (c : Fin m → Cub q N) {d : Cub q N}
    (hd : d ∈ (∑ j, n j • Finsupp.single (c j) (1 : ℤ)).support) : ∃ j, d = c j := by
  classical
  obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum hd)
  have := Finsupp.support_smul hj
  rw [Finsupp.support_single _ one_ne_zero, Finset.mem_singleton] at this
  exact ⟨j, this⟩

/-- **Homotopy invariance of periods.**  For a `(q+2)`-chain in `Y ∖ F_s`, periodic in the second
variable, whose `(t, θ)`-slices are relative cycles of `(·, D)`, the periods at `s` of the two
ends `t = 0`, `t = 1` agree. -/
theorem per_homotopy {m : ℕ} (n : Fin m → ℤ) (G : Fin m → Cub (𝔇.q + 2) 𝔇.N)
    (hG : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (G j)) (s : ℂ)
    (hY : ∀ j, ∀ v ∈ cube (𝔇.q + 2), G j v ∈ 𝔇.Y ∧ MvPolynomial.eval (G j v) 𝔇.U ≠ s)
    (hθ : ∀ j, face 1 0 (G j) = face 1 1 (G j))
    (hcyc : ∀ t ∈ Icc (0 : ℝ) 1, ∀ θ ∈ Icc (0 : ℝ) 1,
      RelCycle 𝔇.q (∑ j, n j • Finsupp.single (slice2 (G j) t θ) 1) 𝔇.D) :
    𝔇.per (∑ j, n j • Finsupp.single (face 0 0 (G j)) 1) s =
      𝔇.per (∑ j, n j • Finsupp.single (face 0 1 (G j)) 1) s := by
  set I : Cub (𝔇.q + 1) 𝔇.N → ℂ := fun c => ∫ x in cube (𝔇.q + 1), 𝔇.perDens c s x with hI
  have hS := LerayStokes.per_bdry_eq_zero 𝔇 (∑ j, n j • Finsupp.single (G j) 1) s
    fun c hc => by
      obtain ⟨j, rfl⟩ := support_chain_subset n G hc
      exact ⟨hG j, hY j⟩
  have hb : bdry (∑ j, n j • Finsupp.single (G j) (1 : ℤ)) = ∑ j, n j • bdryCube (G j) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_zsmul, bdry_single', one_smul]
  rw [hb, per_sum] at hS
  have hj : ∀ j, 𝔇.per (n j • bdryCube (G j)) s = (n j : ℂ) * ((I (face 0 0 (G j)) -
      I (face 0 1 (G j))) + ∑ l : Fin 𝔇.q × Bool,
        (((-1) ^ (l.1 : ℕ) * sg l.2 : ℤ) : ℂ) * I (face l.1.succ.succ (ev l.2) (G j))) := by
    intro j
    have hθ' : face (Fin.succ 0) 0 (G j) = face (Fin.succ 0) 1 (G j) := hθ j
    rw [per_zsmul, LerayStokes.per_bdryCube, Fin.sum_univ_succ, Fin.sum_univ_succ, hθ']
    congr 1
    simp only [Fin.val_zero, pow_zero, one_mul, sub_self, mul_zero, zero_add,
      Fintype.sum_prod_type, Fintype.sum_bool]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Fin.val_succ, sg, ev, hI]
    norm_num
    ring
  rw [Finset.sum_congr rfl fun j _ => hj j] at hS
  have hfaces := sum_integral_perDens_eq_zero 𝔇
    (fun l : Fin m × Fin 𝔇.q × Bool => n l.1 * ((-1) ^ (l.2.1 : ℕ) * sg l.2.2))
    (fun l => face l.2.1.succ.succ (ev l.2.2) (G l.1))
    (fun l => contDiff_face (hG l.1) _ _) s
    (fun l x hx => (hY l.1 _ (insertNth_mem_cube _ (ev_mem _) hx)).2)
    (faces_cancel n G 𝔇.D hcyc)
  have hfaces' : ∑ j, ∑ l : Fin 𝔇.q × Bool,
      ((n j * ((-1) ^ (l.1 : ℕ) * sg l.2) : ℤ) : ℂ) * I (face l.1.succ.succ (ev l.2) (G j)) = 0 := by
    rw [Fintype.sum_prod_type] at hfaces; exact hfaces
  have hX : ∑ j, (n j : ℂ) * (I (face 0 0 (G j)) - I (face 0 1 (G j))) =
      (∑ j, (n j : ℂ) * ((I (face 0 0 (G j)) - I (face 0 1 (G j))) + ∑ l : Fin 𝔇.q × Bool,
        (((-1) ^ (l.1 : ℕ) * sg l.2 : ℤ) : ℂ) * I (face l.1.succ.succ (ev l.2) (G j)))) -
      ∑ j, ∑ l : Fin 𝔇.q × Bool,
        ((n j * ((-1) ^ (l.1 : ℕ) * sg l.2) : ℤ) : ℂ) * I (face l.1.succ.succ (ev l.2) (G j)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_add, Finset.mul_sum, add_sub_assoc, ← Finset.sum_sub_distrib]
    have : ∀ l : Fin 𝔇.q × Bool,
        (n j : ℂ) * ((((-1) ^ (l.1 : ℕ) * sg l.2 : ℤ) : ℂ) * I (face l.1.succ.succ (ev l.2) (G j))) -
        ((n j * ((-1) ^ (l.1 : ℕ) * sg l.2) : ℤ) : ℂ) * I (face l.1.succ.succ (ev l.2) (G j)) = 0 :=
      fun l => by push_cast; ring
    rw [Finset.sum_congr rfl fun l _ => this l, Finset.sum_const_zero, add_zero]
  rw [hS, hfaces', sub_zero] at hX
  rw [per_chain, per_chain, ← sub_eq_zero, ← Finset.sum_sub_distrib, ← hX]
  exact Finset.sum_congr rfl fun j _ => (mul_sub _ _ _).symm

end homotopy

end FibLoc

end SemialgMoments.ArithVar.VarN
