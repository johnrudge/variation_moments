module

public import SemialgMoments.Families.TubeMV4

/-!
# The tube argument, V: the Mayer–Vietoris step

**`tube_core`**: a near cycle `W` (cubes near `F_s`, each in `D` or in the annulus
`ρ/2 < |U - s| < ρ`) is tube-equivalent to `Ap(X) - Am(X)` (upper arc minus lower arc over `X`) for a
relative cycle `X` of `(F_s, D)`.

Proof: split the annulus cubes `Wa = V₁ + V₂` (avoiding the positive, resp. negative, real axis).
The sector homotopies `K₁, K₂` give `V₁ ~ K₁(J)`, `V₂ ~ -K₂(J)` with `J` the interface. `J` splits
into `J⁺` (above the axis) and `J⁻` (below); the squares `Qp, Qm` give `K₁ - K₂ ~ Ap ∘ P` on `J⁺` and
`~ Am ∘ P` on `J⁻`. Finally `P J⁺ + P J⁻ = ∂(P V₁) - P D₁` turns `Am(P J⁻)` into `-Am(P J⁺)`.
-/

@[expose] public section
noncomputable section

open Set Filter Topology Metric Complex
open scoped Classical

namespace SemialgMoments.ArithVar.VarN.TubeOps

open CubeDatum TrivChains LerayCalc

variable {𝔇 : CubeDatum} {s : ℂ}

/-- The cutoffs exist. -/
theorem exists_cut {C : Set ℂ} (hC : IsCompact C) (hCs : C ⊆ slitPlane) :
    ∃ Ct : Cut, ∀ w ∈ C, Ct.χ w = 1 := by
  obtain ⟨χ, hχ, ⟨O, -, hCO, hO⟩, Cl, -, hCl, hz⟩ :=
    FibStokesSA.exists_cutoff hC isOpen_slitPlane hCs
  exact ⟨⟨χ, hχ, fun w hw => hz w fun h => hw (hCl h)⟩, fun w hw => hO w (hCO hw)⟩

/-- Face points are cube points. -/
theorem face_point {m N : ℕ} {V : Chain (m + 1) N} {c' : Cub m N} (hc' : c' ∈ (bdry V).support)
    {x : Fin m → ℝ} (hx : x ∈ cube m) : ∃ c ∈ V.support, ∃ x' ∈ cube (m + 1), c' x = c x' := by
  obtain ⟨c, hc, i, b, rfl⟩ := mem_support_bdry hc'
  obtain ⟨x', hx', e⟩ := mem_image_of_face (c := c) (i := i) (b := b) hx
  exact ⟨c, hc, x', hx', e⟩

/-- **The square step.** -/
theorem bdry_sq_rel {n : ℕ} {F : ℝ → ℝ → (Fin 𝔇.N → ℂ) → Fin 𝔇.N → ℂ}
    (hF : ContDiff ℝ (⊤ : ℕ∞) fun w : ℝ × ℝ × (Fin 𝔇.N → ℂ) => F w.1 w.2.1 w.2.2)
    {J : Chain n 𝔇.N} (hJ : ∀ c ∈ J.support, ContDiff ℝ (⊤ : ℕ∞) c) (hrel : RelCycle n J 𝔇.D)
    (hD : ∀ c ∈ J.support, ∀ σ ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ cube n,
      c x ∈ 𝔇.D → F σ t (c x) ∈ 𝔇.D) :
    ∃ E : Chain (n + 1) 𝔇.N, SuppIn E 𝔇.D ∧ bdry (sq F J) = prism (F 0) J - prism (F 1) J -
      prism (fun t => F t 0) J + prism (fun t => F t 1) J + E := by
  cases n with
  | zero => exact ⟨0, LineLS.suppIn_zero _, by rw [bdry_sq0, add_zero]⟩
  | succ m =>
    refine ⟨sq F (bdry J), ?_, bdry_sq F J⟩
    refine suppIn_sq hF (fun c hc => (hrel c hc).1) fun c' hc' σ hσ t ht x hx => ?_
    obtain ⟨c, hc, x', hx', e⟩ := face_point hc' hx
    have := (hrel c' hc').2 x hx
    rw [e] at this ⊢
    exact hD c hc σ hσ t ht x' hx' this

theorem teq_sq {F : ℝ → ℝ → (Fin 𝔇.N → ℂ) → Fin 𝔇.N → ℂ}
    (hF : ContDiff ℝ (⊤ : ℕ∞) fun w : ℝ × ℝ × (Fin 𝔇.N → ℂ) => F w.1 w.2.1 w.2.2)
    {J : Chain 𝔇.q 𝔇.N} (hJ : ∀ c ∈ J.support, ContDiff ℝ (⊤ : ℕ∞) c) (hrel : RelCycle 𝔇.q J 𝔇.D)
    (hgood : ∀ c ∈ J.support, ∀ σ ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ cube 𝔇.q,
      Good s (F σ t (c x)) (c x))
    (h0 : (fun t => F t 0) = fun _ => _root_.id) :
    TEq 𝔇 s (prism (F 1) J - prism (F 0) J) (prism (fun t => F t 1) J) := by
  obtain ⟨E, hE, hb⟩ := bdry_sq_rel hF hJ hrel fun c hc σ hσ t ht x hx hD =>
    (hgood c hc σ hσ t ht x hx).2.1 hD
  rw [h0] at hb
  refine ⟨-(sq F J), E, -prism (fun _ => _root_.id) J, suppIn_neg' (suppIn_sq hF hJ
    fun c hc σ hσ t ht x hx => ⟨(hgood c hc σ hσ t ht x hx).1,
      fun hF' => (hgood c hc σ hσ t ht x hx).2.2 hF'.2⟩), hE,
    (perNull_prism_const hJ _root_.id contDiff_id).neg, ?_⟩
  rw [map_neg, hb]; abel

/-- Pushes keep relative cycles, checked on cube points. -/
theorem relCycle_push' {n : ℕ} {X : Chain n 𝔇.N} {T T' : Set (Fin 𝔇.N → ℂ)}
    (hX : RelCycle n X T) {f : (Fin 𝔇.N → ℂ) → Fin 𝔇.N → ℂ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hT : ∀ c ∈ X.support, ∀ x ∈ cube n, c x ∈ T → f (c x) ∈ T') : RelCycle n (push f X) T' := by
  cases n with
  | zero => trivial
  | succ m =>
    show SuppIn (bdry (push f X)) T'
    rw [← push_bdry]
    intro c' hc'
    obtain ⟨c'', hc'', rfl⟩ := mem_support_push hc'
    refine ⟨hf.comp (hX c'' hc'').1, fun x hx => ?_⟩
    obtain ⟨c, hc, x', hx', e⟩ := face_point hc'' hx
    have := (hX c'' hc'').2 x hx
    simp only [Function.comp_apply]
    rw [e] at this ⊢
    exact hT c hc x' hx' this

theorem suppIn_push' {n : ℕ} {X : Chain n 𝔇.N} {T T' : Set (Fin 𝔇.N → ℂ)}
    (hX : SuppIn X T) {f : (Fin 𝔇.N → ℂ) → Fin 𝔇.N → ℂ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hT : ∀ c ∈ X.support, ∀ x ∈ cube n, c x ∈ T → f (c x) ∈ T') : SuppIn (push f X) T' := by
  intro c' hc'
  obtain ⟨c, hc, rfl⟩ := mem_support_push hc'
  exact ⟨hf.comp (hX c hc).1, fun x hx => hT c hc x hx ((hX c hc).2 x hx)⟩

/-- Connectedness of cubes: a nonvanishing continuous function has constant sign. -/
theorem sign_const {n : ℕ} {f : (Fin n → ℝ) → ℝ} (hf : Continuous f)
    (h0 : ∀ x ∈ cube n, f x ≠ 0) {x₀ : Fin n → ℝ} (hx₀ : x₀ ∈ cube n) (hneg : f x₀ ≤ 0) :
    ∀ x ∈ cube n, f x < 0 := by
  intro x hx
  by_contra hpos
  push Not at hpos
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, (1 - t) • x₀ + t • x ∈ cube n := fun t ht =>
    (convex_Icc (0 : Fin n → ℝ) 1) hx₀ hx (by linarith [ht.2]) ht.1 (by ring)
  have hc : ContinuousOn (fun t : ℝ => f ((1 - t) • x₀ + t • x)) (Icc 0 1) :=
    (hf.comp (by fun_prop)).continuousOn
  obtain ⟨t, ht, hzero⟩ := intermediate_value_Icc (zero_le_one) hc
    (show (0 : ℝ) ∈ Icc (f ((1 - 0) • x₀ + (0 : ℝ) • x)) (f ((1 - 1) • x₀ + (1 : ℝ) • x)) by
      simp only [sub_zero, one_smul, zero_smul, add_zero, sub_self, zero_add]
      exact ⟨hneg, hpos⟩)
  exact h0 _ (hseg t ht) hzero

namespace TubeSetup

variable (S : TubeSetup 𝔇 s)

/-- Points of the annulus near `F_s`. -/
def Pt (y : Fin 𝔇.N → ℂ) : Prop :=
  y ∈ S.K ∧ S.ρ / 2 < dist (MvPolynomial.eval y 𝔇.U) s ∧ dist (MvPolynomial.eval y 𝔇.U) s < S.ρ

/-- **The core of the tube argument.** -/
theorem tube_core {W : Chain (𝔇.q + 1) 𝔇.N} (hW : NearCycle 𝔇 s S.ρ (S.ρ / 4) S.K W) :
    ∃ X : Chain 𝔇.q 𝔇.N, (∀ c ∈ X.support, ContDiff ℝ (⊤ : ℕ∞) c ∧
      ∀ x ∈ cube 𝔇.q, c x ∈ S.K' ∧ c x ∈ 𝔇.F s) ∧ RelCycle 𝔇.q X 𝔇.D ∧
      TEq 𝔇 s W (prism S.Ap X - prism S.Am X) := by
  -- the pieces of `W`
  set wU : (Fin 𝔇.N → ℂ) → ℂ := fun y => MvPolynomial.eval y 𝔇.U - s with hwU
  set isA : Cub (𝔇.q + 1) 𝔇.N → Prop :=
    fun c => ∀ x ∈ cube (𝔇.q + 1), S.ρ / 2 < dist (MvPolynomial.eval (c x) 𝔇.U) s with hisA
  set isV : Cub (𝔇.q + 1) 𝔇.N → Prop :=
    fun c => ∀ x ∈ cube (𝔇.q + 1), -(wU (c x)) ∈ slitPlane with hisV
  set Wa := W.filter isA with hWa
  set Wd := W.filter fun c => ¬ isA c with hWd
  set V₁ := Wa.filter isV with hV₁
  set V₂ := Wa.filter fun c => ¬ isV c with hV₂
  have hW_split : W = Wa + Wd := (Finsupp.filter_add_filter_not W isA).symm
  have hWa_split : Wa = V₁ + V₂ := (Finsupp.filter_add_filter_not Wa isV).symm
  have mWa : ∀ c ∈ Wa.support, c ∈ W.support ∧ isA c := fun c hc => by
    rw [hWa, Finsupp.support_filter, Finset.mem_filter] at hc; exact hc
  have mWd : ∀ c ∈ Wd.support, c ∈ W.support ∧ ¬ isA c := fun c hc => by
    rw [hWd, Finsupp.support_filter, Finset.mem_filter] at hc; exact hc
  have mV₁ : ∀ c ∈ V₁.support, c ∈ Wa.support ∧ isV c := fun c hc => by
    rw [hV₁, Finsupp.support_filter, Finset.mem_filter] at hc; exact hc
  have mV₂ : ∀ c ∈ V₂.support, c ∈ Wa.support ∧ ¬ isV c := fun c hc => by
    rw [hV₂, Finsupp.support_filter, Finset.mem_filter] at hc; exact hc
  have hWd_D : SuppIn Wd 𝔇.D := fun c hc => by
    refine ⟨hW.smooth c (mWd c hc).1, ?_⟩
    rcases hW.split c (mWd c hc).1 with h | h
    · exact h
    · exact absurd h (mWd c hc).2
  have ptWa : ∀ c ∈ Wa.support, ∀ x ∈ cube (𝔇.q + 1), S.Pt (c x) := fun c hc x hx =>
    ⟨hW.memK c (mWa c hc).1 x hx, (mWa c hc).2 x hx, hW.near c (mWa c hc).1 x hx⟩
  have smWa : ∀ c ∈ Wa.support, ContDiff ℝ (⊤ : ℕ∞) c := fun c hc => hW.smooth c (mWa c hc).1
  have smV₁ : ∀ c ∈ V₁.support, ContDiff ℝ (⊤ : ℕ∞) c := fun c hc => smWa c (mV₁ c hc).1
  have smV₂ : ∀ c ∈ V₂.support, ContDiff ℝ (⊤ : ℕ∞) c := fun c hc => smWa c (mV₂ c hc).1
  -- `V₂` lies in the slit plane
  have slV₂ : ∀ c ∈ V₂.support, ∀ x ∈ cube (𝔇.q + 1), wU (c x) ∈ slitPlane := by
    intro c hc x hx
    obtain ⟨x₀, hx₀, h₀⟩ : ∃ x₀ ∈ cube (𝔇.q + 1), -(wU (c x₀)) ∉ slitPlane := by
      by_contra h; push Not at h; exact (mV₂ c hc).2 h
    have hpt₀ := ptWa c (mV₂ c hc).1 x₀ hx₀
    rw [mem_slitPlane_iff, not_or, not_lt, not_not] at h₀
    simp only [neg_re, neg_im, neg_eq_zero, Left.neg_nonpos_iff] at h₀
    have hn₀ : ‖wU (c x₀)‖ ≤ (wU (c x₀)).re := by
      have := norm_le_abs_re_add_abs_im (wU (c x₀))
      rw [h₀.2, abs_zero, add_zero, abs_of_nonneg h₀.1] at this; exact this
    have hd₀ : S.ρ / 2 < ‖wU (c x₀)‖ := by
      have := hpt₀.2.1; rwa [Complex.dist_eq] at this
    have hosc := hW.osc c (mWa c (mV₂ c hc).1).1 x hx x₀ hx₀
    rw [Complex.dist_eq] at hosc
    have he : wU (c x) - wU (c x₀) =
        MvPolynomial.eval (c x) 𝔇.U - MvPolynomial.eval (c x₀) 𝔇.U := by simp only [hwU]; ring
    have h1 : (wU (c x₀)).re - (wU (c x)).re ≤ ‖wU (c x) - wU (c x₀)‖ := by
      have := abs_re_le_norm (wU (c x) - wU (c x₀))
      rw [sub_re, abs_le] at this; linarith [this.1]
    rw [he] at h1
    rw [mem_slitPlane_iff]; left
    linarith [S.hρ]
  -- the cutoffs
  set C₁s : Set ℂ := ⋃ c ∈ V₁.support, (fun x => -(wU (c x))) '' cube (𝔇.q + 1) with hC₁s
  set C₂s : Set ℂ := ⋃ c ∈ V₂.support, (fun x => wU (c x)) '' cube (𝔇.q + 1) with hC₂s
  have hcontw : ∀ c : Cub (𝔇.q + 1) 𝔇.N, ContDiff ℝ (⊤ : ℕ∞) c →
      Continuous fun x => wU (c x) := fun c hc =>
    ((MvPolynomial.continuous_eval _).comp hc.continuous).sub continuous_const
  obtain ⟨Ct₁, hCt₁⟩ := exists_cut (C := C₁s)
    ((V₁.support.finite_toSet).isCompact_biUnion fun c hc =>
      (TrivPer.isCompact_cube _).image (hcontw c (smV₁ c hc)).neg)
    (by
      intro w hw
      simp only [hC₁s, mem_iUnion] at hw
      obtain ⟨c, hc, x, hx, rfl⟩ := hw
      exact (mV₁ c hc).2 x hx)
  obtain ⟨Ct₂, hCt₂⟩ := exists_cut (C := C₂s)
    ((V₂.support.finite_toSet).isCompact_biUnion fun c hc =>
      (TrivPer.isCompact_cube _).image (hcontw c (smV₂ c hc)))
    (by
      intro w hw
      simp only [hC₂s, mem_iUnion] at hw
      obtain ⟨c, hc, x, hx, rfl⟩ := hw
      exact slV₂ c hc x hx)
  -- point predicates
  set P₁ : (Fin 𝔇.N → ℂ) → Prop := fun y => S.Pt y ∧ -(wU y) ∈ slitPlane ∧ Ct₁.χ (-(wU y)) = 1
    with hP₁
  set P₂ : (Fin 𝔇.N → ℂ) → Prop := fun y => S.Pt y ∧ wU y ∈ slitPlane ∧ Ct₂.χ (wU y) = 1
    with hP₂
  have ptV₁ : ∀ c ∈ V₁.support, ∀ x ∈ cube (𝔇.q + 1), P₁ (c x) := fun c hc x hx =>
    ⟨ptWa c (mV₁ c hc).1 x hx, (mV₁ c hc).2 x hx, hCt₁ _ (by
      simp only [hC₁s, mem_iUnion]; exact ⟨c, hc, x, hx, rfl⟩)⟩
  have ptV₂ : ∀ c ∈ V₂.support, ∀ x ∈ cube (𝔇.q + 1), P₂ (c x) := fun c hc x hx =>
    ⟨ptWa c (mV₂ c hc).1 x hx, slV₂ c hc x hx, hCt₂ _ (by
      simp only [hC₂s, mem_iUnion]; exact ⟨c, hc, x, hx, rfl⟩)⟩
  -- the interface
  set notD : Cub 𝔇.q 𝔇.N → Prop := fun c => ¬ ∀ x ∈ cube 𝔇.q, c x ∈ 𝔇.D with hnotD
  set J := (bdry V₁).filter notD with hJ
  set D₁ := (bdry V₁).filter fun c => ¬ notD c with hD₁
  set D₂ := (bdry V₂).filter fun c => ¬ notD c with hD₂
  have hV₁b : bdry V₁ = J + D₁ := (Finsupp.filter_add_filter_not _ notD).symm
  have hsum : bdry V₁ + bdry V₂ + bdry Wd = 0 := by
    rw [← map_add, ← map_add, ← hWa_split, ← hW_split]; exact hW.cycle
  have hWdb : (bdry Wd).filter notD = 0 := by
    ext c
    rw [Finsupp.filter_apply, Finsupp.zero_apply]
    split_ifs with h
    · by_contra hne
      apply h
      intro x hx
      obtain ⟨c₀, hc₀, x', hx', e⟩ := face_point (Finsupp.mem_support_iff.2 hne) hx
      rw [e]; exact (hWd_D c₀ hc₀).2 x' hx'
    · rfl
  have hV₂f : (bdry V₂).filter notD = -J := by
    have : bdry V₂ = -bdry V₁ - bdry Wd := by
      rw [← sub_eq_zero, ← hsum]; abel
    rw [this, Finsupp.filter_sub, Finsupp.filter_neg, hWdb, sub_zero]
  have hV₂b : bdry V₂ = -J + D₂ := by
    rw [← hV₂f]; exact (Finsupp.filter_add_filter_not _ notD).symm
  have mJ : ∀ c ∈ J.support, c ∈ (bdry V₁).support ∧ c ∈ (bdry V₂).support := by
    intro c hc
    have h1 : c ∈ (bdry V₁).support := by
      rw [hJ, Finsupp.support_filter, Finset.mem_filter] at hc; exact hc.1
    refine ⟨h1, ?_⟩
    have : ((bdry V₂).filter notD) c = -J c := by rw [hV₂f]; rfl
    rw [Finsupp.mem_support_iff] at hc ⊢
    intro h0
    rw [Finsupp.filter_apply, h0] at this
    split_ifs at this <;> exact hc (neg_eq_zero.1 this.symm)
  have ptJ : ∀ c ∈ J.support, ∀ x ∈ cube 𝔇.q, P₁ (c x) ∧ P₂ (c x) := by
    intro c hc x hx
    obtain ⟨c₁, hc₁, x₁, hx₁, e₁⟩ := face_point (mJ c hc).1 hx
    obtain ⟨c₂, hc₂, x₂, hx₂, e₂⟩ := face_point (mJ c hc).2 hx
    exact ⟨e₁ ▸ ptV₁ c₁ hc₁ x₁ hx₁, e₂ ▸ ptV₂ c₂ hc₂ x₂ hx₂⟩
  have imJ : ∀ c ∈ J.support, ∀ x ∈ cube 𝔇.q, (wU (c x)).im ≠ 0 := by
    intro c hc x hx h0
    have h1 := (ptJ c hc x hx).1.2.1
    have h2 := (ptJ c hc x hx).2.2.1
    rw [mem_slitPlane_iff] at h1 h2
    simp only [neg_re, neg_im, h0, neg_zero, ne_eq, not_true_eq_false, or_false] at h1 h2
    linarith
  have smJ : ∀ c ∈ J.support, ContDiff ℝ (⊤ : ℕ∞) c := fun c hc => by
    obtain ⟨c₀, hc₀, i, b, rfl⟩ := mem_support_bdry (mJ c hc).1
    exact contDiff_face (smV₁ c₀ hc₀) i _
  -- upper and lower parts of the interface
  set up : Cub 𝔇.q 𝔇.N → Prop := fun c => ∀ x ∈ cube 𝔇.q, 0 < (wU (c x)).im with hup
  set Jp := J.filter up with hJp
  set Jm := J.filter fun c => ¬ up c with hJm
  have hJs : J = Jp + Jm := (Finsupp.filter_add_filter_not J up).symm
  have mJp : ∀ c ∈ Jp.support, c ∈ J.support ∧ up c := fun c hc => by
    rw [hJp, Finsupp.support_filter, Finset.mem_filter] at hc; exact hc
  have mJm : ∀ c ∈ Jm.support, c ∈ J.support ∧ ¬ up c := fun c hc => by
    rw [hJm, Finsupp.support_filter, Finset.mem_filter] at hc; exact hc
  have lowJm : ∀ c ∈ Jm.support, ∀ x ∈ cube 𝔇.q, (wU (c x)).im < 0 := by
    intro c hc
    obtain ⟨x₀, hx₀, h₀⟩ : ∃ x₀ ∈ cube 𝔇.q, (wU (c x₀)).im ≤ 0 := by
      by_contra h; push Not at h; exact (mJm c hc).2 h
    exact sign_const (f := fun x => (wU (c x)).im)
      (Complex.continuous_im.comp (((MvPolynomial.continuous_eval _).comp
        (smJ c (mJm c hc).1).continuous).sub continuous_const))
      (fun x hx => imJ c (mJm c hc).1 x hx) hx₀ h₀
  have relJ : RelCycle 𝔇.q J 𝔇.D := relCycle_filter_bdry smV₁
  have relJp : RelCycle 𝔇.q Jp 𝔇.D :=
    relCycle_of_split relJ hJs (fun y => 0 < (wU y).im) (fun y => (wU y).im < 0)
      (fun c hc x hx => (mJp c hc).2 x hx) lowJm (fun y h₁ h₂ => by linarith)
  have relJm : RelCycle 𝔇.q Jm 𝔇.D :=
    relCycle_of_split relJ (by rw [hJs, add_comm]) (fun y => (wU y).im < 0)
      (fun y => 0 < (wU y).im) lowJm (fun c hc x hx => (mJp c hc).2 x hx)
      (fun y h₁ h₂ => by linarith)
  have smJp : ∀ c ∈ Jp.support, ContDiff ℝ (⊤ : ℕ∞) c := fun c hc => smJ c (mJp c hc).1
  have smJm : ∀ c ∈ Jm.support, ContDiff ℝ (⊤ : ℕ∞) c := fun c hc => smJ c (mJm c hc).1
  -- the `D`-parts of the boundaries
  have hDpart : ∀ (V : Chain (𝔇.q + 1) 𝔇.N), (∀ c ∈ V.support, ContDiff ℝ (⊤ : ℕ∞) c) →
      SuppIn ((bdry V).filter fun c => ¬ notD c) 𝔇.D := by
    intro V hV c hc
    rw [Finsupp.support_filter, Finset.mem_filter] at hc
    obtain ⟨c₀, hc₀, i, b, rfl⟩ := mem_support_bdry hc.1
    exact ⟨contDiff_face (hV c₀ hc₀) i _, not_not.1 hc.2⟩
  have hD₁D : SuppIn D₁ 𝔇.D := hDpart V₁ smV₁
  have hD₂D : SuppIn D₂ 𝔇.D := hDpart V₂ smV₂
  have ptD₁ : ∀ c ∈ D₁.support, ∀ x ∈ cube 𝔇.q, P₁ (c x) := by
    intro c hc x hx
    rw [hD₁, Finsupp.support_filter, Finset.mem_filter] at hc
    obtain ⟨c₀, hc₀, x', hx', e⟩ := face_point hc.1 hx
    exact e ▸ ptV₁ c₀ hc₀ x' hx'
  have ptD₂ : ∀ c ∈ D₂.support, ∀ x ∈ cube 𝔇.q, P₂ (c x) := by
    intro c hc x hx
    rw [hD₂, Finsupp.support_filter, Finset.mem_filter] at hc
    obtain ⟨c₀, hc₀, x', hx', e⟩ := face_point hc.1 hx
    exact e ▸ ptV₂ c₀ hc₀ x' hx'
  -- goodness of the homotopies
  have gK₁ : ∀ {y}, P₁ y → ∀ t ∈ Icc (0 : ℝ) 1, Good s (S.K₁ Ct₁ t y) y :=
    fun {y} h t ht => S.K₁_good Ct₁ h.1.1 h.1.2.1 h.1.2.2 h.2.2 h.2.1 ht
  have gK₂ : ∀ {y}, P₂ y → ∀ t ∈ Icc (0 : ℝ) 1, Good s (S.K₂ Ct₂ t y) y :=
    fun {y} h t ht => S.K₂_good Ct₂ h.1.1 h.1.2.1 h.1.2.2 h.2.2 h.2.1 ht
  have hρsr : dist (s + -S.ρs) s ≤ S.r ∧ dist (s + S.ρs) s ≤ S.r := by
    simp only [Complex.dist_eq, add_sub_cancel_left, norm_neg, norm_real, Real.norm_eq_abs,
      abs_of_pos S.ρs_pos]
    constructor <;> linarith [S.ρs_lt, S.hρr, S.hρ]
  have hfT : ∀ a : ℂ, ContDiff ℝ (⊤ : ℕ∞) fun y => S.T.φ a (S.proj y) := fun a =>
    S.T.smooth.comp (contDiff_const.prodMk S.contDiff_proj)
  have hρsn : ‖(-S.ρs : ℂ)‖ ≤ S.ρ ∧ ‖((S.ρs : ℝ) : ℂ)‖ ≤ S.ρ := by
    simp only [norm_neg, norm_real, Real.norm_eq_abs, abs_of_pos S.ρs_pos]
    exact ⟨S.ρs_lt.le, S.ρs_lt.le⟩
  -- step 2: `V₁ ~ K₁(J)`
  have T2 : TEq 𝔇 s V₁ (prism (S.K₁ Ct₁) J) := by
    have hend : PerNull 𝔇 s (push (S.K₁ Ct₁ 1) V₁) := by
      rw [S.K₁_one Ct₁]
      refine perNull_push_fibre S (hfT _) smV₁ hρsr.1 fun c hc x hx => ?_
      have hp := S.proj_spec (ptV₁ c hc x hx).1.1 (ptV₁ c hc x hx).1.2.2
      exact S.end_fibre hp.1 hp.2.1 hρsn.1
    have h := teq_of_prism smV₁ (S.contDiff_K₁ Ct₁) (S.K₁_zero Ct₁)
      (fun c hc t ht x hx => gK₁ (ptV₁ c hc x hx) t ht) hend
    rw [hV₁b, map_add] at h
    exact h.trans (TEq.of_D (suppIn_prism_D hD₁D (S.contDiff_K₁ Ct₁)
      fun c hc t ht x hx => gK₁ (ptD₁ c hc x hx) t ht) _)
  -- step 3: `V₂ ~ -K₂(J)`
  have T3 : TEq 𝔇 s V₂ (-prism (S.K₂ Ct₂) J) := by
    have hend : PerNull 𝔇 s (push (S.K₂ Ct₂ 1) V₂) := by
      rw [S.K₂_one Ct₂]
      refine perNull_push_fibre S (hfT _) smV₂ hρsr.2 fun c hc x hx => ?_
      have hp := S.proj_spec (ptV₂ c hc x hx).1.1 (ptV₂ c hc x hx).1.2.2
      exact S.end_fibre hp.1 hp.2.1 hρsn.2
    have h := teq_of_prism smV₂ (S.contDiff_K₂ Ct₂) (S.K₂_zero Ct₂)
      (fun c hc t ht x hx => gK₂ (ptV₂ c hc x hx) t ht) hend
    rw [hV₂b, map_add, map_neg] at h
    exact h.trans (TEq.of_D (suppIn_prism_D hD₂D (S.contDiff_K₂ Ct₂)
      fun c hc t ht x hx => gK₂ (ptD₂ c hc x hx) t ht) _)
  -- steps 4 and 5: the squares
  have T4 : TEq 𝔇 s (prism (S.K₁ Ct₁) Jp - prism (S.K₂ Ct₂) Jp)
      (prism S.Ap (push S.proj Jp)) := by
    have h := teq_sq (S.contDiff_Qp Ct₁ Ct₂) smJp relJp (fun c hc σ hσ t ht x hx => by
      have h₁ := (ptJ c (mJp c hc).1 x hx).1
      have h₂ := (ptJ c (mJp c hc).1 x hx).2
      exact S.Qp_good Ct₁ Ct₂ h₁.1.1 h₁.1.2.1 h₁.1.2.2 h₁.2.2 h₂.2.2 ((mJp c hc).2 x hx) hσ ht)
      (S.Qp_t_zero Ct₁ Ct₂)
    rwa [S.Qp_one, S.Qp_zero, S.Qp_t_one, prism_comp_push S.Ap S.proj] at h
  have T5 : TEq 𝔇 s (prism (S.K₁ Ct₁) Jm - prism (S.K₂ Ct₂) Jm)
      (prism S.Am (push S.proj Jm)) := by
    have h := teq_sq (S.contDiff_Qm Ct₁ Ct₂) smJm relJm (fun c hc σ hσ t ht x hx => by
      have h₁ := (ptJ c (mJm c hc).1 x hx).1
      have h₂ := (ptJ c (mJm c hc).1 x hx).2
      exact S.Qm_good Ct₁ Ct₂ h₁.1.1 h₁.1.2.1 h₁.1.2.2 h₁.2.2 h₂.2.2 (lowJm c hc x hx) hσ ht)
      (S.Qm_t_zero Ct₁ Ct₂)
    rwa [S.Qm_one, S.Qm_zero, S.Qm_t_one, prism_comp_push S.Am S.proj] at h
  -- step 6: `Am(P J⁻) ~ -Am(P J⁺)`
  set R := push S.proj V₁ with hR
  have ptR : ∀ c ∈ R.support, ∀ x ∈ cube (𝔇.q + 1), c x ∈ S.K' ∧ c x ∈ 𝔇.F s := by
    intro c hc x hx
    obtain ⟨c₀, hc₀, rfl⟩ := mem_support_push hc
    have hp := S.proj_spec (ptV₁ c₀ hc₀ x hx).1.1 (ptV₁ c₀ hc₀ x hx).1.2.2
    exact ⟨hp.1, hp.2.1⟩
  have smR : ∀ c ∈ R.support, ContDiff ℝ (⊤ : ℕ∞) c := by
    intro c hc
    obtain ⟨c₀, hc₀, rfl⟩ := mem_support_push hc
    exact S.contDiff_proj.comp (smV₁ c₀ hc₀)
  have hAm1 : ∀ σ : ℝ, ContDiff ℝ (⊤ : ℕ∞) (S.Am σ) := fun σ =>
    S.contDiff_Am.comp (contDiff_const.prodMk contDiff_id)
  have hXsum : push S.proj Jp + push S.proj Jm = bdry R - push S.proj D₁ := by
    rw [← map_add, ← hJs, hR, ← push_bdry, ← map_sub, hV₁b, add_sub_cancel_right]
  have hRb : TEq 𝔇 s (prism S.Am (bdry R)) 0 := by
    have hb := bdry_prism S.Am R
    have hfib : ∀ σ : ℝ, PerNull 𝔇 s (push (S.Am σ) R) := fun σ => by
      have hn : ‖(S.ρs : ℂ) * Complex.exp (-(σ * Real.pi) * I)‖ = S.ρs := by
        rw [norm_mul, show (-(σ * Real.pi) * I : ℂ) = ((-(σ * Real.pi) : ℝ) : ℂ) * I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_eq_abs,
          abs_of_pos S.ρs_pos]
      refine perNull_push_fibre S (hAm1 σ) smR
        (a := s + S.ρs * Complex.exp (-(σ * Real.pi) * I)) ?_ fun c hc x hx => ?_
      · rw [Complex.dist_eq, add_sub_cancel_left, hn]; linarith [S.ρs_lt, S.hρr, S.hρ]
      · exact S.end_fibre (ptR c hc x hx).1 (ptR c hc x hx).2 (hn.le.trans S.ρs_lt.le)
    refine ⟨-prism S.Am R, 0, push (S.Am 0) R - push (S.Am 1) R,
      suppIn_neg' (suppIn_prism S.contDiff_Am smR fun c hc t ht x hx =>
        ⟨(S.Am_good (ptR c hc x hx).1 (ptR c hc x hx).2 t).1,
          fun hF => (S.Am_good (ptR c hc x hx).1 (ptR c hc x hx).2 t).2.2 hF.2⟩),
      LineLS.suppIn_zero _, (hfib 0).sub (hfib 1), ?_⟩
    rw [map_neg, hb]; abel
  have hpD : SuppIn (push S.proj D₁) 𝔇.D :=
    suppIn_push' hD₁D S.contDiff_proj fun c hc x hx hD =>
      (S.proj_spec (ptD₁ c hc x hx).1.1 (ptD₁ c hc x hx).1.2.2).2.2 hD
  have hAmD : SuppIn (prism S.Am (push S.proj D₁)) 𝔇.D := by
    refine suppIn_prism_D (s := s) hpD S.contDiff_Am fun c hc t ht x hx => ?_
    obtain ⟨c₀, hc₀, rfl⟩ := mem_support_push hc
    have hp := S.proj_spec (ptD₁ c₀ hc₀ x hx).1.1 (ptD₁ c₀ hc₀ x hx).1.2.2
    exact S.Am_good hp.1 hp.2.1 t
  have T6 : TEq 𝔇 s (prism S.Am (push S.proj Jm)) (-prism S.Am (push S.proj Jp)) := by
    have e : push S.proj Jm = bdry R - push S.proj D₁ - push S.proj Jp := by
      rw [← hXsum]; abel
    rw [e, map_sub, map_sub]
    have := (hRb.sub (TEq.of_D_zero (s := s) hAmD)).sub (TEq.refl (prism S.Am (push S.proj Jp)))
    simpa using this
  -- assembly
  refine ⟨push S.proj Jp, fun c hc => ?_, relCycle_push' relJp S.contDiff_proj
    fun c hc x hx hD => (S.proj_spec (ptJ c (mJp c hc).1 x hx).1.1.1
      (ptJ c (mJp c hc).1 x hx).1.1.2.2).2.2 hD, ?_⟩
  · obtain ⟨c₀, hc₀, rfl⟩ := mem_support_push hc
    refine ⟨S.contDiff_proj.comp (smJp c₀ hc₀), fun x hx => ?_⟩
    have hp := S.proj_spec (ptJ c₀ (mJp c₀ hc₀).1 x hx).1.1.1 (ptJ c₀ (mJp c₀ hc₀).1 x hx).1.1.2.2
    exact ⟨hp.1, hp.2.1⟩
  have h1 : TEq 𝔇 s W Wa := by rw [hW_split]; exact TEq.of_D hWd_D Wa
  have h2 : TEq 𝔇 s Wa (prism (S.K₁ Ct₁) J + -prism (S.K₂ Ct₂) J) := by
    rw [hWa_split]; exact T2.add T3
  have e3 : prism (S.K₁ Ct₁) J + -prism (S.K₂ Ct₂) J =
      (prism (S.K₁ Ct₁) Jp - prism (S.K₂ Ct₂) Jp) + (prism (S.K₁ Ct₁) Jm - prism (S.K₂ Ct₂) Jm) := by
    rw [hJs, map_add, map_add]; abel
  have h4 := (h1.trans h2).trans (e3 ▸ T4.add T5)
  have h5 := h4.trans ((TEq.refl (prism S.Ap (push S.proj Jp))).add T6)
  rwa [← sub_eq_add_neg] at h5
