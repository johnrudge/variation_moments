module

public import SemialgMoments.Shifts.SlitGeom
public import SemialgMoments.Shifts.InvCross

/-!
# Crossing a slit

Let `f, g` be germs at `t₁` which continue along every path avoiding the finite set `T`, and
`Φ_f, Φ_g` their single-valued continuations to the slit domain `Dom T t₁`. Suppose that a loop
which runs from `t₁` to a point near `s ∈ T` along a segment, around `s` inside a disc, and back
fixes the quotient `f/g` (`LoopFix`). Then near every point `x ≠ s` of the slit from `s` there
are holomorphic `u_f, u_g` with `u_f Φ_g = Φ_f u_g` off the slit (`crossing`): the quotient
`Φ_f/Φ_g` continues across the slit.

The proof continues `Φ` from one side of the slit into a thin rectangle around the segment from
near `s` to beyond `x`, crosses the slit near `s` and returns around `s` inside `Dom`.
-/

@[expose] public section
noncomputable section

open Set Metric Complex Filter Topology unitInterval
open SemialgMoments.Monodromy SemialgMoments.ThmE.Analytic

namespace SemialgMoments.Shifts

/-! ### Generalities on continuation -/

/-- Continuations of continuable germs are continuable. -/
theorem cont_path {S : Set ℂ} {t₀ x : ℂ} {f : ℂ → ℂ} (hf : Cont S t₀ f) (γ : Path t₀ x)
    (hγ : ∀ t, γ t ∉ S) {F : I → ℂ → ℂ} (hF : IsContinuation γ F) (h0 : F 0 =ᶠ[𝓝 t₀] f) :
    Cont S x (F 1) := by
  refine ⟨by simpa using hF.analyticAt 1, fun y δ hδ => ?_⟩
  have hγδ : ∀ t, (γ.trans δ) t ∉ S := by
    intro t
    rw [Path.trans_apply]
    split_ifs
    · exact hγ _
    · exact hδ _
  obtain ⟨H, hH, hH0⟩ := hf.2 y (γ.trans δ) hγδ
  let φ₁ : I → I := fun t => ⟨(t : ℝ) / 2, by constructor <;> nlinarith [t.2.1, t.2.2]⟩
  let φ₂ : I → I := fun t => ⟨(1 + (t : ℝ)) / 2, by constructor <;> nlinarith [t.2.1, t.2.2]⟩
  have hφ₁ : Continuous φ₁ := by fun_prop
  have hφ₂ : Continuous φ₂ := by fun_prop
  have e₁ : (γ.trans δ) ∘ φ₁ = γ := by
    funext t
    simp only [Function.comp_apply, Path.trans_apply, φ₁]
    rw [dite_eq_left (by linarith [t.2.2])]
    congr 1
    ext; simp only; ring
  have e₂ : (γ.trans δ) ∘ φ₂ = δ := by
    funext t
    simp only [Function.comp_apply, Path.trans_apply, φ₂]
    split_ifs with ht
    · have h0 : (t : ℝ) = 0 := by linarith [t.2.1]
      have : t = 0 := Subtype.ext h0
      subst this
      have : (⟨2 * ((1 + ((0 : I) : ℝ)) / 2), by simp⟩ : I) = 1 := Subtype.ext (by simp)
      rw [this, γ.target, δ.source]
    · congr 1
      ext; simp only; ring
  have h₁ := (hH.comp hφ₁).congr_path e₁
  have h₂ := (hH.comp hφ₂).congr_path e₂
  have hmid : (H ∘ φ₁) 1 =ᶠ[𝓝 x] F 1 := by
    have := h₁.eventuallyEq γ.continuous hF (t₀ := 0) (by
      simp only [Function.comp_apply]
      have : φ₁ 0 = 0 := Subtype.ext (by simp [φ₁])
      rw [this, γ.source]
      exact hH0.trans h0.symm) 1
    simpa using this
  refine ⟨H ∘ φ₂, h₂, ?_⟩
  have : φ₂ 0 = φ₁ 1 := Subtype.ext (by simp [φ₁, φ₂])
  simp only [Function.comp_apply, this]
  exact hmid

/-- The cross identity is transported along continuations. -/
theorem cross_transport {γ : I → ℂ} (hγ : Continuous γ) {A B A' B' : I → ℂ → ℂ}
    (hA : IsContinuation γ A) (hB : IsContinuation γ B) (hA' : IsContinuation γ A')
    (hB' : IsContinuation γ B') {t₀ : I}
    (h : A t₀ * B' t₀ =ᶠ[𝓝 (γ t₀)] A' t₀ * B t₀) (t : I) :
    A t * B' t =ᶠ[𝓝 (γ t)] A' t * B t :=
  (hA.mul hB').eventuallyEq hγ (hA'.mul hB) h t

theorem trans_mem {a b c : ℂ} {X : Set ℂ} {p : Path a b} {q : Path b c} (hp : ∀ t, p t ∈ X)
    (hq : ∀ t, q t ∈ X) (t : I) : (p.trans q) t ∈ X := by
  rw [Path.trans_apply]; split_ifs
  · exact hp _
  · exact hq _

theorem symm_mem {a b : ℂ} {X : Set ℂ} {p : Path a b} (hp : ∀ t, p t ∈ X) (t : I) :
    p.symm t ∈ X := hp _

/-- A loop at `t₁` fixes the quotient `f/g`. -/
def LoopFix (t₁ : ℂ) (f g : ℂ → ℂ) (γ : Path t₁ t₁) : Prop :=
  ∀ A B : I → ℂ → ℂ, IsContinuation γ A → IsContinuation γ B → A 0 =ᶠ[𝓝 t₁] f →
    B 0 =ᶠ[𝓝 t₁] g → A 1 * g =ᶠ[𝓝 t₁] f * B 1

variable {T : Set ℂ} {t₁ : ℂ}

/-- The single-valued continuation to the slit domain. -/
theorem phi_global (hT : T.Finite) (hg : Generic T t₁) {f : ℂ → ℂ} (hf : Cont T t₁ f) :
    ∃ Φ : ℂ → ℂ, AnalyticOnNhd ℂ Φ (Dom T t₁) ∧ Φ =ᶠ[𝓝 t₁] f ∧
      ∀ (x : ℂ) (δ : Path t₁ x), (∀ t, δ t ∈ Dom T t₁) → ∀ G : I → ℂ → ℂ,
        IsContinuation δ G → G 0 =ᶠ[𝓝 t₁] f → G 1 =ᶠ[𝓝 x] Φ :=
  exists_globalS (starConvex_dom hg) (isOpen_dom hT) (mem_dom_self hg)
    fun x δ hδ => hf.2 x δ fun t => not_mem_of_mem_dom (hδ t)

/-! ### Coordinates along a slit -/

theorem ray_iff_coord (hg : Generic T t₁) {s x : ℂ} (hs : s ∈ T) (hx : x ∈ ray t₁ s)
    (hxs : x ≠ s) (z : ℂ) :
    z ∈ ray t₁ s ↔ ((z - s) / (x - s)).im = 0 ∧ 0 ≤ ((z - s) / (x - s)).re := by
  have hst := Generic.ne (hg := hg) hs
  obtain ⟨l, hl, rfl⟩ := (mem_ray_iff hst).1 hx
  have hl0 : l ≠ 0 := by rintro rfl; simp at hxs
  have hlpos : 0 < l := lt_of_le_of_ne hl (Ne.symm hl0)
  have e : (z - s) / (s + l * (s - t₁) - s) = (l⁻¹ : ℝ) * ((z - s) / (s - t₁)) := by
    have : (s - t₁) ≠ 0 := sub_ne_zero.2 hst
    have : (l : ℂ) ≠ 0 := by exact_mod_cast hl0
    push_cast; field_simp; ring
  rw [e, re_ofReal_mul, im_ofReal_mul]
  have hli : 0 < l⁻¹ := inv_pos.2 hlpos
  simp only [ray, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨by rw [h1, mul_zero], mul_nonneg hli.le h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨(mul_eq_zero.1 h1).resolve_left hli.ne', nonneg_of_mul_nonneg_right
      (by linarith) hli⟩

/-- Points of the slit beyond `s` in the direction of `x`. -/
theorem coord_mem_ray (hg : Generic T t₁) {s x : ℂ} (hs : s ∈ T) (hx : x ∈ ray t₁ s)
    (hxs : x ≠ s) {τ : ℝ} (hτ : 0 ≤ τ) : s + τ * (x - s) ∈ ray t₁ s := by
  rw [ray_iff_coord hg hs hx hxs]
  have : (s + τ * (x - s) - s) / (x - s) = (τ : ℂ) := by
    have : x - s ≠ 0 := sub_ne_zero.2 hxs
    field_simp; ring
  rw [this]; simp [hτ]

/-- The set of points in a convex region given by affine conditions on `(z - s)/w`. -/
theorem convex_coord {s w : ℂ} {C : Set ℂ} (hC : Convex ℝ C) :
    Convex ℝ {z : ℂ | (z - s) / w ∈ C} := by
  intro z₁ hz₁ z₂ hz₂ a b ha hb hab
  simp only [Set.mem_ofPred_eq] at hz₁ hz₂ ⊢
  have hab' : (a : ℂ) + b = 1 := by exact_mod_cast hab
  have : (a • z₁ + b • z₂ - s) / w = a • ((z₁ - s) / w) + b • ((z₂ - s) / w) := by
    calc (a • z₁ + b • z₂ - s) / w = (a * (z₁ - s) + b * (z₂ - s)) / w := by
          congr 1; simp only [Complex.real_smul]; linear_combination s * hab'
      _ = _ := by simp only [Complex.real_smul]; ring
  rw [this]
  exact hC hz₁ hz₂ ha hb hab

theorem convex_box (a₁ a₂ b₁ b₂ : ℝ) :
    Convex ℝ {ζ : ℂ | a₁ < ζ.re ∧ ζ.re < a₂ ∧ b₁ < ζ.im ∧ ζ.im < b₂} := by
  have h1 : Convex ℝ {ζ : ℂ | a₁ < ζ.re} := convex_halfSpace_gt (f := Complex.reLm) reLm.isLinear a₁
  have h2 : Convex ℝ {ζ : ℂ | ζ.re < a₂} := convex_halfSpace_lt (f := Complex.reLm) reLm.isLinear a₂
  have h3 : Convex ℝ {ζ : ℂ | b₁ < ζ.im} := convex_halfSpace_gt (f := Complex.imLm) imLm.isLinear b₁
  have h4 : Convex ℝ {ζ : ℂ | ζ.im < b₂} := convex_halfSpace_lt (f := Complex.imLm) imLm.isLinear b₂
  exact h1.inter (h2.inter (h3.inter h4))

theorem isOpen_box (a₁ a₂ b₁ b₂ : ℝ) :
    IsOpen {ζ : ℂ | a₁ < ζ.re ∧ ζ.re < a₂ ∧ b₁ < ζ.im ∧ ζ.im < b₂} := by
  refine (isOpen_lt continuous_const continuous_re).inter ((isOpen_lt continuous_re
    continuous_const).inter ((isOpen_lt continuous_const continuous_im).inter
      (isOpen_lt continuous_im continuous_const)))

theorem isOpen_coord {s w : ℂ} {C : Set ℂ} (hC : IsOpen C) :
    IsOpen {z : ℂ | (z - s) / w ∈ C} :=
  hC.preimage ((continuous_id.sub continuous_const).div_const w)

/-- The segment between two points of `s + w · C`, `C` convex. -/
theorem seg_coord {s w : ℂ} {C : Set ℂ} (hC : Convex ℝ C) {ζ₁ ζ₂ : ℂ} (h₁ : ζ₁ ∈ C)
    (h₂ : ζ₂ ∈ C) (hw : w ≠ 0) (t : I) :
    (seg (s + ζ₁ * w) (s + ζ₂ * w) t - s) / w ∈ C := by
  have : (seg (s + ζ₁ * w) (s + ζ₂ * w) t - s) / w = seg ζ₁ ζ₂ t := by
    rw [seg_apply, seg_apply]; field_simp; ring
  rw [this]
  exact seg_mem hC h₁ h₂ t

end SemialgMoments.Shifts

end
