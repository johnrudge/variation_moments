module

public import SemialgMoments.New.BranchClaimStatement
public import SemialgMoments.New.BranchClaimNilsson
public import SemialgMoments.New.BranchClaimOp
public import SemialgMoments.New.VarRational

/-!
# Survey Claim 11.4 from the variation statement (Var)

`New/BranchClaimStatement.lean` states the claim for actual analytic continuations.  This file
proves it **conditionally**, for the power series `Y = Σ M_m t^m` of any sequence of algebraic
numbers, from hypotheses on the actual branch space `V` at a base point `t₀ > 0`.

## The hypotheses

* `Var S t₀ Y` — **the variation statement.**  For every differential operator `D` with
  coefficients in `ℚ̄[t]` and every branch `b` of `Y`: in every Nilsson expansion of
  `D (b - Y)` at `0` along the positive ray, the coefficients of `t^n (log t)^0`, `n ∈ ℤ`, lie
  in `π𝒫`.  (`NilssonData`: the germ is continued along the segment `(0, t₀]` and expanded as
  `Σ_j (log t)^j t^{-K} φ_j(t^{1/e})` near `0⁺`; `nilCoeff` reads the coefficients.)  This is the
  arithmetic input; for semialgebraic pairs it is `notes/var_proof.md`, proved there for pairs of
  dimension `≤ 1` and reduced to cited theorems in general.
* `hrat` — the rational structure: the monodromy operators are combinations, with coefficients
  in a subfield `F ⊆ 𝒫`, of finitely many of them.
* `hker` — an operator `D` over `ℚ̄[t]` whose kernel on `V` is the radical of `V` (the
  intersection of the maximal proper invariant subspaces).  On paper: the radical is canonical,
  so its annihilating operator descends to `ℚ̄(t)`.
* `hnil` — the elements of `D V` have Nilsson expansions at `0` (regular singularity,
  quasi-unipotent local monodromy), with uniform `e`, `d`, `K`.
* `hreg` — an element of `D V` fixed by all loops is a rational function (single-valued and of
  moderate growth).
* continuability of `Y` and finite-dimensionality of `V`.

`claimAt_of_var` concludes `ClaimAt S t₀ Y`.  The coefficient map of `BranchArith.PeriodCoeff` is
**constructed** here (`nilMap`: `v ↦` the coefficients of `t^{m-K} (log t)^0` in `D v`), and its
four clauses are proved: `alg` from the algebraicity of the `M_m`, `var` from `Var`, `rat` from
`hreg` and the uniqueness of Nilsson expansions, `inj` from uniqueness of analytic continuation.
Then `VarRational.trivialCosocle_of_rational` (Hankel congruence, `1/π ∉ 𝒫`) and
`claimAt_of_trivialCosocle` apply.

## The hypotheses are not the conclusion in disguise

`hker`, `hnil`, `hreg`, `hrat`, continuability and finiteness hold for the germ
`1/(1-t) + 1/√(1-t)` (radical `0`, `D = 1`; algebraic coefficients `1 + C(2m,m)/4^m`), for which
the conclusion fails; only `Var` fails for it (`BranchArith.guard_var`, `mixed_var_fails` at the
level of the representation).  Conversely `Var` alone says nothing about invariant subspaces.
An existentially quantified coefficient map with the clauses of `PeriodCoeff` *would* be
equivalent to the conclusion (take `c = 0` once the claim is known), which is why the map is
fixed here and its clauses are proved.
-/

@[expose] public section
noncomputable section

open Filter Topology unitInterval Problem26

namespace SemialgMoments

namespace BranchClaim

open Monodromy Submodule BranchSpace BranchArith RatRec HankelCongr

/-! ### The radical -/

/-- The intersection of the maximal proper invariant subspaces. -/
def radical {V : Type*} [AddCommGroup V] [Module ℂ V] {G : Type*} [Monoid G]
    (ρ : G →* Module.End ℂ V) : Submodule ℂ V :=
  sInf {M | IsInvariant ρ M ∧ M ≠ ⊤ ∧
    ∀ U' : Submodule ℂ V, IsInvariant ρ U' → M ≤ U' → U' = M ∨ U' = ⊤}

/-! ### Continuation along the ray and Nilsson data -/

/-- Two functions holomorphic along the segment `(0, t₀]` with the same germ at `t₀` have the
same germ at every point of the segment. -/
theorem eventuallyEq_of_segment {t₀ : ℝ} {f g : ℂ → ℂ}
    (hf : ∀ t : ℝ, 0 < t → t ≤ t₀ → AnalyticAt ℂ f t)
    (hg : ∀ t : ℝ, 0 < t → t ≤ t₀ → AnalyticAt ℂ g t)
    (h : f =ᶠ[𝓝 (t₀ : ℂ)] g) {t : ℝ} (ht : 0 < t) (ht' : t ≤ t₀) : f =ᶠ[𝓝 (t : ℂ)] g := by
  let γ : I → ℂ := fun s => ((t₀ + (s : ℝ) * (t - t₀) : ℝ) : ℂ)
  have hγc : Continuous γ := by fun_prop
  have hmem : ∀ s : I, 0 < t₀ + (s : ℝ) * (t - t₀) ∧ t₀ + (s : ℝ) * (t - t₀) ≤ t₀ := by
    intro s
    have h0 := s.2.1
    have h1 := s.2.2
    constructor
    · nlinarith
    · nlinarith
  have hF : IsContinuation γ (fun _ => f) :=
    isContinuation_const fun s => hf _ (hmem s).1 (hmem s).2
  have hG : IsContinuation γ (fun _ => g) :=
    isContinuation_const fun s => hg _ (hmem s).1 (hmem s).2
  have h0 : f =ᶠ[𝓝 (γ 0)] g := by simpa [γ] using h
  have := hF.eventuallyEq hγc hG (t₀ := 0) h0 1
  simpa [γ] using this

/-- `H` continues the germ `v` at `t₀` along the segment `(0, t₀]`. -/
structure RayExt (t₀ : ℝ) (v : GermAt (t₀ : ℂ)) (H : ℂ → ℂ) : Prop where
  analytic : ∀ t : ℝ, 0 < t → t ≤ t₀ → AnalyticAt ℂ H t
  germ : ((H : ℂ → ℂ) : GermAt (t₀ : ℂ)) = v

theorem RayExt.eventuallyEq {t₀ : ℝ} (ht₀ : 0 < t₀) {v : GermAt (t₀ : ℂ)} {H H' : ℂ → ℂ}
    (h : RayExt t₀ v H) (h' : RayExt t₀ v H') :
    (fun t : ℝ => H t) =ᶠ[𝓝[>] (0 : ℝ)] fun t : ℝ => H' t := by
  have hg : H =ᶠ[𝓝 (t₀ : ℂ)] H' := Germ.coe_eq.1 (h.germ.trans h'.germ.symm)
  filter_upwards [Ioo_mem_nhdsGT ht₀] with t ht
  exact (eventuallyEq_of_segment h.analytic h'.analytic hg ht.1 ht.2.le).eq_of_nhds

/-- **Nilsson data for a germ at `t₀ > 0`**: its continuation along `(0, t₀]` has the Nilsson
expansion `Σ_j (log t)^j t^{-K} φ_j(t^{1/e})` near `0⁺`. -/
def NilssonData (t₀ : ℝ) (e d K : ℕ) (w : GermAt (t₀ : ℂ)) (φ : Fin (d + 1) → ℂ → ℂ) : Prop :=
  ∃ H : ℂ → ℂ, RayExt t₀ w H ∧ HasNilsson (fun t : ℝ => H t) e d K φ

theorem NilssonData.hasNilsson {t₀ : ℝ} (ht₀ : 0 < t₀) {e d K : ℕ} {w : GermAt (t₀ : ℂ)}
    {φ : Fin (d + 1) → ℂ → ℂ} (h : NilssonData t₀ e d K w φ) {H : ℂ → ℂ} (hH : RayExt t₀ w H) :
    HasNilsson (fun t : ℝ => H t) e d K φ := by
  obtain ⟨H', hH', hN⟩ := h
  exact hN.congr (hH'.eventuallyEq ht₀ hH)

/-- The log-free integer-exponent coefficients are determined by the germ. -/
theorem NilssonData.nilCoeff_unique {t₀ : ℝ} (ht₀ : 0 < t₀) {e d K : ℕ} {w : GermAt (t₀ : ℂ)}
    {φ ψ : Fin (d + 1) → ℂ → ℂ} (h : NilssonData t₀ e d K w φ) (h' : NilssonData t₀ e d K w ψ)
    (m : ℕ) : nilCoeff e φ m = nilCoeff e ψ m := by
  obtain ⟨H, hH, hN⟩ := h
  exact hN.nilCoeff_unique (h'.hasNilsson ht₀ hH) m

theorem NilssonData.add {t₀ : ℝ} {e d K : ℕ} {w w' : GermAt (t₀ : ℂ)}
    {φ ψ : Fin (d + 1) → ℂ → ℂ} (h : NilssonData t₀ e d K w φ) (h' : NilssonData t₀ e d K w' ψ) :
    NilssonData t₀ e d K (w + w') (φ + ψ) := by
  obtain ⟨H, hH, hN⟩ := h
  obtain ⟨H', hH', hN'⟩ := h'
  refine ⟨H + H', ⟨fun t ht ht' => (hH.analytic t ht ht').add (hH'.analytic t ht ht'), ?_⟩,
    hN.add hN'⟩
  rw [← hH.germ, ← hH'.germ]
  rfl

theorem NilssonData.smul {t₀ : ℝ} {e d K : ℕ} {w : GermAt (t₀ : ℂ)}
    {φ : Fin (d + 1) → ℂ → ℂ} (c : ℂ) (h : NilssonData t₀ e d K w φ) :
    NilssonData t₀ e d K (c • w) (c • φ) := by
  obtain ⟨H, hH, hN⟩ := h
  refine ⟨c • H, ⟨fun t ht ht' => (hH.analytic t ht ht').const_smul, ?_⟩, hN.smul c⟩
  rw [← hH.germ]
  rfl

open Classical in
/-- The sequence of coefficients of `t^{m-K} (log t)^0` of a germ (`0` if it has no Nilsson
data with the given parameters). -/
def coeffOf (t₀ : ℝ) (e d K : ℕ) (w : GermAt (t₀ : ℂ)) (m : ℕ) : ℂ :=
  if h : ∃ φ : Fin (d + 1) → ℂ → ℂ, NilssonData t₀ e d K w φ then nilCoeff e h.choose m else 0

theorem coeffOf_eq {t₀ : ℝ} (ht₀ : 0 < t₀) {e d K : ℕ} {w : GermAt (t₀ : ℂ)}
    {φ : Fin (d + 1) → ℂ → ℂ} (h : NilssonData t₀ e d K w φ) (m : ℕ) :
    coeffOf t₀ e d K w m = nilCoeff e φ m := by
  have hex : ∃ φ : Fin (d + 1) → ℂ → ℂ, NilssonData t₀ e d K w φ := ⟨φ, h⟩
  rw [coeffOf, dite_eq_left_of_eq_true (eq_true hex)]
  exact hex.choose_spec.nilCoeff_unique ht₀ h m

/-! ### The variation statement -/

/-- **(Var).**  For every differential operator `D` with coefficients in `ℚ̄[t]` and every
branch `b` of `Y`, the coefficients of `t^n (log t)^0` (`n ∈ ℤ`) in any Nilsson expansion of
`D (b - Y)` at `0` along the positive ray lie in `π𝒫`. -/
def Var (S : Set ℂ) (t₀ : ℝ) (Y : GermAt (t₀ : ℂ)) : Prop :=
  ∀ D : DiffOp, D.IsAlg → ∀ b ∈ branches S (t₀ : ℂ) Y, ∀ (e d K : ℕ) (φ : Fin (d + 1) → ℂ → ℂ),
    NilssonData t₀ e d K (D.appGerm (b - Y)) φ → ∀ m, piP (nilCoeff e φ m)


/-! ### Elements of the branch space are analytic germs -/

theorem exists_analytic_of_mem {S : Set ℂ} {t₀ : ℂ} {Y v : GermAt t₀}
    (hv : v ∈ branchSpace S t₀ Y) : ∃ f : ℂ → ℂ, AnalyticAt ℂ f t₀ ∧ (f : GermAt t₀) = v := by
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨γ, F, hF, -, rfl⟩ := hx
    refine ⟨F 1, ?_, rfl⟩
    have := hF.analyticAt 1
    rwa [γ.1.target] at this
  | zero => exact ⟨0, analyticAt_const, rfl⟩
  | add x y _ _ hx hy =>
    obtain ⟨f, hf, rfl⟩ := hx
    obtain ⟨g, hg, rfl⟩ := hy
    exact ⟨f + g, hf.add hg, rfl⟩
  | smul a x _ hx =>
    obtain ⟨f, hf, rfl⟩ := hx
    exact ⟨a • f, hf.const_smul, rfl⟩

/-! ### The main theorem -/

section Main

variable {M : ℕ → ℂ} {r : ℝ} {S : Set ℂ} {t₀ : ℝ}

/-- The coefficient map: `v ↦` the coefficients of `t^{m-K} (log t)^0` in `D v`. -/
def nilMap (ht₀ : 0 < t₀) {Y : GermAt (t₀ : ℂ)} (D : DiffOp) (e d K : ℕ)
    (hnil : ∀ v ∈ branchSpace S (t₀ : ℂ) Y, ∃ φ : Fin (d + 1) → ℂ → ℂ,
      NilssonData t₀ e d K (D.appGerm v) φ) :
    branchSpace S (t₀ : ℂ) Y →ₗ[ℂ] (ℕ → ℂ) where
  toFun v := coeffOf t₀ e d K (D.appGerm v)
  map_add' v w := by
    obtain ⟨φ, hφ⟩ := hnil v v.2
    obtain ⟨ψ, hψ⟩ := hnil w w.2
    obtain ⟨f, hf, hfv⟩ := exists_analytic_of_mem v.2
    obtain ⟨g, hg, hgw⟩ := exists_analytic_of_mem w.2
    have hadd : D.appGerm ((v + w : branchSpace S (t₀ : ℂ) Y) : GermAt (t₀ : ℂ)) =
        D.appGerm v + D.appGerm w := by
      rw [Submodule.coe_add, ← hfv, ← hgw]
      exact D.appGerm_add hf hg
    funext m
    rw [hadd, coeffOf_eq ht₀ (hφ.add hψ), Pi.add_apply, coeffOf_eq ht₀ hφ, coeffOf_eq ht₀ hψ]
    obtain ⟨_, _, hN⟩ := hφ
    obtain ⟨_, _, hN'⟩ := hψ
    exact nilCoeff_add (hN.analytic 0) (hN'.analytic 0) m
  map_smul' c v := by
    obtain ⟨φ, hφ⟩ := hnil v v.2
    obtain ⟨f, hf, hfv⟩ := exists_analytic_of_mem v.2
    have hsm : D.appGerm ((c • v : branchSpace S (t₀ : ℂ) Y) : GermAt (t₀ : ℂ)) =
        c • D.appGerm v := by
      rw [Submodule.coe_smul, ← hfv]
      exact D.appGerm_smul c hf
    funext m
    rw [hsm, coeffOf_eq ht₀ (hφ.smul c), RingHom.id_apply, Pi.smul_apply, coeffOf_eq ht₀ hφ]
    obtain ⟨_, _, hN⟩ := hφ
    exact nilCoeff_smul c (hN.analytic 0) m

/-- **Claim 11.4 from (Var).**  See the file header for the hypotheses. -/
theorem claimAt_of_var (hr : 0 < r) (hs : ∀ t : ℂ, ‖t‖ < r → Summable fun m => M m * t ^ m)
    (hM : ∀ m, M m ∈ KZ.Qbar) (hne : ∃ m, M m ≠ 0) (ht₀ : 0 < t₀) (htr : t₀ < r)
    (h0 : (t₀ : ℂ) ∉ S)
    (hc : Continuable S (t₀ : ℂ) ((seriesSum M : ℂ → ℂ) : GermAt (t₀ : ℂ)))
    [Module.Finite ℂ (branchSpace S (t₀ : ℂ) ((seriesSum M : ℂ → ℂ) : GermAt (t₀ : ℂ)))]
    (F : Subfield ℂ) (hF : ∀ x ∈ F, x ∈ KZ.periodRing)
    (hrat : ∃ T : Finset (FreeMonoid (Loop S (t₀ : ℂ))),
      ∀ g, loopRep hc g ∈ span F (loopRep hc '' (T : Set (FreeMonoid (Loop S (t₀ : ℂ))))))
    (D : DiffOp) (hD : D.IsAlg)
    (hker : ∀ v : branchSpace S (t₀ : ℂ) ((seriesSum M : ℂ → ℂ) : GermAt (t₀ : ℂ)),
      D.appGerm (v : GermAt (t₀ : ℂ)) = 0 ↔ v ∈ radical (loopRep hc))
    (e d K : ℕ)
    (hnil : ∀ v ∈ branchSpace S (t₀ : ℂ) ((seriesSum M : ℂ → ℂ) : GermAt (t₀ : ℂ)),
      ∃ φ : Fin (d + 1) → ℂ → ℂ, NilssonData t₀ e d K (D.appGerm v) φ)
    (hreg : ∀ v ∈ branchSpace S (t₀ : ℂ) ((seriesSum M : ℂ → ℂ) : GermAt (t₀ : ℂ)),
      (∀ γ : Loop S (t₀ : ℂ), Cont γ.1 (D.appGerm v) (D.appGerm v)) →
      ∃ A B : Polynomial ℂ, B ≠ 0 ∧
        (((fun z => B.eval z : ℂ → ℂ) : GermAt (t₀ : ℂ))) * D.appGerm v =
          ((fun z => A.eval z : ℂ → ℂ) : GermAt (t₀ : ℂ)))
    (hvar : Var S t₀ ((seriesSum M : ℂ → ℂ) : GermAt (t₀ : ℂ))) :
    ClaimAt S (t₀ : ℂ) ((seriesSum M : ℂ → ℂ) : GermAt (t₀ : ℂ)) := by
  set Y : GermAt (t₀ : ℂ) := ((seriesSum M : ℂ → ℂ) : GermAt (t₀ : ℂ)) with hYdef
  have hnorm : ‖(t₀ : ℂ)‖ < r := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht₀]; exact htr
  have hY : Y ≠ 0 := seriesSum_germ_ne_zero hr hs hne hnorm
  have hYan : AnalyticOnNhd ℂ (seriesSum M) (Metric.ball 0 r) := analyticOnNhd_seriesSum hr hs
  -- the function `f = D G`, holomorphic on the disc
  set f : ℂ → ℂ := D.app (seriesSum M) with hf
  have hfan : AnalyticOnNhd ℂ f (Metric.ball 0 r) := fun z hz => D.analyticAt_app (hYan z hz)
  have hreal : ∀ t : ℝ, 0 < t → t ≤ t₀ → (t : ℂ) ∈ Metric.ball (0 : ℂ) r := fun t ht ht' => by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht]; linarith
  have hfray : RayExt t₀ (D.appGerm Y) f :=
    ⟨fun t ht ht' => hfan _ (hreal t ht ht'), (D.appGerm_coe _).symm⟩
  have hf0 : AnalyticAt ℂ f 0 := hfan 0 (Metric.mem_ball_self hr)
  let ρ := loopRep hc
  let Yv := baseVec h0 hc
  let c := nilMap (S := S) ht₀ D e d K hnil
  -- the coefficients of `Y`
  have hcY : ∀ m, c Yv m = if K ≤ m then taylorCoeff f (m - K) else 0 := by
    intro m
    obtain ⟨φ, hφ⟩ := hnil Y Yv.2
    have h1 : c Yv m = nilCoeff e φ m := coeffOf_eq ht₀ hφ m
    rw [h1]
    exact nilCoeff_of_analytic hf0 (Eventually.of_forall fun t => rfl)
      (hφ.hasNilsson ht₀ hfray) m
  have hbranch : ∀ g, ∃ b ∈ branches S (t₀ : ℂ) Y, ((ρ g Yv - Yv : _) : GermAt (t₀ : ℂ)) = b - Y :=
    fun g => ⟨_, orbit_mem_branches h0 hc g, rfl⟩
  have hPC : PeriodCoeff ρ Yv (radical ρ) c := by
    refine ⟨fun m => ?_, fun g m => ?_, fun v hv => ?_, fun hrec g => ?_⟩
    · -- alg
      rw [hcY]
      split_ifs
      · exact D.iteratedDeriv_app_seriesSum_div_mem hr hs hD hM _
      · exact zero_mem _
    · -- var
      obtain ⟨b, hb, hbe⟩ := hbranch g
      obtain ⟨φ, hφ⟩ := hnil _ (ρ g Yv - Yv).2
      have h1 : c (ρ g Yv - Yv) m = nilCoeff e φ m := coeffOf_eq ht₀ hφ m
      rw [h1]
      rw [hbe] at hφ
      exact hvar D hD b hb e d K φ hφ m
    · -- rat
      have hfix : ∀ γ : Loop S (t₀ : ℂ), Cont γ.1 (D.appGerm v) (D.appGerm v) := by
        intro γ
        have h1 := (cont_loopAct hc γ v).diffOp D
        have h2 : D.appGerm ((loopAct hc γ v : _) : GermAt (t₀ : ℂ)) = D.appGerm v := by
          have h3 := hv (FreeMonoid.of γ)
          rw [show ρ (FreeMonoid.of γ) = loopAct hc γ from loopRep_of hc γ] at h3
          have h4 := (hker _).2 h3
          obtain ⟨a, ha, hav⟩ := exists_analytic_of_mem (loopAct hc γ v).2
          obtain ⟨b, hb, hbv⟩ := exists_analytic_of_mem v.2
          rw [Submodule.coe_sub, ← hav, ← hbv, D.appGerm_sub ha hb, sub_eq_zero] at h4
          rw [← hav, ← hbv]; exact h4
        rwa [h2] at h1
      obtain ⟨A, B, hB, hAB⟩ := hreg v v.2 hfix
      obtain ⟨φ, hφ⟩ := hnil v v.2
      have hcv : c v = nilCoeff e φ := funext fun m => coeffOf_eq ht₀ hφ m
      rw [hcv]
      obtain ⟨H, hH, hN⟩ := hφ
      refine eventualLinRec_nilCoeff_of_rational (A := A) (B := B) hB ?_ hN
      -- `B H = A` along the segment
      have hg : (fun z => B.eval z * H z) =ᶠ[𝓝 (t₀ : ℂ)] fun z => A.eval z := by
        rw [← hH.germ] at hAB
        exact Germ.coe_eq.1 hAB
      have hBroots : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), B.eval (t : ℂ) ≠ 0 := by
        have hfin : {t : ℝ | B.eval (t : ℂ) = 0 ∧ t ≠ 0}.Finite := by
          refine Set.Finite.subset ((B.roots.toFinset.finite_toSet).preimage
            (Complex.ofReal_injective.injOn)) fun t ht => ?_
          simpa [Polynomial.mem_roots hB] using ht.1
        have hopen : {t : ℝ | B.eval (t : ℂ) = 0 ∧ t ≠ 0}ᶜ ∈ 𝓝 (0 : ℝ) :=
          hfin.isClosed.isOpen_compl.mem_nhds (by simp)
        filter_upwards [nhdsWithin_le_nhds hopen, self_mem_nhdsWithin] with t ht ht' hz
        exact ht ⟨hz, (show (0 : ℝ) < t from ht').ne'⟩
      filter_upwards [Ioo_mem_nhdsGT ht₀, hBroots] with t ht hBt
      have := (eventuallyEq_of_segment
        (fun s hs hs' => (DiffOp.analyticAt_eval B _).mul (hH.analytic s hs hs'))
        (fun s _ _ => DiffOp.analyticAt_eval A _) hg ht.1 ht.2.le).eq_of_nhds
      rw [eq_div_iff hBt, mul_comm]
      exact this
    · -- inj
      -- the Taylor coefficients of `f` have a rational generating function
      set a : ℕ → ℂ := fun n => iteratedDeriv n f 0 / (n.factorial : ℂ) with ha
      obtain ⟨p, q, hq, hpq⟩ := rational_of_eventualLinRec hrec
      have hmk : PowerSeries.mk (c Yv) = (PowerSeries.X : PowerSeries ℂ) ^ K * PowerSeries.mk a := by
        ext m
        rw [PowerSeries.coeff_mk, hcY, PowerSeries.coeff_X_pow_mul']
        by_cases hKm : K ≤ m
        · simp only [hKm, ite_true, PowerSeries.coeff_mk, taylorCoeff, ha]
        · simp only [hKm, ite_false]
      set Q : Polynomial ℂ := q * Polynomial.X ^ K with hQdef
      have hQ : Q ≠ 0 := mul_ne_zero hq (pow_ne_zero _ Polynomial.X_ne_zero)
      have hQa : (Q : PowerSeries ℂ) * PowerSeries.mk a = p := by
        rw [← hpq, hmk, hQdef]
        push_cast
        ring
      obtain ⟨ρ₀, hρ₀, habs, hev⟩ := taylor_represents hf0
      have hzero0 : (fun z => Q.eval z * f z - p.eval z) =ᶠ[𝓝 0] 0 := by
        filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hρ₀] with z hz
        have hz' : ‖z‖ ≤ ρ₀ := (mem_ball_zero_iff.1 hz).le
        have h1 := PSEval.eval_mul hρ₀.le (PSEval.AbsConv.polynomial hρ₀.le Q) habs hz'
        rw [hQa, PSEval.eval_polynomial hρ₀.le p hz', PSEval.eval_polynomial hρ₀.le Q hz',
          hev z hz'] at h1
        simp [h1]
      have hzero : (fun z => Q.eval z * f z - p.eval z) =ᶠ[𝓝 (t₀ : ℂ)] 0 :=
        eventually_eq_zero_of_ball
          (fun z hz => ((DiffOp.analyticAt_eval Q z).mul (hfan z hz)).sub
            (DiffOp.analyticAt_eval p z))
          hzero0 (mem_ball_zero_iff.2 hnorm)
      -- transport along the loop
      obtain ⟨b, ⟨γ, hγ⟩, hbe⟩ := hbranch g
      obtain ⟨β, hβ, hβb⟩ := exists_analytic_of_mem (subset_branchSpace ⟨γ, hγ⟩)
      have hYt : AnalyticAt ℂ (seriesSum M) (t₀ : ℂ) := hYan _ (mem_ball_zero_iff.2 hnorm)
      have h1 : Cont γ.1 ((D.mulLeft Q).appGerm Y - ((fun z => p.eval z : ℂ → ℂ) : GermAt _))
          ((D.mulLeft Q).appGerm b - ((fun z => p.eval z : ℂ → ℂ) : GermAt _)) :=
        (hγ.diffOp (D.mulLeft Q)).sub
          (Cont.of_analytic γ.1 fun _ => DiffOp.analyticAt_eval p _)
      have h2 : (D.mulLeft Q).appGerm Y - ((fun z => p.eval z : ℂ → ℂ) : GermAt (t₀ : ℂ)) = 0 := by
        rw [hYdef, DiffOp.appGerm_coe]
        refine Germ.coe_eq.2 ?_
        filter_upwards [hzero] with z hz
        simpa [DiffOp.app_mulLeft] using hz
      rw [h2] at h1
      have h3 := h1.unique (Cont.zero γ.1)
      rw [← hβb, DiffOp.appGerm_coe] at h3
      have h4 : (fun z => Q.eval z * (D.app β z - f z)) =ᶠ[𝓝 (t₀ : ℂ)] 0 := by
        have h5 : (fun z => (D.mulLeft Q).app β z - p.eval z) =ᶠ[𝓝 (t₀ : ℂ)] 0 :=
          Germ.coe_eq.1 h3
        filter_upwards [h5, hzero] with z hz hz'
        simp only [DiffOp.app_mulLeft, Pi.zero_apply] at hz hz' ⊢
        linear_combination hz - hz'
      have h6 := eq_zero_of_mul_poly_germ
        ((D.analyticAt_app hβ).sub (hfan _ (mem_ball_zero_iff.2 hnorm))) hQ h4
      apply (hker _).1
      rw [hbe, ← hβb, hYdef, D.appGerm_sub hβ hYt, DiffOp.appGerm_coe, DiffOp.appGerm_coe,
        sub_eq_zero]
      refine Germ.coe_eq.2 ?_
      filter_upwards [h6] with z hz
      simpa [sub_eq_zero, hf] using hz
  have H : TrivialCosocle ρ Yv :=
    VarRational.trivialCosocle_of_rational ρ F hF hrat hPC
      (fun M hM hMt hmax => sInf_le ⟨hM, hMt, hmax⟩)
      (fun v hv => (Submodule.mem_sInf).2 fun M hM => hv M hM.1 hM.2.1 hM.2.2)
  exact claimAt_of_trivialCosocle h0 hc hY H

/-- **The hypotheses of `claimAt_of_var`, bundled**, for the series `Σ M_m t^m` at the base point
`t₀ > 0` with singular set `S`: continuability, finite dimension, the rational structure
(`F ⊆ 𝒫`), an operator over `ℚ̄[t]` cutting out the radical, Nilsson expansions of `D V`,
rationality of the loop-fixed elements of `D V`, and (Var). -/
def VarHyp (M : ℕ → ℂ) (S : Set ℂ) (t₀ : ℝ) : Prop :=
  ∃ hc : Continuable S (t₀ : ℂ) ((seriesSum M : ℂ → ℂ) : GermAt (t₀ : ℂ)),
    Module.Finite ℂ (branchSpace S (t₀ : ℂ) ((seriesSum M : ℂ → ℂ) : GermAt (t₀ : ℂ))) ∧
    (∃ F : Subfield ℂ, (∀ x ∈ F, x ∈ KZ.periodRing) ∧
      ∃ T : Finset (FreeMonoid (Loop S (t₀ : ℂ))),
        ∀ g, loopRep hc g ∈ span F (loopRep hc '' (T : Set (FreeMonoid (Loop S (t₀ : ℂ)))))) ∧
    (∃ D : DiffOp, D.IsAlg ∧
      (∀ v : branchSpace S (t₀ : ℂ) ((seriesSum M : ℂ → ℂ) : GermAt (t₀ : ℂ)),
        D.appGerm (v : GermAt (t₀ : ℂ)) = 0 ↔ v ∈ radical (loopRep hc)) ∧
      (∃ e d K : ℕ,
        ∀ v ∈ branchSpace S (t₀ : ℂ) ((seriesSum M : ℂ → ℂ) : GermAt (t₀ : ℂ)),
          ∃ φ : Fin (d + 1) → ℂ → ℂ, NilssonData t₀ e d K (D.appGerm v) φ) ∧
      (∀ v ∈ branchSpace S (t₀ : ℂ) ((seriesSum M : ℂ → ℂ) : GermAt (t₀ : ℂ)),
        (∀ γ : Loop S (t₀ : ℂ), Cont γ.1 (D.appGerm v) (D.appGerm v)) →
        ∃ A B : Polynomial ℂ, B ≠ 0 ∧
          (((fun z => B.eval z : ℂ → ℂ) : GermAt (t₀ : ℂ))) * D.appGerm v =
            ((fun z => A.eval z : ℂ → ℂ) : GermAt (t₀ : ℂ)))) ∧
    Var S t₀ ((seriesSum M : ℂ → ℂ) : GermAt (t₀ : ℂ))

theorem claimAt_of_varHyp (hr : 0 < r) (hs : ∀ t : ℂ, ‖t‖ < r → Summable fun m => M m * t ^ m)
    (hM : ∀ m, M m ∈ KZ.Qbar) (hne : ∃ m, M m ≠ 0) (ht₀ : 0 < t₀) (htr : t₀ < r)
    (h0 : (t₀ : ℂ) ∉ S) (H : VarHyp M S t₀) :
    ClaimAt S (t₀ : ℂ) ((seriesSum M : ℂ → ℂ) : GermAt (t₀ : ℂ)) := by
  obtain ⟨hc, hfin, ⟨F, hF, hrat⟩, ⟨D, hD, hker, ⟨e, d, K, hnil⟩, hreg⟩, hvar⟩ := H
  exact claimAt_of_var hr hs hM hne ht₀ htr h0 hc F hF hrat D hD hker e d K hnil hreg hvar

/-- **Claim 11.4 for a series with algebraic coefficients, from (Var) and the structural
hypotheses at every base point of `(0, r)` off `S`.** -/
theorem claimFor_of_varHyp (hr : 0 < r) (hs : ∀ t : ℂ, ‖t‖ < r → Summable fun m => M m * t ^ m)
    (hM : ∀ m, M m ∈ KZ.Qbar) (hne : ∃ m, M m ≠ 0) (hS : S.Finite)
    (H : ∀ t₀ : ℝ, 0 < t₀ → t₀ < r → (t₀ : ℂ) ∉ S → VarHyp M S t₀) : ClaimFor M :=
  ⟨r, hr, hs, S, hS, fun t₀ h0 h1 h2 => claimAt_of_varHyp hr hs hM hne h0 h1 h2 (H t₀ h0 h1 h2)⟩

end Main

/-- **Survey Claim 11.4, conditionally.**  If every semialgebraic pair over `ℝ_alg` with
algebraic moments, not all zero, satisfies the hypotheses `VarHyp` at the base points of some
interval `(0, r)` inside the disc of convergence, off a finite set, then `BranchSpaceClaim`
holds. -/
theorem branchSpaceClaim_of_varHyp
    (H : ∀ P : SemialgPair, (∀ m, P.moment m ∈ KZ.Qbar) → (∃ m, P.moment m ≠ 0) →
      ∃ r : ℝ, 0 < r ∧ (∀ t : ℂ, ‖t‖ < r → Summable fun m => P.moment m * t ^ m) ∧
        ∃ S : Set ℂ, S.Finite ∧
          ∀ t₀ : ℝ, 0 < t₀ → t₀ < r → (t₀ : ℂ) ∉ S → VarHyp P.moment S t₀) :
    BranchSpaceClaim := by
  intro P hM hne
  obtain ⟨r, hr, hs, S, hS, hV⟩ := H P hM hne
  exact claimFor_of_varHyp hr hs hM hne hS hV

end BranchClaim

end SemialgMoments

end
end

#print axioms SemialgMoments.BranchClaim.claimAt_of_var
#print axioms SemialgMoments.BranchClaim.branchSpaceClaim_of_varHyp
