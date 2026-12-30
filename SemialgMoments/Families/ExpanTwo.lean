module

public import SemialgMoments.Families.ExpanP
public import SemialgMoments.Families.CoreMProof
public import SemialgMoments.Families.ExpanDeriv
public import SemialgMoments.Families.Rays1

/-!
# Lemma twocoeff(2) in the expansion field

`two2_core`: let `x₀ ∈ NR` be the germ at `τ` of the generating function `G` of a presentation,
and `g` in the monodromy group. Then `g • ∂^e x₀ - ∂^e x₀` lies in `Vπ`: its expansion at `0` has
all coefficients in `π𝒫`. This is Theorem B (`thmB_diffOp_uncond`) for the operator `∂^e`, read
through the expansion homomorphism `expFN`.
-/

@[expose] public section
noncomputable section

open Filter Topology Set Metric Complex Polynomial Finset
open scoped Classical

namespace SemialgMoments.ThmE.Analytic

open SemialgMoments.Monodromy SemialgMoments.ArithVar unitInterval

/-- If all coefficients of an expansion lie in an additive subgroup `V`, so do those of its
Hahn series. -/
theorem hahnG_coeff_mem {P : ℝ → ℂ} {e : ℕ} {k₀ : ℤ} {J : ℕ} {g : ℕ → ℂ → ℂ}
    (hc : ConvExp P e k₀ J g) (V : AddSubgroup ℂ)
    (hV : ∀ k j, j ≤ J → convCoeff g k₀ k j ∈ V) (x : Ex) : (hahnG P).coeff x ∈ V := by
  rw [hahnG_eq hc]
  set β := (ofLex x).1
  set i := (ofLex x).2
  have hx : x = toLex (β, i) := rfl
  rcases lt_or_ge 0 i with hi | hi
  · rw [hx, hahnOf_coeff_pos _ _ _ _ _ hi]; exact V.zero_mem
  · have hij : i = -(((-i).toNat : ℕ) : ℤ) := by omega
    rw [hx, hij, hahnOf_coeff]
    by_cases hb : ∃ n : ℤ, β * e = n
    · obtain ⟨n, hn⟩ := hb
      rw [expCoeff_of hc.pos _ _ _ hn]
      by_cases hj : (-i).toNat ≤ J
      · have hp : padG J g ((-i).toNat) = g ((-i).toNat) := funext fun w => ite_eq_left hj
        rw [convCoeff_eq_opsT, hp, ← convCoeff_eq_opsT]
        exact hV _ _ hj
      · rw [convCoeff_padG_of_gt _ _ _ (by omega)]; exact V.zero_mem
    · rw [expCoeff_of_not _ _ _ hb]; exact V.zero_mem

variable {S : Set ℂ} (hS : S.Finite) {τ : ℝ}

local notation "FNτ" => FN (t₀ := (τ : ℂ)) hS
local notation "NRτ" => NR (τ : ℂ) hS
local notation "ιN" => algebraMap (NR (τ : ℂ) hS) (FN (t₀ := (τ : ℂ)) hS)

/-- Two functions representing `w` along the ray near `0` agree near `0+`. -/
theorem rayRep_agree (hray : RayFree S τ) (hτ : 0 < τ) {w : O S (τ : ℂ)} {R R' : ℝ}
    {Φ Φ' : ℂ → ℂ} (hR : 0 < R) (hR' : 0 < R') (hΦ : AnalyticOnNhd ℂ Φ (slitDisc R))
    (hΦ' : AnalyticOnNhd ℂ Φ' (slitDisc R'))
    (h : ∀ t : ℝ, 0 < t → t ≤ τ → t < R → RayRep t w Φ)
    (h' : ∀ t : ℝ, 0 < t → t ≤ τ → t < R' → RayRep t w Φ') :
    ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), Φ (r : ℂ) = Φ' (r : ℂ) := by
  set m : ℝ := min R R' with hmdef
  have hm : 0 < m := lt_min hR hR'
  set t₀ : ℝ := min m τ / 2 with ht0def
  have ht0 : 0 < t₀ := by have := lt_min hm hτ; rw [ht0def]; positivity
  have htm : t₀ < m := by have := min_le_left m τ; have := lt_min hm hτ; linarith
  have htτ : t₀ ≤ τ := by have := min_le_right m τ; linarith
  have hr1 := h t₀ ht0 htτ (lt_of_lt_of_le htm (min_le_left _ _))
  have hr2 := h' t₀ ht0 htτ (lt_of_lt_of_le htm (min_le_right _ _))
  have hloc := RayRep.unique hray ht0 htτ hr1 hr2
  obtain ⟨hDo, hDc⟩ := halfDisc_props m
  have hident : EqOn Φ Φ' ({z : ℂ | 0 < z.re} ∩ ball 0 m) :=
    (hΦ.mono (halfDisc_sub_slit (min_le_left _ _))).eqOn_of_preconnected_of_eventuallyEq
      (hΦ'.mono (halfDisc_sub_slit (min_le_right _ _))) hDc (ofReal_mem_halfDisc ht0 htm) hloc
  have hsmall : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), r < m := nhdsWithin_le_nhds (Iio_mem_nhds hm)
  filter_upwards [hsmall, self_mem_nhdsWithin] with r hr (hr0 : 0 < r)
  exact hident (ofReal_mem_halfDisc hr0 hr)

theorem anIter {f : ℂ → ℂ} {U : Set ℂ} (hf : AnalyticOnNhd ℂ f U) (e : ℕ) :
    AnalyticOnNhd ℂ (iteratedDeriv e f) U := by
  induction e with
  | zero => simpa using hf
  | succ e ih => rw [iteratedDeriv_succ]; exact ih.deriv

theorem derivN_iter_coe (e : ℕ) (x : NRτ) :
    ((derivN hS)^[e] x : O S (τ : ℂ)) = derivO^[e] (x : O S (τ : ℂ)) := by
  induction e generalizing x with
  | zero => rfl
  | succ e ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
    rfl

theorem rayRep_iter (hray : RayFree S τ) {t₁ : ℝ} (h1 : 0 < t₁) (h2 : t₁ ≤ τ) (e : ℕ)
    {w : O S (τ : ℂ)} {Φ : ℂ → ℂ} (h : RayRep t₁ w Φ) :
    RayRep t₁ (derivO^[e] w) (iteratedDeriv e Φ) := by
  induction e with
  | zero => simpa using h
  | succ e ih =>
    rw [Function.iterate_succ_apply', iteratedDeriv_succ]
    exact RayRep.deriv hray h1 h2 ih

theorem rep_iter_of_eq {φ : O S (τ : ℂ)} {f : ℂ → ℂ} (h : rep φ =ᶠ[𝓝 (τ : ℂ)] f) (e : ℕ) :
    rep (derivO^[e] φ) =ᶠ[𝓝 (τ : ℂ)] iteratedDeriv e f := by
  induction e with
  | zero => simpa using h
  | succ e ih =>
    rw [Function.iterate_succ_apply', iteratedDeriv_succ]
    exact (rep_derivO _).trans ih.deriv

/-- **Lemma twocoeff(2)** through the expansion homomorphism. -/
theorem two2_core (hray : RayFree S τ) (hτ : 0 < τ) (h0S : (0 : ℂ) ∈ S) {n : ℕ}
    {M : ℕ → ℂ} (hM : HasPres n M) {Gf : ℂ → ℂ} {ρ : ℝ}
    (hG : ∀ t : ℂ, ‖t‖ < ρ → HasSum (fun m => M m * t ^ m) (Gf t)) (hτρ : τ < ρ)
    (x₀ : NRτ) (hx₀ : rep (x₀ : O S (τ : ℂ)) =ᶠ[𝓝 (τ : ℂ)] Gf) (e : ℕ) (g : Γ S (τ : ℂ)) :
    g • ιN ((derivN hS)^[e] x₀) - ιN ((derivN hS)^[e] x₀) ∈
      (periodRingsE hS hray hτ h0S).Vpi := by
  have ht₀ : (τ : ℂ) ∉ S := hray τ hτ le_rfl
  obtain ⟨ℓ, hℓ⟩ := exists_realises hS ht₀ g
  obtain ⟨y, hy, -⟩ := hℓ x₀
  -- the monodromy commutes with `∂`
  have hye : ∀ k : ℕ, g • ιN ((derivN hS)^[k] x₀) = ιN ((derivN hS)^[k] y) := by
    intro k
    induction k with
    | zero => exact hy
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact (act_NR hS g).2 _ _ ih
  rw [hye e]
  -- ray data
  obtain ⟨Ry, Φ, hΦ⟩ := exists_rayData hS hray hτ h0S y
  obtain ⟨Rye, Ψy, hΨy⟩ := exists_rayData hS hray hτ h0S ((derivN hS)^[e] y)
  obtain ⟨Rxe, Ψx, hΨx⟩ := exists_rayData hS hray hτ h0S ((derivN hS)^[e] x₀)
  have hGan : AnalyticOnNhd ℂ Gf (ball 0 ρ) := analyticOnNhd_of_hasSum hG
  have hρ0 : 0 < ρ := hτ.trans hτρ
  -- Theorem B for `y - x₀`
  set t₁ : ℝ := min τ Ry / 2 with ht₁def
  have hmin : 0 < min τ Ry := lt_min hτ hΦ.1
  have h1 : 0 < t₁ := by rw [ht₁def]; positivity
  have h2 : t₁ ≤ τ := by have := min_le_left τ Ry; linarith
  have hR : t₁ < Ry := by have := min_le_right τ Ry; linarith
  have hvar := varOf_ray hS hray hτ hG hτρ x₀ hx₀ hℓ y hy h1 h2 hR hΦ.2.1
    (hΦ.2.2.1 t₁ h1 h2 hR)
  have hInV : InV (n + 1) (fun t : ℝ => Φ t - Gf t) := ⟨M, hM.mono (Nat.le_succ n), hvar⟩
  set p : Fin (e + 1) → ℂ[X] := fun i => if (i : ℕ) = e then 1 else 0 with hpdef
  have hp : ∀ i k, (p i).coeff k ∈ Problem26.KZ.Qbar := by
    intro i k
    simp only [hpdef]
    split_ifs
    · rw [Polynomial.coeff_one]; split_ifs
      · exact one_mem _
      · exact zero_mem _
    · rw [Polynomial.coeff_zero]; exact zero_mem _
  have hr : ∀ i k, ((fun _ : Fin (e + 1) => (1 : ℂ[X])) i).coeff k ∈ Problem26.KZ.Qbar := by
    intro i k
    rw [Polynomial.coeff_one]; split_ifs
    · exact one_mem _
    · exact zero_mem _
  obtain ⟨e', k₀, J, g', hc, hcoef⟩ := thmB_diffOp_uncond hInV e p (fun _ => 1) hp hr
    (fun _ => one_ne_zero)
  -- the operator is `∂^e`
  set T : ℝ → ℂ := fun t : ℝ => ∑ i : Fin (e + 1),
    (p i).eval (t : ℂ) / ((fun _ : Fin (e + 1) => (1 : ℂ[X])) i).eval (t : ℂ) *
      iteratedDeriv i (fun t : ℝ => Φ t - Gf t) t with hTdef
  have hT : ∀ t : ℝ, T t = iteratedDeriv e (fun t : ℝ => Φ t - Gf t) t := by
    intro t
    rw [hTdef]
    simp only
    rw [Finset.sum_eq_single (Fin.last e)]
    · simp [hpdef]
    · intro i _ hi
      have : (i : ℕ) ≠ e := fun h => hi (Fin.ext (by simpa using h))
      simp [hpdef, this]
    · simp
  -- the real derivative is the complex one
  set m : ℝ := min (min Ry ρ) (min Rye Rxe) with hmdef
  have hm : 0 < m := lt_min (lt_min hΦ.1 hρ0) (lt_min hΨy.1 hΨx.1)
  have hmRy : m ≤ Ry := (min_le_left _ _).trans (min_le_left _ _)
  have hmρ : m ≤ ρ := (min_le_left _ _).trans (min_le_right _ _)
  set U : Set ℂ := {z : ℂ | 0 < z.re} ∩ ball 0 m with hUdef
  have hUo : IsOpen U := (halfDisc_props m).1
  have hΦU : AnalyticOnNhd ℂ Φ U := fun z hz => hΦ.2.1 z (halfDisc_sub_slit hmRy hz)
  have hGU : AnalyticOnNhd ℂ Gf U := fun z hz => hGan z (ball_subset_ball hmρ hz.2)
  have hsmall : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), r < m := nhdsWithin_le_nhds (Iio_mem_nhds hm)
  have hTc : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ),
      T r = iteratedDeriv e Φ r - iteratedDeriv e Gf r := by
    filter_upwards [hsmall, self_mem_nhdsWithin] with r hr (hr0 : 0 < r)
    have hrU : (r : ℂ) ∈ U := ofReal_mem_halfDisc hr0 hr
    rw [hT r]
    have e1 := iteratedDeriv_ofReal hUo e (hΦU.sub hGU) hrU
    simp only [Pi.sub_apply] at e1
    rw [e1, show iteratedDeriv e (Φ - Gf) (r : ℂ) =
      iteratedDeriv e (fun w => Φ w - Gf w) (r : ℂ) from rfl, iteratedDeriv_fun_sub (hΦU _ hrU).contDiffAt (hGU _ hrU).contDiffAt]
  -- the ray data of the derivatives
  have hagy : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), Ψy (r : ℂ) = iteratedDeriv e Φ (r : ℂ) := by
    refine rayRep_agree hray hτ hΨy.1 hΦ.1 hΨy.2.1 (anIter hΦ.2.1 e) hΨy.2.2.1 ?_
    intro t ht0 htτ htR
    rw [derivN_iter_coe]
    exact rayRep_iter hray ht0 htτ e (hΦ.2.2.1 t ht0 htτ htR)
  have hagx : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), Ψx (r : ℂ) = iteratedDeriv e Gf (r : ℂ) := by
    have hGs : AnalyticOnNhd ℂ (iteratedDeriv e Gf) (slitDisc ρ) :=
      fun z hz => (anIter hGan e) z hz.2
    refine rayRep_agree hray hτ hΨx.1 hρ0 hΨx.2.1 hGs hΨx.2.2.1 ?_
    intro t ht0 htτ htR
    rw [derivN_iter_coe]
    refine rayRep_of_analytic hray ht0 htτ (fun r hr1 hr2 => hGs _
      (ofReal_mem_slitDisc (by linarith) (by linarith [hτρ]))) ?_
    exact rep_iter_of_eq hx₀ e
  -- `D := Ψy - Ψx` has the expansion of Theorem B
  have hD : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), T r = Ψy r - Ψx r := by
    filter_upwards [hTc, hagy, hagx] with r h1 h2 h3
    rw [h1, h2, h3]
  have hcD := hc.congr' hD
  have hEx : HasExp (fun r : ℝ => Ψx r) := hΨx.2.2.2
  have hED : HasExp (fun r : ℝ => Ψy r - Ψx r) := ⟨_, _, _, _, hcD⟩
  have hsum : hahnG (fun r : ℝ => Ψy r) = hahnG (fun r : ℝ => Ψx r) +
      hahnG (fun r : ℝ => Ψy r - Ψx r) := by
    rw [← hahnG_add hEx hED]
    congr 1
    funext r
    ring
  intro i
  show (expFN hS hray hτ h0S (ιN ((derivN hS)^[e] y) - ιN ((derivN hS)^[e] x₀))).coeff i ∈ piV
  rw [map_sub, expFN_algebraMap, expFN_algebraMap, expNR_eq hS hray hτ h0S hΨy,
    expNR_eq hS hray hτ h0S hΨx, hsum, add_sub_cancel_left]
  refine hahnG_coeff_mem hcD piV (fun k j hj => ?_) i
  rcases hcoef k j hj with h0 | ⟨-, a, ha, hca⟩
  · rw [h0]; exact piV.zero_mem
  · exact ⟨a, saSpan_le_periodRing _ ha, hca⟩

/-! ### Lemma twocoeff(3): one branch -/

/-- **Lemma twocoeff(3)** through the expansion homomorphism, before scaling: every
continuation of `∂^e G`, for `G` the generating function of a presentation of dimension at most
`n`, has an expansion at `0` with coefficients in `𝒮_n`. -/
theorem two3_core (hray : RayFree S τ) (hτ : 0 < τ) (h0S : (0 : ℂ) ∈ S) {n : ℕ}
    {M : ℕ → ℂ} (hM : HasPres n M) {Gf : ℂ → ℂ} {ρ : ℝ}
    (hG : ∀ t : ℂ, ‖t‖ < ρ → HasSum (fun m => M m * t ^ m) (Gf t)) (hτρ : τ < ρ)
    (x₀ : NRτ) (hx₀ : rep (x₀ : O S (τ : ℂ)) =ᶠ[𝓝 (τ : ℂ)] Gf) (e : ℕ) (g : Γ S (τ : ℂ))
    (i : Ex) : (expFN hS hray hτ h0S (g • ιN ((derivN hS)^[e] x₀))).coeff i ∈ saSpan n := by
  have ht₀ : (τ : ℂ) ∉ S := hray τ hτ le_rfl
  obtain ⟨ℓ, hℓ⟩ := exists_realises hS ht₀ g
  obtain ⟨y, hy, hcont⟩ := hℓ x₀
  have hye : ∀ k : ℕ, g • ιN ((derivN hS)^[k] x₀) = ιN ((derivN hS)^[k] y) := by
    intro k
    induction k with
    | zero => exact hy
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact (act_NR hS g).2 _ _ ih
  rw [hye e]
  obtain ⟨Ry, Φ, hΦ⟩ := exists_rayData hS hray hτ h0S y
  obtain ⟨Rye, Ψ, hΨ⟩ := exists_rayData hS hray hτ h0S ((derivN hS)^[e] y)
  have hρ0 : 0 < ρ := hτ.trans hτρ
  set t₁ : ℝ := min τ Ry / 2 with ht₁def
  have hmin : 0 < min τ Ry := lt_min hτ hΦ.1
  have h1 : 0 < t₁ := by rw [ht₁def]; positivity
  have h2 : t₁ ≤ τ := by have := min_le_left τ Ry; linarith
  have hR : t₁ < Ry := by have := min_le_right τ Ry; linarith
  -- the branch of `G` on the positive ray
  obtain ⟨F₁, hF₁, hF₁0⟩ := (rep_cont (x₀ : O S (τ : ℂ))).2 _ ℓ.1 ℓ.2
  obtain ⟨F₂, hF₂, hF₂0⟩ := exists_segCont hray h1 h2 (y : O S (τ : ℂ))
  have hjoin : F₁ 1 =ᶠ[𝓝 (τ : ℂ)] F₂ 0 := (hcont F₁ hF₁ hF₁0).symm.trans hF₂0.symm
  have hF := IsContinuation.trans' hF₁ hF₂ hjoin
  have hend : F₂ 1 =ᶠ[𝓝 (t₁ : ℂ)] Φ := hΦ.2.2.1 t₁ h1 h2 hR F₂ hF₂ hF₂0
  have hone : OneOfRay M 1 (fun r : ℝ => Φ r) := by
    refine ⟨Gf, ρ, (τ : ℂ), t₁, ⇑(ℓ.1.trans (raySeg τ t₁)), transFam F₁ F₂, Φ, hG,
      by rw [norm_real, Real.norm_of_nonneg hτ.le]; exact hτρ, h1,
      (ℓ.1.trans (raySeg τ t₁)).continuous, (ℓ.1.trans (raySeg τ t₁)).source,
      by rw [(ℓ.1.trans (raySeg τ t₁)).target, one_mul], hF, ?_, ?_, ?_, ?_⟩
    · rw [transFam_zero]; exact hF₁0.trans hx₀
    · intro x hx hx'
      rw [one_mul]
      exact hΦ.2.1 _ (ofReal_mem_slitDisc hx (lt_of_le_of_lt hx' hR))
    · rw [one_mul, transFam_one]; exact hend.symm
    · exact Eventually.of_forall fun r => by rw [one_mul]
  obtain ⟨e', k₀, J, g', hc, hcoef⟩ :=
    raycoeff1_ray hM (one_mem _) one_ne_zero hone
  have hcD := hc.iteratedDeriv e
  have hcoefD := convCoeff_gDIter_mem hc.pos hc.an ((saSpan n).restrictScalars ℚ)
    (fun k j hj => saSpan_mono (Nat.sub_le n j) (hcoef k j hj)) e
  -- the real derivative is the complex one
  set m : ℝ := min Ry Rye with hmdef
  have hm : 0 < m := lt_min hΦ.1 hΨ.1
  set U : Set ℂ := {z : ℂ | 0 < z.re} ∩ ball 0 m with hUdef
  have hUo : IsOpen U := (halfDisc_props m).1
  have hΦU : AnalyticOnNhd ℂ Φ U := fun z hz =>
    hΦ.2.1 z (halfDisc_sub_slit (min_le_left _ _) hz)
  have hsmall : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), r < m := nhdsWithin_le_nhds (Iio_mem_nhds hm)
  have hagy : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), Ψ (r : ℂ) = iteratedDeriv e Φ (r : ℂ) := by
    refine rayRep_agree hray hτ hΨ.1 hΦ.1 hΨ.2.1 (anIter hΦ.2.1 e) hΨ.2.2.1 ?_
    intro t ht0 htτ htR
    rw [derivN_iter_coe]
    exact rayRep_iter hray ht0 htτ e (hΦ.2.2.1 t ht0 htτ htR)
  have hD : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ),
      iteratedDeriv e (fun r : ℝ => Φ r) r = Ψ r := by
    filter_upwards [hsmall, self_mem_nhdsWithin, hagy] with r hr (hr0 : 0 < r) h3
    rw [iteratedDeriv_ofReal hUo e hΦU (ofReal_mem_halfDisc hr0 hr), h3]
  have hcΨ := hcD.congr' hD
  show (expFN hS hray hτ h0S (ιN ((derivN hS)^[e] y))).coeff i ∈ saSpan n
  rw [expFN_algebraMap, expNR_eq hS hray hτ h0S hΨ]
  exact hahnG_coeff_mem hcΨ ((saSpan n).restrictScalars ℚ).toAddSubgroup
    (fun k j hj => hcoefD k j hj) i

end SemialgMoments.ThmE.Analytic
