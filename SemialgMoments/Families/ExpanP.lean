module

public import SemialgMoments.Families.ExpanNR
public import SemialgMoments.ThmE.Analytic.ModelD
public import SemialgMoments.New.SASpan
public import SemialgMoments.PairThms
public import SemialgMoments.New.FilteredJets
public import OAI.NumberTheory.Transcendence.MumfordTate.Laurent.Puiseux

/-!
# Period rings from the expansion homomorphism

* `lau`: Laurent series as Hahn series; `hahnG` of a Laurent sum is its Laurent series.
* `expFN_of_LRel`: on elements with a Laurent expansion, `expFN` is that expansion.
* `coefSub`, `coefAdd`: Hahn series with coefficients in a subring or an additive subgroup.
* The rings `PzE ⊆ PpE`, `VpiE`, `VBE` (coefficients in `ℚ̄`, `𝒫`, `π𝒫`, `𝔅 = ⋃ π^{-k} 𝒮_k`) and
  their axioms: invpi (`eq_zero_of_piP`), Proposition pilevel(3) (`saSpan_period_level`), and
  `A₀ ⊆ Pz`.
-/

@[expose] public section
noncomputable section

open Filter Topology Set Metric Complex Polynomial Finset LaurentSeries
open scoped Classical

namespace SemialgMoments.ThmE.Analytic

open SemialgMoments.Monodromy SemialgMoments.ArithVar unitInterval

/-! ### Laurent series as Hahn series -/

/-- `ℂ((X)) → HS`, `X ↦ r^{1/e}`. -/
def lau {e : ℕ} (he : 0 < e) : LaurentSeries ℂ →+* HS :=
  HahnSeries.embDomainRingHom (phiE e) (phiE_injective he) (phiE_le he)

theorem puis_eq_lau {e : ℕ} (he : 0 < e) (T : PowerSeries ℂ) :
    puis he T = lau he (T : LaurentSeries ℂ) := rfl

theorem lau_coeff {e : ℕ} (he : 0 < e) (α : LaurentSeries ℂ) (n : ℤ) :
    (lau he α).coeff (phiE e n) = α.coeff n := by
  simp only [lau, HahnSeries.embDomainRingHom_apply]
  exact HahnSeries.embDomain_coeff

theorem lau_coeff_notMem {e : ℕ} (he : 0 < e) (α : LaurentSeries ℂ) {x : Ex}
    (hx : x ∉ Set.range (phiE e)) : (lau he α).coeff x = 0 := by
  simp only [lau, HahnSeries.embDomainRingHom_apply]
  exact HahnSeries.embDomain_of_notMem_range hx

theorem lau_single {e : ℕ} (he : 0 < e) (n : ℤ) (c : ℂ) :
    lau he (HahnSeries.single n c) = HahnSeries.single (phiE e n) c := by
  simp only [lau, HahnSeries.embDomainRingHom_apply]
  exact HahnSeries.embDomain_single

/-- Every coefficient of `lau α` is `0` or a coefficient of `α`. -/
theorem lau_coeff_mem {e : ℕ} (he : 0 < e) (α : LaurentSeries ℂ) (x : Ex) :
    (lau he α).coeff x = 0 ∨ ∃ n, (lau he α).coeff x = α.coeff n := by
  by_cases hx : x ∈ Set.range (phiE e)
  · obtain ⟨n, rfl⟩ := hx
    exact Or.inr ⟨n, lau_coeff he α n⟩
  · exact Or.inl (lau_coeff_notMem he α hx)

/-- **A Laurent sum has an expansion, and its Hahn series is its Laurent series.** -/
theorem laurent_convExp {α : LaurentSeries ℂ} {r : ℝ} {f : ℂ → ℂ} (hr : 0 < r)
    (hα : Represents α r f) :
    ∃ g : ℂ → ℂ, ConvExp (fun x : ℝ => f x) 1 α.order 0 (fun _ => g) ∧
      hahnOf 1 one_pos α.order 0 (fun _ => g) = lau one_pos α := by
  obtain ⟨g, hg, hfg, -⟩ := hα.normal
  have hg0 : AnalyticAt ℂ g 0 := hg 0 (mem_ball_self hr)
  refine ⟨g, ⟨one_pos, fun _ => hg0, ?_⟩, ?_⟩
  · have hsmall : ∀ᶠ x in 𝓝[>] (0 : ℝ), x < r := nhdsWithin_le_nhds (Iio_mem_nhds hr)
    filter_upwards [hsmall, self_mem_nhdsWithin] with x hx (hx0 : 0 < x)
    have hmem : (x : ℂ) ∈ punctured r :=
      ⟨by exact_mod_cast hx0.ne', by rw [norm_real, Real.norm_of_nonneg hx0.le]; exact hx⟩
    rw [hfg hmem]
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, one_mul, Nat.cast_one,
      div_one, Real.rpow_one, Real.rpow_intCast, ofReal_zpow]
  · -- the Taylor series of `g` is the power series part of `α`
    have hat : AtZero (α.powerSeriesPart : LaurentSeries ℂ) g := by
      filter_upwards [punctured_mem hr] with z hz
      have h1 := (hα hz.1 hz.2).part hz.1
      rw [hfg hz, ← mul_assoc, ← zpow_add₀ hz.1, neg_add_cancel, zpow_zero, one_mul] at h1
      exact h1
    have ht : (OAI.NumberTheory.Transcendence.taylorSeries 0 g : LaurentSeries ℂ) =
        α.powerSeriesPart := (AtZero.taylor hg0).unique hat
    have ht' : ArithVar.taylor g = α.powerSeriesPart := HahnSeries.ofPowerSeries_injective ht
    rw [hahnOf]
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, CharP.cast_eq_zero, neg_zero]
    rw [ht', puis_eq_lau]
    conv_rhs => rw [← single_order_mul_powerSeriesPart α]
    rw [map_mul, lau_single]
    rfl

theorem hahnG_laurent {α : LaurentSeries ℂ} {r : ℝ} {f : ℂ → ℂ} (hr : 0 < r)
    (hα : Represents α r f) : HasExp (fun x : ℝ => f x) ∧
      hahnG (fun x : ℝ => f x) = lau one_pos α := by
  obtain ⟨g, hc, hh⟩ := laurent_convExp hr hα
  exact ⟨⟨_, _, _, _, hc⟩, by rw [hahnG_eq hc, hh]⟩

/-! ### `expFN` on elements with a Laurent expansion -/

variable {S : Set ℂ} (hS : S.Finite) {τ : ℝ}

local notation "FNτ" => FN (t₀ := (τ : ℂ)) hS
local notation "NRτ" => NR (τ : ℂ) hS

section LRel

variable (hray : RayFree S τ) (hτ : 0 < τ) (h0S : (0 : ℂ) ∈ S)

theorem ray_eq_raySeg (s : ℝ) : (⇑(ray τ s) : I → ℂ) = ⇑(raySeg τ s) := by
  funext t
  rw [raySeg_apply]
  simp [ray, seg_apply]

include hray in
theorem ctr_eq_of_rayRep {s : ℝ} (hs : 0 < s) (hsτ : s ≤ τ) {φ : O S (τ : ℂ)} {Φ : ℂ → ℂ}
    (h : RayRep s φ Φ) : ctr hray hs hsτ φ = (Φ : Germ (𝓝 (s : ℂ)) ℂ) := by
  obtain ⟨hF, hF0⟩ := ctrF_spec hray hs hsτ φ
  rw [ray_eq_raySeg] at hF
  exact Germ.coe_eq.2 (h _ hF hF0)

theorem expFN_of_LRel {x : FNτ} {α : LaurentSeries ℂ} (hx : LRel hS hray x α) :
    expFN hS hray hτ h0S x = lau one_pos α := by
  obtain ⟨a, b, hb, rfl, r, hr, hrep, s, hs, hsτ, hsr, h⟩ := hx
  obtain ⟨Ra, Φa, ha⟩ := exists_rayData hS hray hτ h0S a
  obtain ⟨Rb, Φb, hbd⟩ := exists_rayData hS hray hτ h0S b
  set m : ℝ := min r (min Ra Rb) with hmdef
  have hm : 0 < m := lt_min hr (lt_min ha.1 hbd.1)
  set s₁ : ℝ := min s m / 2 with hs₁def
  have hsm : 0 < min s m := lt_min hs hm
  have hs₁ : 0 < s₁ := by rw [hs₁def]; positivity
  have hs₁s : s₁ ≤ s := by have := min_le_left s m; linarith
  have hs₁m : s₁ < m := by have := min_le_right s m; linarith
  have hmRa : m ≤ Ra := (min_le_right _ _).trans (min_le_left _ _)
  have hmRb : m ≤ Rb := (min_le_right _ _).trans (min_le_right _ _)
  have hmr : m ≤ r := min_le_left _ _
  have hs₁τ : s₁ ≤ τ := hs₁s.trans hsτ
  have h1 := lrel_down hray hrep hs hsτ hsr h hs₁ hs₁s
  rw [ctr_eq_of_rayRep hray hs₁ _ (ha.2.2.1 s₁ hs₁ hs₁τ (lt_of_lt_of_le hs₁m hmRa)),
    ctr_eq_of_rayRep hray hs₁ _ (hbd.2.2.1 s₁ hs₁ hs₁τ (lt_of_lt_of_le hs₁m hmRb)),
    ← Germ.coe_mul] at h1
  have hloc : (Φb * α.sumAt) =ᶠ[𝓝 (s₁ : ℂ)] Φa := Germ.coe_eq.1 h1
  -- identity theorem on a half disc
  obtain ⟨hDo, hDc⟩ := halfDisc_props m
  have hsub : {z : ℂ | 0 < z.re} ∩ ball 0 m ⊆ punctured r := fun z hz =>
    ⟨fun h0 => by simp [h0] at hz, lt_of_lt_of_le (mem_ball_zero_iff.1 hz.2) hmr⟩
  have hF1 : AnalyticOnNhd ℂ (Φb * α.sumAt) ({z : ℂ | 0 < z.re} ∩ ball 0 m) := fun z hz =>
    (hbd.2.1 z (halfDisc_sub_slit hmRb hz)).mul (hrep.analyticOnNhd z (hsub hz))
  have hF2 : AnalyticOnNhd ℂ Φa ({z : ℂ | 0 < z.re} ∩ ball 0 m) := fun z hz =>
    ha.2.1 z (halfDisc_sub_slit hmRa hz)
  have hident := hF1.eqOn_of_preconnected_of_eventuallyEq hF2 hDc
    (ofReal_mem_halfDisc hs₁ hs₁m) hloc
  have hsmall : ∀ᶠ y : ℝ in 𝓝[>] (0 : ℝ), y < m := nhdsWithin_le_nhds (Iio_mem_nhds hm)
  have hev : ∀ᶠ y : ℝ in 𝓝[>] (0 : ℝ), Φb y * α.sumAt y = Φa y := by
    filter_upwards [hsmall, self_mem_nhdsWithin] with y hy (hy0 : 0 < y)
    exact hident (ofReal_mem_halfDisc hy0 hy)
  obtain ⟨hEα, hα⟩ := hahnG_laurent hr hrep
  have hprod : hahnG (fun y : ℝ => Φa y) = hahnG (fun y : ℝ => Φb y) * lau one_pos α := by
    rw [← hα, ← hahnG_mul hbd.2.2.2 hEα]
    exact (hahnG_congr (hbd.2.2.2.mul hEα) hev).symm
  have hb0 : expNR hS hray hτ h0S b ≠ 0 :=
    (map_ne_zero_iff _ (expNR_injective hS hray hτ h0S)).2 hb
  rw [map_div₀, expFN_algebraMap, expFN_algebraMap, expNR_eq hS hray hτ h0S ha,
    hprod, ← expNR_eq hS hray hτ h0S hbd, mul_div_cancel_left₀ _ hb0]

end LRel

/-! ### Coefficient rings -/

/-- Hahn series with all coefficients in a subring. -/
def coefSub (A : Subring ℂ) : Subring HS where
  carrier := {H | ∀ i, H.coeff i ∈ A}
  zero_mem' i := by simp
  one_mem' i := by
    rw [HahnSeries.coeff_one]
    split_ifs
    · exact A.one_mem
    · exact A.zero_mem
  add_mem' ha hb i := by rw [HahnSeries.coeff_add]; exact A.add_mem (ha i) (hb i)
  neg_mem' ha i := by rw [HahnSeries.coeff_neg]; exact A.neg_mem (ha i)
  mul_mem' ha hb i := by
    rw [HahnSeries.coeff_mul]
    exact A.sum_mem fun ij _ => A.mul_mem (ha _) (hb _)

/-- Hahn series with all coefficients in an additive subgroup. -/
def coefAdd (V : AddSubgroup ℂ) : AddSubgroup HS where
  carrier := {H | ∀ i, H.coeff i ∈ V}
  zero_mem' i := by simp
  add_mem' ha hb i := by rw [HahnSeries.coeff_add]; exact V.add_mem (ha i) (hb i)
  neg_mem' ha i := by rw [HahnSeries.coeff_neg]; exact V.neg_mem (ha i)

theorem coefAdd_mul {A : Subring ℂ} {V : AddSubgroup ℂ} (hAV : ∀ a ∈ A, ∀ v ∈ V, a * v ∈ V)
    {H H' : HS} (hH : H ∈ coefSub A) (hH' : H' ∈ coefAdd V) : H * H' ∈ coefAdd V := fun i => by
  rw [HahnSeries.coeff_mul]
  exact V.sum_mem fun ij _ => hAV _ (hH _) _ (hH' _)

/-- `ℚ̄` as a subring of `ℂ`. -/
def AQ : Subring ℂ := (algebraicClosure ℚ ℂ).toSubalgebra.toSubring

/-- The ring of periods. -/
def PR : Subring ℂ := Problem26.KZ.periodRing.toSubring

/-- `π𝒫`. -/
def piV : AddSubgroup ℂ where
  carrier := {c | piP c}
  zero_mem' := ⟨0, zero_mem _, by simp⟩
  add_mem' := by
    rintro _ _ ⟨p, hp, rfl⟩ ⟨q, hq, rfl⟩
    exact ⟨p + q, add_mem hp hq, by ring⟩
  neg_mem' := by
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨-p, neg_mem hp, by ring⟩

theorem pi_ne_zero' : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero

theorem piPow_mem (k : ℕ) : ((Real.pi : ℂ) ^ k) ∈ saSpan k := by
  rcases k with _ | k
  · simpa using one_mem_saSpan 0
  · exact pi_pow_mem_saSpan k

/-- `𝔅 = ⋃_k π^{-k} 𝒮_k`. -/
def BV : AddSubgroup ℂ where
  carrier := {c | ∃ k : ℕ, c * (Real.pi : ℂ) ^ k ∈ saSpan k}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro c c' ⟨k, hk⟩ ⟨k', hk'⟩
    refine ⟨k + k', ?_⟩
    have h1 := mul_mem_saSpan hk (piPow_mem k')
    have h2 := mul_mem_saSpan hk' (piPow_mem k)
    rw [add_comm k' k] at h2
    have := (saSpan (k + k')).add_mem h1 h2
    convert this using 1
    rw [pow_add]; ring
  neg_mem' := by
    rintro c ⟨k, hk⟩
    exact ⟨k, by rw [neg_mul]; exact (saSpan k).neg_mem hk⟩

theorem AQ_le_PR {c : ℂ} (hc : c ∈ AQ) : c ∈ PR :=
  Problem26.KZ.periodRing.algebraMap_mem ⟨c, hc⟩

theorem piV_le_PR {c : ℂ} (hc : c ∈ piV) : c ∈ PR := by
  obtain ⟨p, hp, rfl⟩ := hc
  exact mul_mem Problem26.KZ.pi_mem_periodRing hp

theorem PR_mul_piV {a v : ℂ} (ha : a ∈ PR) (hv : v ∈ piV) : a * v ∈ piV := by
  obtain ⟨p, hp, rfl⟩ := hv
  exact ⟨a * p, mul_mem ha hp, by ring⟩

theorem AQ_mul_BV {a v : ℂ} (ha : a ∈ AQ) (hv : v ∈ BV) : a * v ∈ BV := by
  obtain ⟨k, hk⟩ := hv
  exact ⟨k, by rw [mul_assoc]; exact qbar_mul_mem_saSpan ha hk⟩

theorem piV_BV {c : ℂ} (h1 : c ∈ piV) (h2 : c ∈ BV) : c = 0 := by
  obtain ⟨p, hp, rfl⟩ := h1
  obtain ⟨k, hk⟩ := h2
  have h := saSpan_period_level hk hp (by ring)
  rcases mul_eq_zero.1 h with h | h
  · exact h
  · exact (pow_ne_zero k pi_ne_zero' h).elim

theorem piV_AQ {c : ℂ} (h1 : c ∈ piV) (h2 : c ∈ AQ) : c = 0 :=
  eq_zero_of_piP h2 h1

/-! ### Algebraic functions have algebraic expansions (Newton–Puiseux) -/

/-- `ℚ̄` as a type. -/
abbrev Ab : Type := ↥(algebraicClosure ℚ ℂ)

instance : IsAlgClosed Ab := IsAlgClosure.isAlgClosed ℚ

/-- `ℚ̄((X)) → HS`, `X ↦ r^{1/e}`. -/
def EA (e : ℕ+) : LaurentSeries Ab →+* HS := (lau (e := (e : ℕ)) e.pos).comp mapA

theorem phiE_mul (e : ℕ+) (m : ℤ) : phiE (e : ℕ) ((e : ℕ) * m) = phiE ((1 : ℕ+) : ℕ) m := by
  rw [phiE_apply, phiE_apply]
  have he : ((e : ℕ) : ℚ) ≠ 0 := by exact_mod_cast e.pos.ne'
  congr 2
  push_cast
  field_simp

theorem EA_expand (e : ℕ+) (β : LaurentSeries Ab) :
    EA e (LaurentSeries.expand e β) = EA 1 β := by
  ext x
  simp only [EA, RingHom.comp_apply]
  by_cases hx : x ∈ Set.range (phiE (e : ℕ))
  · obtain ⟨n, rfl⟩ := hx
    rw [lau_coeff, mapA_coeff, LaurentSeries.coeff_expand]
    split_ifs with hd
    · obtain ⟨m, rfl⟩ := hd
      rw [phiE_mul e m, show (((e : ℕ) : ℤ) * m) / ((e : ℕ) : ℤ) = m by
        rw [Int.mul_ediv_cancel_left _ (by exact_mod_cast e.pos.ne')], lau_coeff, mapA_coeff]
    · rw [lau_coeff_notMem]
      · rfl
      rintro ⟨m, hm⟩
      rw [← phiE_mul e m] at hm
      exact hd ⟨m, (phiE_injective e.pos hm).symm⟩
  · rw [lau_coeff_notMem _ _ hx, lau_coeff_notMem]
    rintro ⟨m, hm⟩
    exact hx ⟨(e : ℕ) * m, by rw [phiE_mul]; exact hm⟩

theorem EA_comp_expand (e : ℕ+) :
    (EA e).comp (LaurentSeries.expand e).toRingHom = EA 1 :=
  RingHom.ext fun β => EA_expand e β

theorem EA_coeff_mem (e : ℕ+) (γ : LaurentSeries Ab) (x : Ex) : (EA e γ).coeff x ∈ AQ := by
  rcases lau_coeff_mem (e := (e : ℕ)) e.pos (mapA γ) x with h | ⟨n, h⟩
  · simp only [EA, RingHom.comp_apply]; rw [h]; exact AQ.zero_mem
  · simp only [EA, RingHom.comp_apply]; rw [h, mapA_coeff]; exact (γ.coeff n).2

section Rings

variable (hray : RayFree S τ) (hτ : 0 < τ) (h0S : (0 : ℂ) ∈ S)

theorem expFN_K0N (c : K0N hS (τ := τ)) : ∃ β : LaurentSeries Ab,
    expFN hS hray hτ h0S c = EA 1 β := by
  obtain ⟨α, hL, halg⟩ := K0N_le_A0N hS hray hτ c.2
  obtain ⟨β, rfl⟩ := exists_mapA halg
  exact ⟨β, expFN_of_LRel hS hray hτ h0S hL⟩

/-- **An element algebraic over `ℚ̄(t)` has an expansion with algebraic coefficients.** -/
theorem alg_coeff_mem {x : FNτ} (hx : IsAlgebraic (K0N hS (τ := τ)) x) (i : Ex) :
    (expFN hS hray hτ h0S x).coeff i ∈ AQ := by
  obtain ⟨p, hp0, hpx⟩ := hx
  choose β hβ using expFN_K0N hS hray hτ h0S
  set f : K0N hS (τ := τ) →+* HS := (expFN hS hray hτ h0S).comp (K0N hS (τ := τ)).subtype
  have hf : Function.Injective f :=
    (expFN hS hray hτ h0S).injective.comp Subtype.val_injective
  set q : Polynomial (LaurentSeries Ab) :=
    ∑ k ∈ p.support, Polynomial.monomial k (β (p.coeff k))
  have hqmap : q.map (EA 1) = p.map f := by
    refine Polynomial.ext fun k => ?_
    rw [Polynomial.coeff_map, Polynomial.coeff_map, Polynomial.finsetSum_coeff, map_sum]
    simp only [Polynomial.coeff_monomial]
    rw [Finset.sum_eq_single k (fun b _ hb => by rw [ite_eq_right hb, map_zero])
      (fun hk => by
        rw [ite_eq_left rfl]; rw [Polynomial.mem_support_iff, not_not] at hk
        rw [hk, ← hβ, ZeroMemClass.coe_zero, map_zero])]
    rw [ite_eq_left rfl]
    exact (hβ _).symm
  have hroot : (p.map f).IsRoot (expFN hS hray hτ h0S x) := by
    rw [Polynomial.IsRoot, Polynomial.eval_map]
    have := congrArg (expFN hS hray hτ h0S) hpx
    rw [map_zero, Polynomial.aeval_def, Polynomial.hom_eval₂] at this
    exact this
  have hpm : p.map f ≠ 0 := (Polynomial.map_ne_zero_iff hf).2 hp0
  obtain ⟨e, hsp⟩ := OAI.NumberTheory.Transcendence.MumfordTate.Puiseux.splits q
  have hcomp : (q.map (LaurentSeries.expand e).toRingHom).map (EA e) = p.map f := by
    rw [Polynomial.map_map, EA_comp_expand, hqmap]
  have hq' : q.map (LaurentSeries.expand e).toRingHom ≠ 0 := by
    intro h
    rw [h, Polynomial.map_zero] at hcomp
    exact hpm hcomp.symm
  rw [← hcomp] at hroot
  obtain ⟨γ, hγ⟩ := hsp.mem_range_of_isRoot hq' hroot
  rw [← hγ]
  exact EA_coeff_mem e γ i

/-- **The period rings.** -/
def periodRingsE : PeriodRings hS (K0N hS (τ := τ)) (A0N hS hray hτ) where
  Pz := (coefSub AQ).comap (expFN hS hray hτ h0S)
  A0_le_Pz x hx i := by
    obtain ⟨α, hL, halg⟩ := hx
    show (expFN hS hray hτ h0S x).coeff i ∈ AQ
    rw [expFN_of_LRel hS hray hτ h0S hL]
    rcases lau_coeff_mem one_pos α i with h | ⟨n, h⟩
    · rw [h]; exact AQ.zero_mem
    · rw [h]; exact halg n
  alg_mem_Pz x hx i := alg_coeff_mem hS hray hτ h0S hx i
  Pp := (coefSub PR).comap (expFN hS hray hτ h0S)
  Pz_le_Pp x hx i := AQ_le_PR (hx i)
  Vpi := (coefAdd piV).comap (expFN hS hray hτ h0S).toAddMonoidHom
  Vpi_le_Pp x hx i := piV_le_PR (hx i)
  Vpi_mul a ha v hv := by
    show expFN hS hray hτ h0S (a * v) ∈ coefAdd piV
    rw [map_mul]
    exact coefAdd_mul (fun _ h1 _ h2 => PR_mul_piV h1 h2) ha hv
  VB := (coefAdd BV).comap (expFN hS hray hτ h0S).toAddMonoidHom
  VB_mul a ha v hv := by
    show expFN hS hray hτ h0S (a * v) ∈ coefAdd BV
    rw [map_mul]
    exact coefAdd_mul (fun _ h1 _ h2 => AQ_mul_BV h1 h2) ha hv
  pi_B x h1 h2 := by
    apply (expFN hS hray hτ h0S).injective
    rw [map_zero]
    ext i
    exact piV_BV (h1 i) (h2 i)
  pi_Pz x h1 h2 := by
    apply (expFN hS hray hτ h0S).injective
    rw [map_zero]
    ext i
    exact piV_AQ (h1 i) (h2 i)

end Rings

end SemialgMoments.ThmE.Analytic
