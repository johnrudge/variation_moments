module

public import SemialgMoments.Families.CoreIdem
public import Mathlib.RingTheory.DedekindDomain.Different
public import Mathlib.RingTheory.Localization.AsSubring
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas

/-!
# Unramified height-one primes avoid the codifferent

**`CoreKey.key2`**: in the setting of `CoreIdem`, let `𝔭` be a prime of `B` over a height-one prime
`P'` of `R`, and suppose some `g ∈ P'` has `g u ∉ 𝔭²` for all `u ∉ 𝔭` (ramification index one).
Then every `μ` of the trace dual `B^*` lies in `B_𝔭`. (Mathlib's different ideal, over the DVR
`R_{P'}`.)
-/

@[expose] public section
noncomputable section

open Algebra Module

attribute [local instance] FractionRing.liftAlgebra FractionRing.isScalarTower_liftAlgebra
  Ideal.Quotient.field

namespace CoreKey

variable {R K B L : Type*} [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
  [CommRing B] [IsDomain B] [Algebra R B] [Field L] [Algebra B L] [IsFractionRing B L]
  [Algebra K L] [Algebra R L] [IsScalarTower R K L] [IsScalarTower R B L]
  [FiniteDimensional K L] [Algebra.IsSeparable K L] [IsIntegralClosure B R L]

/-- The local ring `R_{P'}` inside `K`. -/
abbrev O (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K] (P' : Ideal R) [P'.IsPrime] :
    Subalgebra R K :=
  Localization.subalgebra.ofField K P'.primeCompl P'.primeCompl_le_nonZeroDivisors

theorem mem_O {P' : Ideal R} [P'.IsPrime] (x : K) :
    x ∈ O K P' ↔ ∃ (a d : R) (_ : d ∈ P'.primeCompl), x = algebraMap R K a * (algebraMap R K d)⁻¹ :=
  Iff.rfl

theorem le_nzd [FaithfulSMul R B] (P' : Ideal R) [P'.IsPrime] :
    Algebra.algebraMapSubmonoid B P'.primeCompl ≤ nonZeroDivisors B := by
  rintro _ ⟨d, hd, rfl⟩
  refine mem_nonZeroDivisors_of_ne_zero ?_
  rw [map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective R B)]
  rintro rfl; exact hd P'.zero_mem

/-- `B_{P'}` inside `L`. -/
abbrev BO [FaithfulSMul R B] (L : Type*) [Field L] [Algebra B L] [IsFractionRing B L]
    (P' : Ideal R) [P'.IsPrime] : Subalgebra B L :=
  Localization.subalgebra.ofField L _ (le_nzd (B := B) P')

/-- **The codifferent at an unramified height-one prime.** -/
theorem key2 [FaithfulSMul R B] [IsIntegrallyClosed R] [IsNoetherianRing R] [Algebra ℚ R]
    (P' : Ideal R) [P'.IsPrime] (hP'1 : P'.height = 1) (𝔭 : Ideal B) [𝔭.IsPrime]
    (h𝔭 : 𝔭.comap (algebraMap R B) = P') (g : R) (hg : g ∈ P')
    (hunr : ∀ u : B, u ∉ 𝔭 → algebraMap R B g * u ∉ 𝔭 ^ 2)
    (μ : L) (hμ : μ ∈ CoreIdem.Bstar R K B L) :
    ∃ u : B, u ∉ 𝔭 ∧ ∃ b : B, algebraMap B L b = algebraMap B L u * μ := by
  classical
  have hle : P'.primeCompl ≤ nonZeroDivisors R := P'.primeCompl_le_nonZeroDivisors
  let O' := O K P'
  let B' := BO (B := B) L P'
  have memB' : ∀ x : L, x ∈ B' ↔ ∃ (a d : B) (_ : d ∈ Algebra.algebraMapSubmonoid B P'.primeCompl),
      x = algebraMap B L a * (algebraMap B L d)⁻¹ := fun x => Iff.rfl
  have hRL : ∀ r : R, algebraMap K L (algebraMap R K r) = algebraMap B L (algebraMap R B r) :=
    fun r => by rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
  have hOB : ∀ x : O', algebraMap K L x ∈ B' := by
    rintro ⟨x, hx⟩
    obtain ⟨a, d, hd, rfl⟩ := (mem_O x).1 hx
    refine (memB' _).2 ⟨algebraMap R B a, algebraMap R B d, ⟨d, hd, rfl⟩, ?_⟩
    rw [map_mul, map_inv₀, hRL, hRL]
  letI : Algebra O' B' :=
    (((algebraMap K L).comp O'.val.toRingHom).codRestrict B'.toSubsemiring hOB).toAlgebra
  haveI : IsScalarTower O' B' L := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : IsLocalization P'.primeCompl O' := Localization.subalgebra.isLocalization_ofField K _ hle
  haveI : IsLocalization (Algebra.algebraMapSubmonoid B P'.primeCompl) B' :=
    Localization.subalgebra.isLocalization_ofField L _ (le_nzd (B := B) P')
  haveI : IsIntegrallyClosed O' := isIntegrallyClosed_of_isLocalization (S := O') P'.primeCompl hle
  haveI : IsNoetherianRing O' := IsLocalization.isNoetherianRing P'.primeCompl O' inferInstance
  haveI := KrullInter.dvr_of_height_one P' hP'1
  let eO : Localization.AtPrime P' ≃ₐ[R] O' := IsLocalization.algEquiv P'.primeCompl _ _
  haveI : IsPrincipalIdealRing O' := IsPrincipalIdealRing.of_surjective eO.toRingHom eO.surjective
  haveI : IsDedekindDomain O' := inferInstance
  -- `B'` is the integral closure of `O'` in `L`
  haveI : IsIntegralClosure B' O' L := by
    refine ⟨Subtype.val_injective, fun {x} => ⟨fun hx => ?_, ?_⟩⟩
    · obtain ⟨m, hm⟩ := IsIntegral.exists_multiple_integral_of_isLocalization P'.primeCompl x hx
      obtain ⟨b, hb⟩ := IsIntegralClosure.isIntegral_iff (A := B) (R := R) (B := L) |>.1 hm
      have hm0 : algebraMap B L (algebraMap R B m) ≠ 0 := by
        rw [map_ne_zero_iff _ (IsFractionRing.injective B L),
          map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective R B)]
        rintro h; exact m.2 (h ▸ P'.zero_mem)
      refine ⟨⟨_, (memB' (algebraMap B L b * (algebraMap B L (algebraMap R B m))⁻¹)).2
        ⟨b, _, ⟨m, m.2, rfl⟩, rfl⟩⟩, ?_⟩
      change algebraMap B L b * (algebraMap B L (algebraMap R B m))⁻¹ = x
      rw [hb, Submonoid.smul_def, Algebra.smul_def, ← IsScalarTower.algebraMap_apply,
        IsScalarTower.algebraMap_apply R B L]
      field_simp
    · rintro ⟨⟨y, hy⟩, rfl⟩
      obtain ⟨a, d, ⟨d', hd', rfl⟩, rfl⟩ := (memB' y).1 hy
      have h1 : IsIntegral O' (algebraMap B L a) :=
        ((IsIntegralClosure.isIntegral R L a).algebraMap (B := L)).tower_top
      have hdinv : ((algebraMap B L (algebraMap R B d'))⁻¹) ∈ (algebraMap O' L).range := by
        refine ⟨⟨(algebraMap R K d')⁻¹, (mem_O _).2 ⟨1, d', hd', by simp⟩⟩, ?_⟩
        change algebraMap K L (algebraMap R K d')⁻¹ = _
        rw [map_inv₀, hRL]
      obtain ⟨o, ho⟩ := hdinv
      change IsIntegral O' (algebraMap B L a * (algebraMap B L (algebraMap R B d'))⁻¹)
      rw [← ho]
      exact h1.mul isIntegral_algebraMap
  haveI : IsDedekindDomain B' := IsIntegralClosure.isDedekindDomain O' K L B'
  haveI : Module.Finite O' B' := IsIntegralClosure.finite O' K L B'
  haveI : IsTorsionFree O' B' := IsIntegralClosure.isTorsionFree O' L
  -- the primes
  haveI : IsLocalRing O' := IsLocalization.AtPrime.isLocalRing O' P'
  let p := IsLocalRing.maximalIdeal O'
  have hpmap : P'.map (algebraMap R O') = p := IsLocalization.AtPrime.map_eq_maximalIdeal P' O'
  have hdisj : Disjoint (Algebra.algebraMapSubmonoid B P'.primeCompl : Set B) 𝔭 := by
    rw [Set.disjoint_left]
    rintro _ ⟨d, hd, rfl⟩ h
    exact hd (h𝔭 ▸ Ideal.mem_comap.2 h)
  let 𝔓 := 𝔭.map (algebraMap B B')
  haveI h𝔓p : 𝔓.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint _ B' 𝔭 ‹_› hdisj
  have hBB' : Function.Injective (algebraMap B B') :=
    IsLocalization.injective B' (le_nzd (B := B) P')
  have hgB : algebraMap R B g ∈ 𝔭 := by rw [← Ideal.mem_comap, h𝔭]; exact hg
  have hg0 : g ≠ 0 := by
    rintro rfl
    have := hunr 1 (fun h => (Ideal.IsPrime.ne_top ‹_›) ((Ideal.eq_top_iff_one _).2 h))
    simp at this
  have h𝔓0 : 𝔓 ≠ ⊥ := by
    intro h
    have : algebraMap B B' (algebraMap R B g) ∈ 𝔓 := Ideal.mem_map_of_mem _ hgB
    rw [h, Ideal.mem_bot, map_eq_zero_iff _ hBB',
      map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective R B)] at this
    exact hg0 this
  haveI h𝔓m : 𝔓.IsMaximal := h𝔓p.isMaximal h𝔓0
  have halg : ∀ r : R, algebraMap O' B' (algebraMap R O' r) = algebraMap B B' (algebraMap R B r) :=
    fun r => Subtype.ext (by
      change algebraMap K L (algebraMap R K r) = algebraMap B L (algebraMap R B r)
      exact hRL r)
  have hple : p ≤ 𝔓.comap (algebraMap O' B') := by
    rw [← hpmap, Ideal.map_le_iff_le_comap]
    intro r hr
    rw [Ideal.mem_comap, Ideal.mem_comap, halg]
    exact Ideal.mem_map_of_mem _ (by rw [← Ideal.mem_comap, h𝔭]; exact hr)
  haveI hlies : 𝔓.LiesOver p :=
    ⟨(IsLocalRing.maximalIdeal.isMaximal O').eq_of_le (Ideal.IsPrime.comap _).ne_top hple⟩
  -- `p B' = 𝔓 * Q'` with `Q'` coprime to `𝔓`
  have hgI : algebraMap B B' (algebraMap R B g) ∈ p.map (algebraMap O' B') := by
    rw [← halg]; exact Ideal.mem_map_of_mem _ (hpmap ▸ Ideal.mem_map_of_mem _ hg)
  have hI0 : p.map (algebraMap O' B') ≠ ⊥ := by
    intro h; rw [h, Ideal.mem_bot, map_eq_zero_iff _ hBB',
      map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective R B)] at hgI
    exact hg0 hgI
  obtain ⟨Q', hcop, hI⟩ := Ideal.eq_prime_pow_mul_coprime hI0 𝔓
  set c := Multiset.count 𝔓 (UniqueFactorizationMonoid.normalizedFactors (p.map (algebraMap O' B')))
  have hIle : p.map (algebraMap O' B') ≤ 𝔓 := Ideal.map_le_iff_le_comap.2 hlies.over.le
  have hc1 : c = 1 := by
    rcases Nat.lt_or_ge c 1 with h | h
    · exfalso
      rw [Nat.lt_one_iff.1 h, pow_zero, one_mul] at hI
      apply h𝔓m.ne_top
      have hQ : Q' ≤ 𝔓 := hI ▸ hIle
      rw [← hcop, sup_eq_left.2 hQ]
    rcases Nat.lt_or_ge c 2 with h' | h'
    · omega
    · exfalso
      have h2 : p.map (algebraMap O' B') ≤ 𝔓 ^ 2 := by
        rw [hI]; exact Ideal.mul_le_left.trans (Ideal.pow_le_pow_right h')
      have := h2 hgI
      rw [← Ideal.map_pow] at this
      obtain ⟨⟨a, ⟨_, d, hd, rfl⟩⟩, ha⟩ :=
        (IsLocalization.mem_map_algebraMap_iff (Algebra.algebraMapSubmonoid B P'.primeCompl) B').1
          this
      rw [← map_mul] at ha
      have := hBB' ha
      apply hunr (algebraMap R B d) (fun h => hd (h𝔭 ▸ Ideal.mem_comap.2 h))
      rw [this]; exact a.2
  rw [hc1, pow_one] at hI
  -- separability
  haveI : CharZero (O' ⧸ p) := charZero_of_injective_ringHom
    (f := (algebraMap O' (O' ⧸ p)).comp ((algebraMap R O').comp (algebraMap ℚ R)))
    (RingHom.injective _)
  haveI : CharZero (FractionRing O') := charZero_of_injective_ringHom
    (f := (algebraMap O' (FractionRing O')).comp ((algebraMap R O').comp (algebraMap ℚ R)))
    (RingHom.injective _)
  haveI : Module.Finite (O' ⧸ p) (B' ⧸ 𝔓) :=
    Module.Finite.of_restrictScalars_finite O' (O' ⧸ p) (B' ⧸ 𝔓)
  haveI : Algebra.IsAlgebraic (O' ⧸ p) (B' ⧸ 𝔓) := Algebra.IsAlgebraic.of_finite _ _
  haveI : Algebra.IsSeparable (O' ⧸ p) (B' ⧸ 𝔓) :=
    Algebra.IsAlgebraic.isSeparable_of_perfectField
  have H : RingHom.comp (algebraMap (FractionRing O') (FractionRing B'))
      ↑(FractionRing.algEquiv O' K).symm.toRingEquiv =
        RingHom.comp ↑(FractionRing.algEquiv B' L).symm.toRingEquiv (algebraMap K L) := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors O')
    ext
    simp only [RingHom.coe_comp, RingHom.coe_coe,
      AlgEquiv.coe_ringEquiv, Function.comp_apply, AlgEquiv.commutes,
      ← IsScalarTower.algebraMap_apply]
    rw [IsScalarTower.algebraMap_apply O' B' L, AlgEquiv.commutes, ← IsScalarTower.algebraMap_apply]
  haveI : Algebra.IsSeparable (FractionRing O') (FractionRing B') :=
    Algebra.IsSeparable.of_equiv_equiv _ _ H
  have hnd := not_dvd_differentIdeal_of_isCoprime_of_isSeparable O' 𝔓 Q'
    (Ideal.isCoprime_iff_sup_eq.mpr hcop) hI.symm
  rw [Ideal.dvd_iff_le, IsConcreteLE.not_le_iff_exists] at hnd
  obtain ⟨d, hd, hd𝔓⟩ := hnd
  have hdmem : algebraMap B' L d ∈ IsLocalization.coeSubmodule L (differentIdeal O' B') :=
    ⟨d, hd, rfl⟩
  rw [coeSubmodule_differentIdeal O' K B'] at hdmem
  have hμ' : μ ∈ Submodule.traceDual O' K (1 : Submodule B' L) := by
    rw [Submodule.mem_traceDual]
    intro a ha
    obtain ⟨y, rfl⟩ := Submodule.mem_one.1 ha
    obtain ⟨b, m, ⟨r, hr, rfl⟩, hy⟩ := (memB' y).1 y.2
    obtain ⟨t, ht⟩ := hμ b
    refine ⟨⟨algebraMap R K t * (algebraMap R K r)⁻¹, (mem_O _).2 ⟨t, r, hr, rfl⟩⟩, ?_⟩
    change algebraMap R K t * (algebraMap R K r)⁻¹ = traceForm K L μ (y : L)
    rw [traceForm_apply, hy, ← hRL, ← map_inv₀ (algebraMap K L)]
    have e1 : μ * (algebraMap B L b * algebraMap K L (algebraMap R K r)⁻¹) =
        (algebraMap R K r)⁻¹ • (μ * algebraMap B L b) := by rw [Algebra.smul_def]; ring
    rw [e1, LinearMap.map_smul, smul_eq_mul, ← ht, mul_comm]
  obtain ⟨y, hy⟩ := Submodule.mem_one.1 (Submodule.mem_div_iff_forall_mul_mem.1 hdmem μ hμ')
  obtain ⟨bd, md, ⟨rd, hrd, rfl⟩, hdL⟩ := (memB' d).1 d.2
  obtain ⟨by', my, ⟨ry, hry, rfl⟩, hyL⟩ := (memB' y).1 y.2
  have hnot : ∀ r : R, r ∈ P'.primeCompl → algebraMap R B r ∉ 𝔭 :=
    fun r hr h => hr (h𝔭 ▸ Ideal.mem_comap.2 h)
  have hbd : bd ∉ 𝔭 := by
    intro hbd
    apply hd𝔓
    have h1 : d * algebraMap B B' (algebraMap R B rd) = algebraMap B B' bd := by
      apply Subtype.ext
      change (d : L) * algebraMap B L (algebraMap R B rd) = algebraMap B L bd
      have h0 : algebraMap B L (algebraMap R B rd) ≠ 0 := by
        rw [map_ne_zero_iff _ (IsFractionRing.injective B L),
          map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective R B)]
        rintro h; exact hrd (h ▸ P'.zero_mem)
      rw [hdL]; field_simp
    have h2 : d * algebraMap B B' (algebraMap R B rd) ∈ 𝔓 := h1 ▸ Ideal.mem_map_of_mem _ hbd
    refine (h𝔓p.mem_or_mem h2).resolve_right (fun h => ?_)
    have hu : IsUnit (algebraMap B B' (algebraMap R B rd)) :=
      IsLocalization.map_units B' (⟨_, rd, hrd, rfl⟩ : Algebra.algebraMapSubmonoid B P'.primeCompl)
    exact h𝔓p.ne_top (Ideal.eq_top_of_isUnit_mem _ h hu)
  refine ⟨bd * algebraMap R B ry, fun h => (Ideal.IsPrime.mem_or_mem ‹_› h).elim hbd
    (hnot ry hry), by' * algebraMap R B rd, ?_⟩
  have h0 : ∀ r : R, r ∈ P'.primeCompl → algebraMap B L (algebraMap R B r) ≠ 0 := by
    intro r hr
    rw [map_ne_zero_iff _ (IsFractionRing.injective B L),
      map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective R B)]
    rintro h; exact hr (h ▸ P'.zero_mem)
  have hy' : (y : L) = (d : L) * μ := hy
  rw [hyL, hdL] at hy'
  have := h0 rd hrd; have := h0 ry hry
  rw [map_mul, map_mul]
  field_simp at hy' ⊢
  linear_combination hy'

/-- **KEY**: `ψ` maps the trace dual into `T`. -/
theorem key [FaithfulSMul R B] [IsIntegrallyClosed R] [IsNoetherianRing R] [Algebra ℚ R]
    {T : Type*} [CommRing T] [IsDomain T] [IsNoetherianRing T] [IsIntegrallyClosed T]
    [Algebra R T] [FaithfulSMul R T] (ψ : B →ₐ[R] T)
    (hgd : ∀ Q : Ideal T, Q.IsPrime → (Q.comap (algebraMap R T)).height ≤ Q.height)
    (hunr : ∀ Q : Ideal T, Q.IsPrime → Q.height = 1 → Q.comap (algebraMap R T) ≠ ⊥ →
      ∃ g ∈ Q.comap (algebraMap R T), ∀ s : T, s ∉ Q → algebraMap R T g * s ∉ Q ^ 2) :
    ∀ μ ∈ CoreIdem.Bstar R K B L, ∀ r : R, r ≠ 0 → ∀ b : B,
      algebraMap B L b = algebraMap R L r * μ → ∃ t : T, ψ b = algebraMap R T r * t := by
  classical
  intro μ hμ r hr b hb
  let E := FractionRing T
  have hrT : algebraMap R T r ≠ 0 := (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective R T)).2 hr
  have hrE : algebraMap T E (algebraMap R T r) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective T E)).2 hrT
  obtain ⟨t, ht⟩ := KrullInter.mem_of_forall_height_one (A := T) (K := E)
    (algebraMap T E (ψ b) / algebraMap T E (algebraMap R T r)) (fun Q hQ h1 => by
      by_cases hP' : Q.comap (algebraMap R T) = ⊥
      · refine ⟨ψ b, algebraMap R T r, fun h => hr ?_, div_mul_cancel₀ _ hrE⟩
        have : r ∈ Q.comap (algebraMap R T) := h
        rw [hP'] at this; exact this
      · set P' := Q.comap (algebraMap R T)
        have hle := hgd Q hQ
        rw [h1] at hle
        have hne : P'.height ≠ 0 := fun h => hP' (Ideal.height_eq_zero_iff_eq_bot.1 h)
        have hP'1 : P'.height = 1 := by
          revert hle hne; generalize P'.height = n; intro hle hne
          match n with
          | ⊤ => exact absurd hle (by decide)
          | (n : ℕ) =>
            have : n ≤ 1 := by exact_mod_cast hle
            interval_cases n <;> simp_all
        let 𝔭 : Ideal B := Q.comap ψ.toRingHom
        haveI : 𝔭.IsPrime := Ideal.comap_isPrime _ _
        have h𝔭 : 𝔭.comap (algebraMap R B) = P' := by
          ext x; simp [𝔭, P', Ideal.mem_comap]
        obtain ⟨g, hg, hgQ⟩ := hunr Q hQ h1 hP'
        have hunrB : ∀ u : B, u ∉ 𝔭 → algebraMap R B g * u ∉ 𝔭 ^ 2 := by
          intro u hu hmem
          have hmap : ψ.toRingHom (algebraMap R B g * u) ∈ Q ^ 2 := by
            have := Ideal.mem_map_of_mem ψ.toRingHom hmem
            rw [Ideal.map_pow] at this
            exact Ideal.pow_right_mono (Ideal.map_comap_le) 2 this
          rw [map_mul] at hmap
          exact hgQ (ψ u) hu (by simpa using hmap)
        obtain ⟨u, hu, b', hb'⟩ := key2 P' hP'1 𝔭 h𝔭 g hg hunrB μ hμ
        have hrel : algebraMap R B r * b' = u * b := by
          apply IsFractionRing.injective B L
          rw [map_mul, map_mul, hb', hb, ← IsScalarTower.algebraMap_apply]; ring
        refine ⟨ψ b', ψ u, hu, ?_⟩
        have h2 := congrArg (fun z => algebraMap T E (ψ z)) hrel
        simp only [map_mul, AlgHom.commutes] at h2
        rw [div_mul_eq_mul_div, div_eq_iff hrE]
        linear_combination -h2)
  refine ⟨t, IsFractionRing.injective T E ?_⟩
  rw [map_mul, ht, mul_div_assoc']; exact (mul_div_cancel_left₀ _ hrE).symm

end CoreKey
