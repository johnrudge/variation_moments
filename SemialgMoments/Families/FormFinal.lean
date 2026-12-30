module

public import SemialgMoments.Families.FormMain
public import SemialgMoments.Families.TriHypProof
public import SemialgMoments.Families.RayZ1

/-!
# Lemma transportlemma for the fibre pair, on the rays of the manuscript

**`transportlemma_fibre`** (variation.tex, Lemma `transportlemma`, fibre pair): for an algebraic
cube datum there is a finite set `E` such that for every ray `s(r) = a + ξ r` or `s(r) = ξ/r`
(`a, ξ` algebraic, `ξ ≠ 0`, `0 < r < r₀`, `s(r) ∉ E`), every transported family of classes
`η_r ∈ H_q(F_{s(r)}, F_{s(r)} ∩ D; ℤ)` and every family of smooth closed `q`-forms `ρ_r` on the
fibres which restrict to zero on each component of `F_{s(r)} ∩ D` and whose coefficients in `z`
are restrictions of functions of `(r, y)` semialgebraic over the real algebraic numbers,
`r ↦ ∫_{η_r} ρ_r` belongs to `ℐ_q`.

The rays are reduced to `s = r` and `s = 1/r` by the affine change of observable
`U ↦ ξ⁻¹ (U - a)` (`shiftD`), which changes neither `Y` nor `D`; the triangulation in any degree
(`triAtQ`) and Hardt triviality (`ray_hardt`, `ray_hardt0`) for the shifted datum are then fed to
`transport_abstract`.
-/

@[expose] public section
noncomputable section

open Set Filter Topology Metric MeasureTheory

namespace SemialgMoments.ArithVar.VarN

namespace FormTransport

open FormStokes FormPair FormSA RayTop TrivChains TrivHyp CubeDatum FibStokesSA
open OAI.NumberTheory.Transcendence.Geo OAI.NumberTheory.Transcendence.Geo.SA

variable {𝔇 : CubeDatum} {q : ℕ}

/-! ## Triangulation in every degree -/

variable (𝔇) in
theorem triAtQ {kp : Set ℝ} [𝔇.CoeffK kp] : ∃ E : Set ℂ, E.Finite ∧ ∀ r : ℚ, 0 < r →
    (((r : ℝ) : ℂ))⁻¹ ∉ E → ∀ q, TriAt 𝔇 kp q (((r : ℝ) : ℂ))⁻¹ := by
  obtain ⟨E, hE, hR⟩ := faceRetrHyp 𝔇
  refine ⟨E, hE, fun r hr hs q Z' hZ' => ?_⟩
  obtain ⟨V, hKV, ⟨R⟩⟩ := hR _ hs (chainImg Z') (isCompact_chainImg (suppInC_of_suppIn hZ'.1))
    (chainImg_sub (suppInC_of_suppIn hZ'.1))
  obtain ⟨Z₁, k, hZ₁, hZ₁r, hg, hhom⟩ := face_collapse_aux R hZ'.1 hZ'.2 hKV
  obtain ⟨M, hM⟩ := exists_SC hr (isCompact_chainImg (suppInC_of_suppIn hZ₁))
    (chainImg_sub (suppInC_of_suppIn hZ₁))
  have hZS : SuppIn Z₁ (SC 𝔇 r M) := fun c hc =>
    ⟨(hZ₁ c hc).1, fun x hx => hM (mem_chainImg hc hx)⟩
  obtain ⟨V, hV, ⟨C⟩⟩ := exists_chart 𝔇 (kp := kp) r M
  obtain ⟨Z₃, hsa, hrel, hg3, hK⟩ := approx_chart' C (SC_sub_F hr M) hZS hZ₁r hg
  refine ⟨Sd^[k] Z₃, relCycC_Sd_iter k hrel, fun c hc => ?_, bdryInFaces_Sd_iter hg3,
    ⟨k, ((hhom.Sd_iter k).trans hK.toHomCF_Sd).symm⟩⟩
  obtain ⟨c₀, hc₀, j, -, rfl⟩ := mem_support_Sd_iter k hc
  exact (hsa c₀ hc₀).comp (sa_cell k j)

/-! ## The affine change of observable -/

variable (𝔇) in
/-- The cube datum with observable `ξ⁻¹ (U - a)`. -/
abbrev shiftD (a ξ : ℂ) : CubeDatum :=
  { 𝔇 with U := MvPolynomial.C ξ⁻¹ * (𝔇.U - MvPolynomial.C a) }

theorem shiftD_F {a ξ : ℂ} (hξ : ξ ≠ 0) (s : ℂ) : (shiftD 𝔇 a ξ).F s = 𝔇.F (a + ξ * s) := by
  ext y
  show (y ∈ 𝔇.Y ∧ MvPolynomial.eval y (MvPolynomial.C ξ⁻¹ * (𝔇.U - MvPolynomial.C a)) = s) ↔
    (y ∈ 𝔇.Y ∧ MvPolynomial.eval y 𝔇.U = a + ξ * s)
  simp only [map_mul, map_sub, MvPolynomial.eval_C]
  constructor
  · rintro ⟨hY, h⟩; refine ⟨hY, ?_⟩
    rw [← h]; field_simp; ring
  · rintro ⟨hY, h⟩; refine ⟨hY, ?_⟩
    rw [h]; field_simp; ring

theorem coeff_shiftU {a ξ : ℂ} (h𝔇 : 𝔇.Alg) (ha : a ∈ Problem26.KZ.Qbar)
    (hξ : ξ ∈ Problem26.KZ.Qbar) (d : Fin (𝔇.q + 1 + 𝔇.k) →₀ ℕ) :
    (MvPolynomial.C ξ⁻¹ * (𝔇.U - MvPolynomial.C a)).coeff d ∈ Problem26.KZ.Qbar := by
  have e : (MvPolynomial.C ξ⁻¹ * (𝔇.U - MvPolynomial.C a)).coeff d =
      ξ⁻¹ * (𝔇.U.coeff d - (MvPolynomial.C a : MvPolynomial (Fin (𝔇.q + 1 + 𝔇.k)) ℂ).coeff d) := by
    simp only [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_sub]
  have e2 : (MvPolynomial.C a : MvPolynomial (Fin (𝔇.q + 1 + 𝔇.k)) ℂ).coeff d =
      if 0 = d then a else 0 := by
    simp only [MvPolynomial.coeff_C]
  rw [e, e2]
  refine Problem26.KZ.Qbar.mul_mem (Problem26.KZ.Qbar.inv_mem hξ)
    (Problem26.KZ.Qbar.sub_mem (h𝔇.qbar_U d) ?_)
  split_ifs
  · exact ha
  · exact Problem26.KZ.Qbar.zero_mem

theorem shiftD_alg {a ξ : ℂ} (h𝔇 : 𝔇.Alg) (ha : a ∈ Problem26.KZ.Qbar)
    (hξ : ξ ∈ Problem26.KZ.Qbar) : (shiftD 𝔇 a ξ).Alg where
  qbar_eqs := h𝔇.qbar_eqs
  qbar_h := h𝔇.qbar_h
  qbar_b := h𝔇.qbar_b
  qbar_U := coeff_shiftU h𝔇 ha hξ

theorem CRelF_shiftD {a ξ : ℂ} (hξ : ξ ≠ 0) (s : ℂ) :
    (CRelF (shiftD 𝔇 a ξ) q s : Set (Chain q 𝔇.N)) = CRelF 𝔇 q (a + ξ * s) := by
  ext Z
  show (SuppIn Z ((shiftD 𝔇 a ξ).F s) ∧ RelCycle q Z ((shiftD 𝔇 a ξ).D ∩ (shiftD 𝔇 a ξ).F s)) ↔
    (SuppIn Z (𝔇.F (a + ξ * s)) ∧ RelCycle q Z (𝔇.D ∩ 𝔇.F (a + ξ * s)))
  rw [shiftD_F hξ]
  rfl

theorem bdryInFaces_shiftD {a ξ : ℂ} {Z : Chain q 𝔇.N} (h : BdryInFaces (shiftD 𝔇 a ξ) q Z) :
    BdryInFaces 𝔇 q Z := by
  cases q with
  | zero => trivial
  | succ q => exact h

theorem triAt_shiftD {kp : Set ℝ} {a ξ : ℂ} (hξ : ξ ≠ 0) {s : ℂ}
    (h : TriAt (shiftD 𝔇 a ξ) kp q s) : TriAt 𝔇 kp q (a + ξ * s) := by
  intro Z' hZ'
  have hZ'' : Z' ∈ CRelF (shiftD 𝔇 a ξ) q s := by
    rw [← SetLike.mem_coe, CRelF_shiftD hξ]; exact hZ'
  obtain ⟨Z, hZ, hsa, hf, hh⟩ := h Z' hZ''
  refine ⟨Z, ?_, hsa, bdryInFaces_shiftD hf, ?_⟩
  · have := shiftD_F (𝔇 := 𝔇) (a := a) hξ s
    rw [this] at hZ; exact hZ
  · have := shiftD_F (𝔇 := 𝔇) (a := a) hξ s
    rw [this] at hh; exact hh

/-- Hardt triviality is carried along the affine change of observable. -/
def HardtRay.ofShift {kp : Set ℝ} {a ξ : ℂ} (hξ : ξ ≠ 0) {sr' sr : ℝ → ℂ} {b : ℝ}
    (hsr : ∀ t, sr t = a + ξ * sr' t) (H : HardtRay (shiftD 𝔇 a ξ) kp sr' b) :
    HardtRay 𝔇 kp sr b where
  T := H.T
  sa := H.sa
  cont r₀ hr₀ := by
    have := H.cont r₀ hr₀
    rwa [shiftD_F hξ, ← hsr] at this
  id r₀ hr₀ y hy := H.id r₀ hr₀ y (by rw [shiftD_F hξ, ← hsr]; exact hy)
  maps r₀ hr₀ y hy t ht := by
    have := H.maps r₀ hr₀ y (by rw [shiftD_F hξ, ← hsr]; exact hy) t ht
    rw [shiftD_F hξ, ← hsr] at this
    exact this

/-! ## Rational base points and avoidance -/

theorem exists_rat_avoid {S : Set ℝ} (hS : S.Finite) {b : ℝ} (hb : 0 < b) :
    ∃ rq : ℚ, (rq : ℝ) ∈ Ioo 0 b ∧ (rq : ℝ) ∉ S := by
  classical
  set T := S ∩ Ioi 0 with hT
  have hTf : T.Finite := hS.subset inter_subset_left
  by_cases hne : T.Nonempty
  · set m := hTf.toFinset.min' (by simpa using hne) with hm
    have hmT : m ∈ T := by
      have := hTf.toFinset.min'_mem (by simpa using hne)
      simpa using this
    have hm0 : 0 < m := hmT.2
    obtain ⟨rq, h1, h2⟩ := exists_rat_btwn (lt_min hb hm0)
    refine ⟨rq, ⟨h1, h2.trans_le (min_le_left _ _)⟩, fun hS' => ?_⟩
    have hle : m ≤ (rq : ℝ) := hTf.toFinset.min'_le _ (by simpa using ⟨hS', h1⟩)
    linarith [h2.trans_le (min_le_right b m)]
  · obtain ⟨rq, h1, h2⟩ := exists_rat_btwn hb
    exact ⟨rq, ⟨h1, h2⟩, fun hS' => hne ⟨_, hS', h1⟩⟩

theorem IsTransportF.mono {sr : ℝ → ℂ} {J J' : Set ℝ} {κ : ∀ r, LamF 𝔇 q (sr r)}
    (h : IsTransportF 𝔇 sr J κ) (hJ : J' ⊆ J) : IsTransportF 𝔇 sr J' κ := by
  intro r₀ hr₀
  obtain ⟨ρ, hρ, K, I, hI, Z₀, h₀, hK, hκ, hev⟩ := h r₀ (hJ hr₀)
  exact ⟨ρ, hρ, K, I, hI, Z₀, h₀, hK, hκ, hev.mono fun r hr hr' => hr (hJ hr')⟩

theorem ZCoeffs.mono {kp : Set ℝ} {sr : ℝ → ℂ} {J J' : Set ℝ} {ρ : ℝ → Form q 𝔇.N}
    (h : ZCoeffs 𝔇 kp sr J ρ) (hJ : J' ⊆ J) : ZCoeffs 𝔇 kp sr J' ρ := by
  obtain ⟨a, ha, hρ⟩ := h
  exact ⟨a, ha, fun r hr => hρ r (hJ hr)⟩

/-! ## The rays -/

/-- The rays of the manuscript: `s(r) = ξ / r` (`inv = true`) or `s(r) = a + ξ r`. -/
def rayS (a ξ : ℂ) (inv : Bool) (r : ℝ) : ℂ := if inv then ξ / (r : ℂ) else a + ξ * (r : ℂ)

variable (𝔇) in
/-- **Lemma transportlemma, fibre pair**: for an algebraic cube datum there is a finite set `E`
such that along every ray `s(r) = a + ξ r` or `ξ / r` (`a, ξ` algebraic, `ξ ≠ 0`) which avoids
`E` for `0 < r < r₀`, the integral of a family of closed forms on the fibre pairs, with
coefficients in `z` semialgebraic over the real algebraic numbers, over a transported family of
classes belongs to `ℐ_q`. -/
theorem transportlemma_fibre (h𝔇 : 𝔇.Alg) : ∃ E : Set ℂ, E.Finite ∧
    ∀ (a ξ : ℂ), a ∈ Problem26.KZ.Qbar → ξ ∈ Problem26.KZ.Qbar → ξ ≠ 0 →
    ∀ (inv : Bool) (r₀ : ℝ), 0 < r₀ → (∀ r ∈ Ioo 0 r₀, rayS a ξ inv r ∉ E) →
    ∀ (q : ℕ) (η : ∀ r, LamF 𝔇 q (rayS a ξ inv r)),
      IsTransportF 𝔇 (rayS a ξ inv) (Ioo 0 r₀) η →
    ∀ ρ : ℝ → Form q 𝔇.N, (∀ r ∈ Ioo 0 r₀, FibForm 𝔇 (rayS a ξ inv r) (ρ r)) →
      ZCoeffs 𝔇 ∅ (rayS a ξ inv) (Ioo 0 r₀) ρ →
      InI q (fun r => perF (ρ r) (η r)) := by
  obtain ⟨E, hE, hT⟩ := transport_abstract 𝔇
  refine ⟨E, hE, fun a ξ ha hξq hξ inv r₀ hr₀ hEr q η hη ρ hρ hZc => ?_⟩
  set a' : ℂ := if inv then 0 else a with ha'
  have ha'q : a' ∈ Problem26.KZ.Qbar := by
    rw [ha']; split_ifs
    · exact Problem26.KZ.Qbar.zero_mem
    · exact ha
  set 𝔇' := shiftD 𝔇 a' ξ with h𝔇'
  have : 𝔇'.CoeffK ∅ := (shiftD_alg h𝔇 ha'q hξq).coeffK
  set sr' : ℝ → ℂ := fun t => if inv then ((t : ℂ))⁻¹ else (t : ℂ) with hsr'
  have hsr : ∀ t, rayS a ξ inv t = a' + ξ * sr' t := fun t => by
    simp only [rayS, ha', hsr']; split_ifs <;> simp [div_eq_mul_inv]
  -- Hardt triviality for the shifted datum
  obtain ⟨b, hb, H'⟩ : ∃ b : ℝ, 0 < b ∧ Nonempty (HardtRay 𝔇' ∅ sr' b) := by
    cases inv with
    | true =>
      obtain ⟨b, hb, T, hTsa, hTp⟩ := ray_hardt 𝔇' (kp := ∅)
      exact ⟨b, hb, ⟨⟨T, hTsa, fun r₀ hr₀ => (hTp r₀ hr₀).1,
        fun r₀ hr₀ y hy => ((hTp r₀ hr₀).2 y hy).1,
        fun r₀ hr₀ y hy => ((hTp r₀ hr₀).2 y hy).2⟩⟩⟩
    | false =>
      obtain ⟨b, hb, T, hTsa, hTp⟩ := ray_hardt0 𝔇' (kp := ∅)
      exact ⟨b, hb, ⟨⟨T, hTsa, fun r₀ hr₀ => (hTp r₀ hr₀).1,
        fun r₀ hr₀ y hy => ((hTp r₀ hr₀).2 y hy).1,
        fun r₀ hr₀ y hy => ((hTp r₀ hr₀).2 y hy).2⟩⟩⟩
  obtain ⟨H'⟩ := H'
  have H := HardtRay.ofShift (𝔇 := 𝔇) hξ hsr H'
  have hcont : ContinuousOn (rayS a ξ inv) (Ioo 0 b) := by
    cases inv with
    | true =>
      refine (continuousOn_const.div Complex.continuous_ofReal.continuousOn) fun t ht => ?_
      exact Complex.ofReal_ne_zero.2 ht.1.ne'
    | false =>
      exact (continuousOn_const.add (continuousOn_const.mul
        Complex.continuous_ofReal.continuousOn))
  set b' := min b r₀ with hb'
  have hb'0 : 0 < b' := lt_min hb hr₀
  have hsub : Ioo 0 b' ⊆ Ioo 0 r₀ := fun r hr => ⟨hr.1, hr.2.trans_le (min_le_right _ _)⟩
  -- a rational base point at which the shifted datum is triangulated
  obtain ⟨E', hE', hTri⟩ := triAtQ 𝔇' (kp := ∅)
  have hbad : {r : ℝ | sr' r ∈ E'}.Finite := by
    cases inv with
    | true =>
      refine (hE'.image fun s => (s⁻¹).re).subset fun r hr => ⟨_, hr, ?_⟩
      simp only [hsr', ite_true, inv_inv, Complex.ofReal_re]
    | false =>
      refine (hE'.image fun s => s.re).subset fun r hr => ⟨_, hr, ?_⟩
      simp only [hsr', Bool.false_eq_true, ite_false, Complex.ofReal_re]
  obtain ⟨rq, hrq, hrqE⟩ := exists_rat_avoid hbad hb'0
  have hTri' : TriAt 𝔇' ∅ q (sr' rq) := by
    cases inv with
    | true =>
      have := hTri rq (by exact_mod_cast hrq.1) (fun h => hrqE h) q
      simpa [hsr'] using this
    | false =>
      have hq : (0 : ℚ) < rq⁻¹ := inv_pos.2 (by exact_mod_cast hrq.1)
      have h1 : (((rq⁻¹ : ℚ) : ℝ) : ℂ)⁻¹ = sr' rq := by
        simp [hsr']
      have := hTri rq⁻¹ hq (by rw [h1]; exact hrqE) q
      rw [h1] at this
      exact this
  have hTriD : TriAt 𝔇 ∅ q (rayS a ξ inv rq) := by
    rw [hsr]; exact triAt_shiftD hξ hTri'
  exact hT H hcont (min_le_left _ _) (fun r hr => hEr r (hsub hr)) hrq hTriD η (hη.mono hsub) ρ
    (fun r hr => hρ r (hsub hr)) (ZCoeffs.mono hZc hsub)

end FormTransport

end SemialgMoments.ArithVar.VarN
