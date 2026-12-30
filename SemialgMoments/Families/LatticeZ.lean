module

public import SemialgMoments.Families.CHApprox
public import SemialgMoments.Families.ThmDFull

/-!
# Lemma lattice, integral form

Lemma lattice asks for a *finitely generated abelian group* `Λ` with a `Γ`-action, an invariant
`ε : Λ → ℤ`, `λ₀` with `ε λ₀ = 1` and an equivariant `Π` to germs with `Π λ₀ = G`. With
`L` the `ℤ`-span of the orbit `Γ G`, `Λ = ℤ × L` does it, once `L` is finitely generated.

* `finCFZ`: face-adapted homology is finitely generated with *integer* coefficients (the
  approximation `approx_main` gives `n = 1` in `finCF`).
* `fibPerFG`: off a countable set of `s`, fibre periods lie in a finitely generated subgroup.
* `fg_restrict_of_pointwise`: holomorphic functions on a disc whose values at uncountably many
  points lie in finitely generated groups, and whose `ℚ`-span is finite dimensional
  (`fd_restrict_of_pointwise`), span a finitely generated group: evaluation at a point off the
  countable union of zero sets of the (countably many) nonzero elements is injective.
* `latticeZ`: the `ℤ`-span of the orbit of the germ of a presented series is finitely generated.
* **`lattice_lit`**: Lemma lattice as stated.
-/

@[expose] public section
noncomputable section

open Set Filter Topology Metric
open scoped Classical PowerSeries

namespace SemialgMoments.ArithVar.VarN.RayTop

open OAI.NumberTheory.Transcendence.Geo OAI.NumberTheory.Transcendence.Geo.SA
open CubeDatum TrivChains TrivHyp FibStokes

/-- Integral finite generation of face-adapted homology. -/
def FinCFZ (𝔇 : CubeDatum) (s : ℂ) : Prop :=
  ∃ (r : ℕ) (G : Fin r → Chain 𝔇.q 𝔇.N), (∀ i, SAF 𝔇 s (G i)) ∧ ∀ Z, SAF 𝔇 s Z →
    ∃ (a : Fin r → ℤ) (W : Chain 𝔇.q 𝔇.N), SAF 𝔇 s W ∧
      (∀ c ∈ W.support, Degen c) ∧
      HomCF 𝔇 (𝔇.F s) (𝔇.D ∩ 𝔇.F s) Z (∑ i, a i • G i + W)

/-- **Integral finite generation of face-adapted homology of the fibres.** -/
theorem finCFZ (𝔇 : CubeDatum) (s : ℂ) : FinCFZ 𝔇 s := by
  obtain ⟨S0, -, hS0⟩ := fgRelF 𝔇 s 𝔇.q
  set M₀ : Set (CubHom.Ch 𝔇.q ↥(𝔇.F s)) := Φ 𝔇 s '' {Z | SAF 𝔇 s Z} with hM₀
  have hM : M₀ ⊆ ((Submodule.span ℤ ↑S0 ⊔ CubHom.relBndK (PF 𝔇 s) 𝔇.q :
      Submodule ℤ (CubHom.Ch 𝔇.q ↥(𝔇.F s))) : Set (CubHom.Ch 𝔇.q ↥(𝔇.F s))) := by
    rintro _ ⟨Z, hZ, rfl⟩
    exact hS0 (Φ_relCycK_of hZ.1 hZ.2.2)
  obtain ⟨T, hTM, hT⟩ := CubHom.fg_select (B := CubHom.relBndK (PF 𝔇 s) 𝔇.q) (S := S0)
    (M₀ := M₀) hM
  have hpre : ∀ τ ∈ T, ∃ Z, SAF 𝔇 s Z ∧ Φ 𝔇 s Z = τ := fun τ hτ => hTM hτ
  choose! Gc hGc hGcΦ using hpre
  refine ⟨T.card, fun i => Gc (T.equivFin.symm i), fun i => hGc _ (T.equivFin.symm i).2,
    fun Z hZ => ?_⟩
  obtain ⟨y, hy, β, hβ, hyβ⟩ := Submodule.mem_sup.1 (hT ⟨Z, hZ, rfl⟩)
  obtain ⟨r, -, hr⟩ := (Submodule.mem_span_finset).1 hy
  set X := ∑ τ ∈ T, r τ • Gc τ with hX
  have hXs : SAF 𝔇 s X := Finset.sum_induction _ (SAF 𝔇 s) (fun _ _ h h' => h.add h') SAF.zero
    fun τ hτ => (hGc τ hτ).zsmul (r τ)
  have hZ' : SAF 𝔇 s (Z - X) := by
    have : Z - X = Z + (-1 : ℤ) • X := by rw [neg_one_zsmul, sub_eq_add_neg]
    rw [this]; exact hZ.add (hXs.zsmul _)
  have hΦ : Φ 𝔇 s (Z - X) ∈ CubHom.relBndK (PF 𝔇 s) 𝔇.q := by
    have e1 : Φ 𝔇 s X = y := by
      rw [hX, map_sum, ← hr]
      exact Finset.sum_congr rfl fun τ hτ => by rw [map_zsmul, hGcΦ τ hτ]
    rw [map_sub, e1, ← hyβ, add_sub_cancel_left]
    exact hβ
  obtain ⟨W, hWr, hWsa, hWf, hWd, hH⟩ := approx_main hZ'.1 hZ'.2.2 hΦ
  refine ⟨fun i => r (T.equivFin.symm i), W, ⟨hWr, hWsa, hWf⟩, hWd, ?_⟩
  have hsum : ∑ i, r (T.equivFin.symm i) • Gc (T.equivFin.symm i) = X := by
    rw [Equiv.sum_comp T.equivFin.symm (fun τ : T => r τ • Gc τ)]
    exact Finset.sum_coe_sort T (fun τ => r τ • Gc τ)
  obtain ⟨e, d, he, hd, hg, heq⟩ := hH
  exact ⟨e, d, he, hd, hg, by rw [hsum, ← heq]; abel⟩

/-- **Fibre periods lie in a finitely generated group**, off a countable set. -/
theorem fibPerFG (𝔇 : CubeDatum) : ∃ E : Set ℂ, E.Countable ∧ ∀ s ∉ E, ∃ F : Finset ℂ,
    ∀ Φ : 𝔇.FibFam s, 𝔇.fibPer Φ s ∈ Submodule.span ℤ (F : Set ℂ) := by
  obtain ⟨E₁, hE₁, hTr⟩ := triGenHyp 𝔇
  obtain ⟨E₃, hE₃, hP⟩ := pairing_of_coreS (coreHyp 𝔇)
  obtain ⟨E₄, hE₄, hS⟩ := smoothingF 𝔇
  refine ⟨E₁ ∪ E₃ ∪ E₄ ∪ K₀ 𝔇, ((hE₁.union hE₃.countable).union
    hE₄.countable).union (K₀_finite 𝔇).countable, fun s hs => ?_⟩
  simp only [mem_union, not_or] at hs
  obtain ⟨⟨⟨hs₁, hs₃⟩, hs₄⟩, hsK⟩ := hs
  obtain ⟨r, G, hG, hgen⟩ := finCFZ 𝔇 s
  refine ⟨Finset.univ.image fun i => fibPerC 𝔇 (G i), fun Φ => ?_⟩
  have hgrad : ∀ y ∈ 𝔇.F s, gradSq 𝔇 y ≠ 0 := fun y hy =>
    RayTop.gradSq_ne_zero_of 𝔇 hy.1 (by rw [show MvPolynomial.eval y 𝔇.U = s from hy.2]; exact hsK)
  have hper : 𝔇.fibPer Φ s = fibPerC 𝔇 (Φ.cyc s) :=
    (fibPer_eq_fibPerC 𝔇 Φ).self_of_nhds fun j x hx => hgrad _ (Φ.mem.self_of_nhds j x hx)
  obtain ⟨Z, hZ, hh⟩ := hTr s hs₁ _ (suppIn_cyc Φ) Φ.cycle.self_of_nhds
  have h1 : perVc 𝔇 Z = fibPerC 𝔇 (Φ.cyc s) :=
    hP s hs₃ Z _ hZ.1 hZ.2.1 hZ.2.2 (suppIn_cyc Φ) Φ.cycle.self_of_nhds hh
  obtain ⟨a, W, hWs, hWd, hH⟩ := hgen Z hZ
  have hW := (SAF.sum hG a).add hWs
  obtain ⟨W', hW'1, hW'2, hWW'⟩ := hS s hs₄ _ hW.1 hW.2.2
  have h2 : perVc 𝔇 Z = fibPerC 𝔇 W' :=
    hP s hs₃ _ W' hZ.1 hZ.2.1 hZ.2.2 hW'1 hW'2 (hH.trans hWW').toHomCS
  have h3 : perVc 𝔇 (∑ i, a i • G i + W) = fibPerC 𝔇 W' :=
    hP s hs₃ _ W' hW.1 hW.2.1 hW.2.2 hW'1 hW'2 hWW'.toHomCS
  rw [perVc_eq_fibPerC] at h1 h2 h3
  rw [← h3, fibPerC_add, fibPerC_degen hWd, add_zero, fibPerC_sum] at h2
  simp only [fibPerC_zsmul] at h2
  show 𝔇.fibPer Φ s ∈ _
  rw [hper, ← h1, h2]
  refine Submodule.sum_mem _ fun i _ => ?_
  have hm : fibPerC 𝔇 (G i) ∈ Submodule.span ℤ
      (↑(Finset.univ.image fun i => fibPerC 𝔇 (G i)) : Set ℂ) :=
    Submodule.subset_span (by simp)
  rw [← zsmul_eq_mul]
  exact Submodule.smul_mem _ _ hm

end SemialgMoments.ArithVar.VarN.RayTop

namespace SemialgMoments.ThmE.Analytic

open SemialgMoments.Monodromy SemialgMoments.ArithVar SemialgMoments.ArithVar.VarN
  SemialgMoments.PSEval SemialgMoments.MG SemialgMoments.LatticePt

namespace LatticeZ

/-- **Pointwise finite generation implies finite generation on the disc.** -/
theorem fg_restrict_of_pointwise {ι : Type*} {c : ℂ} {r : ℝ} (g : ι → ℂ → ℂ)
    (hg : ∀ i, AnalyticOnNhd ℂ (g i) (ball c r)) {T : Set ℂ} (hTB : T ⊆ ball c r)
    (hT : ¬ T.Countable)
    (hfin : ∀ t ∈ T, ∃ F : Finset ℂ, ∀ i, g i t ∈ Submodule.span ℤ (F : Set ℂ)) :
    (Submodule.span ℤ (range fun i => (ball c r).domRestrict (g i))).FG := by
  have hfdq : ∀ t ∈ T, FiniteDimensional ℚ (Submodule.span ℚ (range fun i => g i t)) := by
    intro t ht
    obtain ⟨F, hF⟩ := hfin t ht
    haveI : FiniteDimensional ℚ (Submodule.span ℚ (F : Set ℂ)) :=
      FiniteDimensional.span_finset ℚ F
    refine Submodule.finiteDimensional_of_le (S₂ := Submodule.span ℚ (F : Set ℂ))
      (Submodule.span_le.2 ?_)
    rintro _ ⟨i, rfl⟩
    exact Submodule.span_le_restrictScalars ℤ ℚ _ (hF i)
  haveI hN := fd_restrict_of_pointwise g hg hTB hT hfdq
  set N := Submodule.span ℚ (range fun i => (ball c r).domRestrict (g i)) with hNdef
  have hNan : ∀ f ∈ N, ∃ h : ℂ → ℂ, AnalyticOnNhd ℂ h (ball c r) ∧ (ball c r).domRestrict h = f := by
    intro f hf
    induction hf using Submodule.span_induction with
    | mem y hy => obtain ⟨i, rfl⟩ := hy; exact ⟨g i, hg i, rfl⟩
    | zero => exact ⟨fun _ => 0, analyticOnNhd_const, rfl⟩
    | add a b _ _ ha hb =>
      obtain ⟨h1, hh1, rfl⟩ := ha
      obtain ⟨h2, hh2, rfl⟩ := hb
      exact ⟨h1 + h2, hh1.add hh2, rfl⟩
    | smul q a _ ha =>
      obtain ⟨h1, hh1, rfl⟩ := ha
      refine ⟨fun z => (q : ℂ) * h1 z, fun z hz => analyticAt_const.mul (hh1 z hz), ?_⟩
      funext z
      show (q : ℂ) * h1 z = q • h1 z
      rw [Rat.smul_def]
  have hNc : Countable N := Function.Injective.countable (Module.finBasis ℚ N).equivFun.injective
  have hzero : ∀ f ∈ N, f ≠ 0 → {t : ℂ | ∃ ht : t ∈ ball c r, f ⟨t, ht⟩ = 0}.Countable := by
    intro f hf hf0
    by_contra hu
    obtain ⟨h, hh, rfl⟩ := hNan f hf
    obtain ⟨x, hxB, hx⟩ := exists_accPt_in_ball (fun t ht => ht.fst) hu
    have hfreq : ∃ᶠ z in 𝓝[≠] x, h z = 0 := by
      rw [accPt_iff_frequently_nhdsNE] at hx
      exact hx.mono fun z ⟨_, hz⟩ => hz
    apply hf0
    funext z
    exact hh.eqOn_zero_of_preconnected_of_frequently_eq_zero (convex_ball c r).isPreconnected
      hxB hfreq z.2
  set Bad : Set ℂ := ⋃ f : N, {t | (f : ball c r → ℂ) ≠ 0 ∧ ∃ ht : t ∈ ball c r,
    (f : ball c r → ℂ) ⟨t, ht⟩ = 0} with hBad
  have hBadc : Bad.Countable := by
    refine countable_iUnion fun f => ?_
    by_cases hf : (f : ball c r → ℂ) = 0
    · simp [hf]
    · exact (hzero f f.2 hf).mono fun t ht => ht.2
  obtain ⟨t, htT, htB⟩ : (T \ Bad).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at h
    exact hT (hBadc.mono h)
  have htb : t ∈ ball c r := hTB htT
  obtain ⟨F, hF⟩ := hfin t htT
  set Wz := Submodule.span ℤ (range fun i => (ball c r).domRestrict (g i)) with hWz
  let E : (ball c r → ℂ) →ₗ[ℤ] ℂ := LinearMap.proj (R := ℤ) (φ := fun _ : ball c r => ℂ) ⟨t, htb⟩
  have hWN : ∀ f ∈ Wz, f ∈ N := fun f hf => Submodule.span_le_restrictScalars ℤ ℚ _ hf
  have hinj : Function.Injective (E.domRestrict Wz) := by
    refine (injective_iff_map_eq_zero _).2 fun f hf => ?_
    by_contra hne
    have hne' : (f : ball c r → ℂ) ≠ 0 := fun h => hne (Subtype.ext h)
    exact htB (mem_iUnion.2 ⟨⟨f, hWN f f.2⟩, hne', htb, hf⟩)
  have hE : ∀ y ∈ Wz, E y ∈ Submodule.span ℤ (F : Set ℂ) := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy => obtain ⟨i, rfl⟩ := hy; exact hF i
    | zero => rw [map_zero]; exact zero_mem _
    | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
    | smul n a _ ha => rw [map_smul]; exact Submodule.smul_mem _ n ha
  haveI : IsNoetherian ℤ (Submodule.span ℤ (F : Set ℂ)) :=
    isNoetherian_of_fg_of_noetherian _ (Submodule.fg_span F.finite_toSet)
  let E' : Wz →ₗ[ℤ] Submodule.span ℤ (F : Set ℂ) :=
    (E.domRestrict Wz).codRestrict _ (fun f => hE f f.2)
  have hE' : Function.Injective E' := fun a b h => hinj (congrArg Subtype.val h)
  haveI : IsNoetherian ℤ Wz := isNoetherian_of_injective E' hE'
  exact Submodule.fg_top Wz |>.1 (IsNoetherian.noetherian ⊤)

/-- Integral relations transfer finite generation. -/
theorem fg_of_relations {ι V W : Type*} [AddCommGroup V] [AddCommGroup W] (v : ι → V)
    (w : ι → W)
    (h : ∀ l : ι →₀ ℤ, Finsupp.linearCombination ℤ w l = 0 →
      Finsupp.linearCombination ℤ v l = 0)
    (hw : (Submodule.span ℤ (range w)).FG) : (Submodule.span ℤ (range v)).FG := by
  have hker : LinearMap.ker (Finsupp.linearCombination ℤ w) ≤
      LinearMap.ker (Finsupp.linearCombination ℤ v) := fun l hl => h l hl
  let L := (LinearMap.ker (Finsupp.linearCombination ℤ w)).liftQ
    (Finsupp.linearCombination ℤ v) hker
  rw [← Finsupp.range_linearCombination] at hw ⊢
  haveI : Module.Finite ℤ (LinearMap.range (Finsupp.linearCombination ℤ w)) :=
    Module.Finite.iff_fg.2 hw
  haveI : Module.Finite ℤ ((ι →₀ ℤ) ⧸ LinearMap.ker (Finsupp.linearCombination ℤ w)) :=
    Module.Finite.equiv (LinearMap.quotKerEquivRange _).symm
  have hrange : LinearMap.range L = LinearMap.range (Finsupp.linearCombination ℤ v) :=
    Submodule.range_liftQ _ _ _
  rw [← hrange]
  exact Module.Finite.iff_fg.1 inferInstance

/-- A branch system whose values lie in finitely generated groups off a countable set. -/
def PtFGBranch (M : ℕ → ℂ) : Prop :=
  ∃ (S' : Set ℂ) (B : ℂ → (ℂ → ℂ) → Prop), S'.Finite ∧ BranchSys S'ᶜ B ∧
    (∀ᶠ t in 𝓝[≠] (0 : ℂ), B t (fun z => ∑' m, M m * z ^ m)) ∧
    ∃ E : Set ℂ, E.Countable ∧ ∀ t ∉ E, ∃ F : Finset ℂ,
      ∀ f, B t f → f t ∈ Submodule.span ℤ (F : Set ℂ)

/-- Branch values are fibre periods. -/
theorem ptFG_of_pres {n : ℕ} {M : ℕ → ℂ} (hM : HasPres n M) : PtFGBranch M := by
  obtain ⟨S, J, 𝔇', hS, -, -, hB, hseed⟩ := pres_branch_tA hM
  choose E hE hfin using fun j => RayTop.fibPerFG (𝔇' j)
  refine ⟨S, _, hS, hB, hseed, {0} ∪ ⋃ j, (fun w => w⁻¹) '' E j,
    (countable_singleton 0).union (countable_iUnion fun j => (hE j).image _), fun t ht => ?_⟩
  have htE : ∀ j, t⁻¹ ∉ E j := fun j h => ht (Or.inr (mem_iUnion.2 ⟨j, t⁻¹, h, inv_inv t⟩))
  choose F hF using fun j => hfin j t⁻¹ (htE j)
  refine ⟨Finset.univ.biUnion fun j => (F j).image (t⁻¹ * ·), fun f hf => ?_⟩
  obtain ⟨a, ha, hfa⟩ := hf
  choose Φ hΦ using ha
  have h1 := hfa.eq_of_nhds
  have h2 : ∀ j, a j t⁻¹ = 2 * Real.pi * Complex.I * (𝔇' j).fibPer (Φ j) t⁻¹ :=
    fun j => (hΦ j).eq_of_nhds
  simp only [h2] at h1
  have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  have hft : f t = ∑ j, t⁻¹ * (𝔇' j).fibPer (Φ j) t⁻¹ := by
    apply mul_left_cancel₀ h2pi
    rw [h1, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [hft]
  refine Submodule.sum_mem _ fun j _ => ?_
  have hm : t⁻¹ * (𝔇' j).fibPer (Φ j) t⁻¹ ∈
      (Submodule.span ℤ (F j : Set ℂ)).map (LinearMap.mulLeft ℤ t⁻¹) :=
    Submodule.mem_map_of_mem (hF j (Φ j))
  rw [Submodule.map_span] at hm
  refine Submodule.span_mono ?_ hm
  rintro _ ⟨y, hy, rfl⟩
  simp only [Finset.coe_biUnion, Finset.coe_univ, Finset.coe_image, mem_iUnion, mem_image,
    Finset.mem_coe, mem_univ, exists_true_left]
  exact ⟨j, y, hy, rfl⟩

theorem lattice_of_ptFG' {S : Set ℂ} (hS : S.Finite) {t₀ : ℂ} (ht₀ : t₀ ∉ S) {ρ : ℝ}
    (hρ : ‖t₀‖ < ρ) {M : ℕ → ℂ} (hAC : AbsConv (PowerSeries.mk M) ρ) (x : NR t₀ hS)
    (hx : rep (x : O S t₀) =ᶠ[𝓝 t₀] eval (PowerSeries.mk M))
    (hP : PtFGBranch M) :
    (Submodule.span ℤ (range fun γ : Γ S t₀ =>
      γ • algebraMap (NR t₀ hS) (FN (t₀ := t₀) hS) x)).FG := by
  obtain ⟨S', B, hS', hB, hseed, E, hE, hfin⟩ := hP
  set Good : NR t₀ hS → Prop := fun ψ => ∀ᶠ t in 𝓝[≠] t₀, B t (rep (ψ : O S t₀)) with hGood
  have hfinc : (S'ᶜ)ᶜ.Finite := by rw [compl_compl]; exact hS'
  -- the germ of the series is a branch near `t₀`
  have hbase : Good x := by
    have hspec := hx
    have hρ0 : 0 < ρ := lt_of_le_of_lt (norm_nonneg _) hρ
    have han := LatticeRed.analyticOnNhd_eval hρ0 hAC
    have hser : eval (PowerSeries.mk M) = fun z => ∑' m, M m * z ^ m := by
      funext z; simp [eval, PowerSeries.coeff_mk]
    have hcont : IsContinuation (seg 0 t₀) (fun _ => eval (PowerSeries.mk M)) :=
      SemialgMoments.ThmE.Analytic.isContinuation_const fun t => han _ (by
        rw [mem_ball_zero_iff]
        have := seg_mem (a := 0) (b := t₀) (convex_closedBall (0 : ℂ) ‖t₀‖)
          (mem_closedBall_self (norm_nonneg _)) (mem_closedBall_zero_iff.2 le_rfl) t
        rw [mem_closedBall_zero_iff] at this
        exact lt_of_le_of_lt this hρ)
    have h0 : ∀ᶠ s in 𝓝[≠] ((seg 0 t₀) 0),
        B s ((fun _ => eval (PowerSeries.mk M)) (0 : unitInterval)) := by
      simp only [Path.source]; rw [hser]; exact hseed
    have h1 := VarN.IsContinuation.branch_punctured hB hfinc (seg 0 t₀).continuous hcont h0 1
    simp only [Path.target] at h1
    filter_upwards [h1, nhdsWithin_le_nhds hspec.eventuallyEq_nhds] with s hs hs'
    exact hB.congr hs hs'.symm
  -- continuation along a loop keeps branches
  have hstep : ∀ (γ : Loop S t₀) (ψ : NR t₀ hS), Good ψ → Good (contEquivN hS γ ψ) := by
    intro γ ψ hψ
    obtain ⟨hF, hF0⟩ := contFam_spec γ (ψ : O S t₀)
    have h0 : ∀ᶠ s in 𝓝[≠] (γ.1 0), B s (contFam γ (ψ : O S t₀) 0) := by
      simp only [Path.source]
      filter_upwards [hψ, nhdsWithin_le_nhds hF0.eventuallyEq_nhds] with s hs hs'
      exact hB.congr hs hs'.symm
    have h1 := VarN.IsContinuation.branch_punctured hB hfinc γ.1.continuous hF h0 1
    simp only [Path.target] at h1
    have hrep : rep ((contEquivN hS γ ψ : NR t₀ hS) : O S t₀) =ᶠ[𝓝 t₀]
        contFam γ (ψ : O S t₀) 1 := by
      show rep (contMap γ (ψ : O S t₀)) =ᶠ[𝓝 t₀] _
      exact rep_mk _
    filter_upwards [h1, nhdsWithin_le_nhds hrep.eventuallyEq_nhds] with s hs hs'
    exact hB.congr hs hs'.symm
  -- the orbit consists of good germs
  have horbit : ∀ g : Γ S t₀, ∀ ψ : NR t₀ hS, Good ψ → ∃ ψ' : NR t₀ hS, Good ψ' ∧
      g • algebraMap (NR t₀ hS) (FN (t₀ := t₀) hS) ψ = algebraMap _ _ ψ' := by
    intro g
    refine FreeGroup.induction_on g ?_ ?_ ?_ ?_
    · intro ψ hψ; exact ⟨ψ, hψ, one_smul _ _⟩
    · intro γ ψ hψ
      exact ⟨_, hstep γ ψ hψ, by rw [smul_of, contFieldN_algebraMap]⟩
    · intro γ _ ψ hψ
      refine ⟨(contEquivN hS γ).symm ψ, hstep γ.symm ψ hψ, ?_⟩
      apply MulAction.injective (FreeGroup.of γ)
      show FreeGroup.of γ • _ = FreeGroup.of γ • _
      rw [smul_inv_smul, smul_of, contFieldN_algebraMap, RingEquiv.apply_symm_apply]
    · intro g h hg hh ψ hψ
      obtain ⟨ψ₁, h1, e1⟩ := hh ψ hψ
      obtain ⟨ψ₂, h2, e2⟩ := hg ψ₁ h1
      exact ⟨ψ₂, h2, by rw [mul_smul, e1, e2]⟩
  -- a disc about `t₀`
  obtain ⟨r, hr, hball⟩ : ∃ r > 0, ∀ z ∈ ball t₀ r, z ∉ S ∧ (z ≠ t₀ → z ∉ S') := by
    have hF : ((S ∪ S') \ {t₀}).Finite := (hS.union hS').subset Set.sdiff_subset
    have hmem : t₀ ∈ ((S ∪ S') \ {t₀})ᶜ := by simp
    obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 hF.isClosed.isOpen_compl t₀ hmem
    refine ⟨r, hr, fun z hz => ?_⟩
    have := hsub hz
    simp only [mem_compl_iff, Set.mem_sdiff, mem_union, mem_singleton_iff, not_and, not_not] at this
    refine ⟨fun hzS => ?_, fun hne hzS' => hne (this (Or.inr hzS'))⟩
    by_cases hzt : z = t₀
    · exact ht₀ (hzt ▸ hzS)
    · exact hzt (this (Or.inl hzS))
  -- good germs extend to the disc as branches
  have hglob : ∀ ψ : NR t₀ hS, Good ψ → ∃ u : ℂ → ℂ, AnalyticOnNhd ℂ u (ball t₀ r) ∧
      u =ᶠ[𝓝 t₀] rep (ψ : O S t₀) ∧ ∀ t ∈ ball t₀ r \ {t₀}, B t u := by
    intro ψ hψ
    have hC : ContIn (ball t₀ r) t₀ (rep (ψ : O S t₀)) := fun x δ hδ =>
      (rep_cont (ψ : O S t₀)).2 x δ fun t => (hball _ (hδ t)).1
    obtain ⟨u, hu, hut, -⟩ := exists_global (convex_ball t₀ r) isOpen_ball (mem_ball_self hr) hC
    refine ⟨u, hu, hut, ?_⟩
    have hBu : ∀ᶠ t in 𝓝[≠] t₀, B t u := by
      filter_upwards [hψ, nhdsWithin_le_nhds hut.eventuallyEq_nhds] with s hs hs'
      exact hB.congr hs hs'.symm
    have hb : ball t₀ r ∈ 𝓝[≠] t₀ := mem_nhdsWithin_of_mem_nhds (ball_mem_nhds t₀ hr)
    obtain ⟨s₁, hBs, hsb, hsne⟩ := (hBu.and (Filter.inter_mem hb self_mem_nhdsWithin)).exists
    exact hB.spread_punctured hu (fun z hz hzS' => (hball z hz.1).2 hz.2 hzS') ⟨hsb, hsne⟩ hBs
  choose ψ hψG hψe using fun g : Γ S t₀ => horbit g _ hbase
  choose u hu hut huB using fun g => hglob (ψ g) (hψG g)
  -- finite generation on the disc
  have hW : (Submodule.span ℤ (range fun g => (ball t₀ r).domRestrict (u g))).FG := by
    refine fg_restrict_of_pointwise u hu (T := ball t₀ r \ ({t₀} ∪ E))
      (fun t ht => ht.1) (LatticeRed.not_countable_ball_diff hr
        ((countable_singleton t₀).union hE)) fun t ht => ?_
    have htE : t ∉ E := fun h => ht.2 (Or.inr h)
    have htt : t ∉ ({t₀} : Set ℂ) := fun h => ht.2 (Or.inl h)
    obtain ⟨F, hF⟩ := hfin t htE
    exact ⟨F, fun g => hF _ (huB g t ⟨ht.1, htt⟩)⟩
  -- relations on the disc are relations between the germs
  refine fg_of_relations _ (fun g => (ball t₀ r).domRestrict (u g)) (fun l hl => ?_) hW
  rw [Finsupp.linearCombination_apply, Finsupp.sum] at hl ⊢
  simp only [hψe]
  set κ : ℂ →+* NR t₀ hS := (Mom1.polyNHom hS).comp Polynomial.C with hκdef
  set χ : NR t₀ hS := ∑ g ∈ l.support, κ (l g : ℂ) * ψ g with hχdef
  have hκ : ∀ a : ℤ, algebraMap (NR t₀ hS) (FN (t₀ := t₀) hS) (κ (a : ℂ)) =
      (a : FN (t₀ := t₀) hS) :=
    fun a => map_intCast ((algebraMap (NR t₀ hS) (FN (t₀ := t₀) hS)).comp κ) a
  have hsum : ∑ g ∈ l.support, l g • algebraMap (NR t₀ hS) (FN (t₀ := t₀) hS) (ψ g) =
      algebraMap _ _ χ := by
    simp only [χ, map_sum, map_mul, hκ, zsmul_eq_mul]
  rw [hsum]
  set ι₀ : NR t₀ hS →+* Germ (𝓝 t₀) ℂ := (O S t₀).subtype.comp (NR t₀ hS).subtype with hι₀def
  have hι₀ : Function.Injective ι₀ := Subtype.val_injective.comp Subtype.val_injective
  have hψg : ∀ g, ι₀ (ψ g) = ((u g : ℂ → ℂ) : Germ (𝓝 t₀) ℂ) := fun g => by
    show ((ψ g : O S t₀) : Germ (𝓝 t₀) ℂ) = _
    rw [← rep_coe (ψ g : O S t₀)]
    exact Germ.coe_eq.2 (hut g).symm
  have hκg : ∀ c : ℂ, ι₀ (κ c) = ((fun _ : ℂ => c : ℂ → ℂ) : Germ (𝓝 t₀) ℂ) := fun c => by
    show ((fun z => (Polynomial.C c).eval z : ℂ → ℂ) : Germ (𝓝 t₀) ℂ) = _
    exact Germ.coe_eq.2 (Eventually.of_forall fun z => by simp)
  have hχ : ι₀ χ = 0 := by
    have e1 : ι₀ χ = Germ.coeRingHom (𝓝 t₀)
        (∑ g ∈ l.support, (fun _ : ℂ => (l g : ℂ)) * u g) := by
      rw [map_sum, map_sum]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [map_mul, map_mul, hψg, hκg]
      rfl
    rw [e1]
    refine (Germ.coe_eq.2 ?_).trans Germ.coe_zero
    filter_upwards [ball_mem_nhds t₀ hr] with z hz
    have := congrFun hl ⟨z, hz⟩
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply] at this
    simp only [Finset.sum_apply, Pi.mul_apply, Pi.zero_apply]
    rw [← this]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [zsmul_eq_mul]
    rfl
  have : χ = 0 := hι₀ (by rw [hχ, map_zero])
  rw [this, map_zero]


/-- **The `ℤ`-span of the orbit of the germ of a presented series is finitely generated.** -/
theorem latticeZ {S : Set ℂ} (hS : S.Finite) {t₀ : ℂ} (ht₀ : t₀ ∉ S) {ρ : ℝ}
    (hρ : ‖t₀‖ < ρ) {n : ℕ} {M : ℕ → ℂ} (hM : HasPres n M) (hMk : PowerSeries.mk M ∈ CR t₀ hS ρ hρ) :
    (Submodule.span ℤ (range fun γ : Γ S t₀ =>
      γ • algebraMap (NR t₀ hS) (FN (t₀ := t₀) hS) (sumN hS hρ ⟨_, hMk⟩))).FG :=
  lattice_of_ptFG' hS ht₀ hρ hMk.1 _ (sumN_spec hS hρ ⟨_, hMk⟩) (ptFG_of_pres hM)

end LatticeZ

end SemialgMoments.ThmE.Analytic

end
