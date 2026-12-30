module

public import SemialgMoments.ThmE.Mom1.Atom

/-!
# `AtomData` for the one-variable moment series (non-constant `f`)
-/

@[expose] public section
noncomputable section

open Filter Topology Set Complex Polynomial
open scoped Classical

namespace SemialgMoments.ThmE.Mom1

open SemialgMoments.Monodromy SemialgMoments.ThmE.Analytic SemialgMoments.ThmE.LogN
  SemialgMoments.ThmE.Concrete

set_option maxHeartbeats 1000000 in
theorem atomData_moment_one (f h : MvPolynomial (Fin 1) ℂ) (hd : 0 < (F1 f).natDegree) :
    AtomData (momentSeries 1 f h) := by
  set F := F1 f with hFdef
  set H := F1 h with hHdef
  set lc := F.leadingCoeff
  set F₁ := F.comp (X + C 1)
  have hd1 : 0 < F₁.natDegree := by
    simp only [F₁]; rw [natDegree_comp, natDegree_X_add_C, mul_one]; exact hd
  obtain ⟨A₀, B₀, D, hD, hUV⟩ := exists_bezout (Bp_sep hd)
  set Sg : Set ℂ := {0} ∪ (Regular (Bp F))ᶜ ∪ (Regular (Bp F₁))ᶜ ∪ {z | D.eval z = 0} ∪
    {z | 1 - z * F.eval 0 = 0} ∪ {z | 1 - z * F₁.eval 0 = 0} with hSgdef
  have hSg : Sg.Finite := (((((Set.finite_singleton 0).union
    (finite_compl_regular (Bp_sep hd))).union (finite_compl_regular (Bp_sep hd1))).union
    (Polynomial.finite_setOfPred_isRoot hD)).union (finite_one_sub _)).union (finite_one_sub _)
  have hmemSg : ∀ z, z ∉ Sg → z ≠ 0 ∧ z ∈ Regular (Bp F) ∧ z ∈ Regular (Bp F₁) ∧
      D.eval z ≠ 0 ∧ 1 - z * F.eval 0 ≠ 0 ∧ 1 - z * F₁.eval 0 ≠ 0 := by
    intro z hz
    simp only [Sg, Set.mem_union, Set.mem_singleton_iff, Set.mem_compl_iff, Set.mem_ofPred_eq,
      not_or, not_not] at hz
    tauto
  have hregB : (Regular (Bp F))ᶜ ⊆ Sg := fun z hz => by
    simp only [Sg, Set.mem_union]; tauto
  have hregB1 : (Regular (Bp F₁))ᶜ ⊆ Sg := fun z hz => by
    simp only [Sg, Set.mem_union]; tauto
  have hDsub : {z | D.eval z = 0} ⊆ Sg := fun z hz => by
    simp only [Sg, Set.mem_union]; tauto
  have hXsub : {z | (X : ℂ[X]).eval z = 0} ⊆ Sg := fun z hz => by
    have h0 : z = 0 := by simpa using hz
    simp only [Sg, Set.mem_union, Set.mem_singleton_iff]; tauto
  have hZ0 : ∀ z ∉ Sg, ((Bp F).coeff 0).eval z ≠ 0 := fun z hz => by
    rw [coeff_zero_Bp]; exact (hmemSg z hz).2.2.2.2.1
  have hZ1 : ∀ z ∉ Sg, ((Bp F₁).coeff 0).eval z ≠ 0 := fun z hz => by
    rw [coeff_zero_Bp]; exact (hmemSg z hz).2.2.2.2.2
  -- the radius
  obtain ⟨τ₁, hτ₁, hτ₁le⟩ := exists_pos_le_fin (hSg.sdiff (t := {0}))
    (f := fun r => ‖r‖) fun r hr => norm_pos_iff.2 hr.2
  set τ := min τ₁ (1 / (2 * (pbound F + 1)))
  have hτ : 0 < τ := lt_min hτ₁ (by have := pbound_nonneg F; positivity)
  have hray : ∀ s : ℝ, 0 < s → s < τ → (s : ℂ) ∉ Sg := fun s h0 h1 hs => by
    have := hτ₁le (s : ℂ) ⟨hs, by simpa using h0.ne'⟩
    rw [Complex.norm_real, Real.norm_of_nonneg h0.le] at this
    linarith [min_le_left τ₁ (1 / (2 * (pbound F + 1)))]
  refine ⟨Sg, hSg, τ, hτ, hray, fun t₀ h0 h1 => ?_⟩
  set T : ℂ := (t₀ : ℂ)
  have hT : T ∉ Sg := hray t₀ h0 h1
  obtain ⟨hTne, hT0, -, hDT, -, -⟩ := hmemSg T hT
  have hn : ‖T‖ = t₀ := by simp only [T]; rw [Complex.norm_real, Real.norm_of_nonneg h0.le]
  have hP := pbound_nonneg F
  have h2 : t₀ * (2 * (pbound F + 1)) < 1 := by
    have h2 : t₀ < 1 / (2 * (pbound F + 1)) := h1.trans_le (min_le_right _ _)
    rwa [lt_div_iff₀ (by positivity)] at h2
  have hTsmall : ‖T‖ * pbound F < 1 := by rw [hn]; nlinarith
  set ρr := 2 * t₀
  have hρ : ‖T‖ < ρr := by rw [hn]; simp only [ρr]; linarith
  have hρF : ρr * pbound F < 1 := by simp only [ρr]; nlinarith
  have habs : PSEval.AbsConv (momentSeries 1 f h) ρr :=
    (gBnd_moment_one f h).absConv (by simp only [ρr]; linarith) hρF (pbound_nonneg _)
  -- the root germs
  set R := rootSet hSg hT0
  have hcardR : R.card = F.natDegree :=
    (card_rootSet hSg hregB hT hT0).trans (natDegree_spec_Bp hd hTne)
  have hRroot : ∀ ρ ∈ R, T * F.eval (rep ((ρ : NR T hSg) : O Sg T) T) = 1 := fun ρ hρ => by
    have := ((mem_rootSet hSg).1 hρ).self_of_nhds
    rw [spec_Bp] at this; simp only [eval_sub, eval_one, eval_mul, eval_C] at this
    exact (sub_eq_zero.1 this).symm
  have hRbig : ∀ ρ ∈ R, 1 < ‖rep ((ρ : NR T hSg) : O Sg T) T‖ := fun ρ hρ =>
    one_lt_norm_of_root hTsmall (hRroot ρ hρ)
  -- logarithms of the roots
  have hlog : ∀ ρ : R, ∃ ψ₀ ψ₁ : NR T hSg,
      (∀ᶠ z in 𝓝 T, cexp (rep ((ψ₀ : NR T hSg) : O Sg T) z) = rep (((ρ : NR T hSg)) : O Sg T) z) ∧
      (∀ᶠ z in 𝓝 T, cexp (rep ((ψ₁ : NR T hSg) : O Sg T) z) =
        rep ((((ρ : NR T hSg) - 1 : NR T hSg)) : O Sg T) z) := by
    rintro ⟨ρ, hρ⟩
    have hr := (mem_rootSet hSg).1 hρ
    have hbig := hRbig ρ hρ
    have hw : rep ((ρ : NR T hSg) : O Sg T) T ≠ 0 := by
      intro e; rw [e, norm_zero] at hbig; linarith
    have hg : AnalyticAt ℂ (rep ((ρ : NR T hSg) : O Sg T)) T := (rep_cont _).1
    obtain ⟨hL, -, hLexp⟩ := locLog_spec hg hw (Complex.exp_log hw)
    obtain ⟨ψ₀, hψ₀⟩ := exists_logN hSg hregB hT hZ0 hg hr hL hLexp
    have hg1 : AnalyticAt ℂ (fun z => rep ((ρ : NR T hSg) : O Sg T) z - 1) T :=
      hg.sub analyticAt_const
    have hr1 : ∀ᶠ z in 𝓝 T, (spec (Bp F₁) z).eval (rep ((ρ : NR T hSg) : O Sg T) z - 1) = 0 :=
      hr.mono fun z hz => by rw [spec_Bp_comp]; exact hz
    have hw1 : rep ((ρ : NR T hSg) : O Sg T) T - 1 ≠ 0 := by
      intro e; rw [sub_eq_zero] at e; rw [e, norm_one] at hbig; exact lt_irrefl _ hbig
    obtain ⟨hL1, -, hL1exp⟩ := locLog_spec hg1 hw1 (Complex.exp_log hw1)
    obtain ⟨ψ₁, hψ₁⟩ := exists_logN hSg hregB1 hT hZ1 hg1 hr1 hL1 hL1exp
    refine ⟨ψ₀, ψ₁, ?_, ?_⟩
    · filter_upwards [hψ₀, hLexp] with z a b; rw [a, b]
    · filter_upwards [hψ₁, hL1exp, rep_subN hSg ρ 1, rep_oneN hSg] with z a b c d
      rw [a, b, c, d]
  choose ψ₀ ψ₁ hψ₀ hψ₁ using hlog
  -- inverse germs
  obtain ⟨iD, hiD, hiDinv⟩ := exists_invN hSg hD hDsub hT
  obtain ⟨iT, hiT, hiTinv⟩ := exists_invN hSg X_ne_zero hXsub hT
  have hiDfix : ∀ γ : Loop Sg T, contEquivN hSg γ iD = iD := fun γ => contEquivN_fixed hSg γ hiDinv
  have hiTfix : ∀ γ : Loop Sg T, contEquivN hSg γ iT = iT := fun γ => contEquivN_fixed hSg γ hiTinv
  -- the coefficients
  set K : ℂ[X][X] := H.map C * B₀
  set cN : NR T hSg → NR T hSg := fun ρ => evalN hSg K ρ * iD
  have hcN : ∀ ρ : NR T hSg, rep ((cN ρ : NR T hSg) : O Sg T) =ᶠ[𝓝 T] fun z =>
      H.eval (rep (ρ : O Sg T) z) * (spec B₀ z).eval (rep (ρ : O Sg T) z) * (D.eval z)⁻¹ := by
    intro ρ
    filter_upwards [rep_mulN hSg (evalN hSg K ρ) iD, rep_evalN hSg K ρ, hiD] with z a b c
    rw [a, b, c]
    rw [show spec K z = spec (H.map C) z * spec B₀ z from Polynomial.map_mul _, spec_map_C,
      eval_mul]
  have hcNfix : ∀ (γ : Loop Sg T) (ρ : NR T hSg), contEquivN hSg γ (cN ρ) = cN (contEquivN hSg γ ρ) := by
    intro γ ρ
    simp only [cN, map_mul, contEquivN_evalN, hiDfix]
  -- the Laurent polynomial part
  set Qc := Hu H /ₘ Du F
  set q₀ : NR T hSg := ∑ k ∈ Finset.range (Qc.natDegree + 1),
    polyN hSg (C (-lc⁻¹ / (k + 1))) * evalN hSg ((Qc.coeff k).map C) iT
  have hq₀ : rep ((q₀ : NR T hSg) : O Sg T) =ᶠ[𝓝 T] fun z =>
      -lc⁻¹ * ∑ k ∈ Finset.range (Qc.natDegree + 1), (Qc.coeff k).eval z⁻¹ / (k + 1) := by
    have hk : ∀ k ∈ Finset.range (Qc.natDegree + 1), ∀ᶠ z in 𝓝 T,
        rep ((polyN hSg (C (-lc⁻¹ / (k + 1))) * evalN hSg ((Qc.coeff k).map C) iT : NR T hSg) :
          O Sg T) z = -lc⁻¹ / (k + 1) * (Qc.coeff k).eval z⁻¹ := by
      intro k _
      filter_upwards [rep_mulN hSg (polyN hSg (C (-lc⁻¹ / (k + 1))))
        (evalN hSg ((Qc.coeff k).map C) iT), rep_polyN' hSg (C (-lc⁻¹ / (k + 1))),
        rep_evalN hSg ((Qc.coeff k).map C) iT, hiT] with z a b c d
      rw [a, b, c, d, spec_map_C, eval_C, eval_X]
    filter_upwards [rep_sumN hSg (Finset.range (Qc.natDegree + 1)) (fun k =>
      polyN hSg (C (-lc⁻¹ / (k + 1))) * evalN hSg ((Qc.coeff k).map C) iT),
      (eventually_all_finset _).2 hk] with z a b
    rw [a, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk' => ?_
    rw [b k hk']; ring
  have hq₀fix : ∀ γ : Loop Sg T, contEquivN hSg γ q₀ = q₀ := by
    intro γ
    simp only [q₀, map_sum, map_mul, contEquivN_polyN, contEquivN_evalN, hiTfix]
  -- enumerate the root germs
  set m := R.card
  set e : Fin m ≃ {x // x ∈ R} := R.equivFin.symm
  -- `log (1 - 1/ρ) = log (ρ - 1) - log ρ + κ`
  have hlogid : ∀ i : Fin m, ∃ κ : ℂ, ∀ᶠ z in 𝓝 T,
      Complex.log (1 - 1 / rep (((e i : R) : NR T hSg) : O Sg T) z) =
        rep ((ψ₁ (e i) : NR T hSg) : O Sg T) z - rep ((ψ₀ (e i) : NR T hSg) : O Sg T) z + κ := by
    intro i
    have hbig := hRbig _ (e i).2
    set r := rep (((e i : R) : NR T hSg) : O Sg T)
    have hr0 : r T ≠ 0 := by intro h0; rw [h0, norm_zero] at hbig; linarith
    have hrc : ContinuousAt r T := (rep_cont _).1.continuousAt
    have hslit : 1 - 1 / r T ∈ slitPlane := by
      left
      have a1 : (1 / r T).re ≤ ‖1 / r T‖ := Complex.re_le_norm _
      have a2 : ‖1 / r T‖ < 1 := by
        rw [norm_div, norm_one]; exact (div_lt_one (by linarith)).2 hbig
      simp only [sub_re, one_re]; linarith
    have hfc : ContinuousAt (fun z => 1 - 1 / r z) T :=
      continuousAt_const.sub (continuousAt_const.div hrc hr0)
    have hlc : ContinuousAt (fun z => Complex.log (1 - 1 / r z)) T := hfc.clog hslit
    have hgc : ContinuousAt (fun z => rep ((ψ₁ (e i) : NR T hSg) : O Sg T) z -
        rep ((ψ₀ (e i) : NR T hSg) : O Sg T) z) T :=
      (rep_cont _).1.continuousAt.sub (rep_cont _).1.continuousAt
    have hevs : ∀ᶠ z in 𝓝 T, 1 - 1 / r z ∈ slitPlane :=
      hfc.eventually (isOpen_slitPlane.mem_nhds hslit)
    have hexp : ∀ᶠ z in 𝓝 T, cexp (Complex.log (1 - 1 / r z)) =
        cexp (rep ((ψ₁ (e i) : NR T hSg) : O Sg T) z - rep ((ψ₀ (e i) : NR T hSg) : O Sg T) z) := by
      filter_upwards [hevs, hrc.eventually_ne hr0, hψ₀ (e i), hψ₁ (e i),
        rep_subN hSg ((e i : R) : NR T hSg) 1, rep_oneN hSg] with z a b c d g k
      rw [Complex.exp_log (slitPlane_ne_zero a), Complex.exp_sub, c, d, g, k]
      change 1 - 1 / r z = (r z - 1) / r z
      field_simp
    exact ⟨_, shift_of_exp hlc hgc hexp⟩
  choose κ hκ using hlogid
  -- the germ of the sum
  set x : NR T hSg := q₀ + ∑ i, cN (e i) * (ψ₁ (e i) - ψ₀ (e i) + polyN hSg (C (κ i)))
  have hx : rep ((x : NR T hSg) : O Sg T) =ᶠ[𝓝 T] PSEval.eval (momentSeries 1 f h) := by
    have hterm : ∀ i ∈ (Finset.univ : Finset (Fin m)), ∀ᶠ z in 𝓝 T,
        rep ((cN (e i) * (ψ₁ (e i) - ψ₀ (e i) + polyN hSg (C (κ i))) : NR T hSg) : O Sg T) z =
          H.eval (rep (((e i : R) : NR T hSg) : O Sg T) z) *
            (spec B₀ z).eval (rep (((e i : R) : NR T hSg) : O Sg T) z) * (D.eval z)⁻¹ *
            Complex.log (1 - 1 / rep (((e i : R) : NR T hSg) : O Sg T) z) := by
      intro i _
      filter_upwards [rep_mulN hSg (cN (e i)) (ψ₁ (e i) - ψ₀ (e i) + polyN hSg (C (κ i))),
        hcN (e i), rep_addN hSg (ψ₁ (e i) - ψ₀ (e i)) (polyN hSg (C (κ i))),
        rep_subN hSg (ψ₁ (e i)) (ψ₀ (e i)), rep_polyN' hSg (C (κ i)), hκ i] with z a b c d g k
      rw [a, b, c, d, g, k, eval_C]
    have hsmall : ∀ᶠ z in 𝓝 T, ‖z‖ * pbound F < 1 :=
      (isOpen_lt (continuous_norm.mul continuous_const) continuous_const).mem_nhds hTsmall
    filter_upwards [rep_addN hSg q₀
        (∑ i, cN (e i) * (ψ₁ (e i) - ψ₀ (e i) + polyN hSg (C (κ i)))), hq₀,
      rep_sumN hSg Finset.univ
        (fun i => cN (e i) * (ψ₁ (e i) - ψ₀ (e i) + polyN hSg (C (κ i)))),
      (eventually_all_finset _).2 hterm, eventually_ne_nhds hTne, hsmall,
      D.continuous.continuousAt.eventually_ne hDT, eventually_root hSg hT0,
      eventually_injOn hSg hT0] with z a b c d hz0 hzs hzD hzr hzi
    rw [a, b, c, Finset.sum_congr rfl d]
    have hsroot : ∀ ξ ∈ R.image (fun ρ : NR T hSg => rep (ρ : O Sg T) z), z * F.eval ξ = 1 := by
      intro ξ hξ
      obtain ⟨ρ, hρ, rfl⟩ := Finset.mem_image.1 hξ
      have := hzr ρ hρ
      rw [spec_Bp] at this
      simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul,
        Polynomial.eval_C] at this
      exact (sub_eq_zero.1 this).symm
    have hscard : (R.image (fun ρ : NR T hSg => rep (ρ : O Sg T) z)).card = F.natDegree := by
      rw [Finset.card_image_of_injOn hzi]; exact hcardR
    rw [moment_formula f h hd hz0 hzs (spec_Du_eq_prod hd hz0 hsroot hscard) hscard hUV hzD]
    congr 1
    rw [Finset.sum_image hzi, ← Finset.sum_coe_sort R, ← Equiv.sum_comp e]
  -- the spanning vectors
  set V₁ : Fin (m + 1) → NR T hSg := Fin.cons q₀ (fun i => cN (e i))
  set V₂ : Fin (m + m + 1) → NR T hSg :=
    Fin.cons 1 (Fin.append (fun i => ψ₀ (e i)) (fun i => ψ₁ (e i)))
  have hroot' : ∀ (γ : Loop Sg T) (i : Fin m), contEquivN hSg γ ((e i : R) : NR T hSg) ∈ R :=
    fun γ i => (mem_rootSet hSg).2 (contEquivN_root hSg γ ((mem_rootSet hSg).1 (e i).2))
  have hidx : ∀ (γ : Loop Sg T) (i : Fin m),
      ((e (e.symm ⟨_, hroot' γ i⟩) : R) : NR T hSg) = contEquivN hSg γ ((e i : R) : NR T hSg) := by
    intro γ i; rw [Equiv.apply_symm_apply]
  have hst1 : ∀ (γ : Loop Sg T) (j : Fin (m + 1)), contEquivN hSg γ (V₁ j) ∈ cSpan hSg V₁ := by
    intro γ j
    refine Fin.cases ?_ (fun i => ?_) j
    · have := mem_cSpan hSg V₁ 0
      simp only [V₁, Fin.cons_zero] at this ⊢
      rw [hq₀fix]; exact this
    · have := mem_cSpan hSg V₁ (e.symm ⟨_, hroot' γ i⟩).succ
      simp only [V₁, Fin.cons_succ] at this ⊢
      rw [hcNfix, ← hidx]; exact this
  have hone : (1 : NR T hSg) ∈ cSpan hSg V₂ := by
    have := mem_cSpan hSg V₂ 0
    simp only [V₂, Fin.cons_zero] at this; exact this
  have hcst : ∀ c : ℂ, polyN hSg (C c) ∈ cSpan hSg V₂ := fun c => by
    simpa using cSpan_smul hSg c hone
  have hst2 : ∀ (γ : Loop Sg T) (j : Fin (m + m + 1)), contEquivN hSg γ (V₂ j) ∈ cSpan hSg V₂ := by
    intro γ j
    refine Fin.cases ?_ (fun k => ?_) j
    · simp only [V₂, Fin.cons_zero, map_one]; exact hone
    · refine Fin.addCases (fun i => ?_) (fun i => ?_) k
      · simp only [V₂, Fin.cons_succ, Fin.append_left]
        have hexp : ∀ᶠ z in 𝓝 T, cexp (rep ((contEquivN hSg γ (ψ₀ (e i)) : NR T hSg) : O Sg T) z) =
            cexp (rep ((ψ₀ (e (e.symm ⟨_, hroot' γ i⟩)) : NR T hSg) : O Sg T) z) := by
          filter_upwards [contEquivN_exp hSg γ (hψ₀ (e i)), hψ₀ (e (e.symm ⟨_, hroot' γ i⟩))]
            with z a b
          rw [a, b, hidx]
        rw [log_shift hSg hexp]
        refine cSpan_add hSg ?_ (hcst _)
        have := mem_cSpan hSg V₂ (Fin.castAdd m (e.symm ⟨_, hroot' γ i⟩)).succ
        simp only [V₂, Fin.cons_succ, Fin.append_left] at this; exact this
      · simp only [V₂, Fin.cons_succ, Fin.append_right]
        have hexp : ∀ᶠ z in 𝓝 T, cexp (rep ((contEquivN hSg γ (ψ₁ (e i)) : NR T hSg) : O Sg T) z) =
            cexp (rep ((ψ₁ (e (e.symm ⟨_, hroot' γ i⟩)) : NR T hSg) : O Sg T) z) := by
          have hc : contEquivN hSg γ (((e i : R) : NR T hSg) - 1) =
              ((e (e.symm ⟨_, hroot' γ i⟩) : R) : NR T hSg) - 1 := by
            rw [map_sub, map_one, hidx]
          filter_upwards [contEquivN_exp hSg γ (hψ₁ (e i)), hψ₁ (e (e.symm ⟨_, hroot' γ i⟩))]
            with z a b
          rw [a, b, hc]
        rw [log_shift hSg hexp]
        refine cSpan_add hSg ?_ (hcst _)
        have := mem_cSpan hSg V₂ (Fin.natAdd m (e.symm ⟨_, hroot' γ i⟩)).succ
        simp only [V₂, Fin.cons_succ, Fin.append_right] at this; exact this
  -- the sum lies in the span of the products
  have hm1 : polyN hSg (C (-1)) = (-1 : NR T hSg) := by
    show polyNHom hSg (C (-1)) = -1
    rw [C_neg, C_1, map_neg, map_one]
  have hxmem : x ∈ cSpan hSg (prodVec hSg V₁ V₂) := by
    refine cSpan_add hSg ?_ (cSpan_sum hSg _ _ fun i _ => ?_)
    · have := mul_mem_prodVec hSg V₁ V₂ 0 0
      simp only [V₁, V₂, Fin.cons_zero, mul_one] at this; exact this
    · have a1 := mul_mem_prodVec hSg V₁ V₂ i.succ (Fin.natAdd m i).succ
      have a0 := mul_mem_prodVec hSg V₁ V₂ i.succ (Fin.castAdd m i).succ
      have a2 := mul_mem_prodVec hSg V₁ V₂ i.succ 0
      simp only [V₁, V₂, Fin.cons_succ, Fin.cons_zero, Fin.append_left, Fin.append_right,
        mul_one] at a1 a0 a2
      have eq : cN (e i) * (ψ₁ (e i) - ψ₀ (e i) + polyN hSg (C (κ i))) =
          cN (e i) * ψ₁ (e i) + polyN hSg (C (-1)) * (cN (e i) * ψ₀ (e i)) +
            polyN hSg (C (κ i)) * cN (e i) := by
        rw [hm1]; ring
      rw [eq]
      exact cSpan_add hSg (cSpan_add hSg a1 (cSpan_smul hSg _ a0)) (cSpan_smul hSg _ a2)
  have hmem : momentSeries 1 f h ∈ CR T hSg ρr hρ := ⟨habs, x, hx⟩
  have hsum : sumN hSg hρ ⟨_, hmem⟩ = x := NR_ext hSg ((sumN_spec hSg hρ _).trans hx.symm)
  refine ⟨ρr, hρ, hmem, _, prodVec hSg V₁ V₂, by rw [hsum]; exact hxmem, fun γ k => ?_⟩
  simp only [prodVec, map_mul]
  exact cSpan_mul hSg (hst1 γ _) (hst2 γ _)

end SemialgMoments.ThmE.Mom1

namespace SemialgMoments.ThmE.Mom1

open SemialgMoments.Monodromy SemialgMoments.ThmE.Analytic SemialgMoments.ThmE.Concrete

/-- For constant `F = c` the series is `(∫ H)/(1 - c t)`. -/
theorem atomData_moment_one_const (f h : MvPolynomial (Fin 1) ℂ) (hd : (F1 f).natDegree = 0) :
    AtomData (momentSeries 1 f h) := by
  set c := (F1 f).coeff 0
  have hF : F1 f = C c := eq_C_of_natDegree_eq_zero hd
  set I := ∫ y in (0:ℝ)..1, (F1 h).eval (y : ℂ)
  have hcoef : ∀ m, PowerSeries.coeff m (momentSeries 1 f h) = c ^ m * I := fun m => by
    rw [momentSeries, PowerSeries.coeff_mk, cubeMoment_one, hF, ← intervalIntegral.integral_const_mul]
    simp
  refine atomData_rat (pbound_nonneg _) (gBnd_moment_one f h) (P := C I) (Q := 1 - C c * X)
    (fun h0 => by simpa using congrArg (Polynomial.coeff · 0) h0) ?_
  ext n
  rw [show ((1 - C c * X : ℂ[X]) : PowerSeries ℂ) = 1 - PowerSeries.C c * PowerSeries.X by simp,
    sub_mul, one_mul, mul_assoc, map_sub, PowerSeries.coeff_C_mul]
  rcases n with _ | n
  · simp [hcoef]
  · rw [PowerSeries.coeff_succ_X_mul, hcoef, hcoef, Polynomial.coeff_coe, coeff_C]
    simp [pow_succ]; ring

/-- **Lemma complexdata for one-variable moments.** -/
theorem atomData_moment_one' (f h : MvPolynomial (Fin 1) ℂ) : AtomData (momentSeries 1 f h) := by
  rcases Nat.eq_zero_or_pos (F1 f).natDegree with hd | hd
  · exact atomData_moment_one_const f h hd
  · exact atomData_moment_one f h hd

end SemialgMoments.ThmE.Mom1
