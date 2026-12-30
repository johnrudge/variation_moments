module

public import SemialgMoments.Families.Osgood
public import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# Towards Riemann extension in several variables (step 3 of Lemma lift)

* **`pcauchy_analytic`**: the parametric Cauchy integral
  `G(w, t) = ∮_{|s - c₀| = r} F(w, s) / (s - t) ds` is analytic in `(w, t)` when `F` is continuous
  on `P̄ × S` and holomorphic in each `wⱼ`. Proof: `G(w, t) = Λ(Φ(w) · k(t))` with `Φ` continuous and
  separately holomorphic (by `analyticOn_curry`) and `k` analytic, then `osgood`.
-/

@[expose] public section
noncomputable section

open Set Metric Real Complex Filter Topology

namespace SemialgMoments.Families.Osgood

variable {m : ℕ} {c : Fin m → ℂ} {R : Fin m → ℝ} {c0 : ℂ} {r : ℝ}

/-- The circle `|s - c₀| = r` as a one-dimensional torus. -/
abbrev circS (c0 : ℂ) (r : ℝ) : Set (Fin 1 → ℂ) := torusSet (fun _ => c0) (fun _ => r)

theorem mem_circS {ζ : Fin 1 → ℂ} (h : ζ ∈ circS c0 r) : ζ 0 ∈ sphere c0 r := h 0

open Classical in
/-- `w ↦ F(w, ·)` on the circle, as an element of `C(S, ℂ)`. -/
def phiS (F : (Fin m → ℂ) → ℂ → ℂ)
    (hF : ContinuousOn (fun p : (Fin m → ℂ) × ℂ => F p.1 p.2) (cpoly c R ×ˢ sphere c0 r))
    (w : Fin m → ℂ) : C(circS c0 r, ℂ) :=
  if hw : w ∈ cpoly c R then
    ⟨fun ζ => F w (ζ.1 0), (hF.comp_continuous (continuous_const.prodMk
      ((continuous_apply 0).comp continuous_subtype_val)) fun ζ => ⟨hw, mem_circS ζ.2⟩)⟩
  else 0

theorem phiS_apply {F : (Fin m → ℂ) → ℂ → ℂ}
    {hF : ContinuousOn (fun p : (Fin m → ℂ) × ℂ => F p.1 p.2) (cpoly c R ×ˢ sphere c0 r)}
    {w : Fin m → ℂ} (hw : w ∈ cpoly c R) (ζ : circS c0 r) : phiS F hF w ζ = F w (ζ.1 0) := by
  simp [phiS, hw]

theorem phiS_continuousOn {F : (Fin m → ℂ) → ℂ → ℂ}
    (hF : ContinuousOn (fun p : (Fin m → ℂ) × ℂ => F p.1 p.2) (cpoly c R ×ˢ sphere c0 r)) :
    ContinuousOn (phiS F hF) (cpoly c R) := by
  let H : C(cpoly c R × circS c0 r, ℂ) := ⟨fun p => F p.1.1 (p.2.1 0),
    hF.comp_continuous ((continuous_subtype_val.comp continuous_fst).prodMk
      ((continuous_apply 0).comp (continuous_subtype_val.comp continuous_snd)))
      fun p => ⟨p.1.2, mem_circS p.2.2⟩⟩
  have hc : Continuous fun w : cpoly c R => phiS F hF w := by
    have : (fun w : cpoly c R => phiS F hF w) = H.curry := by
      funext w; ext ζ; rw [phiS_apply w.2]; rfl
    rw [this]; exact H.curry.continuous
  exact continuousOn_iff_continuous_domRestrict.2 hc

theorem update_mem_cpoly {w : Fin m → ℂ} (hw : w ∈ cpoly c R) {j : Fin m} {z : ℂ}
    (hz : z ∈ closedBall (c j) (R j)) : Function.update w j z ∈ cpoly c R := by
  intro i
  by_cases h : i = j
  · subst h; simpa using hz
  · simpa [Function.update_of_ne h] using hw i

theorem phiS_slice {F : (Fin m → ℂ) → ℂ → ℂ}
    (hF : ContinuousOn (fun p : (Fin m → ℂ) × ℂ => F p.1 p.2) (cpoly c R ×ˢ sphere c0 r))
    (hhol : ∀ s ∈ sphere c0 r, ∀ w ∈ cpoly c R, ∀ j,
      DifferentiableOn ℂ (fun z => F (Function.update w j z) s) (ball (c j) (R j)))
    (hR : ∀ j, 0 < R j) {w : Fin m → ℂ} (hw : w ∈ cpoly c R) (j : Fin m) :
    DifferentiableOn ℂ (fun z => phiS F hF (Function.update w j z)) (ball (c j) (R j)) := by
  obtain ⟨G, hG, hGv⟩ := analyticOn_curry (K := circS c0 r)
    (F := fun z ζ => F (Function.update w j z) (ζ.1 0)) (hR j)
    (ContinuousOn.comp (g := fun p : (Fin m → ℂ) × ℂ => F p.1 p.2)
      (f := fun p : ℂ × circS c0 r => (Function.update w j p.1, p.2.1 0)) hF
      (show Continuous (fun p : ℂ × circS c0 r => (Function.update w j p.1, p.2.1 0)) from
        (Continuous.update (f := fun _ : ℂ × circS c0 r => w) continuous_const j
          (g := fun p : ℂ × circS c0 r => p.1) continuous_fst).prodMk
          (((continuous_apply 0).comp continuous_subtype_val).comp continuous_snd)).continuousOn
      fun (p : ℂ × circS c0 r) (hp : p ∈ closedBall (c j) (R j) ×ˢ univ) =>
        ⟨update_mem_cpoly hw hp.1, mem_circS p.2.2⟩)
    (fun ζ => hhol _ (mem_circS ζ.2) w hw j)
  refine fun z hz => ((hG z hz).differentiableAt.differentiableWithinAt).congr (fun z' hz' => ?_) ?_
  · ext ζ; rw [phiS_apply (update_mem_cpoly hw (ball_subset_closedBall hz')), hGv z' hz']
  · ext ζ; rw [phiS_apply (update_mem_cpoly hw (ball_subset_closedBall hz)), hGv z hz]

/-- The parametric Cauchy integral as a function on `ℂ^{m+1}` (`t` the last coordinate). -/
def pcG (F : (Fin m → ℂ) → ℂ → ℂ)
    (hF : ContinuousOn (fun p : (Fin m → ℂ) × ℂ => F p.1 p.2) (cpoly c R ×ˢ sphere c0 r))
    (hr : 0 ≤ r) (v : Fin (m + 1) → ℂ) : ℂ :=
  intT (c := fun _ : Fin 1 => c0) (R := fun _ => r) (fun _ => hr)
    (phiS F hF (Fin.init v) * kfac (fun _ => c0) (fun _ => r) 0 (v (Fin.last m)))

/-- **The parametric Cauchy integral is analytic.** -/
theorem pcauchy_analytic {F : (Fin m → ℂ) → ℂ → ℂ}
    (hF : ContinuousOn (fun p : (Fin m → ℂ) × ℂ => F p.1 p.2) (cpoly c R ×ˢ sphere c0 r))
    (hhol : ∀ s ∈ sphere c0 r, ∀ w ∈ cpoly c R, ∀ j,
      DifferentiableOn ℂ (fun z => F (Function.update w j z) s) (ball (c j) (R j)))
    (hR : ∀ j, 0 < R j) {r' : ℝ} (hr' : 0 < r') (hrr : r' < r)
    {v : Fin (m + 1) → ℂ} (hv : ∀ j, Fin.init v j ∈ ball (c j) (R j))
    (hvl : v (Fin.last m) ∈ ball c0 r') :
    AnalyticAt ℂ (pcG F hF (hr'.le.trans hrr.le)) v := by
  set cs : Fin (m + 1) → ℂ := Fin.snoc c c0
  set Rs : Fin (m + 1) → ℝ := Fin.snoc R r'
  have hr0 : 0 ≤ r := hr'.le.trans hrr.le
  have hRs : ∀ j, 0 < Rs j := fun j => by
    induction j using Fin.lastCases with
    | last => simpa [Rs] using hr'
    | cast j => simpa [Rs] using hR j
  have hmem : ∀ u ∈ cpoly cs Rs, Fin.init u ∈ cpoly c R ∧ u (Fin.last m) ∈ closedBall c0 r' := by
    intro u hu
    refine ⟨fun j => ?_, ?_⟩
    · simpa [cs, Rs, Fin.init] using hu j.castSucc
    · simpa [cs, Rs] using hu (Fin.last m)
  have hk : ∀ t ∈ closedBall c0 r', AnalyticAt ℂ (kfac (fun _ : Fin 1 => c0) (fun _ => r) 0) t :=
    fun t ht => analyticAt_kfac (c := fun _ : Fin 1 => c0) (R := fun _ => r) (j := 0)
      (by simp only [mem_ball, mem_closedBall] at ht ⊢; linarith)
  set L := intT (c := fun _ : Fin 1 => c0) (R := fun _ => r) (fun _ => hr0)
  have hcont : ContinuousOn (pcG F hF hr0) (cpoly cs Rs) := by
    refine L.continuous.comp_continuousOn (ContinuousOn.mul ?_ ?_)
    · exact (phiS_continuousOn hF).comp (by fun_prop) fun u hu => (hmem u hu).1
    · exact fun u hu => ((hk _ (hmem u hu).2).continuousAt.comp
        (f := fun u : Fin (m + 1) → ℂ => u (Fin.last m))
        (continuous_apply (Fin.last m)).continuousAt).continuousWithinAt
  refine osgood hRs hcont (fun u hu i => ?_) (fun j => ?_)
  · induction i using Fin.lastCases with
    | last =>
      intro t ht
      have ht' : t ∈ closedBall c0 r' := by simpa [cs, Rs] using ball_subset_closedBall ht
      have : (fun t => pcG F hF hr0 (Function.update u (Fin.last m) t)) =
          fun t => L (phiS F hF (Fin.init u) * kfac (fun _ : Fin 1 => c0) (fun _ => r) 0 t) := by
        funext t; simp [pcG, L, Fin.init_update_last]
      rw [this]
      exact ((L.comp (ContinuousLinearMap.mul ℂ _ (phiS F hF (Fin.init u)))).analyticAt _
        |>.comp (hk t ht')).differentiableAt.differentiableWithinAt
    | cast j =>
      have : (fun z => pcG F hF hr0 (Function.update u j.castSucc z)) =
          fun z => L (phiS F hF (Function.update (Fin.init u) j z) *
            kfac (fun _ : Fin 1 => c0) (fun _ => r) 0 (u (Fin.last m))) := by
        funext z
        simp only [pcG, L, Fin.init_update_castSucc]
        rw [Function.update_of_ne (Fin.castSucc_lt_last j).ne']
      rw [this]
      have hsl := phiS_slice hF hhol hR (hmem u hu).1 j
      have hball : ball (cs j.castSucc) (Rs j.castSucc) = ball (c j) (R j) := by simp [cs, Rs]
      rw [hball]
      set Ψ : C(circS c0 r, ℂ) →L[ℂ] ℂ := L.comp ((ContinuousLinearMap.mul ℂ _).flip
        (kfac (fun _ : Fin 1 => c0) (fun _ => r) 0 (u (Fin.last m))))
      exact (Ψ.differentiable.comp_differentiableOn hsl).congr fun z _ => by
        simp [Ψ, mul_comm]
  · induction j using Fin.lastCases with
    | last => simpa [cs, Rs] using hvl
    | cast j => simpa [cs, Rs, Fin.init] using hv j

/-- **Removable singularities at finitely many points** (one variable). -/
theorem removable_finite (Z : Finset ℂ) : ∀ {f : ℂ → ℂ} {s : Set ℂ}, IsOpen s →
    DifferentiableOn ℂ f (s \ Z) → ∀ {M : ℝ}, (∀ z ∈ s \ Z, ‖f z‖ ≤ M) →
    ∃ f' : ℂ → ℂ, DifferentiableOn ℂ f' s ∧ (∀ z ∈ s, ‖f' z‖ ≤ M) ∧ ∀ z ∈ s \ Z, f' z = f z := by
  classical
  induction Z using Finset.induction_on with
  | empty =>
    intro f s _ hd M hb
    exact ⟨f, by simpa using hd, by simpa using hb, fun _ _ => rfl⟩
  | insert p Z hp ih =>
    intro f s hs hd M hb
    set s₁ := s \ (Z : Set ℂ)
    have hs₁ : IsOpen s₁ := hs.sdiff Z.finite_toSet.isClosed
    have hd₁ : DifferentiableOn ℂ f (s₁ \ {p}) := hd.mono fun z hz =>
      ⟨hz.1.1, by simp only [Finset.coe_insert, mem_insert_iff, not_or]; exact ⟨hz.2, hz.1.2⟩⟩
    have hb₁ : ∀ z ∈ s₁ \ {p}, ‖f z‖ ≤ M := fun z hz => hb z
      ⟨hz.1.1, by simp only [Finset.coe_insert, mem_insert_iff, not_or]; exact ⟨hz.2, hz.1.2⟩⟩
    -- remove `p`
    obtain ⟨f₁, hf₁d, hf₁b, hf₁e⟩ : ∃ f₁ : ℂ → ℂ, DifferentiableOn ℂ f₁ s₁ ∧
        (∀ z ∈ s₁, ‖f₁ z‖ ≤ M) ∧ ∀ z ∈ s₁ \ {p}, f₁ z = f z := by
      by_cases hps : p ∈ s₁
      · set f₁ := Function.update f p (limUnder (𝓝[≠] p) f)
        have hdiff : DifferentiableOn ℂ f₁ s₁ :=
          differentiableOn_update_limUnder_of_bddAbove (hs₁.mem_nhds hps) hd₁
            ⟨M, by rintro _ ⟨z, hz, rfl⟩; exact hb₁ z hz⟩
        refine ⟨f₁, hdiff, fun z hz => ?_, fun z hz => Function.update_of_ne hz.2 _ _⟩
        by_cases hzp : z = p
        · subst hzp
          have hc : Filter.Tendsto f₁ (𝓝[≠] z) (𝓝 (f₁ z)) :=
            ((hdiff.differentiableAt (hs₁.mem_nhds hz)).continuousAt).tendsto.mono_left
              nhdsWithin_le_nhds
          refine le_of_tendsto hc.norm ?_
          filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hs₁.mem_nhds hz)] with y hy hys
          simp only [f₁, Function.update_of_ne hy]
          exact hb₁ y ⟨hys, hy⟩
        · simp only [f₁, Function.update_of_ne hzp]; exact hb₁ z ⟨hz, hzp⟩
      · refine ⟨f, ?_, fun z hz => hb₁ z ⟨hz, fun h => hps (h ▸ hz)⟩, fun _ _ => rfl⟩
        exact hd₁.mono fun z hz => ⟨hz, fun h => hps ((mem_singleton_iff.1 h) ▸ hz)⟩
    obtain ⟨f', hf'd, hf'b, hf'e⟩ := ih hs hf₁d hf₁b
    refine ⟨f', hf'd, hf'b, fun z hz => ?_⟩
    have hz' : z ∈ s \ (Z : Set ℂ) := ⟨hz.1, fun h => hz.2 (by simp [h])⟩
    rw [hf'e z hz', hf₁e z ⟨hz', fun h => hz.2 (by simp [mem_singleton_iff.1 h])⟩]

/-- Zeros of a nonzero analytic function in a smaller closed disc are finite. -/
theorem zeros_finite {ψ : ℂ → ℂ} {t0 : ℂ} {ε r : ℝ} (hrε : r < ε)
    (hψ : AnalyticOnNhd ℂ ψ (ball t0 ε)) (hne : ∃ s ∈ ball t0 ε, ψ s ≠ 0) :
    {s | s ∈ closedBall t0 r ∧ ψ s = 0}.Finite := by
  by_contra hinf
  obtain ⟨x, hx, hacc⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hinf
    (isCompact_closedBall t0 r) (fun s hs => hs.1)
  have hfr : ∃ᶠ y in 𝓝[≠] x, ψ y = 0 :=
    (accPt_iff_frequently_nhdsNE.1 hacc).mono fun y hy => hy.2
  have hxb : x ∈ ball t0 ε := mem_ball.2 (lt_of_le_of_lt (mem_closedBall.1 hx) hrε)
  have h0 := hψ.eqOn_zero_of_preconnected_of_frequently_eq_zero
    (convex_ball t0 ε).isPreconnected hxb hfr
  obtain ⟨s, hs, hψs⟩ := hne
  exact hψs (h0 hs)

/-- `pcG` as a circle integral. -/
theorem pcG_eq {F : (Fin m → ℂ) → ℂ → ℂ}
    {hF : ContinuousOn (fun p : (Fin m → ℂ) × ℂ => F p.1 p.2) (cpoly c R ×ˢ sphere c0 r)}
    (hr : 0 < r) {v : Fin (m + 1) → ℂ} (hv : Fin.init v ∈ cpoly c R)
    (hvl : v (Fin.last m) ∈ ball c0 r) :
    pcG F hF hr.le v = ∮ s in C(c0, r), (s - v (Fin.last m))⁻¹ * F (Fin.init v) s := by
  rw [pcG, intT_apply, torusIntegral_dim1]
  refine circleIntegral.integral_congr hr.le fun s hs => ?_
  have hmem : (fun _ : Fin 1 => s) ∈ circS c0 r := fun _ => hs
  simp only [extT, hmem, dite_true, ContinuousMap.mul_apply]
  rw [phiS_apply hv, kfac_apply (c := fun _ : Fin 1 => c0) (R := fun _ => r) (j := 0) hvl]
  exact mul_comm _ _

theorem analyticAt_snoc_last (w : Fin m → ℂ) (t : ℂ) :
    AnalyticAt ℂ (fun t : ℂ => (Fin.snoc w t : Fin (m + 1) → ℂ)) t := by
  rw [show (fun t : ℂ => (Fin.snoc w t : Fin (m + 1) → ℂ)) =
    fun t => fun i => (Fin.snoc w t : Fin (m + 1) → ℂ) i from rfl, analyticAt_pi_iff]
  intro i
  induction i using Fin.lastCases with
  | last => simp only [Fin.snoc_last]; exact analyticAt_id
  | cast j => simpa using analyticAt_const

theorem analyticAt_snoc_update (w : Fin m → ℂ) (j : Fin m) (s z : ℂ) :
    AnalyticAt ℂ (fun z : ℂ => (Fin.snoc (Function.update w j z) s : Fin (m + 1) → ℂ)) z := by
  rw [show (fun z : ℂ => (Fin.snoc (Function.update w j z) s : Fin (m + 1) → ℂ)) =
    fun z => fun i => (Fin.snoc (Function.update w j z) s : Fin (m + 1) → ℂ) i from rfl,
    analyticAt_pi_iff]
  intro i
  induction i using Fin.lastCases with
  | last => simpa using analyticAt_const
  | cast k =>
    simp only [Fin.snoc_castSucc]
    by_cases h : k = j
    · subst h; simp only [Function.update_self]; exact analyticAt_id
    · simpa [Function.update_of_ne h] using analyticAt_const

theorem continuous_snoc_pair :
    Continuous (fun p : (Fin m → ℂ) × ℂ => (Fin.snoc p.1 p.2 : Fin (m + 1) → ℂ)) := by
  refine continuous_pi fun i => ?_
  induction i using Fin.lastCases with
  | last => simpa using continuous_snd
  | cast j => simp only [Fin.snoc_castSucc]; exact (continuous_apply j).comp continuous_fst

theorem dist_snoc_le {w w' : Fin m → ℂ} {t t' : ℂ} {ε : ℝ} (hε : 0 ≤ ε) (h1 : dist w w' ≤ ε)
    (h2 : dist t t' ≤ ε) :
    dist (Fin.snoc w t : Fin (m + 1) → ℂ) (Fin.snoc w' t') ≤ ε := by
  rw [dist_pi_le_iff hε]
  intro i
  induction i using Fin.lastCases with
  | last => simpa using h2
  | cast j => simpa using (dist_le_pi_dist w w' j).trans h1

theorem mem_cpoly_iff_dist {w a : Fin m → ℂ} {δ : ℝ} (hδ : 0 ≤ δ) :
    w ∈ cpoly a (fun _ => δ) ↔ dist w a ≤ δ := by
  rw [dist_pi_le_iff hδ]; rfl

/-- **Riemann extension, core case** (good direction = last coordinate): a function bounded and
analytic off the zeros of an analytic `g`, where `g` does not vanish identically on the last
coordinate line through `a`, agrees near `a` with an analytic function off `{g = 0}`. -/
theorem riemann_core {g F : (Fin (m + 1) → ℂ) → ℂ} {a : Fin (m + 1) → ℂ} {ε : ℝ} (hε : 0 < ε)
    (hg : ∀ z ∈ closedBall a ε, AnalyticAt ℂ g z)
    (hline : ¬ ∀ᶠ t in 𝓝 (a (Fin.last m)), g (Fin.snoc (Fin.init a) t) = 0)
    (hF : ∀ z ∈ closedBall a ε, g z ≠ 0 → AnalyticAt ℂ F z) {M : ℝ}
    (hb : ∀ z ∈ closedBall a ε, g z ≠ 0 → ‖F z‖ ≤ M) :
    ∃ G : (Fin (m + 1) → ℂ) → ℂ, AnalyticAt ℂ G a ∧ ∀ᶠ z in 𝓝 a, g z ≠ 0 → G z = F z := by
  set a' := Fin.init a
  set t0 := a (Fin.last m)
  have ha : (Fin.snoc a' t0 : Fin (m + 1) → ℂ) = a := Fin.snoc_init_self a
  have hsn : ∀ w' s, dist w' a' ≤ ε → dist s t0 ≤ ε →
      (Fin.snoc w' s : Fin (m + 1) → ℂ) ∈ closedBall a ε := fun w' s h1 h2 => by
    rw [mem_closedBall, ← ha]; exact dist_snoc_le hε.le h1 h2
  -- S2: the line function has isolated zeros at t0
  have hψ0 : AnalyticAt ℂ (fun t => g (Fin.snoc a' t)) t0 := by
    refine AnalyticAt.comp (g := g) (f := fun t => (Fin.snoc a' t : Fin (m + 1) → ℂ)) ?_
      (analyticAt_snoc_last a' t0)
    rw [ha]; exact hg a (mem_closedBall_self hε.le)
  have hne0 : ∀ᶠ t in 𝓝[≠] t0, g (Fin.snoc a' t) ≠ 0 :=
    hψ0.eventually_eq_zero_or_eventually_ne_zero.resolve_left hline
  obtain ⟨r₁, hr₁, hr₁'⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hne0)
  set r := min (r₁ / 2) (ε / 4)
  have hr : 0 < r := lt_min (half_pos hr₁) (by linarith)
  have hrε : r ≤ ε / 4 := min_le_right _ _
  have hsph : ∀ s ∈ sphere t0 r, g (Fin.snoc a' s) ≠ 0 := fun s hs => by
    refine hr₁' ?_ ?_
    · rw [mem_sphere.1 hs]; linarith [min_le_left (r₁ / 2) (ε / 4)]
    · intro h; rw [mem_singleton_iff] at h; rw [h, mem_sphere, dist_self] at hs; linarith
  -- S3: tube
  have htube : ∀ᶠ w' in 𝓝 a', ∀ s ∈ sphere t0 r, g (Fin.snoc w' s) ≠ 0 := by
    refine (isCompact_sphere t0 r).eventually_forall_of_forall_eventually fun s hs => ?_
    have hgc : ContinuousAt (fun p : (Fin m → ℂ) × ℂ => g (Fin.snoc p.1 p.2)) (a', s) := by
      refine ContinuousAt.comp (g := g) ?_ continuous_snoc_pair.continuousAt
      refine (hg _ (hsn a' s (by simp [hε.le]) ?_)).continuousAt
      rw [mem_sphere.1 hs]; linarith
    exact hgc.eventually_ne (hsph s hs)
  obtain ⟨δ₁, hδ₁, hδ₁'⟩ := Metric.eventually_nhds_iff.1 htube
  set δ := min (δ₁ / 2) (ε / 2)
  have hδ : 0 < δ := lt_min (half_pos hδ₁) (half_pos hε)
  have hδε : δ ≤ ε / 2 := min_le_right _ _
  have hδδ : δ < δ₁ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ₁)
  have hcp : ∀ w' ∈ cpoly a' (fun _ => δ), dist w' a' ≤ δ := fun w' hw =>
    (mem_cpoly_iff_dist hδ.le).1 hw
  have hgood : ∀ w' ∈ cpoly a' (fun _ => δ), ∀ s ∈ sphere t0 r,
      (Fin.snoc w' s : Fin (m + 1) → ℂ) ∈ closedBall a ε ∧ g (Fin.snoc w' s) ≠ 0 :=
    fun w' hw s hs => ⟨hsn w' s (by linarith [hcp w' hw]) (by rw [mem_sphere.1 hs]; linarith),
      hδ₁' (lt_of_le_of_lt (hcp w' hw) hδδ) s hs⟩
  -- S4: the parametric integral
  let F₀ : (Fin m → ℂ) → ℂ → ℂ := fun w' s => F (Fin.snoc w' s)
  have hF₀ : ContinuousOn (fun p : (Fin m → ℂ) × ℂ => F₀ p.1 p.2)
      (cpoly a' (fun _ => δ) ×ˢ sphere t0 r) := by
    intro p hp
    obtain ⟨h1, h2⟩ := hgood p.1 hp.1 p.2 hp.2
    exact (ContinuousAt.comp (g := F)
      (f := fun p : (Fin m → ℂ) × ℂ => (Fin.snoc p.1 p.2 : Fin (m + 1) → ℂ))
      (hF _ h1 h2).continuousAt continuous_snoc_pair.continuousAt).continuousWithinAt
  have hhol : ∀ s ∈ sphere t0 r, ∀ w ∈ cpoly a' (fun _ => δ), ∀ j,
      DifferentiableOn ℂ (fun z => F₀ (Function.update w j z) s) (ball (a' j) δ) := by
    intro s hs w hw j z hz
    have hw' : Function.update w j z ∈ cpoly a' (fun _ => δ) :=
      update_mem_cpoly hw (ball_subset_closedBall hz)
    obtain ⟨h1, h2⟩ := hgood _ hw' s hs
    exact (AnalyticAt.comp (g := F)
      (f := fun z => (Fin.snoc (Function.update w j z) s : Fin (m + 1) → ℂ)) (hF _ h1 h2)
      (analyticAt_snoc_update w j s z)).differentiableAt.differentiableWithinAt
  have hr2 : r / 2 < r := half_lt_self hr
  refine ⟨fun v => (2 * π * I : ℂ)⁻¹ * pcG F₀ hF₀ hr.le v, ?_, ?_⟩
  · refine analyticAt_const.mul (pcauchy_analytic hF₀ hhol (fun _ => hδ) (half_pos hr) hr2
      (fun j => ?_) ?_)
    · simp [a', hδ]
    · simp [t0, half_pos hr]
  · set ρ := min δ (r / 2)
    have hρ : 0 < ρ := lt_min hδ (half_pos hr)
    filter_upwards [Metric.ball_mem_nhds a hρ] with v hv hgv
    set w' := Fin.init v
    set t := v (Fin.last m)
    have hvv : (Fin.snoc w' t : Fin (m + 1) → ℂ) = v := Fin.snoc_init_self v
    have hdv : dist v a < ρ := hv
    have hw'd : dist w' a' < δ := by
      refine lt_of_le_of_lt ?_ (lt_of_lt_of_le hdv (min_le_left _ _))
      rw [dist_pi_le_iff dist_nonneg]
      intro j; exact dist_le_pi_dist v a j.castSucc
    have htd : dist t t0 < r / 2 :=
      lt_of_le_of_lt (dist_le_pi_dist v a (Fin.last m)) (lt_of_lt_of_le hdv (min_le_right _ _))
    have hw'c : w' ∈ cpoly a' (fun _ => δ) := (mem_cpoly_iff_dist hδ.le).2 hw'd.le
    have hw'ε : dist w' a' ≤ ε := by linarith
    -- finitely many zeros on the line
    set r₂ := ε / 2 with hr₂d
    have hrr₂ : r < r₂ := by rw [hr₂d]; linarith
    have hr₂ε : r₂ ≤ ε := by rw [hr₂d]; linarith
    have hψ : AnalyticOnNhd ℂ (fun s => g (Fin.snoc w' s)) (ball t0 ε) := fun s hs =>
      AnalyticAt.comp (g := g) (f := fun s => (Fin.snoc w' s : Fin (m + 1) → ℂ))
        (hg _ (hsn w' s hw'ε (mem_ball.1 hs).le)) (analyticAt_snoc_last w' s)
    have hψne : ∃ s ∈ ball t0 ε, g (Fin.snoc w' s) ≠ 0 := by
      refine ⟨t0 + r, ?_, (hgood w' hw'c (t0 + r) ?_).2⟩
      · rw [mem_ball, dist_eq_norm]; simp [abs_of_pos hr]; linarith
      · rw [mem_sphere, dist_eq_norm]; simp [abs_of_pos hr]
    have hZ := zeros_finite (r := r₂) (by rw [hr₂d]; linarith) hψ hψne
    set Z := hZ.toFinset
    have hφd : DifferentiableOn ℂ (fun s => F (Fin.snoc w' s)) (ball t0 r₂ \ (Z : Set ℂ)) := by
      intro s hs
      have hsZ : g (Fin.snoc w' s) ≠ 0 := fun h0 =>
        hs.2 (hZ.mem_toFinset.2 ⟨ball_subset_closedBall hs.1, h0⟩)
      have h1 := hsn w' s hw'ε ((mem_ball.1 hs.1).le.trans hr₂ε)
      exact (AnalyticAt.comp (g := F) (f := fun s => (Fin.snoc w' s : Fin (m + 1) → ℂ))
        (hF _ h1 hsZ) (analyticAt_snoc_last w' s)).differentiableAt.differentiableWithinAt
    have hφb : ∀ s ∈ ball t0 r₂ \ (Z : Set ℂ), ‖F (Fin.snoc w' s)‖ ≤ M := by
      intro s hs
      have hsZ : g (Fin.snoc w' s) ≠ 0 := fun h0 =>
        hs.2 (hZ.mem_toFinset.2 ⟨ball_subset_closedBall hs.1, h0⟩)
      exact hb _ (hsn w' s hw'ε ((mem_ball.1 hs.1).le.trans hr₂ε)) hsZ
    obtain ⟨φ', hφ'd, -, hφ'e⟩ := removable_finite Z isOpen_ball hφd hφb
    have hDC : DiffContOnCl ℂ φ' (ball t0 r) := by
      refine DifferentiableOn.diffContOnCl (hφ'd.mono ?_)
      rw [closure_ball t0 hr.ne']
      exact closedBall_subset_ball hrr₂
    have hcf := hDC.two_pi_i_inv_smul_circleIntegral_sub_inv_smul
      (show t ∈ ball t0 r from mem_ball.2 (by linarith))
    have htZ : t ∉ (Z : Set ℂ) := by
      intro h
      have := (hZ.mem_toFinset.1 h).2
      rw [hvv] at this; exact hgv this
    have hφt : φ' t = F v := by
      rw [hφ'e t ⟨mem_ball.2 (by linarith), htZ⟩, hvv]
    have hint : (∮ s in C(t0, r), (s - t)⁻¹ * F₀ w' s) = ∮ s in C(t0, r), (s - t)⁻¹ • φ' s := by
      refine circleIntegral.integral_congr hr.le fun s hs => ?_
      have hsZ : s ∉ (Z : Set ℂ) := fun h => (hgood w' hw'c s hs).2 (hZ.mem_toFinset.1 h).2
      have hsb : s ∈ ball t0 r₂ := mem_ball.2 (by rw [mem_sphere.1 hs]; exact hrr₂)
      simp only [smul_eq_mul, F₀]
      rw [hφ'e s ⟨hsb, hsZ⟩]
    show (2 * π * I : ℂ)⁻¹ * pcG F₀ hF₀ hr.le v = F v
    rw [pcG_eq hr hw'c (mem_ball.2 (by linarith)), hint, ← smul_eq_mul, hcf, hφt]

section Shear

variable {m : ℕ}

/-- `A u = u + u_last • (v - e_last)`, so that `A e_last = v`. -/
def shear (v : Fin (m + 1) → ℂ) : (Fin (m + 1) → ℂ) →L[ℂ] (Fin (m + 1) → ℂ) :=
  ContinuousLinearMap.id ℂ _ +
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (m + 1) => ℂ) (Fin.last m)).smulRight
      (v - Pi.single (Fin.last m) 1)

/-- The inverse shear. -/
def shearInv (v : Fin (m + 1) → ℂ) : (Fin (m + 1) → ℂ) →L[ℂ] (Fin (m + 1) → ℂ) :=
  ContinuousLinearMap.id ℂ _ -
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (m + 1) => ℂ) (Fin.last m)).smulRight
      ((v (Fin.last m))⁻¹ • (v - Pi.single (Fin.last m) 1))

theorem shear_apply (v u : Fin (m + 1) → ℂ) :
    shear v u = u + u (Fin.last m) • (v - Pi.single (Fin.last m) 1) := rfl

theorem shearInv_apply (v u : Fin (m + 1) → ℂ) :
    shearInv v u = u - u (Fin.last m) • ((v (Fin.last m))⁻¹ • (v - Pi.single (Fin.last m) 1)) :=
  rfl

theorem shear_shearInv {v : Fin (m + 1) → ℂ} (hv : v (Fin.last m) ≠ 0) (u : Fin (m + 1) → ℂ) :
    shear v (shearInv v u) = u := by
  rw [shear_apply, shearInv_apply]
  funext i
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hi : i = Fin.last m
  · subst hi; simp; field_simp; ring
  · simp [Pi.single_apply, hi]; field_simp; ring

theorem shearInv_shear {v : Fin (m + 1) → ℂ} (hv : v (Fin.last m) ≠ 0) (u : Fin (m + 1) → ℂ) :
    shearInv v (shear v u) = u := by
  rw [shear_apply, shearInv_apply]
  funext i
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hi : i = Fin.last m
  · subst hi; simp; field_simp; ring
  · simp [Pi.single_apply, hi]; field_simp; ring

theorem shear_snoc_zero (v : Fin (m + 1) → ℂ) (t : ℂ) :
    shear v (Fin.snoc 0 t) = t • v := by
  rw [shear_apply]
  funext i
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Fin.snoc_last]
  induction i using Fin.lastCases with
  | last => simp; ring
  | cast j => simp [(Fin.castSucc_lt_last j).ne]

end Shear

theorem analyticAt_affine {n : ℕ} {g : (Fin n → ℂ) → ℂ} (a : Fin n → ℂ)
    (A : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ)) {u : Fin n → ℂ} (hg : AnalyticAt ℂ g (a + A u)) :
    AnalyticAt ℂ (fun u => g (a + A u)) u :=
  AnalyticAt.comp (g := g) (f := fun u => a + A u) hg (analyticAt_const.add (A.analyticAt u))

/-- **Riemann extension theorem** in several complex variables: a function analytic and bounded
off the zero set of an analytic `g ≢ 0` agrees there, near `a`, with a function analytic at `a`. -/
theorem riemann_ext {n : ℕ} {g F : (Fin n → ℂ) → ℂ} {a : Fin n → ℂ} {ε : ℝ} (hε : 0 < ε)
    (hg : ∀ z ∈ ball a ε, AnalyticAt ℂ g z) (hg0 : ¬ ∀ᶠ z in 𝓝 a, g z = 0)
    (hF : ∀ z ∈ ball a ε, g z ≠ 0 → AnalyticAt ℂ F z) {M : ℝ}
    (hb : ∀ z ∈ ball a ε, g z ≠ 0 → ‖F z‖ ≤ M) :
    ∃ G : (Fin n → ℂ) → ℂ, AnalyticAt ℂ G a ∧ ∀ᶠ z in 𝓝 a, g z ≠ 0 → G z = F z := by
  by_cases hga : g a ≠ 0
  · exact ⟨F, hF a (mem_ball_self hε) hga, Filter.Eventually.of_forall fun _ _ => rfl⟩
  push Not at hga
  cases n with
  | zero =>
    exact absurd (Filter.Eventually.of_forall fun z => by rw [Subsingleton.elim z a]; exact hga)
      hg0
  | succ m =>
    -- a point `b` with `g b ≠ 0` and `b_last ≠ a_last`
    obtain ⟨b, hbb, hgb, hbl⟩ : ∃ b ∈ ball a ε, g b ≠ 0 ∧ b (Fin.last m) ≠ a (Fin.last m) := by
      have hfr : ∃ᶠ z in 𝓝 a, g z ≠ 0 := Filter.not_eventually.1 hg0
      obtain ⟨b, hgb, hbb⟩ := (hfr.and_eventually (ball_mem_nhds a hε)).exists
      by_cases hbl : b (Fin.last m) ≠ a (Fin.last m)
      · exact ⟨b, hbb, hgb, hbl⟩
      push Not at hbl
      have hopen : ∀ᶠ z in 𝓝 b, g z ≠ 0 ∧ z ∈ ball a ε :=
        ((hg b hbb).continuousAt.eventually_ne hgb).and (isOpen_ball.mem_nhds hbb)
      obtain ⟨η, hη, hη'⟩ := Metric.eventually_nhds_iff.1 hopen
      set b' := b + ((η / 2 : ℝ) : ℂ) • (Pi.single (Fin.last m) 1 : Fin (m + 1) → ℂ)
      have hd : dist b' b < η := by
        rw [dist_eq_norm]
        simp only [b', add_sub_cancel_left, norm_smul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (half_pos hη)]
        rw [show ‖(Pi.single (Fin.last m) 1 : Fin (m + 1) → ℂ)‖ = 1 by
          rw [Pi.norm_single]; simp]
        linarith
      refine ⟨b', (hη' hd).2, (hη' hd).1, ?_⟩
      simp only [b', Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one, hbl]
      intro h
      have : ((η / 2 : ℝ) : ℂ) = 0 := by linear_combination h
      exact (half_pos hη).ne' (by exact_mod_cast this)
    set v := b - a
    have hvl : v (Fin.last m) ≠ 0 := by simp only [v, Pi.sub_apply]; exact sub_ne_zero.2 hbl
    have hv0 : 0 < ‖v‖ := norm_pos_iff.2 fun h => hvl (by rw [h]; rfl)
    have hvε : ‖v‖ < ε := by simpa [v, dist_eq_norm] using hbb
    set A := shear v
    -- the line is non-degenerate
    have hline' : ¬ ∀ᶠ t in 𝓝 (0 : ℂ), g (a + t • v) = 0 := by
      intro hev
      set R' := ε / ‖v‖
      have hℓ : AnalyticOnNhd ℂ (fun t : ℂ => g (a + t • v)) (ball 0 R') := by
        intro t ht
        have hmem : a + t • v ∈ ball a ε := by
          rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul]
          have := mem_ball_zero_iff.1 ht
          calc ‖t‖ * ‖v‖ < R' * ‖v‖ := mul_lt_mul_of_pos_right this hv0
            _ = ε := div_mul_cancel₀ ε hv0.ne'
        exact AnalyticAt.comp (g := g) (f := fun t : ℂ => a + t • v) (hg _ hmem)
          (analyticAt_const.add (analyticAt_id.smul analyticAt_const))
      have h1 : (1 : ℂ) ∈ ball (0 : ℂ) R' := by
        rw [mem_ball_zero_iff, norm_one]; exact (one_lt_div hv0).2 hvε
      have := hℓ.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_ball 0 R').isPreconnected
        (mem_ball_self (div_pos hε hv0)) hev h1
      apply hgb
      simpa [v] using this
    -- transport
    set ε' := ε / (2 * (‖A‖ + 1))
    have hε' : 0 < ε' := div_pos hε (by positivity)
    have hAu : ∀ u ∈ closedBall (0 : Fin (m + 1) → ℂ) ε', a + A u ∈ ball a ε := by
      intro u hu
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
      have hu' : ‖u‖ ≤ ε' := by simpa using hu
      calc ‖A u‖ ≤ ‖A‖ * ‖u‖ := A.le_opNorm u
        _ ≤ (‖A‖ + 1) * ε' := mul_le_mul (by linarith) hu' (norm_nonneg _) (by positivity)
        _ = ε / 2 := by simp only [ε']; field_simp
        _ < ε := half_lt_self hε
    obtain ⟨G', hG'a, hG'e⟩ := riemann_core (g := fun u => g (a + A u)) (F := fun u => F (a + A u))
      (a := 0) hε' (fun u hu => analyticAt_affine a A (hg _ (hAu u hu)))
      (by
        intro hev
        apply hline'
        have h0 : Fin.init (0 : Fin (m + 1) → ℂ) = 0 := rfl
        simp only [h0, Pi.zero_apply] at hev
        filter_upwards [hev] with t ht
        rwa [shear_snoc_zero] at ht)
      (fun u hu hgu => analyticAt_affine a A (hF _ (hAu u hu) hgu))
      (fun u hu hgu => hb _ (hAu u hu) hgu)
    set Ai := shearInv v
    refine ⟨fun y => G' (Ai (y - a)), ?_, ?_⟩
    · have h0 : Ai (a - a) = 0 := by simp
      refine AnalyticAt.comp (g := G') (f := fun y => Ai (y - a)) (by rw [h0]; exact hG'a) ?_
      exact (Ai.analyticAt _).comp (analyticAt_id.sub analyticAt_const)
    · have hc : Filter.Tendsto (fun y => Ai (y - a)) (𝓝 a) (𝓝 0) := by
        have hcont : Continuous fun y : Fin (m + 1) → ℂ => Ai (y - a) :=
          Ai.continuous.comp (continuous_id.sub continuous_const)
        have := hcont.tendsto a
        simpa using this
      filter_upwards [hc.eventually hG'e] with y hy hgy
      have hAA : a + A (Ai (y - a)) = y := by rw [shear_shearInv hvl]; abel
      simp only [hAA] at hy
      exact hy hgy

end SemialgMoments.Families.Osgood
