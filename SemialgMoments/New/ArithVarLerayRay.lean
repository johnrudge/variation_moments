module

public import SemialgMoments.New.ArithVarLerayPer
public import SemialgMoments.New.ArithVarLerayExt
public import SemialgMoments.New.ArithVarTwoFinal

/-!
# `Leray2Concl` from the local system of periods: transport to the ray

`leray2Concl_of_perSys_ray`: if the bad parameters of a period datum `𝒟` are finite, and `D` is
analytic at, and an element of the local system of periods `PerSys 𝒟` at, every point of a short
interval `(0, ε)` of the ray, then every germ `Δ` equal to `D` near `0+` satisfies the
conclusion `Leray2Concl` of the hypothesis `Leray2`.

Proof: at a base point `rs` the element is `2πi Σ_j n_j perC 𝒟 z (γ_j z)` for families `γ_j`
(`PerSys.exists_sum`).  The slices of these families are extended down the segment `(0, rs]`
by gluing finitely many local families (`exists_fam_ext`, on balls given by a Lebesgue number)
over each of the segments `[a₀/(k+2), a₀/(k+1)]`; at each gluing point the sum of periods of the
new families agrees with the old one on a one-sided neighbourhood (`perC_eventuallyEq_of_fam`),
and it is analytic (`analyticAt_perC`), so it equals `D / 2πi` on the new segment by the identity
theorem.  No semialgebraic trivialisation is needed.
-/

@[expose] public section
noncomputable section

open Filter Topology Set Polynomial unitInterval Problem26
open OAI.NumberTheory.Transcendence

namespace SemialgMoments.ArithVar.Leray

open SemialgMoments.OneVar SemialgMoments.Monodromy SemialgMoments.ArithVar.Two
open SemialgMoments.ArithVar.Incl

/-! ## The identity theorem along a real segment -/

theorem eq_zero_of_frequently_real {f : ℂ → ℂ} {lo hi : ℝ} (hle : lo ≤ hi)
    (hf : ∀ r ∈ Icc lo hi, AnalyticAt ℂ f r) (hacc : ∃ᶠ z in 𝓝[≠] (hi : ℂ), f z = 0) :
    ∀ r ∈ Icc lo hi, f r = 0 := by
  set V : Set ℂ := {z | AnalyticAt ℂ f z}
  have hV : IsOpen V := isOpen_analyticAt ℂ f
  have hhi : ((hi : ℝ) : ℂ) ∈ (fun r : ℝ => (r : ℂ)) '' Icc lo hi := ⟨hi, ⟨hle, le_rfl⟩, rfl⟩
  have hsub : (fun r : ℝ => (r : ℂ)) '' Icc lo hi ⊆ connectedComponentIn V (hi : ℂ) :=
    (isPreconnected_Icc.image _ Complex.continuous_ofReal.continuousOn).subset_connectedComponentIn
      hhi (by rintro _ ⟨r, hr, rfl⟩; exact hf r hr)
  have han : AnalyticOnNhd ℂ f (connectedComponentIn V (hi : ℂ)) := fun z hz =>
    (connectedComponentIn_subset V (hi : ℂ)) hz
  have := han.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_connectedComponentIn
    (mem_connectedComponentIn (hf hi ⟨hle, le_rfl⟩)) hacc
  intro r hr
  exact this (hsub ⟨r, hr, rfl⟩)

theorem frequently_of_nhdsGT {f : ℂ → ℂ} {x : ℝ} (h : ∀ᶠ r : ℝ in 𝓝[>] x, f (r : ℂ) = 0) :
    ∃ᶠ z in 𝓝[≠] (x : ℂ), f z = 0 := by
  have ht : Tendsto (fun r : ℝ => (r : ℂ)) (𝓝[>] x) (𝓝[≠] (x : ℂ)) := by
    refine tendsto_nhdsWithin_iff.2
      ⟨(Complex.continuous_ofReal.tendsto x).mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact fun e => (ne_of_gt hr) (Complex.ofReal_injective e)
  exact ht.frequently h.frequently

/-! ## Admissible families on a segment `[a, rs]` -/

/-- Extension of paths to families over `V`. -/
def ExtOn (𝒟 : PerDatum) (V : Set ℂ) : Prop :=
  ∀ s ∈ V, ∀ c : I → ℂ × ℂ, Continuous c →
    (∀ τ, Two.evC 𝒟.P ((s, (c τ).1), (c τ).2) = 0) → (∀ τ, bev 𝒟.B s (c τ).1 ≠ 0) →
    bev 𝒟.E s (c 0).1 = 0 → bev 𝒟.E s (c 1).1 = 0 →
    ∃ γ : ℂ → I → ℂ × ℂ, IsFam 𝒟 V γ ∧ γ s = c

/-- Families of paths over the real segment `[a, rs]` whose combination of periods is `D/2πi`. -/
def Adm (𝒟 : PerDatum) {m : ℕ} (n : Fin m → ℤ) (D : ℂ → ℂ) (rs a : ℝ)
    (c : Fin m → ℝ → I → ℂ × ℂ) : Prop :=
  (∀ j, ContinuousOn (fun q : ℝ × I => c j q.1 q.2) (Icc a rs ×ˢ univ)) ∧
  (∀ j, ∀ r ∈ Icc a rs, ∀ τ, Two.evC 𝒟.P (((r : ℂ), (c j r τ).1), (c j r τ).2) = 0) ∧
  (∀ j, ∀ r ∈ Icc a rs, ∀ τ, bev 𝒟.B (r : ℂ) (c j r τ).1 ≠ 0) ∧
  (∀ j, ∀ r ∈ Icc a rs, bev 𝒟.E (r : ℂ) (c j r 0).1 = 0) ∧
  (∀ j, ∀ r ∈ Icc a rs, bev 𝒟.E (r : ℂ) (c j r 1).1 = 0) ∧
  (∀ r ∈ Icc a rs, D r = twoPiI * ∑ j, (n j : ℂ) * perC 𝒟 r (c j r))

/-- One gluing step. -/
theorem adm_step {𝒟 : PerDatum} {m : ℕ} {n : Fin m → ℤ} {D : ℂ → ℂ} {rs x x' : ℝ}
    {c : Fin m → ℝ → I → ℂ × ℂ} {V : Set ℂ} (hV : IsOpen V) (hVg : ∀ z ∈ V, 𝒟.Good z)
    (hext : ExtOn 𝒟 V) (hx'x : x' ≤ x) (hxrs : x < rs) (hJ : ∀ r ∈ Icc x' x, (r : ℂ) ∈ V)
    (hDa : ∀ r ∈ Icc x' x, AnalyticAt ℂ D r) (hc : Adm 𝒟 n D rs x c) :
    ∃ c', Adm 𝒟 n D rs x' c' ∧ ∀ j, ∀ r ∈ Icc x rs, c' j r = c j r := by
  classical
  obtain ⟨hcont, hcur, hav, he0, he1, hsum⟩ := hc
  have hxI : x ∈ Icc x rs := ⟨le_rfl, hxrs.le⟩
  have hxV : (x : ℂ) ∈ V := hJ x ⟨hx'x, le_rfl⟩
  have hcx : ∀ j, Continuous (c j x) := fun j =>
    (hcont j).comp_continuous (f := fun τ : I => (x, τ)) (by fun_prop)
      (fun τ => ⟨hxI, mem_univ _⟩)
  have hγ : ∀ j, ∃ γ : ℂ → I → ℂ × ℂ, IsFam 𝒟 V γ ∧ γ x = c j x := fun j =>
    hext x hxV (c j x) (hcx j) (hcur j x hxI) (hav j x hxI) (he0 j x hxI) (he1 j x hxI)
  choose γ hγV hγx using hγ
  -- the sum of periods of the new families agrees with `D / 2πi` on `[x', x]`
  set F : ℂ → ℂ := fun z => D z - twoPiI * ∑ j, (n j : ℂ) * perC 𝒟 z (γ j z) with hFdef
  have hFa : ∀ r ∈ Icc x' x, AnalyticAt ℂ F r := by
    intro r hr
    have hVn : V ∈ 𝓝 (r : ℂ) := hV.mem_nhds (hJ r hr)
    refine (hDa r hr).sub (analyticAt_const.mul ?_)
    have := Finset.analyticAt_sum (𝕜 := ℂ) Finset.univ
      (f := fun j z => (n j : ℂ) * perC 𝒟 z (γ j z)) (c := (r : ℂ))
      (fun j _ => analyticAt_const.mul (analyticAt_perC hVn hVg (hγV j)))
    convert this using 1
    funext z
    simp
  have hright : ∀ᶠ r : ℝ in 𝓝[>] x, F (r : ℂ) = 0 := by
    set U : Set ℂ := V ∩ ((fun r : ℝ => (r : ℂ)) '' Icc x rs) with hUdef
    have hxU : (x : ℂ) ∈ U := ⟨hxV, x, hxI, rfl⟩
    have hUg : ∀ z ∈ U, 𝒟.Good z := fun z hz => hVg z hz.1
    have hcU : ∀ j, IsFam 𝒟 U (fun z => c j z.re) := by
      intro j
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · refine (hcont j).comp (f := fun q : ℂ × I => (q.1.re, q.2)) (by fun_prop) ?_
        rintro ⟨z, τ⟩ ⟨⟨-, r, hr, rfl⟩, -⟩
        exact ⟨by simpa using hr, mem_univ _⟩
      · rintro z ⟨-, r, hr, rfl⟩ τ
        simpa using hcur j r hr τ
      · rintro z ⟨-, r, hr, rfl⟩ τ
        simpa using hav j r hr τ
      · rintro z ⟨-, r, hr, rfl⟩
        simpa using he0 j r hr
      · rintro z ⟨-, r, hr, rfl⟩
        simpa using he1 j r hr
    have hev : ∀ j, ∀ᶠ z in 𝓝[U] (x : ℂ), perC 𝒟 z (γ j z) = perC 𝒟 z (c j z.re) := fun j =>
      perC_eventuallyEq_of_fam hxU hUg ((hγV j).mono inter_subset_left) (hcU j)
        (by simp only [Complex.ofReal_re]; exact hγx j)
    have htend : Tendsto (fun r : ℝ => (r : ℂ)) (𝓝[>] x) (𝓝[U] (x : ℂ)) := by
      refine tendsto_nhdsWithin_iff.2
        ⟨(Complex.continuous_ofReal.tendsto x).mono_left nhdsWithin_le_nhds, ?_⟩
      have h1 : ∀ᶠ r in 𝓝[>] x, ((r : ℝ) : ℂ) ∈ V :=
        ((Complex.continuous_ofReal.tendsto x).eventually (hV.mem_nhds hxV)).filter_mono
          nhdsWithin_le_nhds
      filter_upwards [h1, Icc_mem_nhdsGT hxrs] with r h1 h2 using ⟨h1, r, h2, rfl⟩
    filter_upwards [htend.eventually (eventually_all.2 hev), Icc_mem_nhdsGT hxrs] with r hr hrI
    simp only [hFdef, sub_eq_zero]
    rw [hsum r hrI]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hr j, Complex.ofReal_re]
  have hFz := eq_zero_of_frequently_real hx'x hFa (frequently_of_nhdsGT hright)
  refine ⟨fun j r => if r < x then γ j r else c j r, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩,
    fun j r hr => by simp [not_lt.2 hr.1]⟩
  · intro j
    have hsplit : Icc x' rs ×ˢ (univ : Set I) = (Icc x' x ×ˢ univ) ∪ (Icc x rs ×ˢ univ) := by
      rw [← union_prod, Icc_union_Icc_eq_Icc hx'x hxrs.le]
    rw [hsplit]
    refine ContinuousOn.union_of_isClosed ?_ ?_ (isClosed_Icc.prod isClosed_univ)
      (isClosed_Icc.prod isClosed_univ)
    · have h1 : ContinuousOn (fun q : ℝ × I => γ j (q.1 : ℂ) q.2) (Icc x' x ×ˢ univ) :=
        (hγV j).cont.comp (f := fun q : ℝ × I => ((q.1 : ℂ), q.2)) (by fun_prop)
          (fun q hq => ⟨hJ _ hq.1, mem_univ _⟩)
      refine h1.congr fun q hq => ?_
      simp only
      split_ifs with h
      · rfl
      · have : q.1 = x := le_antisymm hq.1.2 (not_lt.1 h)
        rw [this, hγx]
    · refine (hcont j).congr fun q hq => ?_
      simp [not_lt.2 hq.1.1]
  · intro j r hr τ
    dsimp only
    split_ifs with h
    · exact (hγV j).curve _ (hJ r ⟨hr.1, h.le⟩) τ
    · exact hcur j r ⟨not_lt.1 h, hr.2⟩ τ
  · intro j r hr τ
    dsimp only
    split_ifs with h
    · exact (hγV j).avoid _ (hJ r ⟨hr.1, h.le⟩) τ
    · exact hav j r ⟨not_lt.1 h, hr.2⟩ τ
  · intro j r hr
    dsimp only
    split_ifs with h
    · exact (hγV j).end0 _ (hJ r ⟨hr.1, h.le⟩)
    · exact he0 j r ⟨not_lt.1 h, hr.2⟩
  · intro j r hr
    dsimp only
    split_ifs with h
    · exact (hγV j).end1 _ (hJ r ⟨hr.1, h.le⟩)
    · exact he1 j r ⟨not_lt.1 h, hr.2⟩
  · intro r hr
    by_cases h : r < x
    · simp only [h, ↓reduceIte]
      exact sub_eq_zero.1 (hFz r ⟨hr.1, h.le⟩)
    · simp only [h, ↓reduceIte]
      exact hsum r ⟨not_lt.1 h, hr.2⟩


/-- Finitely many gluing steps: extension from `[a, rs]` to `[b, rs]`. -/
theorem adm_ext {𝒟 : PerDatum} {m : ℕ} {n : Fin m → ℤ} {D : ℂ → ℂ} {rs ε₀ : ℝ}
    (hG : IsOpen {z | 𝒟.Good z}) (hgood : ∀ r ∈ Ioo 0 ε₀, 𝒟.Good (r : ℂ))
    (hDa : ∀ r ∈ Ioo 0 ε₀, AnalyticAt ℂ D (r : ℂ)) {a b : ℝ} (hb : 0 < b) (hba : b ≤ a)
    (har : a < rs) (hrs : rs < ε₀) {c : Fin m → ℝ → I → ℂ × ℂ} (hc : Adm 𝒟 n D rs a c) :
    ∃ c', Adm 𝒟 n D rs b c' ∧ ∀ j, ∀ r ∈ Icc a rs, c' j r = c j r := by
  have hloc : ∀ t : ℝ, ∃ ρ > 0, t ∈ Ioo 0 ε₀ →
      ((∀ z ∈ Metric.ball (t : ℂ) ρ, 𝒟.Good z) ∧ ExtOn 𝒟 (Metric.ball (t : ℂ) ρ)) := by
    intro t
    by_cases ht : t ∈ Ioo 0 ε₀
    · have hΩ : ∀ᶠ z in 𝓝 (t : ℂ), 𝒟.Good z := hG.mem_nhds (hgood t ht)
      obtain ⟨ρ₀, hρ₀, hE⟩ := exists_fam_ext hΩ
      obtain ⟨ρ₁, hρ₁, hsub⟩ := Metric.mem_nhds_iff.1 hΩ
      refine ⟨min ρ₀ ρ₁, lt_min hρ₀ hρ₁, fun _ => ⟨fun z hz =>
        hsub (Metric.ball_subset_ball (min_le_right _ _) hz), ?_⟩⟩
      intro s hs c hc h1 h2 h3 h4
      obtain ⟨γ, hγ, hγs⟩ :=
        hE s (Metric.ball_subset_ball (min_le_left _ _) hs) c hc h1 h2 h3 h4
      exact ⟨γ, hγ.mono (Metric.ball_subset_ball (min_le_left _ _)), hγs⟩
    · exact ⟨1, one_pos, fun h => absurd h ht⟩
  choose ρ hρ hρP using hloc
  obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric (s := Icc b a)
    (c := fun t : Icc b a => {r : ℝ | (r : ℂ) ∈ Metric.ball ((t : ℝ) : ℂ) (ρ t)}) isCompact_Icc
    (fun t => Metric.isOpen_ball.preimage Complex.continuous_ofReal)
    (fun r hr => mem_iUnion.2 ⟨⟨r, hr⟩, Metric.mem_ball_self (hρ r)⟩)
  obtain ⟨N, hN⟩ := exists_nat_gt ((a - b) / δ)
  have hN0 : (0 : ℝ) < N := lt_of_le_of_lt (div_nonneg (by linarith) hδ.le) hN
  set h := (a - b) / N with hhdef
  have hh : 0 ≤ h := div_nonneg (by linarith) hN0.le
  have hNh : (N : ℝ) * h = a - b := by rw [hhdef]; field_simp
  have hhδ : h < δ := by
    rw [hhdef, div_lt_iff₀ hN0]
    rw [div_lt_iff₀ hδ] at hN
    linarith
  set xk : ℕ → ℝ := fun k => a - k * h with hxk
  have key : ∀ k : ℕ, k ≤ N → ∃ c', Adm 𝒟 n D rs (xk k) c' ∧ ∀ j, ∀ r ∈ Icc a rs, c' j r = c j r := by
    intro k
    induction k with
    | zero => intro _; exact ⟨c, by simpa [xk] using hc, fun _ _ _ => rfl⟩
    | succ k ih =>
      intro hk
      obtain ⟨c', hc', hag⟩ := ih (by omega)
      have hkN : (k : ℝ) + 1 ≤ N := by exact_mod_cast hk
      have hxk_b : b ≤ xk (k + 1) := by
        simp only [hxk]; push_cast; nlinarith
      have hxk_a : xk k ≤ a := by simp only [hxk]; nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
      have hxk1 : xk (k + 1) = xk k - h := by simp only [hxk]; push_cast; ring
      have hxk_b' : b ≤ xk k := by rw [hxk1] at hxk_b; linarith
      obtain ⟨i, hi⟩ := hleb (xk k) ⟨hxk_b', hxk_a⟩
      have hiI : ((i : Icc b a) : ℝ) ∈ Ioo 0 ε₀ :=
        ⟨hb.trans_le i.2.1, i.2.2.trans_lt (har.trans hrs)⟩
      obtain ⟨hVg, hVext⟩ := hρP i hiI
      have hJ : ∀ r ∈ Icc (xk (k + 1)) (xk k), (r : ℂ) ∈ Metric.ball ((i : ℝ) : ℂ) (ρ i) := by
        intro r hr
        refine hi ?_
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        rw [hxk1] at hr
        constructor <;> linarith [hr.1, hr.2]
      obtain ⟨c'', hc'', hag''⟩ := adm_step Metric.isOpen_ball hVg hVext (by linarith)
        (hxk_a.trans_lt har) hJ
        (fun r hr => hDa r ⟨hb.trans_le (hxk_b.trans hr.1),
          hr.2.trans_lt (hxk_a.trans_lt (har.trans hrs))⟩) hc'
      exact ⟨c'', hc'', fun j r hr => (hag'' j r ⟨hxk_a.trans hr.1, hr.2⟩).trans (hag j r hr)⟩
  obtain ⟨c', hc', hag⟩ := key N le_rfl
  have hxN : xk N = b := by simp only [hxk]; rw [hNh]; ring
  rw [hxN] at hc'
  exact ⟨c', hc', hag⟩


/-- **Transport to the ray.** -/
theorem leray2Concl_of_perSys_ray {𝒟 : PerDatum} (hfin : {z | ¬ 𝒟.Good z}.Finite)
    {D : ℂ → ℂ} {ε : ℝ} (hε : 0 < ε)
    (hDa : ∀ r : ℝ, 0 < r → r < ε → AnalyticAt ℂ D (r : ℂ))
    (hsys : ∀ r : ℝ, 0 < r → r < ε → PerSys 𝒟 (r : ℂ) D) {Δ : ℝ → ℂ}
    (hΔ : ∀ᶠ r : ℝ in 𝓝[>] 0, Δ r = D r) : Two.Leray2Concl Δ := by
  classical
  have hG : IsOpen {z | 𝒟.Good z} := by
    have : {z | 𝒟.Good z} = {z | ¬ 𝒟.Good z}ᶜ := by ext; simp
    rw [this]; exact hfin.isClosed.isOpen_compl
  obtain ⟨ε₁, hε₁, hε₁ε, hε₁g⟩ := exists_Ioo_avoid (B := {r : ℝ | ¬ 𝒟.Good (r : ℂ)})
    (hfin.preimage Complex.ofReal_injective.injOn) hε
  obtain ⟨ε₂, hε₂, hε₂Δ⟩ := eventually_Ioo_of_nhdsGT hΔ
  set ε₀ := min ε₁ ε₂ with hε₀def
  have hε₀ : 0 < ε₀ := lt_min hε₁ hε₂
  have hε₀1 : ε₀ ≤ ε₁ := min_le_left _ _
  have hε₀2 : ε₀ ≤ ε₂ := min_le_right _ _
  have hgood : ∀ r ∈ Ioo 0 ε₀, 𝒟.Good (r : ℂ) := fun r hr =>
    not_not.1 (hε₁g r ⟨hr.1, hr.2.trans_le hε₀1⟩)
  have hΔD : ∀ r ∈ Ioo 0 ε₀, Δ r = D r := fun r hr => hε₂Δ r ⟨hr.1, hr.2.trans_le hε₀2⟩
  have hDa' : ∀ r ∈ Ioo 0 ε₀, AnalyticAt ℂ D (r : ℂ) := fun r hr =>
    hDa r hr.1 (hr.2.trans_le (hε₀1.trans hε₁ε))
  set rs := ε₀ / 2 with hrsdef
  have hrs : 0 < rs := by positivity
  have hrsε : rs < ε₀ := by linarith
  obtain ⟨m, n, γ, U, hU, hγ, hDγ⟩ :=
    (hsys rs hrs (hrsε.trans_le (hε₀1.trans hε₁ε))).exists_sum
  have hev : ∀ᶠ z in 𝓝 (rs : ℂ), z ∈ U ∧ 𝒟.Good z ∧ D z = perComb 𝒟 n γ z :=
    Filter.Eventually.and (p := fun z => z ∈ U) hU
      (Filter.Eventually.and (p := fun z => 𝒟.Good z) (hG.mem_nhds (hgood rs ⟨hrs, hrsε⟩)) hDγ)
  obtain ⟨η, hη, hηsub⟩ := Metric.mem_nhds_iff.1 hev
  set η' := min η rs with hη'def
  have hη' : 0 < η' := lt_min hη hrs
  have hη'1 : η' ≤ η := min_le_left _ _
  have hη'2 : η' ≤ rs := min_le_right _ _
  set a₀ := rs - η' / 2 with ha₀def
  have ha₀ : 0 < a₀ := by linarith
  have ha₀rs : a₀ < rs := by linarith
  have hball : ∀ r ∈ Icc a₀ rs, (r : ℂ) ∈ Metric.ball (rs : ℂ) η := by
    intro r hr
    rw [Metric.mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, abs_lt]
    constructor <;> linarith [hr.1, hr.2]
  have h0 : Adm 𝒟 n D rs a₀ (fun j r => γ j r) := by
    refine ⟨fun j => ?_, fun j r hr τ => (hγ j).curve _ (hηsub (hball r hr)).1 τ,
      fun j r hr τ => (hγ j).avoid _ (hηsub (hball r hr)).1 τ,
      fun j r hr => (hγ j).end0 _ (hηsub (hball r hr)).1,
      fun j r hr => (hγ j).end1 _ (hηsub (hball r hr)).1,
      fun r hr => (hηsub (hball r hr)).2.2⟩
    exact (hγ j).cont.comp (f := fun q : ℝ × I => ((q.1 : ℂ), q.2)) (by fun_prop)
      (fun q hq => ⟨(hηsub (hball _ hq.1)).1, mem_univ _⟩)
  -- the sequence of extensions
  set aseq : ℕ → ℝ := fun k => a₀ / ((k : ℝ) + 1) with haseq
  have haseq_pos : ∀ k, 0 < aseq k := fun k => by simp only [haseq]; positivity
  have haseq_anti : ∀ k k', k ≤ k' → aseq k' ≤ aseq k := by
    intro k k' hkk'
    simp only [haseq]
    refine div_le_div_of_nonneg_left ha₀.le (by positivity) ?_
    have : (k : ℝ) ≤ k' := by exact_mod_cast hkk'
    linarith
  have haseq_le₀ : ∀ k, aseq k ≤ a₀ := fun k => by
    have := haseq_anti 0 k (Nat.zero_le k)
    simpa [haseq] using this
  have hstep : ∀ k (c : {c // Adm 𝒟 n D rs (aseq k) c}),
      ∃ c' : {c // Adm 𝒟 n D rs (aseq (k + 1)) c},
        ∀ j, ∀ r ∈ Icc (aseq k) rs, c'.1 j r = c.1 j r := by
    intro k c
    obtain ⟨c', h1, h2⟩ := adm_ext hG hgood hDa' (haseq_pos (k + 1))
      (haseq_anti k (k + 1) (Nat.le_succ k)) ((haseq_le₀ k).trans_lt ha₀rs) hrsε c.2
    exact ⟨⟨c', h1⟩, h2⟩
  choose F hF using hstep
  have h0' : Adm 𝒟 n D rs (aseq 0) (fun j r => γ j r) := by
    have : aseq 0 = a₀ := by simp [haseq]
    rw [this]; exact h0
  let seq : (k : ℕ) → {c // Adm 𝒟 n D rs (aseq k) c} := fun k =>
    Nat.rec (motive := fun k => {c // Adm 𝒟 n D rs (aseq k) c}) ⟨_, h0'⟩ (fun k s => F k s) k
  have hseq_succ : ∀ k, seq (k + 1) = F k (seq k) := fun k => rfl
  have hagree : ∀ k k', k ≤ k' → ∀ j, ∀ r ∈ Icc (aseq k) rs, (seq k').1 j r = (seq k).1 j r := by
    intro k k' hkk'
    induction k', hkk' using Nat.le_induction with
    | base => intros; rfl
    | succ k' hk ih =>
      intro j r hr
      rw [hseq_succ, hF k' (seq k') j r ⟨(haseq_anti k k' hk).trans hr.1, hr.2⟩]
      exact ih j r hr
  set cfin : Fin m → ℝ → I → ℂ × ℂ := fun j r => (seq ⌈a₀ / r⌉₊).1 j r with hcfindef
  have hcfin : ∀ k j, ∀ r ∈ Icc (aseq k) rs, cfin j r = (seq k).1 j r := by
    intro k j r hr
    have hr0 : 0 < r := (haseq_pos k).trans_le hr.1
    have hN : aseq ⌈a₀ / r⌉₊ ≤ r := by
      simp only [haseq]
      rw [div_le_iff₀ (by positivity)]
      have := Nat.le_ceil (a₀ / r)
      rw [div_le_iff₀ hr0] at this
      nlinarith
    rcases le_total k ⌈a₀ / r⌉₊ with h | h
    · exact hagree k _ h j r hr
    · exact (hagree _ k h j r ⟨hN, hr.2⟩).symm
  have hexk : ∀ r : ℝ, 0 < r → ∃ k, aseq k < r := by
    intro r hr
    obtain ⟨k, hk⟩ := exists_nat_gt (a₀ / r)
    refine ⟨k, ?_⟩
    simp only [haseq]
    rw [div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ hr] at hk
    nlinarith
  have hgrs := hgood rs ⟨hrs, hrsε⟩
  have hE0 : 𝒟.E ≠ 0 := by
    intro h
    have := hgrs.regE.1
    simp [toC, h] at this
  refine ⟨𝒟.P, 𝒟.N, 𝒟.D, 𝒟.B, m, n, cfin, fun _ => 𝒟.E, fun _ => 𝒟.E, rs, hrs, ?_, ?_, ?_⟩
  · intro r hr
    have hg := hgood r ⟨hr.1, hr.2.trans_lt hrsε⟩
    refine ⟨specR_ne_zero ?_, fun x hx => ⟨hg.curve x hx, fun w hw => hg.pole x w hx hw⟩⟩
    have h1 := hg.regB.1
    rwa [toC, Polynomial.leadingCoeff_map_of_injective
      (Polynomial.map_injective _ (algebraMap KZ.Qbar ℂ).injective), Polynomial.coe_mapRingHom,
      Polynomial.eval_map] at h1
  · intro j
    refine ⟨?_, ?_, hE0, hE0, ?_⟩
    · intro q hq
      obtain ⟨k, hk⟩ := hexk q.1 hq.1.1
      have hc' : ContinuousOn (fun q : ℝ × I => cfin j q.1 q.2) (Icc (aseq k) rs ×ˢ univ) :=
        ((seq k).2.1 j).congr fun p hp => by rw [hcfin k j p.1 hp.1]
      refine (hc' q ⟨⟨hk.le, hq.1.2⟩, mem_univ _⟩).mono_of_mem_nhdsWithin ?_
      refine mem_nhdsWithin.2 ⟨Ioi (aseq k) ×ˢ univ, isOpen_Ioi.prod isOpen_univ,
        ⟨hk, mem_univ _⟩, ?_⟩
      rintro p ⟨⟨hp1, -⟩, ⟨hp2, -⟩⟩
      exact ⟨⟨le_of_lt hp1, hp2.2⟩, mem_univ _⟩
    · intro r hr τ
      obtain ⟨k, hk⟩ := hexk r hr.1
      have hrI : r ∈ Icc (aseq k) rs := ⟨hk.le, hr.2⟩
      rw [hcfin k j r hrI]
      exact ⟨(seq k).2.2.1 j r hrI τ, (seq k).2.2.2.1 j r hrI τ⟩
    · intro r hr
      obtain ⟨k, hk⟩ := hexk r hr.1
      have hrI : r ∈ Icc (aseq k) rs := ⟨hk.le, hr.2⟩
      rw [hcfin k j r hrI]
      exact ⟨(seq k).2.2.2.2.1 j r hrI, (seq k).2.2.2.2.2.1 j r hrI⟩
  · intro r hr
    obtain ⟨k, hk⟩ := hexk r hr.1
    have hrI : r ∈ Icc (aseq k) rs := ⟨hk.le, hr.2⟩
    rw [hΔD r ⟨hr.1, hr.2.trans_lt hrsε⟩, (seq k).2.2.2.2.2.2 r hrI, twoPiI]
    simp only [perSum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hcfin k j r hrI]
    rfl

end SemialgMoments.ArithVar.Leray
