module

public import SemialgMoments.Families.SingPerC

/-!
# Lemma `pairing` on singular homology

`Λ_s = H_{q+1}(Y ∖ F_s, D ∖ F_s; ℤ)` (`LamS`, normalised cubical singular homology).

A family `κ_τ ∈ Λ_{s_τ}` is a **transport** along `s_τ = γ τ` (`IsTransportS`) if near every
time `τ₀` it is obtained from one relative cycle `Z` of `(Y ∖ F_{s_{τ₀}}, D ∖ F_{s_{τ₀}})` by a
jointly continuous deformation `Ψ_τ`, `Ψ_{τ₀} = id`, through maps of pairs on the support of `Z`:
`κ_τ = [(Ψ_τ)_* Z]`. (The manuscript's transport is `(Ψ_τ)_*` for the trivialising isotopy of
§`trivial`; any deformation of pairs gives the same classes.)

**`pairing_sing`** (Lemma `pairing`): then `τ ↦ ⟨κ_τ⟩(s_τ)` is the analytic continuation of the germ
`⟨κ_0⟩` along the path.
-/

@[expose] public section
noncomputable section

open Set Filter Topology Metric unitInterval

namespace SemialgMoments.ArithVar.VarN.RayTop.Sing

open CubeDatum TrivChains CubHom Monodromy

variable (𝔇 : CubeDatum)

/-- `Y ∖ F_s`. -/
abbrev SC (s : ℂ) : Set (Fin 𝔇.N → ℂ) := 𝔇.Y \ 𝔇.F s

variable {𝔇}

/-! ## Stability of compact chains -/

theorem eventually_suppInC_SC {r : ℕ} {X : Chain r 𝔇.N} {s₀ : ℂ} (h : SuppInC X (SC 𝔇 s₀)) :
    ∀ᶠ s in 𝓝 s₀, SuppInC X (SC 𝔇 s) := by
  set Uf : (Fin 𝔇.N → ℂ) → ℂ := fun y => MvPolynomial.eval y 𝔇.U
  have hUc : Continuous Uf := MvPolynomial.continuous_eval _
  have hK := isCompact_chainImg h
  have hcl : IsClosed (Uf '' chainImg X) := (hK.image hUc).isClosed
  have hs₀ : s₀ ∉ Uf '' chainImg X := by
    rintro ⟨y, hy, hys⟩
    have := chainImg_sub h hy
    exact this.2 ⟨this.1, hys⟩
  filter_upwards [hcl.isOpen_compl.mem_nhds hs₀] with s hs c hc
  exact ⟨(h c hc).1, fun x hx => ⟨((h c hc).2 x hx).1, fun hF =>
    hs ⟨c x, mem_chainImg hc hx, hF.2⟩⟩⟩

theorem eventually_suppIn_SC {r : ℕ} {X : Chain r 𝔇.N} {s₀ : ℂ} (h : SuppIn X (SC 𝔇 s₀)) :
    ∀ᶠ s in 𝓝 s₀, SuppIn X (SC 𝔇 s) := by
  filter_upwards [eventually_suppInC_SC (suppInC_of_suppIn h)] with s hs c hc
  exact ⟨(h c hc).1, (hs c hc).2⟩

theorem eventually_smoothRelD {W : Chain (𝔇.q + 1) 𝔇.N} {s₀ : ℂ}
    (h : SmoothRelD 𝔇 (𝔇.q + 1) W (SC 𝔇 s₀)) :
    ∀ᶠ s in 𝓝 s₀, SmoothRelD 𝔇 (𝔇.q + 1) W (SC 𝔇 s) := by
  obtain ⟨hW, d, δ, hb, hd, hδ, hδd⟩ := h
  have hd' : SuppIn d (SC 𝔇 s₀) := fun c hc => ⟨(hd c hc).1, fun x hx => ((hd c hc).2 x hx).2⟩
  filter_upwards [eventually_suppIn_SC hW, eventually_suppIn_SC hd', eventually_suppIn_SC hδ]
    with s h1 h2 h3
  exact ⟨h1, d, δ, hb, fun c hc => ⟨(h2 c hc).1, fun x hx =>
    ⟨((hd c hc).2 x hx).1, (h2 c hc).2 x hx⟩⟩, h3, hδd⟩

/-! ## Restriction sees only the cube -/

theorem ΦS_clS {r : ℕ} {S : Set (Fin 𝔇.N → ℂ)} (Z : Chain r 𝔇.N) : ΦS S (clS Z) = ΦS S Z := by
  induction Z using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add]
  | single c n =>
    rw [clS_single, ΦS_single, ΦS_single, resQS_congr (c := c ∘ clampR) (c' := c) fun x hx => by
      simp only [Function.comp_apply, clampR_of_mem hx]]

/-! ## Homotopies through maps of pairs -/

theorem degen_prismCube {r : ℕ} (H : ℝ → (Fin 𝔇.N → ℂ) → (Fin 𝔇.N → ℂ)) {c : Cub r 𝔇.N}
    (h : Degen c) : Degen (prismCube H c) := by
  obtain ⟨j, hj⟩ := h
  refine ⟨j.succ, fun v t => ?_⟩
  have h0 : (Function.update v j.succ t) 0 = v 0 := by
    rw [Function.update_of_ne (Fin.succ_ne_zero j).symm]
  have ht : Fin.tail (Function.update v j.succ t) = Function.update (Fin.tail v) j t := by
    funext m
    simp only [Fin.tail]
    by_cases hm : m = j
    · subst hm; simp
    · rw [Function.update_of_ne (fun h => hm (Fin.succ_injective _ h)),
        Function.update_of_ne hm]
      rfl
  simp only [prismCube, h0, ht, hj]

theorem suppInC_self {r : ℕ} {Z : Chain r 𝔇.N} (h : ∀ c ∈ Z.support, ContinuousOn c (cube r)) :
    SuppInC Z (chainImg Z) := fun c hc => ⟨h c hc, fun x hx => mem_chainImg hc hx⟩

/-- **A homotopy through maps of pairs does not change the singular class.** -/
theorem prism_relBnd {r : ℕ} {S' : Set (Fin 𝔇.N → ℂ)} {Z : Chain (r + 1) 𝔇.N} {d δ : Chain r 𝔇.N}
    (hZc : ∀ c ∈ Z.support, ContinuousOn c (cube (r + 1)))
    (hdc : ∀ c ∈ d.support, ContinuousOn c (cube r))
    (hδc : ∀ c ∈ δ.support, ContinuousOn c (cube r))
    (hbd : bdry Z = d + δ) (hδd : ∀ c ∈ δ.support, Degen c)
    {H : ℝ → (Fin 𝔇.N → ℂ) → (Fin 𝔇.N → ℂ)} (hH : Continuous fun p : ℝ × (Fin 𝔇.N → ℂ) => H p.1 p.2)
    (hH0 : ∀ y, H 0 y = y)
    (hHZ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ chainImg Z, H t y ∈ S')
    (hHδ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ chainImg δ, H t y ∈ S')
    (hHd : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ chainImg d, H t y ∈ S' ∩ 𝔇.D) :
    ΦS S' (TrivChains.push (H 1) Z) - ΦS S' Z ∈ relBnd (Tsub S' 𝔇.D) (r + 1) := by
  have hb := bdry_prism H Z
  have h0 : TrivChains.push (H 0) Z = Z := by
    rw [show H 0 = id from funext hH0, push_id]
  have key : TrivChains.push (H 1) Z - Z =
      -(bdry (prism H Z) + prism H d + prism H δ) := by
    rw [hb, h0, hbd, map_add]; abel
  rw [← map_sub, key, map_neg]
  refine Submodule.neg_mem _ (ΦS_relBnd ?_ ?_ ?_)
  · exact suppInC_prism (suppInC_self hZc) hH.continuousOn hHZ
  · exact suppInC_prism (suppInC_self hdc) hH.continuousOn hHd
  · intro c' hc'
    refine ⟨suppInC_prism (suppInC_self hδc) hH.continuousOn hHδ c' hc', ?_⟩
    obtain ⟨c, hc, rfl⟩ := mem_support_prism hc'
    exact degen_prismCube H (hδd c hc)

/-! ## Segments in the unit interval -/

/-- The point `(1 - t) a + t b` of `I`. -/
def segI (a b : I) (t : ℝ) : I := Set.projIcc 0 1 zero_le_one ((1 - t) * (a : ℝ) + t * b)

theorem segI_zero (a b : I) : segI a b 0 = a := by
  simp only [segI, sub_zero, one_mul, zero_mul, add_zero]
  exact Set.projIcc_val zero_le_one a

theorem segI_one (a b : I) : segI a b 1 = b := by
  simp only [segI, sub_self, zero_mul, one_mul, zero_add]
  exact Set.projIcc_val zero_le_one b

theorem continuous_segI (a b : I) : Continuous (segI a b) :=
  continuous_projIcc.comp (by fun_prop)

theorem dist_segI_le (a b : I) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : dist (segI a b t) a ≤ dist b a := by
  have ha := a.2; have hb := b.2
  have hm : (1 - t) * (a : ℝ) + t * b ∈ Icc (0 : ℝ) 1 := by
    obtain ⟨ha0, ha1⟩ := ha; obtain ⟨hb0, hb1⟩ := hb; obtain ⟨ht0, ht1⟩ := ht
    constructor <;> nlinarith
  rw [segI, Set.projIcc_of_mem zero_le_one hm, Subtype.dist_eq, Subtype.dist_eq]
  simp only [Real.dist_eq]
  rw [show (1 - t) * (a : ℝ) + t * b - a = t * (b - a) by ring, abs_mul,
    abs_of_nonneg ht.1]
  exact mul_le_of_le_one_left (abs_nonneg _) ht.2

/-! ## Transport -/

variable (𝔇) in
/-- **Transport** in `Λ_s` along `s_τ = γ τ`: near each time, the classes are the images of one
relative cycle under a continuous deformation through maps of pairs starting at the identity. -/
def IsTransportS (γ : I → ℂ) (κ : ∀ τ, LamS 𝔇 (γ τ)) : Prop :=
  ∀ τ₀ : I, ∃ (Z : Chain (𝔇.q + 1) 𝔇.N) (d δ : Chain 𝔇.q 𝔇.N)
    (Ψ : I → (Fin 𝔇.N → ℂ) → (Fin 𝔇.N → ℂ)),
    (∀ c ∈ Z.support, ContinuousOn c (cube (𝔇.q + 1))) ∧
    (∀ c ∈ d.support, ContinuousOn c (cube 𝔇.q)) ∧ (∀ c ∈ δ.support, ContinuousOn c (cube 𝔇.q)) ∧
    bdry Z = d + δ ∧ (∀ c ∈ δ.support, Degen c) ∧
    Continuous (fun p : I × (Fin 𝔇.N → ℂ) => Ψ p.1 p.2) ∧ (∀ y, Ψ τ₀ y = y) ∧
    ∀ᶠ τ in 𝓝 τ₀, (∀ y ∈ chainImg Z ∪ chainImg δ, Ψ τ y ∈ SC 𝔇 (γ τ)) ∧
      (∀ y ∈ chainImg d, Ψ τ y ∈ SC 𝔇 (γ τ) ∩ 𝔇.D) ∧
      ∃ h, κ τ = clsS 𝔇.D (ΦS (SC 𝔇 (γ τ)) (TrivChains.push (Ψ τ) Z)) h

theorem mem_SC_of_eval_ne {s : ℂ} {y : Fin 𝔇.N → ℂ} (hY : y ∈ 𝔇.Y)
    (h : MvPolynomial.eval y 𝔇.U ≠ s) : y ∈ SC 𝔇 s := ⟨hY, fun hF => h hF.2⟩

theorem eval_ne_of_mem_SC {s : ℂ} {y : Fin 𝔇.N → ℂ} (h : y ∈ SC 𝔇 s) :
    MvPolynomial.eval y 𝔇.U ≠ s := fun he => h.2 ⟨h.1, he⟩

/-- **Local form of Lemma `pairing`.** -/
theorem pairing_local {γ : I → ℂ} (hγ : Continuous γ) {κ : ∀ τ, LamS 𝔇 (γ τ)}
    (hκ : IsTransportS 𝔇 γ κ) (τ₀ : I) : ∃ W : Chain (𝔇.q + 1) 𝔇.N,
      SmoothRelD 𝔇 (𝔇.q + 1) W (SC 𝔇 (γ τ₀)) ∧
      ∀ᶠ τ in 𝓝 τ₀, pairCS 𝔇 (γ τ) (κ τ) = ((𝔇.per W : ℂ → ℂ) : Germ (𝓝 (γ τ)) ℂ) := by
  classical
  obtain ⟨Z, d, δ, Ψ, hZc, hdc, hδc, hbd, hδd, hΨc, hΨ0, hev⟩ := hκ τ₀
  set S₀ := SC 𝔇 (γ τ₀) with hS₀
  set Uf : (Fin 𝔇.N → ℂ) → ℂ := fun y => MvPolynomial.eval y 𝔇.U with hUf
  have hUc : Continuous Uf := MvPolynomial.continuous_eval _
  -- the data at `τ₀`
  obtain ⟨hZ0, hd0, hm0, hκ0⟩ := hev.self_of_nhds
  have hpush0 : TrivChains.push (Ψ τ₀) Z = Z := by
    rw [show Ψ τ₀ = id from funext hΨ0, push_id]
  have hZS : SuppInC Z S₀ := fun c hc => ⟨hZc c hc, fun x hx => by
    have := hZ0 _ (Or.inl (mem_chainImg hc hx)); rwa [hΨ0] at this⟩
  -- a smooth representative
  obtain ⟨W, hW, hmW, hκW, -⟩ := pairS_exists (perFunC 𝔇 (γ τ₀)) sdiff_subset
    (retrSupply_comp 𝔇 (γ τ₀)) (κ τ₀)
  have hZW : ΦS S₀ (Z - W) ∈ relBnd (Tsub S₀ 𝔇.D) (𝔇.q + 1) := by
    have h1 := hκ0.symm.trans hκW
    rw [clsS_eq_iff] at h1
    rwa [hpush0, ← map_sub] at h1
  have hWC := suppInC_of_suppIn hW.1
  have hZWg : AllGoodS S₀ (Z - W) := allGoodS_of_suppInC (by
    rw [sub_eq_add_neg]; exact suppInC_add hZS (fun c hc => by
      rw [Finsupp.support_neg] at hc; exact hWC c hc))
  obtain ⟨e, d', δ', hcl, he, hd', hδ'⟩ := bridgeS_rel hZWg hZW
  have heS : SuppInC e S₀ := fun c hc => ⟨(he c hc).1.continuousOn, fun x _ => (he c hc).2 x⟩
  have hd'S : SuppInC d' S₀ := fun c hc =>
    ⟨(hd' c hc).1.continuousOn, fun x _ => ((hd' c hc).2 x).1⟩
  have hδ'S : SuppInC δ' S₀ := fun c hc =>
    ⟨(hδ' c hc).1.continuousOn, fun x _ => (hδ' c hc).2.1 x⟩
  -- the deformation stays off the fibres near `τ₀`
  set K₀ := chainImg Z ∪ chainImg d ∪ chainImg δ with hK₀
  have hK₀c : IsCompact K₀ := ((isCompact_chainImg (suppInC_self hZc)).union
    (isCompact_chainImg (suppInC_self hdc))).union (isCompact_chainImg (suppInC_self hδc))
  have hK₀S : ∀ y ∈ K₀, Uf y ≠ γ τ₀ := by
    rintro y ((hy | hy) | hy)
    · have := hZ0 y (Or.inl hy); rw [hΨ0] at this; exact eval_ne_of_mem_SC this
    · have := (hd0 y hy).1; rw [hΨ0] at this; exact eval_ne_of_mem_SC this
    · have := hZ0 y (Or.inr hy); rw [hΨ0] at this; exact eval_ne_of_mem_SC this
  have hR : ∀ᶠ p : I × I in 𝓝 (τ₀, τ₀), ∀ y ∈ K₀, Uf (Ψ p.1 y) ≠ γ p.2 := by
    refine hK₀c.eventually_forall_of_forall_eventually fun y hy => ?_
    have hcont : Continuous fun z : (I × I) × (Fin 𝔇.N → ℂ) => Uf (Ψ z.1.1 z.2) - γ z.1.2 :=
      (hUc.comp (hΨc.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd))).sub
        (hγ.comp (continuous_snd.comp continuous_fst))
    have hne : Uf (Ψ τ₀ y) - γ τ₀ ≠ 0 := by rw [hΨ0]; exact sub_ne_zero.2 (hK₀S y hy)
    filter_upwards [hcont.continuousAt.eventually_ne hne] with z hz
    exact sub_ne_zero.1 hz
  have hQ : ∀ᶠ p : I × I in 𝓝 (τ₀, τ₀), ((∀ y ∈ chainImg Z ∪ chainImg δ, Ψ p.1 y ∈ SC 𝔇 (γ p.1)) ∧
      (∀ y ∈ chainImg d, Ψ p.1 y ∈ SC 𝔇 (γ p.1) ∩ 𝔇.D)) :=
    (continuous_fst.tendsto (τ₀, τ₀)).eventually (p := fun τ : I =>
      (∀ y ∈ chainImg Z ∪ chainImg δ, Ψ τ y ∈ SC 𝔇 (γ τ)) ∧
      (∀ y ∈ chainImg d, Ψ τ y ∈ SC 𝔇 (γ τ) ∩ 𝔇.D)) (hev.mono fun τ h => ⟨h.1, h.2.1⟩)
  obtain ⟨ε, hε, hεP⟩ := Metric.eventually_nhds_iff.1 (hR.and hQ)
  have hball : ∀ u τ : I, dist u τ₀ < ε → dist τ τ₀ < ε →
      (∀ y ∈ K₀, Uf (Ψ u y) ≠ γ τ) ∧ (∀ y ∈ chainImg Z ∪ chainImg δ, Ψ u y ∈ SC 𝔇 (γ u)) ∧
      (∀ y ∈ chainImg d, Ψ u y ∈ SC 𝔇 (γ u) ∩ 𝔇.D) := fun u τ hu hτ => by
    have := @hεP (u, τ) (by
      rw [Prod.dist_eq]; exact max_lt hu hτ)
    exact ⟨this.1, this.2.1, this.2.2⟩
  -- the relations near `τ₀`
  have hγt := hγ.tendsto τ₀
  refine ⟨W, hW, ?_⟩
  filter_upwards [hγt.eventually (eventually_suppInC_SC heS),
    hγt.eventually (eventually_suppInC_SC hd'S), hγt.eventually (eventually_suppInC_SC hδ'S),
    hγt.eventually (eventually_suppInC_SC hZS), hγt.eventually (eventually_suppInC_SC hWC),
    hγt.eventually (eventually_smoothRelD hW), hev, Metric.ball_mem_nhds τ₀ hε]
    with τ heτ hd'τ hδ'τ hZτ hWτ hWsτ hevτ hτε
  obtain ⟨-, -, hmτ, hκτ⟩ := hevτ
  set Sτ := SC 𝔇 (γ τ) with hSτ
  -- `Z ~ W` in `Sτ`
  have h1 : ΦS Sτ Z - ΦS Sτ W ∈ relBnd (Tsub Sτ 𝔇.D) (𝔇.q + 1) := by
    have := ΦS_relBnd (S := Sτ) (T := 𝔇.D) (allGoodS_of_suppInC heτ)
      (fun c hc => ⟨(hd'τ c hc).1, fun x hx => ⟨(hd'τ c hc).2 x hx, ((hd' c hc).2 x).2⟩⟩)
      (fun c hc => ⟨hδ'τ c hc, (hδ' c hc).2.2⟩)
    rwa [← hcl, ΦS_clS, map_sub] at this
  -- `Ψ_τ Z ~ Z` in `Sτ`
  have hτ' : dist τ τ₀ < ε := hτε
  have h2 : ΦS Sτ (TrivChains.push (Ψ τ) Z) - ΦS Sτ Z ∈ relBnd (Tsub Sτ 𝔇.D) (𝔇.q + 1) := by
    have hH : Continuous fun p : ℝ × (Fin 𝔇.N → ℂ) => Ψ (segI τ₀ τ p.1) p.2 :=
      hΨc.comp (((continuous_segI τ₀ τ).comp continuous_fst).prodMk continuous_snd)
    have hpt : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ K₀,
        Uf (Ψ (segI τ₀ τ t) y) ≠ γ τ ∧ (y ∈ chainImg Z ∪ chainImg δ →
          Ψ (segI τ₀ τ t) y ∈ SC 𝔇 (γ (segI τ₀ τ t))) ∧
          (y ∈ chainImg d → Ψ (segI τ₀ τ t) y ∈ SC 𝔇 (γ (segI τ₀ τ t)) ∩ 𝔇.D) :=
      fun t ht y hy => by
        have hb := hball (segI τ₀ τ t) τ ((dist_segI_le τ₀ τ ht).trans_lt hτ') hτ'
        exact ⟨hb.1 y hy, fun h => hb.2.1 y h, fun h => hb.2.2 y h⟩
    have := prism_relBnd (S' := Sτ) (H := fun t y => Ψ (segI τ₀ τ t) y) hZc hdc hδc hbd hδd hH
      (fun y => by show Ψ (segI τ₀ τ 0) y = y; rw [segI_zero, hΨ0])
      (fun t ht y hy => by
        have hp := hpt t ht y (Or.inl (Or.inl hy))
        exact mem_SC_of_eval_ne (hp.2.1 (Or.inl hy)).1 hp.1)
      (fun t ht y hy => by
        have hp := hpt t ht y (Or.inr hy)
        exact mem_SC_of_eval_ne (hp.2.1 (Or.inr hy)).1 hp.1)
      (fun t ht y hy => by
        have hp := hpt t ht y (Or.inl (Or.inr hy))
        exact ⟨mem_SC_of_eval_ne (hp.2.2 hy).1.1 hp.1, (hp.2.2 hy).2⟩)
    rwa [segI_one] at this
  have h3 : ΦS Sτ (TrivChains.push (Ψ τ) Z) - ΦS Sτ W ∈ relBnd (Tsub Sτ 𝔇.D) (𝔇.q + 1) := by
    have := Submodule.add_mem _ h2 h1
    rwa [sub_add_sub_cancel] at this
  rw [hκτ]
  exact pairCS_cls 𝔇 hmτ hWsτ h3

/-- **Lemma `pairing`.** Let `κ_τ` be the transport of `κ_0 ∈ Λ_{s_0}` along a path `s_τ`. Then
`τ ↦ ⟨κ_τ⟩(s_τ)` is the analytic continuation of the germ `⟨κ_0⟩` at `s_0` along the path. -/
theorem pairing_sing {γ : I → ℂ} (hγ : Continuous γ) {κ : ∀ τ, LamS 𝔇 (γ τ)}
    (hκ : IsTransportS 𝔇 γ κ) :
    ∃ F : I → ℂ → ℂ, IsContinuation γ F ∧
      ∀ τ, ((F τ : ℂ → ℂ) : Germ (𝓝 (γ τ)) ℂ) = pairCS 𝔇 (γ τ) (κ τ) := by
  choose W hW hev using pairing_local hγ hκ
  refine ⟨fun τ => 𝔇.per (W τ), ⟨fun τ => ?_, fun t => ?_⟩, fun τ => (hev τ).self_of_nhds.symm⟩
  · exact TrivPer.analyticAt_per (W τ) (fun c hc => ((hW τ).1 c hc).1)
      fun c hc x hx => eval_ne_of_mem_SC (((hW τ).1 c hc).2 x hx)
  · filter_upwards [hev t] with s hs
    have := (hev s).self_of_nhds.symm.trans hs
    exact Germ.coe_eq.1 this

end SemialgMoments.ArithVar.VarN.RayTop.Sing
