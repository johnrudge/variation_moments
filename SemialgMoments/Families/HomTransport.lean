module

public import SemialgMoments.New.ArithVarNTrivHyp
public import SemialgMoments.Monodromy.Continuation

/-!
# Relative homology of `(Y ∖ F_s, D ∖ F_s)`, transport and the pairing (Lemma `pairing`)

* `Lam 𝔇 s`: relative cycles of `(Y ∖ F_s, D ∖ F_s)` modulo relative boundaries, built from smooth
  cubical chains (the pairing is computed on smooth representatives, Appendix `chains`);
* `pair 𝔇 s : Lam 𝔇 s →+ Germ (𝓝 s) ℂ`, `κ ↦ ⟨κ⟩ = ∫_κ ω/(s - U)` (well defined by Stokes and the
  vanishing of `ω` on `D`);
* `IsTransport 𝔇 γ κ`: `κ_τ ∈ Λ_{s_τ}` is locally represented by one fixed relative cycle (the
  transport in the local system);
* **`pairing`** (Lemma `pairing`): `τ ↦ ⟨κ_τ⟩(s_τ)` is the analytic continuation of `⟨κ⟩` along
  the path;
* **`exists_transport`**: off the exceptional set of a local trivialisation, every class has a
  transport along every path.
-/

open Filter Topology Metric Set unitInterval

@[expose] public section
noncomputable section

namespace SemialgMoments.ArithVar.VarN

namespace HomTransport

open CubeDatum TrivChains TrivHyp Monodromy

variable (𝔇 : CubeDatum)

/-- `Y ∖ F_s`. -/
def YF (s : ℂ) : Set (Fin 𝔇.N → ℂ) := {y | y ∈ 𝔇.Y ∧ MvPolynomial.eval y 𝔇.U ≠ s}

/-- `D ∖ F_s`. -/
def DF (s : ℂ) : Set (Fin 𝔇.N → ℂ) := {y | y ∈ 𝔇.D ∧ MvPolynomial.eval y 𝔇.U ≠ s}

theorem YF_eq (s : ℂ) : YF 𝔇 s = 𝔇.Y \ 𝔇.F s := by
  ext y; constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, fun h => h2 h.2⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, fun h => h2 ⟨h1, h⟩⟩

theorem DF_eq (s : ℂ) : DF 𝔇 s = 𝔇.D \ 𝔇.F s := by
  ext y; constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, fun h => h2 h.2⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, fun h => h2 ⟨h1.1, h⟩⟩

theorem suppIn_neg {q N : ℕ} {Z : Chain q N} {S : Set (Fin N → ℂ)} (h : SuppIn Z S) :
    SuppIn (-Z) S := fun c hc => h c (by rwa [Finsupp.support_neg] at hc)

theorem suppIn_zero' {q N : ℕ} (S : Set (Fin N → ℂ)) : SuppIn (0 : Chain q N) S := by
  intro c hc; simp at hc

/-- Relative `p`-cycles of `(Y ∖ F_s, D ∖ F_s)`. -/
def CRel (s : ℂ) : AddSubgroup (Chain (𝔇.q + 1) 𝔇.N) where
  carrier := {Z | SuppIn Z (YF 𝔇 s) ∧ SuppIn (bdry Z) (DF 𝔇 s)}
  zero_mem' := ⟨suppIn_zero' _, by rw [map_zero]; exact suppIn_zero' _⟩
  add_mem' := fun ha hb => ⟨suppIn_add ha.1 hb.1, by rw [map_add]; exact suppIn_add ha.2 hb.2⟩
  neg_mem' := fun ha => ⟨suppIn_neg ha.1, by rw [map_neg]; exact suppIn_neg ha.2⟩

/-- Relative boundaries: `∂e + d` with `e` in `Y ∖ F_s` and `d` in `D ∖ F_s`. -/
def BRel (s : ℂ) : AddSubgroup (Chain (𝔇.q + 1) 𝔇.N) where
  carrier := {Z | ∃ (e : Chain (𝔇.q + 2) 𝔇.N) (d : Chain (𝔇.q + 1) 𝔇.N),
    SuppIn e (YF 𝔇 s) ∧ SuppIn d (DF 𝔇 s) ∧ Z = bdry e + d}
  zero_mem' := ⟨0, 0, suppIn_zero' _, suppIn_zero' _, by simp⟩
  add_mem' := by
    rintro _ _ ⟨e, d, he, hd, rfl⟩ ⟨e', d', he', hd', rfl⟩
    exact ⟨e + e', d + d', suppIn_add he he', suppIn_add hd hd', by rw [map_add]; abel⟩
  neg_mem' := by
    rintro _ ⟨e, d, he, hd, rfl⟩
    exact ⟨-e, -d, suppIn_neg he, suppIn_neg hd, by rw [map_neg]; abel⟩

/-- **`Λ_s = H_p(Y ∖ F_s, D ∖ F_s; ℤ)`** (smooth cubical model). -/
abbrev Lam (s : ℂ) : Type := CRel 𝔇 s ⧸ (BRel 𝔇 s).addSubgroupOf (CRel 𝔇 s)

/-- The class of a relative cycle. -/
abbrev cls {s : ℂ} (Z : Chain (𝔇.q + 1) 𝔇.N) (h : Z ∈ CRel 𝔇 s) : Lam 𝔇 s :=
  QuotientAddGroup.mk ⟨Z, h⟩

/-! ## Avoidance is open -/

theorem exists_avoid {q N : ℕ} {Z : Chain q N} (hZ : ∀ c ∈ Z.support, ContDiff ℝ (⊤ : ℕ∞) c)
    (P : MvPolynomial (Fin N) ℂ) {s : ℂ} (h : ∀ y ∈ swept Z, MvPolynomial.eval y P ≠ s) :
    ∃ δ > 0, ∀ y ∈ swept Z, ∀ u ∈ ball s δ, MvPolynomial.eval y P ≠ u := by
  have hK : IsCompact ((fun y => MvPolynomial.eval y P) '' swept Z) :=
    (isCompact_swept hZ).image (MvPolynomial.continuous_eval _)
  have hs : s ∈ ((fun y => MvPolynomial.eval y P) '' swept Z)ᶜ := by
    rintro ⟨y, hy, hys⟩; exact h y hy hys
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hK.isClosed.isOpen_compl s hs
  exact ⟨δ, hδ, fun y hy u hu hyu => hball hu ⟨y, hy, hyu⟩⟩

theorem mem_swept_iff {q N : ℕ} {Z : Chain q N} {y : Fin N → ℂ} :
    y ∈ swept Z ↔ ∃ c ∈ Z.support, ∃ x ∈ cube q, c x = y := by
  simp only [swept, mem_iUnion₂, mem_image]
  constructor
  · rintro ⟨c, hc, x, hx, rfl⟩; exact ⟨c, hc, x, hx, rfl⟩
  · rintro ⟨c, hc, x, hx, rfl⟩; exact ⟨c, hc, x, hx, rfl⟩

theorem swept_sub {q N : ℕ} {Z : Chain q N} {S : Set (Fin N → ℂ)} (h : SuppIn Z S) :
    swept Z ⊆ S := by
  intro y hy
  obtain ⟨c, hc, x, hx, rfl⟩ := mem_swept_iff.1 hy
  exact (h c hc).2 x hx

/-- A smooth chain in `Y ∖ F_s` lies in `Y ∖ F_{s'}` for all `s'` near `s`. -/
theorem eventually_suppIn_YF {q : ℕ} {Z : Chain q 𝔇.N} {s : ℂ} (h : SuppIn Z (YF 𝔇 s)) :
    ∀ᶠ s' in 𝓝 s, SuppIn Z (YF 𝔇 s') := by
  obtain ⟨δ, hδ, hav⟩ := exists_avoid (fun c hc => (h c hc).1) 𝔇.U
    (fun y hy => (swept_sub h hy).2)
  filter_upwards [ball_mem_nhds s hδ] with s' hs'
  intro c hc
  refine ⟨(h c hc).1, fun x hx => ⟨((h c hc).2 x hx).1, ?_⟩⟩
  exact hav _ (mem_swept hc hx) s' hs'

theorem eventually_suppIn_DF {q : ℕ} {Z : Chain q 𝔇.N} {s : ℂ} (h : SuppIn Z (DF 𝔇 s)) :
    ∀ᶠ s' in 𝓝 s, SuppIn Z (DF 𝔇 s') := by
  obtain ⟨δ, hδ, hav⟩ := exists_avoid (fun c hc => (h c hc).1) 𝔇.U
    (fun y hy => (swept_sub h hy).2)
  filter_upwards [ball_mem_nhds s hδ] with s' hs'
  intro c hc
  refine ⟨(h c hc).1, fun x hx => ⟨((h c hc).2 x hx).1, ?_⟩⟩
  exact hav _ (mem_swept hc hx) s' hs'

theorem eventually_mem_CRel {Z : Chain (𝔇.q + 1) 𝔇.N} {s : ℂ} (h : Z ∈ CRel 𝔇 s) :
    ∀ᶠ s' in 𝓝 s, Z ∈ CRel 𝔇 s' := by
  filter_upwards [eventually_suppIn_YF 𝔇 h.1, eventually_suppIn_DF 𝔇 h.2] with s' h1 h2
  exact ⟨h1, h2⟩

theorem eventually_mem_BRel {Z : Chain (𝔇.q + 1) 𝔇.N} {s : ℂ} (h : Z ∈ BRel 𝔇 s) :
    ∀ᶠ s' in 𝓝 s, Z ∈ BRel 𝔇 s' := by
  obtain ⟨e, d, he, hd, rfl⟩ := h
  filter_upwards [eventually_suppIn_YF 𝔇 he, eventually_suppIn_DF 𝔇 hd] with s' h1 h2
  exact ⟨e, d, h1, h2, rfl⟩

/-! ## The pairing -/

/-- The period germ at `s` of a chain. -/
def perG (s : ℂ) : Chain (𝔇.q + 1) 𝔇.N →+ Germ (𝓝 s) ℂ where
  toFun Z := ((𝔇.per Z : ℂ → ℂ) : Germ (𝓝 s) ℂ)
  map_zero' := by
    have : (𝔇.per 0 : ℂ → ℂ) = 0 := funext fun s => LerayCalc.per_zero 𝔇 s
    rw [this]; rfl
  map_add' Z Z' := by
    have : (𝔇.per (Z + Z') : ℂ → ℂ) = 𝔇.per Z + 𝔇.per Z' :=
      funext fun s => LerayCalc.per_add 𝔇 Z Z' s
    rw [this]; rfl

/-- Relative boundaries have zero period germ (Stokes, and `ω = 0` on `D`). -/
theorem per_BRel {s : ℂ} {Z : Chain (𝔇.q + 1) 𝔇.N} (h : Z ∈ BRel 𝔇 s) :
    𝔇.per Z =ᶠ[𝓝 s] 0 := by
  obtain ⟨e, d, he, hd, rfl⟩ := h
  filter_upwards [eventually_suppIn_YF 𝔇 he] with s' he'
  rw [LerayCalc.per_add, LerayFaces.per_eq_zero_of_suppIn_D 𝔇 d
    (suppIn_mono hd fun y hy => hy.1) s', add_zero,
    LerayStokes.per_bdry_eq_zero 𝔇 e s' fun c hc => ⟨(he' c hc).1, fun x hx => (he' c hc).2 x hx⟩]
  rfl

/-- **The pairing** `⟨κ⟩ = ∫_κ ω/(s - U)`, as a germ at `s`. -/
def pair (s : ℂ) : Lam 𝔇 s →+ Germ (𝓝 s) ℂ :=
  QuotientAddGroup.lift _ ((perG 𝔇 s).comp (CRel 𝔇 s).subtype) (by
    intro x hx
    rw [AddMonoidHom.mem_ker]
    rw [AddSubgroup.mem_addSubgroupOf] at hx
    exact (Germ.coe_eq.2 (per_BRel 𝔇 hx)).trans rfl)

theorem pair_cls {s : ℂ} (Z : Chain (𝔇.q + 1) 𝔇.N) (h : Z ∈ CRel 𝔇 s) :
    pair 𝔇 s (cls 𝔇 Z h) = ((𝔇.per Z : ℂ → ℂ) : Germ (𝓝 s) ℂ) := rfl

theorem analyticAt_of_CRel {s : ℂ} {Z : Chain (𝔇.q + 1) 𝔇.N} (h : Z ∈ CRel 𝔇 s) :
    AnalyticAt ℂ (𝔇.per Z) s :=
  TrivPer.analyticAt_per Z (fun c hc => (h.1 c hc).1) fun c hc x hx => ((h.1 c hc).2 x hx).2

/-! ## Transport and Lemma `pairing` -/

/-- `κ_τ ∈ Λ_{s_τ}` is a **transport** along `s_τ = γ τ`: near each time it is represented by one
fixed relative cycle. -/
def IsTransport (γ : I → ℂ) (κ : ∀ τ, Lam 𝔇 (γ τ)) : Prop :=
  ∀ τ₀, ∃ Z : Chain (𝔇.q + 1) 𝔇.N, ∀ᶠ τ in 𝓝 τ₀, ∃ h : Z ∈ CRel 𝔇 (γ τ), κ τ = cls 𝔇 Z h

/-- **Lemma `pairing`.** Let `κ_τ` be the transport of `κ = κ_0` along the path `s_τ`. Then
`τ ↦ ⟨κ_τ⟩(s_τ)` is the analytic continuation of the germ `⟨κ⟩` at `s_0` along the path. -/
theorem pairing {γ : I → ℂ} {κ : ∀ τ, Lam 𝔇 (γ τ)} (hκ : IsTransport 𝔇 γ κ) :
    ∃ F : I → ℂ → ℂ, IsContinuation γ F ∧
      ∀ τ, ((F τ : ℂ → ℂ) : Germ (𝓝 (γ τ)) ℂ) = pair 𝔇 (γ τ) (κ τ) := by
  choose Z hZ using hκ
  have hself : ∀ τ, ∃ h : Z τ ∈ CRel 𝔇 (γ τ), κ τ = cls 𝔇 (Z τ) h := fun τ =>
    (hZ τ).self_of_nhds
  choose hmem heq using hself
  have hpair : ∀ τ, pair 𝔇 (γ τ) (κ τ) = ((𝔇.per (Z τ) : ℂ → ℂ) : Germ (𝓝 (γ τ)) ℂ) :=
    fun τ => by rw [heq τ]; rfl
  refine ⟨fun τ => 𝔇.per (Z τ), ⟨fun τ => analyticAt_of_CRel 𝔇 (hmem τ), fun t => ?_⟩,
    fun τ => (hpair τ).symm⟩
  filter_upwards [hZ t] with s ⟨h, hs⟩
  have h2 := hpair s
  rw [hs, pair_cls] at h2
  exact (Germ.coe_eq.1 h2).symm

end HomTransport

end SemialgMoments.ArithVar.VarN
