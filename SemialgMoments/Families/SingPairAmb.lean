module

public import SemialgMoments.Families.SingAmb
public import SemialgMoments.Families.SingPairing

/-!
# Lemma `pairing` for the transport of Section `trivial`

The manuscript transports a class `κ ∈ Λ_{s_0} = H_p(Y ∖ F_{s_0}, D ∖ F_{s_0}; ℤ)` (singular
homology) along a path `s_τ` by one family of maps `Ψ_τ` of `Y` which preserve `D` and carry the
fibre over `s_0` to the fibre over `s_τ`: `κ_τ = (Ψ_τ)_* κ`.

* `PathTrans 𝔇 γ`: such a family. We only ask for homeomorphisms of `Y`, jointly continuous in
  `(τ, y)` together with their inverses (the diffeomorphisms of Section `trivial` are an instance).
* `IsPathTrans P κ`: `κ_τ = (Ψ_τ)_* κ_0`, for every representative of `κ_0`.
* **`pairing_path`** (Lemma `pairing`): `τ ↦ ⟨κ_τ⟩(s_τ)` is the analytic continuation of
  `⟨κ_0⟩` along the path.

The proof reduces to `pairing_sing`: by compactness, an ambient transport is locally represented
by one relative cycle (`isTransportCS_of_amb`), which is a transport in the sense of
`IsTransportS` with the trivial deformation.
-/

open Set Filter Topology unitInterval

@[expose] public section
noncomputable section

namespace SemialgMoments.ArithVar.VarN.RayTop.Sing

open CubeDatum TrivChains Monodromy

variable {𝔇 : CubeDatum}

variable (𝔇) in
/-- **Transport along a path** `s_τ = γ τ` (Section `trivial`): homeomorphisms `Ψ_τ` of `Y`,
jointly continuous with their inverses, preserving `D`, with `Ψ_τ(F_{s_0}) = F_{s_τ}`. -/
structure PathTrans (γ : I → ℂ) where
  Ψ : I → (Fin 𝔇.N → ℂ) → (Fin 𝔇.N → ℂ)
  Ψi : I → (Fin 𝔇.N → ℂ) → (Fin 𝔇.N → ℂ)
  cont : ContinuousOn (fun p : I × (Fin 𝔇.N → ℂ) => Ψ p.1 p.2) (univ ×ˢ 𝔇.Y)
  conti : ContinuousOn (fun p : I × (Fin 𝔇.N → ℂ) => Ψi p.1 p.2) (univ ×ˢ 𝔇.Y)
  mapY : ∀ τ, ∀ y ∈ 𝔇.Y, Ψ τ y ∈ 𝔇.Y
  mapYi : ∀ τ, ∀ y ∈ 𝔇.Y, Ψi τ y ∈ 𝔇.Y
  left : ∀ τ, ∀ y ∈ 𝔇.Y, Ψi τ (Ψ τ y) = y
  right : ∀ τ, ∀ y ∈ 𝔇.Y, Ψ τ (Ψi τ y) = y
  mapD : ∀ τ, ∀ y ∈ 𝔇.Y, (Ψ τ y ∈ 𝔇.D ↔ y ∈ 𝔇.D)
  fib : ∀ τ, ∀ y ∈ 𝔇.Y, (Ψ τ y ∈ 𝔇.F (γ τ) ↔ y ∈ 𝔇.F (γ 0))

namespace PathTrans

variable {γ : I → ℂ} (P : PathTrans 𝔇 γ)

/-- The clamp `ℝ → I`. -/
abbrev pr (r : ℝ) : I := projIcc 0 1 zero_le_one r

theorem continuous_pr : Continuous pr := continuous_projIcc

/-- The same transport, as an ambient transport over all of `ℝ` (constant off `[0, 1]`). -/
def toAmb : AmbTrans 𝔇 (fun r => γ (pr r)) univ where
  r₁ := 0
  mem := mem_univ _
  Ψ r := P.Ψ (pr r)
  Ψi r := P.Ψi (pr r)
  cont := P.cont.comp ((continuous_pr.comp continuous_fst).prodMk continuous_snd).continuousOn
    fun p hp => ⟨mem_univ _, hp.2⟩
  conti := P.conti.comp ((continuous_pr.comp continuous_fst).prodMk continuous_snd).continuousOn
    fun p hp => ⟨mem_univ _, hp.2⟩
  mapY r _ := P.mapY (pr r)
  mapYi r _ := P.mapYi (pr r)
  left r _ := P.left (pr r)
  right r _ := P.right (pr r)
  mapD r _ := P.mapD (pr r)
  fib r _ y hy := by
    have e : pr 0 = (0 : I) := projIcc_left _
    simp only [e]
    exact P.fib (pr r) y hy

end PathTrans

/-- **`κ_τ = (Ψ_τ)_* κ_0`**: for every continuous relative cycle `Z` representing `κ_0`, the
push-forward `(Ψ_τ)_* Z` represents `κ_τ`. -/
def IsPathTrans {γ : I → ℂ} (P : PathTrans 𝔇 γ) (κ : ∀ τ, LamS 𝔇 (γ τ)) : Prop :=
  ∀ (Z : Chain (𝔇.q + 1) 𝔇.N) (hZ : RelD 𝔇 (𝔇.q + 1) Z (SC 𝔇 (γ 0))),
    κ 0 = clsS 𝔇.D _ (ΦS_relD hZ) →
    ∀ τ, ∃ h, κ τ = clsS 𝔇.D (ΦS (SC 𝔇 (γ τ)) (TrivChains.push (P.Ψ τ) Z)) h

/-- **The transport of Section `trivial` is a transport in the sense of `IsTransportS`.** -/
theorem isTransportS_of_path {γ : I → ℂ} (hγ : Continuous γ) (P : PathTrans 𝔇 γ)
    {κ : ∀ τ, LamS 𝔇 (γ τ)} (hκ : IsPathTrans P κ) : IsTransportS 𝔇 γ κ := by
  classical
  set A := P.toAmb with hA
  let η : ∀ r : ℝ, Hs (SC 𝔇 (γ (PathTrans.pr r))) 𝔇.D (𝔇.q + 1) := fun r => κ (PathTrans.pr r)
  -- the base point, up to the clamp
  have hgen : ∀ (ϑ : I), ϑ = 0 → ∀ (Z : Chain (𝔇.q + 1) 𝔇.N)
      (hZ : RelD 𝔇 (𝔇.q + 1) Z (SC 𝔇 (γ ϑ))), κ ϑ = clsS 𝔇.D _ (ΦS_relD hZ) →
      ∀ τ, ∃ h, κ τ = clsS 𝔇.D (ΦS (SC 𝔇 (γ τ)) (TrivChains.push (P.Ψ τ) Z)) h := by
    intro ϑ hϑ; subst hϑ; exact hκ
  have hη : IsAmbTransC A η := by
    intro Z hZ h0 r _
    obtain ⟨h, hr⟩ := hgen (PathTrans.pr 0) (projIcc_left _) Z hZ h0 (PathTrans.pr r)
    exact hr
  have hsr : ContinuousOn (fun r => γ (PathTrans.pr r)) univ :=
    (hγ.comp PathTrans.continuous_pr).continuousOn
  have hCS := isTransportCS_of_amb isOpen_univ hsr A hη
  intro τ₀
  obtain ⟨Z, hev⟩ := hCS τ₀.1 (mem_univ _)
  -- pull back to `I`, and undo the clamp
  have hev' : ∀ᶠ τ in 𝓝 τ₀, ∃ h : RelD 𝔇 (𝔇.q + 1) Z (SC 𝔇 (γ τ)),
      κ τ = clsS 𝔇.D _ (ΦS_relD h) := by
    filter_upwards [(continuous_subtype_val.tendsto τ₀).eventually hev] with τ hτ
    obtain ⟨h, hκτ⟩ := hτ (mem_univ _)
    have key : ∀ ϑ : I, ϑ = τ → ∀ h : RelD 𝔇 (𝔇.q + 1) Z (SC 𝔇 (γ ϑ)),
        κ ϑ = clsS 𝔇.D _ (ΦS_relD h) → ∃ h : RelD 𝔇 (𝔇.q + 1) Z (SC 𝔇 (γ τ)),
          κ τ = clsS 𝔇.D _ (ΦS_relD h) := by
      intro ϑ hϑ; subst hϑ; exact fun h e => ⟨h, e⟩
    exact key (PathTrans.pr τ.1) (projIcc_val _ τ) h hκτ
  obtain ⟨h₀, -⟩ := hev'.self_of_nhds
  obtain ⟨hZs, d, δ, hbd, hd, hδ⟩ := h₀
  have hγt : Tendsto γ (𝓝 τ₀) (𝓝 (γ τ₀)) := hγ.tendsto τ₀
  have hδev := hγt.eventually (eventually_suppInC_SC (dgC_suppInC hδ))
  have hdev := hγt.eventually (eventually_suppInC_SC (suppInC_mono hd inter_subset_right))
  refine ⟨Z, d, δ, fun _ y => y, fun c hc => (hZs c hc).1, fun c hc => (hd c hc).1,
    fun c hc => (dgC_suppInC hδ c hc).1, hbd, fun c hc => (hδ c hc).2, continuous_snd,
    fun y => rfl, ?_⟩
  filter_upwards [hev', hδev, hdev] with τ ⟨h, hκτ⟩ hδτ hdτ
  refine ⟨fun y hy => ?_, fun y hy => ?_, ?_⟩
  · rcases hy with hy | hy
    · exact chainImg_sub h.supp hy
    · exact chainImg_sub hδτ hy
  · exact ⟨chainImg_sub hdτ hy, (chainImg_sub hd hy).1⟩
  · have hp : TrivChains.push (fun y : Fin 𝔇.N → ℂ => y) Z = Z := push_id _
    simp only [hp]
    exact ⟨ΦS_relD h, hκτ⟩

/-- **Lemma `pairing`.** Let `κ_τ = (Ψ_τ)_* κ_0` be the transport of `κ_0 ∈ Λ_{s_0}` along a
path `s_τ`, by a transport of Section `trivial`. Then `τ ↦ ⟨κ_τ⟩(s_τ)` is the analytic
continuation of the germ `⟨κ_0⟩` at `s_0` along the path. -/
theorem pairing_path {γ : I → ℂ} (hγ : Continuous γ) (P : PathTrans 𝔇 γ)
    {κ : ∀ τ, LamS 𝔇 (γ τ)} (hκ : IsPathTrans P κ) :
    ∃ F : I → ℂ → ℂ, IsContinuation γ F ∧
      ∀ τ, ((F τ : ℂ → ℂ) : Germ (𝓝 (γ τ)) ℂ) = pairCS 𝔇 (γ τ) (κ τ) :=
  pairing_sing hγ (isTransportS_of_path hγ P hκ)

end SemialgMoments.ArithVar.VarN.RayTop.Sing
