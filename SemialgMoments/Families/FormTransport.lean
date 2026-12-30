module

public import SemialgMoments.Families.FormPair
public import SemialgMoments.Families.HomTransport
public import SemialgMoments.Families.LocTrivF
public import SemialgMoments.Families.FaceCollapse

/-!
# Relative homology of the fibre pair, transported families and the pairing with forms

For a cube datum `𝔇` and `s ∈ ℂ`, in any degree `q`:

* `LamF 𝔇 q s = H_q(F_s, F_s ∩ D)` in the smooth cubical model: smooth relative cycles modulo
  boundaries of smooth chains of `F_s` plus smooth chains of `F_s ∩ D`;
* `pairF ρ hρ : LamF 𝔇 q s →+ ℂ`, `[Z] ↦ ∫_Z ρ`, for a form `ρ` on the fibre pair (`FibForm`),
  well defined by Stokes;
* `IsTransportF 𝔇 sr J κ`: a family of classes `κ r ∈ LamF 𝔇 q (sr r)`, `r ∈ J`, is transported
  if near every `r₀` it is the push-forward of one class by a face-preserving local trivialisation;
* the isotopy toolkit: push-forward by an isotopy (`homCF_iso_pushF`), the homotopy
  `I₁.φ(α t) ∘ I₂.φ(β t)` (`homCF_isoComp`), independence of the trivialisation
  (`homCF_twoIso`), and the inverse of a push-forward (`homCF_pull`).
-/

@[expose] public section
noncomputable section

open Set Filter Topology Metric

namespace SemialgMoments.ArithVar.VarN

namespace FormTransport

open FormStokes FormPair RayTop TrivChains TrivHyp CubeDatum

variable {𝔇 : CubeDatum} {q : ℕ}

theorem relCycle_add {N : ℕ} {Z Z' : Chain q N} {S : Set (Fin N → ℂ)} (h : RelCycle q Z S)
    (h' : RelCycle q Z' S) : RelCycle q (Z + Z') S := by
  cases q with
  | zero => trivial
  | succ q => rw [RelCycle, map_add]; exact suppIn_add h h'

theorem relCycle_zero {N : ℕ} (S : Set (Fin N → ℂ)) : RelCycle q (0 : Chain q N) S := by
  cases q with
  | zero => trivial
  | succ q => rw [RelCycle, map_zero]; exact HomTransport.suppIn_zero' S

/-! ## The classes -/

variable (𝔇 q) in
/-- Smooth relative cycles of `(F_s, F_s ∩ D)`. -/
def CRelF (s : ℂ) : AddSubgroup (Chain q 𝔇.N) where
  carrier := {Z | SuppIn Z (𝔇.F s) ∧ RelCycle q Z (𝔇.D ∩ 𝔇.F s)}
  add_mem' h h' := ⟨suppIn_add h.1 h'.1, relCycle_add h.2 h'.2⟩
  zero_mem' := ⟨HomTransport.suppIn_zero' _, relCycle_zero _⟩
  neg_mem' h := ⟨HomTransport.suppIn_neg h.1, LerayHypProof.relCycle_neg h.2⟩

variable (𝔇 q) in
/-- Relative boundaries: `∂e + d` with `e` smooth in `F_s` and `d` smooth in `F_s ∩ D`. -/
def BRelF (s : ℂ) : AddSubgroup (Chain q 𝔇.N) where
  carrier := {Z | ∃ (e : Chain (q + 1) 𝔇.N) (d : Chain q 𝔇.N), SuppIn e (𝔇.F s) ∧
    SuppIn d (𝔇.D ∩ 𝔇.F s) ∧ Z = bdry e + d}
  add_mem' := by
    rintro _ _ ⟨e, d, he, hd, rfl⟩ ⟨e', d', he', hd', rfl⟩
    exact ⟨e + e', d + d', suppIn_add he he', suppIn_add hd hd', by rw [map_add]; abel⟩
  zero_mem' := ⟨0, 0, HomTransport.suppIn_zero' _, HomTransport.suppIn_zero' _, by simp⟩
  neg_mem' := by
    rintro _ ⟨e, d, he, hd, rfl⟩
    exact ⟨-e, -d, HomTransport.suppIn_neg he, HomTransport.suppIn_neg hd, by rw [map_neg]; abel⟩

variable (𝔇 q) in
/-- **`H_q(F_s, F_s ∩ D; ℤ)`** (smooth cubical model). -/
abbrev LamF (s : ℂ) : Type :=
  CRelF 𝔇 q s ⧸ (BRelF 𝔇 q s).addSubgroupOf (CRelF 𝔇 q s)

/-- The class of a smooth relative cycle. -/
def clsF {s : ℂ} (Z : Chain q 𝔇.N) (h : Z ∈ CRelF 𝔇 q s) : LamF 𝔇 q s :=
  QuotientAddGroup.mk (⟨Z, h⟩ : CRelF 𝔇 q s)

theorem clsF_surj {s : ℂ} (κ : LamF 𝔇 q s) : ∃ Z, ∃ h : Z ∈ CRelF 𝔇 q s, κ = clsF Z h := by
  obtain ⟨⟨Z, h⟩, rfl⟩ := QuotientAddGroup.mk_surjective κ
  exact ⟨Z, h, rfl⟩

/-- Smooth relative homology implies face-adapted continuous relative homology. -/
theorem homCF_of_clsF_eq {s : ℂ} {Z Z' : Chain q 𝔇.N} {h : Z ∈ CRelF 𝔇 q s}
    {h' : Z' ∈ CRelF 𝔇 q s} (he : clsF Z h = clsF Z' h') :
    HomCF 𝔇 (𝔇.F s) (𝔇.D ∩ 𝔇.F s) Z Z' := by
  have := (QuotientAddGroup.eq).1 he
  rw [AddSubgroup.mem_addSubgroupOf] at this
  obtain ⟨e, d, he, hd, hed⟩ := this
  refine ⟨-e, -d, suppInC_of_suppIn (HomTransport.suppIn_neg he),
    suppInC_of_suppIn (HomTransport.suppIn_neg hd),
    fun c hc => Or.inr ⟨c, ((HomTransport.suppIn_neg hd) c hc).1, fun _ _ => rfl⟩, ?_⟩
  simp only [AddSubgroup.coe_add, AddSubgroup.coe_neg] at hed
  rw [map_neg, ← neg_add, ← hed]; abel

/-- The integral of a form on the fibre pair, as a homomorphism on chains. -/
def fPerHom (ρ : Form q 𝔇.N) : Chain q 𝔇.N →+ ℂ where
  toFun := fPer ρ
  map_zero' := fPer_zero ρ
  map_add' := fPer_add ρ

/-- **The pairing `[Z] ↦ ∫_Z ρ`** of `H_q(F_s, F_s ∩ D)` with a form on the fibre pair. -/
def pairF {s : ℂ} (ρ : Form q 𝔇.N) (hρ : FibForm 𝔇 s ρ) : LamF 𝔇 q s →+ ℂ :=
  QuotientAddGroup.lift _ ((fPerHom ρ).comp (CRelF 𝔇 q s).subtype) (by
    rintro ⟨Z, hZ⟩ hB
    rw [AddSubgroup.mem_addSubgroupOf] at hB
    obtain ⟨e, d, he, hd, hed⟩ := hB
    obtain ⟨W, hW, hFW, hρs, hcl, hz⟩ := hρ
    show fPer ρ Z = 0
    rw [show Z = bdry e + d from hed, fPer_add,
      fPer_bdry_eq_zero_closed (Pf 𝔇) ρ hW hFW (hρs.of_le (by simp)) (levelSet_F s) hcl e he,
      fPer_eq_zero_faces (Pf 𝔇) (zc 𝔇) hW (fun y hy => hFW hy.2) hρs.continuousOn
        (levelSet_DF s) (fun y hy => hy.1.2) hz d hd, add_zero])

theorem pairF_cls {s : ℂ} (ρ : Form q 𝔇.N) (hρ : FibForm 𝔇 s ρ) (Z : Chain q 𝔇.N)
    (h : Z ∈ CRelF 𝔇 q s) : pairF ρ hρ (clsF Z h) = fPer ρ Z := rfl

/-! ## Local triviality -/

variable (𝔇) in
/-- Face-preserving local triviality at `s₀` with radius `ρ`, on every compact subset of `Y`. -/
def LTF (s₀ : ℂ) (ρ : ℝ) : Prop :=
  ∀ K : Set (Fin 𝔇.N → ℂ), IsCompact K → K ⊆ 𝔇.Y → ∃ I : Iso 𝔇 s₀ ρ K, IsoFace I

variable (𝔇) in
theorem ltf : ∃ E : Set ℂ, E.Finite ∧ ∀ s₀ ∉ E, ∃ ρ > 0, LTF 𝔇 s₀ ρ := by
  obtain ⟨E, hE, hLT⟩ := locTrivHypF 𝔇
  refine ⟨E, hE, fun s₀ hs₀ => ?_⟩
  obtain ⟨ρ, hρ, hK⟩ := hLT s₀ hs₀
  refine ⟨ρ, hρ, fun K hKc hKY => ?_⟩
  obtain ⟨φ, hsm, hinit, hprop⟩ := hK K hKc hKY
  refine ⟨⟨φ, hsm, hinit, fun a ha y hy => (hprop a ha y hy).1,
    fun a ha y hy hyD => ?_, fun a ha y hy => (hprop a ha y hy).2.2⟩,
    fun a ha y hy => (hprop a ha y hy).2.1⟩
  obtain ⟨hyY, i, hi⟩ := hyD
  refine ⟨(hprop a ha y hy).1, i, ?_⟩
  rcases hi with hi | hi
  · exact Or.inl ((hprop a ha y hy).2.1 i 0 (Or.inl rfl) hi)
  · exact Or.inr ((hprop a ha y hy).2.1 i 1 (Or.inr rfl) hi)

/-! ## Transported families -/

variable (𝔇) in
/-- **A transported family of classes** `κ r ∈ H_q(F_{sr r}, F_{sr r} ∩ D)`, `r ∈ J`: near every
`r₀ ∈ J` the family is the push-forward of one class by a face-preserving local trivialisation
of the family of pairs. -/
def IsTransportF (sr : ℝ → ℂ) (J : Set ℝ) (κ : ∀ r, LamF 𝔇 q (sr r)) : Prop :=
  ∀ r₀ ∈ J, ∃ ρ > 0, ∃ K : Set (Fin 𝔇.N → ℂ), ∃ I : Iso 𝔇 (sr r₀) ρ K, IsoFace I ∧
    ∃ Z₀ : Chain q 𝔇.N, ∃ h₀ : Z₀ ∈ CRelF 𝔇 q (sr r₀),
      (∀ c ∈ Z₀.support, ∀ x ∈ cube q, c x ∈ K) ∧ κ r₀ = clsF Z₀ h₀ ∧
      ∀ᶠ r in 𝓝 r₀, r ∈ J → sr r ∈ ball (sr r₀) ρ ∧
        ∃ h : TrivChains.push (I.φ (sr r)) Z₀ ∈ CRelF 𝔇 q (sr r), κ r = clsF _ h

/-! ## The isotopy toolkit -/

variable {s₀ : ℂ} {ρ : ℝ}

theorem iso_mapsF' {K : Set (Fin 𝔇.N → ℂ)} (I : Iso 𝔇 s₀ ρ K) (hρ : 0 < ρ) {u v : ℂ}
    (hu : u ∈ ball s₀ ρ) (hv : v ∈ ball s₀ ρ) {y : Fin 𝔇.N → ℂ} (hyK : y ∈ K)
    (hy : y ∈ 𝔇.F v) : I.φ u y ∈ 𝔇.F (v + (u - s₀)) := iso_mapsF I hρ hu hv hyK hy

/-- **Push step** in any degree. -/
theorem homCF_iso_pushF {K : Set (Fin 𝔇.N → ℂ)} (I : Iso 𝔇 s₀ ρ K)
    (hIf : IsoFace I) (hρ : 0 < ρ) {u : ℂ} (hu : u ∈ ball s₀ ρ) {W W' : Chain q 𝔇.N}
    (h : HomCF 𝔇 (𝔇.F s₀ ∩ K) (𝔇.D ∩ 𝔇.F s₀ ∩ K) W W') :
    HomCF 𝔇 (𝔇.F u) (𝔇.D ∩ 𝔇.F u) (TrivChains.push (I.φ u) W)
      (TrivChains.push (I.φ u) W') := by
  have hF : ∀ y ∈ 𝔇.F s₀ ∩ K, I.φ u y ∈ 𝔇.F u := fun y hy => by
    have := iso_mapsF I hρ hu (mem_ball_self hρ) hy.2 hy.1
    rwa [add_sub_cancel] at this
  refine h.push (contDiff_slice I.smooth u) (fun y hy => ⟨hy.1.2, hy.2⟩) hF
    (fun y hy => ⟨I.memD u hu y hy.2 hy.1.1, hF y ⟨hy.1.2, hy.2⟩⟩)
    fun y hy => hIf u hu y hy.2

/-- The push-forward of a smooth relative cycle of `F_{s₀} ∩ K` by an isotopy. -/
theorem mem_CRelF_push {K : Set (Fin 𝔇.N → ℂ)} (I : Iso 𝔇 s₀ ρ K) (hρ : 0 < ρ) {u : ℂ}
    (hu : u ∈ ball s₀ ρ) {Z : Chain q 𝔇.N} (hZ : Z ∈ CRelF 𝔇 q s₀)
    (hZK : ∀ c ∈ Z.support, ∀ x ∈ cube q, c x ∈ K) :
    TrivChains.push (I.φ u) Z ∈ CRelF 𝔇 q u := by
  have hF : ∀ y ∈ 𝔇.F s₀ ∩ K, I.φ u y ∈ 𝔇.F u := fun y hy => by
    have := iso_mapsF I hρ hu (mem_ball_self hρ) hy.2 hy.1
    rwa [add_sub_cancel] at this
  have hZK' : SuppIn Z (𝔇.F s₀ ∩ K) := fun c hc =>
    ⟨(hZ.1 c hc).1, fun x hx => ⟨(hZ.1 c hc).2 x hx, hZK c hc x hx⟩⟩
  refine ⟨TrivHyp.suppIn_push hZK' (contDiff_slice I.smooth _) hF, ?_⟩
  cases q with
  | zero => trivial
  | succ p =>
    refine FibLoc.relCycle_push hZK hZ.2 (contDiff_slice I.smooth _) fun y hy => ?_
    exact ⟨I.memD _ hu y hy.2 hy.1.1, hF y ⟨hy.1.2, hy.2⟩⟩

/-- The segment `t ↦ s₀ + t (a - s₀)`. -/
def seg (s₀ a : ℂ) (t : ℝ) : ℂ := s₀ + (t : ℂ) * (a - s₀)

theorem contDiff_seg (s₀ a : ℂ) : ContDiff ℝ (⊤ : ℕ∞) (seg s₀ a) :=
  contDiff_const.add (Complex.ofRealCLM.contDiff.mul contDiff_const)

theorem seg_mem_ball {a : ℂ} (ha : a ∈ ball s₀ ρ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    seg s₀ a t ∈ ball s₀ ρ := by
  rw [mem_ball, dist_eq_norm, seg, add_sub_cancel_left, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg ht.1]
  rw [mem_ball, dist_eq_norm] at ha
  calc t * ‖a - s₀‖ ≤ 1 * ‖a - s₀‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)
    _ < ρ := by rw [one_mul]; exact ha

/-- Boundary cubes of a chain whose cubes lie in `K` lie in `K`. -/
theorem relCycle_inter {S K : Set (Fin 𝔇.N → ℂ)} {X : Chain q 𝔇.N} (hX : RelCycle q X S)
    (hXK : ∀ c ∈ X.support, ∀ x ∈ cube q, c x ∈ K) : RelCycle q X (S ∩ K) := by
  cases q with
  | zero => trivial
  | succ p =>
    intro c' hc'
    refine ⟨(hX c' hc').1, fun x hx => ⟨(hX c' hc').2 x hx, ?_⟩⟩
    obtain ⟨c, hc, i, b, rfl⟩ := mem_support_bdry hc'
    exact hXK c hc _ (insertNth_mem_cube i (ev_mem b) hx)

/-- **The homotopy `t ↦ I₁.φ(α t) ∘ I₂.φ(β t)`** carries `F_{s₀}` into `F_{s'}` when
`α t + β t - s₀ = s'`; so the two ends push a smooth relative cycle to homologous ones. -/
theorem homCF_isoComp {K₁ K₂ : Set (Fin 𝔇.N → ℂ)} (I₁ : Iso 𝔇 s₀ ρ K₁) (I₂ : Iso 𝔇 s₀ ρ K₂)
    (hρ : 0 < ρ) {α β : ℝ → ℂ} (hα : ContDiff ℝ (⊤ : ℕ∞) α) (hβ : ContDiff ℝ (⊤ : ℕ∞) β)
    (hαb : ∀ t ∈ Icc (0 : ℝ) 1, α t ∈ ball s₀ ρ) (hβb : ∀ t ∈ Icc (0 : ℝ) 1, β t ∈ ball s₀ ρ)
    {s' : ℂ} (hs' : ∀ t ∈ Icc (0 : ℝ) 1, β t + (α t - s₀) = s')
    (hK : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ K₂, I₂.φ (β t) y ∈ K₁)
    {X : Chain q 𝔇.N} (hX : X ∈ CRelF 𝔇 q s₀) (hXK : ∀ c ∈ X.support, ∀ x ∈ cube q, c x ∈ K₂) :
    HomCF 𝔇 (𝔇.F s') (𝔇.D ∩ 𝔇.F s')
      (TrivChains.push (fun y => I₁.φ (α 0) (I₂.φ (β 0) y)) X)
      (TrivChains.push (fun y => I₁.φ (α 1) (I₂.φ (β 1) y)) X) := by
  set H : ℝ → (Fin 𝔇.N → ℂ) → (Fin 𝔇.N → ℂ) := fun t y => I₁.φ (α t) (I₂.φ (β t) y) with hH
  have hHs : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 𝔇.N → ℂ) => H p.1 p.2) := by
    have h2 : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 𝔇.N → ℂ) => I₂.φ (β p.1) p.2) :=
      I₂.smooth.comp ((hβ.comp contDiff_fst).prodMk contDiff_snd)
    exact I₁.smooth.comp ((hα.comp contDiff_fst).prodMk h2)
  have hXS : SuppIn X (𝔇.F s₀ ∩ K₂) := fun c hc =>
    ⟨(hX.1 c hc).1, fun x hx => ⟨(hX.1 c hc).2 x hx, hXK c hc x hx⟩⟩
  have hmapF : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ 𝔇.F s₀ ∩ K₂, H t y ∈ 𝔇.F s' := fun t ht y hy => by
    have h1 := iso_mapsF I₂ hρ (hβb t ht) (mem_ball_self hρ) hy.2 hy.1
    rw [add_sub_cancel] at h1
    have h2 := iso_mapsF I₁ hρ (hαb t ht) (hβb t ht) (hK t ht y hy.2) h1
    rwa [hs' t ht] at h2
  have hXr : RelCycle q X (𝔇.D ∩ 𝔇.F s₀ ∩ K₂) := relCycle_inter hX.2 hXK
  have hmapD : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ 𝔇.D ∩ 𝔇.F s₀ ∩ K₂, H t y ∈ 𝔇.D ∩ 𝔇.F s' :=
    fun t ht y hy => ⟨I₁.memD _ (hαb t ht) _ (hK t ht y hy.2)
      (I₂.memD _ (hβb t ht) y hy.2 hy.1.1), hmapF t ht y ⟨hy.1.2, hy.2⟩⟩
  exact homCF_homotopy_smooth hXS hXr hHs hmapF hmapD

/-- **Independence of the trivialisation**: two isotopies at `s₀` push a smooth relative cycle
to homologous relative cycles of `F_a`. -/
theorem homCF_twoIso {K K' : Set (Fin 𝔇.N → ℂ)} (I : Iso 𝔇 s₀ ρ K) (I' : Iso 𝔇 s₀ ρ K')
    (hρ : 0 < ρ) {a : ℂ} (ha : a ∈ ball s₀ ρ)
    (hK : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ K', I'.φ (seg s₀ a t) y ∈ K)
    {X : Chain q 𝔇.N} (hX : X ∈ CRelF 𝔇 q s₀) (hXK : ∀ c ∈ X.support, ∀ x ∈ cube q, c x ∈ K') :
    HomCF 𝔇 (𝔇.F a) (𝔇.D ∩ 𝔇.F a) (TrivChains.push (I.φ a) X)
      (TrivChains.push (I'.φ a) X) := by
  have h := homCF_isoComp I I' hρ (α := fun t => seg s₀ a (1 - t)) (β := seg s₀ a)
    ((contDiff_seg s₀ a).comp (contDiff_const.sub contDiff_id)) (contDiff_seg s₀ a)
    (fun t ht => seg_mem_ball ha ⟨by linarith [ht.2], by linarith [ht.1]⟩)
    (fun t ht => seg_mem_ball ha ht) (s' := a) (fun t _ => by simp only [seg]; push_cast; ring)
    hK hX hXK
  have e0 : (fun y => I.φ (seg s₀ a (1 - 0)) (I'.φ (seg s₀ a 0) y)) = I.φ a := by
    funext y; simp [seg, I'.init]
  have e1 : (fun y => I.φ (seg s₀ a (1 - 1)) (I'.φ (seg s₀ a 1) y)) = I'.φ a := by
    funext y; simp [seg, I.init]
  rw [e0, e1] at h
  exact h

/-- **The inverse of a push-forward**: if two pushed relative cycles are homologous in `F_a`
(within a compact set on which the trivialisation at `s₀` is controlled), the cycles are
homologous in `F_{s₀}`. -/
theorem homCF_pull {K K₁ : Set (Fin 𝔇.N → ℂ)} (I : Iso 𝔇 s₀ ρ K) (J : Iso 𝔇 s₀ ρ K₁)
    (hJf : IsoFace J) (hρ : 0 < ρ) {a : ℂ} (ha : a ∈ ball s₀ ρ)
    (hK : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ K, I.φ (seg s₀ a t) y ∈ K₁)
    {X Y : Chain q 𝔇.N} (hX : X ∈ CRelF 𝔇 q s₀) (hXK : ∀ c ∈ X.support, ∀ x ∈ cube q, c x ∈ K)
    (hY : Y ∈ CRelF 𝔇 q s₀) (hYK : ∀ c ∈ Y.support, ∀ x ∈ cube q, c x ∈ K)
    (h : HomCF 𝔇 (𝔇.F a ∩ K₁) (𝔇.D ∩ 𝔇.F a ∩ K₁) (TrivChains.push (I.φ a) X)
      (TrivChains.push (I.φ a) Y)) :
    HomCF 𝔇 (𝔇.F s₀) (𝔇.D ∩ 𝔇.F s₀) X Y := by
  set a' : ℂ := s₀ - (a - s₀) with ha'
  have ha'b : a' ∈ ball s₀ ρ := by
    rw [mem_ball, dist_eq_norm, ha', show s₀ - (a - s₀) - s₀ = -(a - s₀) by ring, norm_neg,
      ← dist_eq_norm]
    exact ha
  -- push the homology back by `J.φ a'`
  have hFa : ∀ y ∈ 𝔇.F a ∩ K₁, J.φ a' y ∈ 𝔇.F s₀ := fun y hy => by
    have := iso_mapsF J hρ ha'b ha hy.2 hy.1
    rwa [show a + (a' - s₀) = s₀ by rw [ha']; ring] at this
  have h2 := h.push (S' := 𝔇.F s₀) (T' := 𝔇.D ∩ 𝔇.F s₀) (contDiff_slice J.smooth a')
    (fun y hy => ⟨hy.1.2, hy.2⟩) hFa
    (fun y hy => ⟨J.memD _ ha'b y hy.2 hy.1.1, hFa y ⟨hy.1.2, hy.2⟩⟩) fun y hy => hJf _ ha'b y hy.2
  rw [push_comp, push_comp] at h2
  -- the homotopy `J.φ(s₀ - t(a - s₀)) ∘ I.φ(s₀ + t(a - s₀))` from the identity
  have hH : ∀ {Z : Chain q 𝔇.N}, Z ∈ CRelF 𝔇 q s₀ → (∀ c ∈ Z.support, ∀ x ∈ cube q, c x ∈ K) →
      HomCF 𝔇 (𝔇.F s₀) (𝔇.D ∩ 𝔇.F s₀) Z (TrivChains.push (J.φ a' ∘ I.φ a) Z) := by
    intro Z hZ hZK
    have h := homCF_isoComp J I hρ (α := seg s₀ a') (β := seg s₀ a) (contDiff_seg s₀ a')
      (contDiff_seg s₀ a) (fun t ht => seg_mem_ball ha'b ht) (fun t ht => seg_mem_ball ha ht)
      (s' := s₀) (fun t _ => by simp only [seg, ha']; ring) hK hZ hZK
    have e0 : (fun y => J.φ (seg s₀ a' 0) (I.φ (seg s₀ a 0) y)) = id := by
      funext y; simp [seg, I.init, J.init]
    have e1 : (fun y => J.φ (seg s₀ a' 1) (I.φ (seg s₀ a 1) y)) = J.φ a' ∘ I.φ a := by
      funext y; simp [seg]
    rw [e0, e1, push_id] at h
    exact h
  exact (hH hX hXK).trans (h2.trans (hH hY hYK).symm)

end FormTransport

end SemialgMoments.ArithVar.VarN
