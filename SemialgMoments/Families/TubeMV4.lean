module

public import SemialgMoments.Families.TubeMV3

/-!
# The tube argument, IV: chain lemmas

* `teq_of_prism`: a homotopy `H` from the identity whose track avoids `F_s` (and preserves `D`)
  gives `V ~ H(∂V)` once the end `H₁ V` is period-null.
* `perNull_push_fibre`: chains pushed into one regular fibre are period-null.
* `perNull_prism_const`: prisms of constant homotopies (degenerate cubes) are period-null.
* `relCycle_of_split`: a relative cycle splits into relative cycles along disjoint regions.
-/

@[expose] public section
noncomputable section

open Set Filter Topology Metric Complex

namespace SemialgMoments.ArithVar.VarN.TubeOps

open CubeDatum TrivChains LerayCalc

variable {𝔇 : CubeDatum} {s : ℂ}

theorem mem_support_push {q N : ℕ} {f : (Fin N → ℂ) → (Fin N → ℂ)} {Z : Chain q N}
    {c' : Cub q N} (h : c' ∈ (push f Z).support) : ∃ c ∈ Z.support, c' = f ∘ c := by
  classical
  obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support h)
  exact ⟨c, hc, rfl⟩

theorem prism_comp_push {p N : ℕ} (H : ℝ → (Fin N → ℂ) → Fin N → ℂ) (f : (Fin N → ℂ) → Fin N → ℂ)
    (Z : Chain p N) : prism (fun σ y => H σ (f y)) Z = prism H (push f Z) := by
  induction Z using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single c n => rw [prism_single, push_single, prism_single]; rfl

theorem mem_cube_of_oCube {n : ℕ} {x : Fin n → ℝ} (hx : x ∈ LerayTube.oCube n) :
    ∀ᶠ x' in 𝓝 x, x' ∈ cube n :=
  Filter.mem_of_superset ((LerayTube.isOpen_oCube n).mem_nhds hx) (LerayTube.oCube_subset n)

/-- **Pushes into one regular fibre are period-null.** -/
theorem perNull_push_fibre (S : TubeSetup 𝔇 s) {Z : Chain (𝔇.q + 1) 𝔇.N}
    {f : (Fin 𝔇.N → ℂ) → Fin 𝔇.N → ℂ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hZ : ∀ c ∈ Z.support, ContDiff ℝ (⊤ : ℕ∞) c) {a : ℂ} (ha : dist a s ≤ S.r)
    (h : ∀ c ∈ Z.support, ∀ x ∈ cube (𝔇.q + 1), f (c x) ∈ 𝔇.F a) : PerNull 𝔇 s (push f Z) := by
  refine perNull_of_dens (Eventually.of_forall fun s' c' hc' x hx => ?_)
  obtain ⟨c, hc, rfl⟩ := mem_support_push hc'
  have hev := mem_cube_of_oCube hx
  have hx' := LerayTube.oCube_subset _ hx
  refine perDens_eq_zero_of_fibre (a := a) ((hf.comp (hZ c hc)).differentiable (by simp) x)
    (hev.mono fun x' h' => (h c hc x' h').1) (hev.mono fun x' h' => (h c hc x' h').2) ?_ s'
  refine S.reg _ (h c hc x hx').1 ?_
  show dist (MvPolynomial.eval (f (c x)) 𝔇.U) s ≤ S.r
  rw [(h c hc x hx').2]; exact ha

/-- **Degenerate prisms are period-null.** -/
theorem perNull_prism_const {J : Chain 𝔇.q 𝔇.N} (hJ : ∀ c ∈ J.support, ContDiff ℝ (⊤ : ℕ∞) c)
    (g : (Fin 𝔇.N → ℂ) → Fin 𝔇.N → ℂ) (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
    PerNull 𝔇 s (prism (fun _ => g) J) := by
  refine perNull_of_dens (Eventually.of_forall fun s' c' hc' x _ => ?_)
  obtain ⟨c, hc, rfl⟩ := mem_support_prism hc'
  have htail : ContDiff ℝ (⊤ : ℕ∞) fun v : Fin (𝔇.q + 1) → ℝ => Fin.tail v := by
    unfold Fin.tail; exact contDiff_pi.2 fun i => contDiff_apply ℝ ℝ i.succ
  have hd : DifferentiableAt ℝ (prismCube (fun _ => g) c) x :=
    ((hg.comp (hJ c hc)).comp htail).differentiable (by simp) x
  refine perDens_eq_zero_of_fderiv 0 ?_ hd s'
  have e : prismCube (fun _ => g) c = (g ∘ c) ∘ fun v : Fin (𝔇.q + 1) → ℝ => Fin.tail v := rfl
  rw [e, fderiv_comp x ((hg.comp (hJ c hc)).differentiable (by simp) _)
    (htail.differentiable (by simp) x)]
  have : fderiv ℝ (fun v : Fin (𝔇.q + 1) → ℝ => Fin.tail v) x (Pi.single 0 1) = 0 := by
    have hl : (fun v : Fin (𝔇.q + 1) → ℝ => Fin.tail v) =
        ⇑(ContinuousLinearMap.pi fun i : Fin 𝔇.q =>
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (𝔇.q + 1) => ℝ) i.succ) := by
      funext v; rfl
    rw [hl, ContinuousLinearMap.fderiv]
    funext i
    simp [Pi.single_apply, Fin.succ_ne_zero]
  simp [this]

/-- **The prism step.** -/
theorem teq_of_prism {V : Chain (𝔇.q + 1) 𝔇.N} (hV : ∀ c ∈ V.support, ContDiff ℝ (⊤ : ℕ∞) c)
    {H : ℝ → (Fin 𝔇.N → ℂ) → Fin 𝔇.N → ℂ}
    (hH : ContDiff ℝ (⊤ : ℕ∞) fun w : ℝ × (Fin 𝔇.N → ℂ) => H w.1 w.2) (h0 : H 0 = _root_.id)
    (hgood : ∀ c ∈ V.support, ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ cube (𝔇.q + 1),
      TubeOps.Good s (H t (c x)) (c x))
    (h1 : PerNull 𝔇 s (push (H 1) V)) : TEq 𝔇 s V (prism H (bdry V)) := by
  have hb := bdry_prism H V
  rw [h0] at hb
  have hid : push (_root_.id : (Fin 𝔇.N → ℂ) → Fin 𝔇.N → ℂ) V = V := Finsupp.mapDomain_id
  rw [hid] at hb
  refine ⟨prism H V, 0, push (H 1) V, suppIn_prism hH hV fun c hc t ht x hx =>
    ⟨(hgood c hc t ht x hx).1, fun hF => (hgood c hc t ht x hx).2.2 hF.2⟩,
    LineLS.suppIn_zero _, h1, ?_⟩
  rw [hb]; abel

theorem suppIn_prism_D {p : ℕ} {Z : Chain p 𝔇.N} (hZ : SuppIn Z 𝔇.D)
    {H : ℝ → (Fin 𝔇.N → ℂ) → Fin 𝔇.N → ℂ}
    (hH : ContDiff ℝ (⊤ : ℕ∞) fun w : ℝ × (Fin 𝔇.N → ℂ) => H w.1 w.2)
    (hgood : ∀ c ∈ Z.support, ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ cube p,
      TubeOps.Good s (H t (c x)) (c x)) : SuppIn (prism H Z) 𝔇.D :=
  suppIn_prism hH (fun c hc => (hZ c hc).1) fun c hc t ht x hx =>
    (hgood c hc t ht x hx).2.1 ((hZ c hc).2 x hx)

theorem zero_mem_cube (n : ℕ) : (0 : Fin n → ℝ) ∈ cube n :=
  ⟨fun _ => le_rfl, fun _ => zero_le_one⟩

/-- **Splitting a relative cycle along disjoint regions.** -/
theorem relCycle_of_split {n N : ℕ} {J J₁ J₂ : Chain n N} {T : Set (Fin N → ℂ)}
    (hJ : RelCycle n J T) (hsplit : J = J₁ + J₂) (P₁ P₂ : (Fin N → ℂ) → Prop)
    (h₁ : ∀ c ∈ J₁.support, ∀ x ∈ cube n, P₁ (c x)) (h₂ : ∀ c ∈ J₂.support, ∀ x ∈ cube n, P₂ (c x))
    (hdisj : ∀ y, P₁ y → P₂ y → False) : RelCycle n J₁ T := by
  cases n with
  | zero => trivial
  | succ m =>
    show SuppIn (bdry J₁) T
    intro c' hc'
    by_cases hJc : c' ∈ (bdry J).support
    · exact hJ c' hJc
    · exfalso
      have h0 : (bdry J) c' = 0 := Finsupp.notMem_support_iff.1 hJc
      rw [hsplit, map_add, Finsupp.add_apply] at h0
      have hc2 : c' ∈ (bdry J₂).support := by
        rw [Finsupp.mem_support_iff] at hc' ⊢
        intro h; apply hc'; rw [h, add_zero] at h0; exact h0
      obtain ⟨c₁, hc₁, i₁, b₁, rfl⟩ := mem_support_bdry hc'
      obtain ⟨c₂, hc₂, i₂, b₂, he⟩ := mem_support_bdry hc2
      obtain ⟨x₁, hx₁, e₁⟩ := mem_image_of_face (c := c₁) (i := i₁) (b := b₁) (zero_mem_cube m)
      have hP₁ := h₁ c₁ hc₁ x₁ hx₁
      have : face i₁ (ev b₁) c₁ 0 = face i₂ (ev b₂) c₂ 0 := by rw [he]
      obtain ⟨x₂, hx₂, e₂⟩ := mem_image_of_face (c := c₂) (i := i₂) (b := b₂) (zero_mem_cube m)
      have hP₂ := h₂ c₂ hc₂ x₂ hx₂
      rw [← e₁, this, e₂] at hP₁
      exact hdisj _ hP₁ hP₂

/-- Faces of cubes in `S` lie in `S`. -/
theorem suppIn_bdry_of {m N : ℕ} {Z : Chain (m + 1) N} {T : Set (Fin N → ℂ)} (hZ : SuppIn Z T) :
    SuppIn (bdry Z) T := by
  intro c' hc'
  obtain ⟨c, hc, i, b, rfl⟩ := mem_support_bdry hc'
  refine ⟨contDiff_face (hZ c hc).1 i _, fun x hx => ?_⟩
  obtain ⟨x', hx', e⟩ := mem_image_of_face (c := c) (i := i) (b := b) hx
  rw [e]; exact (hZ c hc).2 x' hx'

open scoped Classical in
/-- The part of a boundary off a set `T` is a relative cycle of `T`. -/
theorem relCycle_filter_bdry {n N : ℕ} {V : Chain (n + 1) N} {T : Set (Fin N → ℂ)}
    (hV : ∀ c ∈ V.support, ContDiff ℝ (⊤ : ℕ∞) c) :
    RelCycle n ((bdry V).filter fun c => ¬ ∀ x ∈ cube n, c x ∈ T) T := by
  classical
  cases n with
  | zero => trivial
  | succ m =>
    show SuppIn (bdry _) T
    have hs : (bdry V).filter (fun c => ¬ ∀ x ∈ cube (m + 1), c x ∈ T) =
        bdry V - (bdry V).filter (fun c => ∀ x ∈ cube (m + 1), c x ∈ T) := by
      rw [eq_sub_iff_add_eq]
      exact (add_comm _ _).trans (Finsupp.filter_add_filter_not _ _)
    rw [hs, map_sub, bdry_bdry, zero_sub]
    refine suppIn_neg' (suppIn_bdry_of fun c hc => ?_)
    rw [Finsupp.support_filter, Finset.mem_filter] at hc
    obtain ⟨c₀, hc₀, i, b, rfl⟩ := mem_support_bdry hc.1
    exact ⟨contDiff_face (hV c₀ hc₀) i _, hc.2⟩

theorem relCycle_push {n : ℕ} {X : Chain n 𝔇.N} {T T' : Set (Fin 𝔇.N → ℂ)}
    (hX : RelCycle n X T) {f : (Fin 𝔇.N → ℂ) → Fin 𝔇.N → ℂ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hT : ∀ y ∈ T, f y ∈ T') : RelCycle n (push f X) T' := by
  cases n with
  | zero => trivial
  | succ m =>
    show SuppIn (bdry (push f X)) T'
    rw [← push_bdry]
    exact TrivHyp.suppIn_push hX hf hT

end SemialgMoments.ArithVar.VarN.TubeOps
