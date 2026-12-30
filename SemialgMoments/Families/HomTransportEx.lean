module

public import SemialgMoments.Families.HomTransport

/-!
# Existence of transport along paths

**`exists_transport`**: if the triples `(Y, D, F_s)` are locally trivial off `E` (isotopies on
compacta, as in `LocTrivHyp`), then every class `κ ∈ Λ_{s_0}` has a transport `κ_τ` along every
path `s_τ` in `ℂ ∖ E`.
-/

open Filter Topology Metric Set unitInterval

@[expose] public section
noncomputable section

namespace SemialgMoments.ArithVar.VarN

namespace HomTransport

open CubeDatum TrivChains TrivHyp Monodromy

variable (𝔇 : CubeDatum)

/-- Local triviality of `(Y, D, F_s)` over `ℂ ∖ E`, on compacta. -/
def LocTrivOff (E : Set ℂ) : Prop :=
  ∀ s₀ ∉ E, ∃ r > 0, ∀ K : Set (Fin 𝔇.N → ℂ), IsCompact K → K ⊆ 𝔇.Y →
    ∃ φ : ℂ → (Fin 𝔇.N → ℂ) → (Fin 𝔇.N → ℂ),
      ContDiff ℝ (⊤ : ℕ∞) (fun p : ℂ × (Fin 𝔇.N → ℂ) => φ p.1 p.2) ∧ φ s₀ = id ∧
      ∀ a ∈ ball s₀ r, ∀ y ∈ K, φ a y ∈ 𝔇.Y ∧ (y ∈ 𝔇.D → φ a y ∈ 𝔇.D) ∧
        ∀ u ∈ ball s₀ r,
          (MvPolynomial.eval (φ a y) 𝔇.U = u + (a - s₀) ↔ MvPolynomial.eval y 𝔇.U = u)

/-- The local statement behind the transport: on the half ball, a relative cycle spreads to a
family of relative cycles, locally constant in homology. -/
def LocalSpread (c : ℂ) (ρ : ℝ) : Prop :=
  ∀ s ∈ ball c ρ, ∀ Z ∈ CRel 𝔇 s, ∃ G : ℂ → Chain (𝔇.q + 1) 𝔇.N, G s = Z ∧
    ∀ s' ∈ ball c ρ, ∀ᶠ s'' in 𝓝 s', G s' ∈ CRel 𝔇 s'' ∧ G s'' ∈ CRel 𝔇 s'' ∧
      G s'' - G s' ∈ BRel 𝔇 s''

theorem localSpread {E : Set ℂ} (hT : LocTrivOff 𝔇 E) {c : ℂ} (hc : c ∉ E) :
    ∃ r > 0, LocalSpread 𝔇 c (r / 2) := by
  obtain ⟨r, hr, hK⟩ := hT c hc
  refine ⟨r, hr, fun s hs Z hZ => ?_⟩
  have hZs : ∀ c' ∈ Z.support, ContDiff ℝ (⊤ : ℕ∞) c' := fun c' hc' => (hZ.1 c' hc').1
  set K := swept Z with hKdef
  have hKY : K ⊆ 𝔇.Y := fun y hy => (swept_sub hZ.1 hy).1
  obtain ⟨φ, hsm, hinit, hprop⟩ := hK K (isCompact_swept hZs) hKY
  let Is : Iso 𝔇 c r K := ⟨φ, hsm, hinit, fun a ha y hy => (hprop a ha y hy).1,
    fun a ha y hy => (hprop a ha y hy).2.1, fun a ha y hy => (hprop a ha y hy).2.2⟩
  obtain ⟨δ, hδ, hav⟩ := exists_avoid hZs 𝔇.U fun y hy => (swept_sub hZ.1 hy).2
  set S : Set (Fin 𝔇.N → ℂ) := {y | y ∈ K ∧ ∀ u ∈ ball s δ, MvPolynomial.eval y 𝔇.U ≠ u}
    with hSdef
  have hZS : SuppIn Z S := fun c' hc' =>
    ⟨hZs c' hc', fun x hx => ⟨mem_swept hc' hx, hav _ (mem_swept hc' hx)⟩⟩
  have hbdS : SuppIn (bdry Z) (S ∩ 𝔇.D) := fun c' hc' =>
    ⟨(hZ.2 c' hc').1, fun x hx =>
      ⟨⟨bdry_mem_swept hc' hx, hav _ (bdry_mem_swept hc' hx)⟩, ((hZ.2 c' hc').2 x hx).1⟩⟩
  have hsr : dist s c < r / 2 := hs
  set a : ℂ → ℂ := fun x => x - s + c with hadef
  have ha : ∀ s' ∈ ball c (r / 2), a s' ∈ ball c r := by
    intro s' hs'
    have h' : dist s' c < r / 2 := hs'
    rw [mem_ball]
    calc dist (a s') c = dist s' s := by simp only [hadef, dist_eq_norm, add_sub_cancel_right]
      _ ≤ dist s' c + dist s c := dist_triangle_right _ _ _
      _ < r := by linarith
  -- the core avoidance estimate
  have core : ∀ s₁ ∈ ball c (r / 2), ∀ s₂ ∈ ball c (r / 2), dist s₂ s₁ < min δ (r / 2) →
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ S,
        MvPolynomial.eval (φ (a s₂ + (t : ℂ) * (a s₁ - a s₂)) y) 𝔇.U ≠ s₂ := by
    intro s₁ hs₁ s₂ hs₂ hd t ht y hy
    have hseg := seg_mem (ha s₂ hs₂) (ha s₁ hs₁) ht
    have hu : s₂ - (a s₂ + (t : ℂ) * (a s₁ - a s₂)) + c = s + (t : ℂ) * (s₂ - s₁) := by
      simp only [hadef]; ring
    have hnorm : ‖(t : ℂ) * (s₂ - s₁)‖ ≤ dist s₂ s₁ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1, ← dist_eq_norm]
      exact mul_le_of_le_one_left dist_nonneg ht.2
    refine Is.avoid hseg hy.1 ?_ ?_
    · rw [hu, mem_ball, dist_eq_norm]
      have : s + (t : ℂ) * (s₂ - s₁) - c = (s - c) + (t : ℂ) * (s₂ - s₁) := by ring
      rw [this]
      calc ‖(s - c) + (t : ℂ) * (s₂ - s₁)‖ ≤ ‖s - c‖ + ‖(t : ℂ) * (s₂ - s₁)‖ := norm_add_le _ _
        _ < r / 2 + r / 2 := by
          rw [← dist_eq_norm]
          have := min_le_right δ (r / 2)
          exact add_lt_add_of_lt_of_le hsr (by linarith)
        _ = r := by ring
    · rw [hu]
      refine hy.2 _ ?_
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
      exact lt_of_le_of_lt hnorm (lt_of_lt_of_le hd (min_le_left _ _))
  have hmin : 0 < min δ (r / 2) := lt_min hδ (half_pos hr)
  refine ⟨fun s' => push (φ (a s')) Z, ?_, fun s' hs' => ?_⟩
  · have has : a s = c := by simp only [hadef]; ring
    simp only [has, hinit, push_id]
  filter_upwards [isOpen_ball.mem_nhds hs', ball_mem_nhds s' hmin] with s'' hs''c hs''
  have hd : dist s'' s' < min δ (r / 2) := hs''
  have hd0 : dist s'' s'' < min δ (r / 2) := by rw [dist_self]; exact hmin
  have hsl := contDiff_slice (𝔇 := 𝔇) hsm
  have e1 : a s'' + ((1 : ℝ) : ℂ) * (a s' - a s'') = a s' := by push_cast; ring
  have e0 : a s'' + ((0 : ℝ) : ℂ) * (a s'' - a s'') = a s'' := by push_cast; ring
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · refine suppIn_push hZS (hsl _) fun y hy => ⟨Is.memY _ (ha s' hs') y hy.1, ?_⟩
    have := core s' hs' s'' hs''c hd 1 h1 y hy
    rwa [e1] at this
  · rw [← push_bdry]
    refine suppIn_push hbdS (hsl _) fun y hy => ⟨Is.memD _ (ha s' hs') y hy.1.1 hy.2, ?_⟩
    have := core s' hs' s'' hs''c hd 1 h1 y hy.1
    rwa [e1] at this
  · refine suppIn_push hZS (hsl _) fun y hy => ⟨Is.memY _ (ha s'' hs''c) y hy.1, ?_⟩
    have := core s'' hs''c s'' hs''c hd0 0 h0 y hy
    rwa [e0] at this
  · rw [← push_bdry]
    refine suppIn_push hbdS (hsl _) fun y hy => ⟨Is.memD _ (ha s'' hs''c) y hy.1.1 hy.2, ?_⟩
    have := core s'' hs''c s'' hs''c hd0 0 h0 y hy.1
    rwa [e0] at this
  · have hH := contDiff_hom (𝔇 := 𝔇) hsm (a s'') (a s')
    have hb := bdry_prism (hom φ (a s'') (a s')) Z
    rw [hom_zero, hom_one] at hb
    refine ⟨prism (hom φ (a s'') (a s')) Z, prism (hom φ (a s'') (a s')) (bdry Z),
      suppIn_prism hZS hH fun t ht y hy =>
        ⟨Is.memY _ (seg_mem (ha s'' hs''c) (ha s' hs') ht) y hy.1,
          core s' hs' s'' hs''c hd t ht y hy⟩,
      suppIn_prism hbdS hH fun t ht y hy =>
        ⟨Is.memD _ (seg_mem (ha s'' hs''c) (ha s' hs') ht) y hy.1.1 hy.2,
          core s' hs' s'' hs''c hd t ht y hy.1⟩, ?_⟩
    rw [hb]; abel

/-- A transport of `Z₀` up to time `τ`, by representatives. -/
def PartT (γ : I → ℂ) (Z₀ : Chain (𝔇.q + 1) 𝔇.N) (τ : I) : Prop :=
  ∃ Zf : I → Chain (𝔇.q + 1) 𝔇.N, Zf 0 = Z₀ ∧ (∀ t ≤ τ, Zf t ∈ CRel 𝔇 (γ t)) ∧
    ∀ t ≤ τ, ∀ᶠ τ' in 𝓝 t, τ' ≤ τ → Zf t ∈ CRel 𝔇 (γ τ') ∧ Zf τ' - Zf t ∈ BRel 𝔇 (γ τ')

theorem PartT.step {γ : I → ℂ} (hγ : Continuous γ) {Z₀ : Chain (𝔇.q + 1) 𝔇.N} {c : ℂ} {ρ : ℝ}
    (hl : LocalSpread 𝔇 c ρ) {τ₁ τ : I} (h12 : τ₁ ≤ τ)
    (hW : ∀ t, τ₁ ≤ t → t ≤ τ → γ t ∈ ball c ρ) (hP : PartT 𝔇 γ Z₀ τ₁) :
    PartT 𝔇 γ Z₀ τ := by
  classical
  obtain ⟨Zf, hF0, hFm, hFl⟩ := hP
  obtain ⟨G, hG1, hGl⟩ := hl (γ τ₁) (hW τ₁ le_rfl h12) (Zf τ₁) (hFm τ₁ le_rfl)
  refine ⟨fun t => if t ≤ τ₁ then Zf t else G (γ t), ?_, fun t ht => ?_, fun t ht => ?_⟩
  · simp only [zero_le, ite_true]; exact hF0
  · by_cases h : t ≤ τ₁
    · simp only [h, ite_true]; exact hFm t h
    · simp only [h, ite_false]
      exact (hGl (γ t) (hW t (le_of_not_ge h) ht)).self_of_nhds.2.1
  · rcases lt_trichotomy t τ₁ with h | h | h
    · filter_upwards [hFl t h.le, eventually_lt_nhds h] with s hs hs1 _
      simp only [hs1.le, h.le, ite_true]
      exact hs hs1.le
    · subst h
      filter_upwards [hFl t le_rfl, (hγ.tendsto t).eventually (hGl (γ t) (hW t le_rfl h12))]
        with s hs hP hsτ
      by_cases h2 : s ≤ t
      · simp only [h2, le_refl, ite_true]; exact hs h2
      · simp only [h2, le_refl, ite_true, ite_false]
        rw [← hG1]
        exact ⟨hP.1, hP.2.2⟩
    · filter_upwards [eventually_gt_nhds h,
        (hγ.tendsto t).eventually (hGl (γ t) (hW t h.le ht))] with s hs1 hP _
      simp only [not_le.2 hs1, not_le.2 h, ite_false]
      exact ⟨hP.1, hP.2.2⟩

/-- **Existence of transport** along every path in `ℂ ∖ E`. -/
theorem exists_transport {E : Set ℂ} (hT : LocTrivOff 𝔇 E) {γ : I → ℂ} (hγ : Continuous γ)
    (hγE : ∀ t, γ t ∉ E) (κ₀ : Lam 𝔇 (γ 0)) :
    ∃ κ : ∀ τ, Lam 𝔇 (γ τ), IsTransport 𝔇 γ κ ∧ κ 0 = κ₀ := by
  obtain ⟨⟨Z₀, h₀⟩, rfl⟩ := QuotientAddGroup.mk_surjective κ₀
  have hgood := fun t : I => localSpread 𝔇 hT (hγE t)
  choose r hr hl using hgood
  obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric (s := (univ : Set I))
    (c := fun t : I => γ ⁻¹' ball (γ t) (r t / 2)) isCompact_univ
    (fun t => isOpen_ball.preimage hγ)
    (fun t _ => mem_iUnion.2 ⟨t, mem_ball_self (half_pos (hr t))⟩)
  have key : ∀ k : ℕ, ∀ τ : I, (τ : ℝ) ≤ k * (δ / 2) → PartT 𝔇 γ Z₀ τ := by
    intro k
    induction k with
    | zero =>
      intro τ hτ
      have hτ0 : τ = 0 := le_antisymm (by exact_mod_cast (by simpa using hτ : (τ : ℝ) ≤ 0)) bot_le
      subst hτ0
      refine ⟨fun _ => Z₀, rfl, fun t ht => ?_, fun t ht => Eventually.of_forall fun s hs => ?_⟩
      · have : t = 0 := le_antisymm ht bot_le
        subst this; exact h₀
      · have : s = 0 := le_antisymm hs bot_le
        subst this
        exact ⟨h₀, by rw [sub_self]; exact (BRel 𝔇 _).zero_mem⟩
    | succ k ih =>
      intro τ hτ
      have hτ1 : max ((τ : ℝ) - δ / 2) 0 ∈ I :=
        ⟨le_max_right _ _, max_le (by linarith [τ.2.2]) zero_le_one⟩
      set τ₁ : I := ⟨max ((τ : ℝ) - δ / 2) 0, hτ1⟩ with hτ₁
      have h1 : (τ₁ : ℝ) ≤ k * (δ / 2) := by
        refine max_le ?_ (by positivity)
        push_cast at hτ; linarith
      have h12 : τ₁ ≤ τ := by
        change (τ₁ : ℝ) ≤ τ
        exact max_le (by linarith) τ.2.1
      obtain ⟨i, hi⟩ := hleb τ (mem_univ _)
      refine PartT.step 𝔇 hγ (hl i) h12 (fun t ht1 ht2 => ?_) (ih τ₁ h1)
      refine hi ?_
      rw [mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt]
      have a1 : (τ₁ : ℝ) ≤ t := ht1
      have a2 : (t : ℝ) ≤ τ := ht2
      have a3 : (τ : ℝ) - δ / 2 ≤ τ₁ := le_max_left _ _
      constructor <;> linarith
  obtain ⟨k, hk⟩ := exists_nat_ge (2 / δ)
  have h1 : ((1 : I) : ℝ) ≤ k * (δ / 2) := by
    have : 2 / δ * (δ / 2) = 1 := by field_simp
    calc ((1 : I) : ℝ) = 2 / δ * (δ / 2) := by rw [this]; rfl
      _ ≤ k * (δ / 2) := by gcongr
  obtain ⟨Zf, hF0, hFm, hFl⟩ := key k 1 h1
  refine ⟨fun τ => cls 𝔇 (Zf τ) (hFm τ le_one'), fun τ₀ => ⟨Zf τ₀, ?_⟩, ?_⟩
  · filter_upwards [hFl τ₀ le_one'] with τ hτ
    obtain ⟨h1, h2⟩ := hτ le_one'
    refine ⟨h1, QuotientAddGroup.eq.2 ?_⟩
    rw [AddSubgroup.mem_addSubgroupOf]
    have := (BRel 𝔇 (γ τ)).neg_mem h2
    simpa [neg_sub, sub_eq_neg_add] using this
  · change cls 𝔇 (Zf 0) _ = cls 𝔇 Z₀ h₀
    congr 2

end HomTransport

end SemialgMoments.ArithVar.VarN
