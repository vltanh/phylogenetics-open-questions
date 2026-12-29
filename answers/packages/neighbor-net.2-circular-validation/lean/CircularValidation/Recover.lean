module

public import CircularValidation.Joint

set_option autoImplicit false

@[expose] public section

namespace CircularValidation
noncomputable section
open Finset
open scoped Classical

variable {n : ℕ} {d o f : Distance n} {p q u v : Chord n} {x y a b c e : Fin n}
  {ε η : ℝ} {t : Quartet n} {w z : Chord n → ℝ}


lemma pos_detect {x y a : ℝ} (k : |y-x| ≤ a) (e : 0 < x → 2*a < x) : a < y ↔ 0 < x := by
  constructor
  · intro d; linarith [abs_le.mp k]
  · intro d;linarith [e d,abs_le.mp k]

lemma exact_bound (o g : Distance n) (a : fitting o g) (e : 0 ≤ ε) :
    fitRadius ε o g (g-o) = fitThreshold n ε := by
  rw [fitRadius,(Proof.dual_certificate _ _ a).2.2,Real.sqrt_zero,add_zero,
    Real.sqrt_mul (Nat.cast_nonneg _),Real.sqrt_sq e,fitThreshold]
  ring

lemma sign_scale {x c : ℝ} (h : 0 ≤ c) :
    ∃ r > 0, ∀ t, 0 < t → t ≤ r → 0 < x → 2 * (c*t) < x := by
  by_cases g : 0 < x
  · have d : 0 < 2*c+1 := by linarith
    refine ⟨x/(2*c+1),div_pos g d,fun t p q _ => ?_⟩
    linarith [(le_div_iff₀ d).mp q]
  exact ⟨1,zero_lt_one,fun _ _ _ e => (g e).elim⟩

lemma fit_recover (b : isDissimilarity d) :
    ∃ t > 0, ∀ ε, 0 < ε → ε ≤ t → ∀ o, isDissimilarity o → within ε o d →
      ∀ σ f g z, fitting (inOrder σ d) f → circular g → dualFeasible z →
        dualGap (inOrder σ o) g z ≤ ε^2 → ∀ p ∈ chords n,
        fitRadius ε (inOrder σ o) g z < coefficient g p ↔ 0 < coefficient f p := by
  have h (x : Order n × Chord n) : ∃ t > 0, ∀ y, 0 < y → y ≤ t → ∀ f,
      fitting (inOrder x.1 d) f → 0 < coefficient f x.2 → 2*((2 + Real.sqrt (chords n).card / 2)*y) < coefficient f x.2 := by
    obtain ⟨f,k⟩ := Proof.fit_exists _ (b.reindex x.1)
    obtain ⟨r,u,v⟩ := sign_scale (x := coefficient f x.2)
      (show 0 ≤ (2+Real.sqrt (chords n).card/2) from by positivity)
    refine ⟨r,u,fun y p g F e => ?_⟩
    rw [← (Proof.fit_stability _ _ _ _ k e).2 rfl]
    exact v y p g
  obtain ⟨r,k,m⟩ := common _ h
  refine ⟨r,k,?_⟩
  intro ε j t o y e σ f g z u l a h p i
  have bnd := Proof.trial_interval _ _ _ _ _ _ (e.reindex σ) (b.reindex σ) (y.reindex σ)
    u l a p i
  refine pos_detect bnd (fun p' => ?_)
  have q := m (σ,p) f u p'
  have v := mul_le_mul_of_nonneg_left t (show 0 ≤ (2+Real.sqrt (chords n).card/2) by positivity)
  change 2*((2 + Real.sqrt (chords n).card/2)*r) < coefficient f p at q
  rw [fitRadius,Real.sqrt_mul (Nat.cast_nonneg _),Real.sqrt_sq j.le]
  have k := Real.sqrt_le_sqrt h
  rw [Real.sqrt_sq j.le] at k
  linarith

lemma iso_recover (d : Distance n) :
    ∃ t > 0, ∀ ε, 0 < ε → ε ≤ t → ∀ o, within ε o d → ∀ B, properSide B →
      (2*ε < isolation o B ↔ 0 < isolation d B) := by
  have h (B : Fin n → Prop) := sign_scale (x := isolation d B) (c := 2) (by norm_num)
  obtain ⟨r,k,m⟩ := common _ h
  refine ⟨r,k,fun ε _ g o e B u =>
    pos_detect (Proof.isolation_error d o ε e B u (Equiv.refl _)).2 (fun t => ?_)⟩
  linarith [m B t]

lemma order_recover (b : isDissimilarity d) :
    ∃ t > 0, ∀ ε, 0 < ε → ε ≤ t → ∀ o, within ε o d → ∀ σ,
      ¬rejectsOrder ε (inOrder σ o) ↔ circular (inOrder σ d) := by
  have h (x : Order n × Chord n) := sign_scale (x := -coefficient (inOrder x.1 d) x.2)
    (c := 2) (by norm_num)
  obtain ⟨r,k,m⟩ := common _ h
  refine ⟨r,k,fun ε _ g o e σ => ⟨?_,order_sound (e.reindex σ)⟩⟩
  intro z
  rw [(Proof.circular_coordinates _ (b.reindex σ)).2.2]
  intro p l
  by_contra! u
  have y : 2 * (2*r) < -coefficient (inOrder σ d) p := m (σ,p) (neg_pos.mpr u)
  exact z ⟨p,l,by linarith [abs_le.mp (Proof.coordinate_error _ _ _ e σ p)]⟩

lemma tree_recover (d : Distance n) :
    ∃ t > 0, ∀ ε, 0 < ε → ε ≤ t → ∀ o, within ε o d →
      (¬rejectsTree ε o ↔ treeCondition d) := by
  by_cases r : treeCondition d
  · exact ⟨1,zero_lt_one,fun _ _ _ _ e => ⟨fun _ => r,tree_sound e⟩⟩
  by_cases y : fourPoint d
  · have h : ¬ ∀ i j k, d i j ≤ d i k + d k j := fun t => r ⟨y,t⟩
    push Not at h
    obtain ⟨i,j,k,u⟩ := h
    refine ⟨(d i j - (d i k+d k j))/7,by linarith,fun _ _ a o e =>
      ⟨fun m => (m (.inr ⟨i,j,k,?_⟩)).elim,tree_sound e⟩⟩
    linarith [abs_le.mp (e i j),abs_le.mp (e i k),abs_le.mp (e k j)]
  unfold fourPoint at y
  push Not at y
  obtain ⟨q,z,u⟩ := y
  have g := (gap_nn d q).lt_of_ne u.symm
  refine ⟨gap d q / 9,by linarith,fun _ _ a o e =>
    ⟨fun m => (m (.inl ⟨q,z,?_⟩)).elim,tree_sound e⟩⟩
  linarith [abs_le.mp (Proof.quartet_gap_error _ _ _ e q)]

lemma crossing_recover (hn : 4 ≤ n) (d : Distance n) :
    ∃ t > 0, ∀ ε, 0 < ε → ε ≤ t → ∀ o, within ε o d →
      ¬fourPoint d → ∀ σ, circular (inOrder σ d) → ∀ p q,
        strongestPair (coefficient (inOrder σ o)) p q →
        4*ε < gap (inOrder σ o) (witness p q) := by
  by_cases y : fourPoint d
  · exact ⟨1,zero_lt_one,fun _ _ _ _ _ t => (t y).elim⟩
  by_cases a : ∃ σ, circular (inOrder σ d)
  · obtain ⟨r,u,t⟩ := Proof.circular_consistency_radius hn d y a
    refine ⟨r,u,fun ε _ h o e _ σ s p q k =>
      lt_of_le_of_lt ?_ (t o (e.mono h) σ s p q k)⟩
    exact mul_le_mul_of_nonneg_left h (by norm_num)
  exact ⟨1,zero_lt_one,fun _ _ _ _ _ _ σ u => (a ⟨σ,u⟩).elim⟩

/-- `thm:recovery` A uniform radius gives correct order and tree decisions and recovers intrinsic and projected supports. -/
theorem Proof.support_recovery {n : ℕ} (hn : 4 ≤ n) (d : Distance n) (b : isDissimilarity d) :
    ∃ t > 0, ∀ ε, 0 < ε → ε ≤ t → ∀ o, isDissimilarity o → within ε o d → recovered ε d o := by
  obtain ⟨p,y,h⟩ := fit_recover b
  obtain ⟨q,z,k⟩ := iso_recover d
  obtain ⟨u,j,l⟩ := order_recover b
  obtain ⟨v,m,g⟩ := tree_recover d
  obtain ⟨r,i,f⟩ := crossing_recover hn d
  refine ⟨min p (min q (min u (min v r))),by positivity,?_⟩
  intro ε a t o c e
  simp only [le_min_iff] at t
  obtain ⟨w,x,s,b,d⟩ := t
  refine ⟨l _ a s o e,g _ a b o e,k _ a x o e,?_,h _ a w o c e,f _ a d o e⟩
  intro σ v' r' m t p j
  obtain ⟨y,z⟩ := (Proof.dual_certificate _ _ t).2
  have u := h _ a w o c e σ v' r' _ m t.1 y (by rw [z];positivity) p j
  rwa [exact_bound _ _ t a.le] at u

open Filter Topology MeasureTheory

/-- `thm:limit` Shrinking simultaneous bands with vanishing failure give consistency for the whole report. -/
theorem Proof.consistent {n : ℕ} (hn : 4 ≤ n) (d : Distance n) (b : isDissimilarity d)
    {Ω : ℕ → Type} [∀ j, MeasurableSpace (Ω j)] (μ : ∀ j, Measure (Ω j))
    (o : ∀ j, Ω j → Distance n) (c : ∀ j x, isDissimilarity (o j x))
    (ε : ℕ → ℝ) (e : ∀ᶠ j in atTop, 0 < ε j) (s : Tendsto ε atTop (𝓝 0))
    (t : Tendsto (fun j => μ j {x | ¬within (ε j) (o j x) d}) atTop (𝓝 0)) :
    Tendsto (fun j => μ j {x | ¬recovered (ε j) d (o j x)}) atTop (𝓝 0) := by
  obtain ⟨r,u,k⟩ := Proof.support_recovery hn d b
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds t
  · exact Eventually.of_forall fun _ => bot_le
  filter_upwards [e,s.eventually (gt_mem_nhds u)] with j a l
  apply measure_mono
  exact fun x g h => g (k _ a (le_of_lt l) _ (c j x) h)

end
end CircularValidation
