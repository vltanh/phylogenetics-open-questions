import PPMSubset.ProfileBase

open scoped BigOperators
namespace PPMSubset.Profile
noncomputable section
attribute [local instance] Classical.propDecidable

variable {α β σ : Type*} [Fintype α] [Fintype β]
  [DecidableEq α] [DecidableEq β]

@[simp] theorem twoFreq_embed (u v : σ → ℚ) (t : Option α) (s : σ) :
    twoFreq (α := α) (β := β) u v (embedTop t) s = u s := by
  cases t <;> rfl

theorem two_nonnegative (u v : σ → ℚ) (H : TwoProfiles u v) :
    ∀ x : α ⊕ β, ∀ s, 0 ≤ twoFreq u v (some x) s := by
  intro x s
  cases x with
  | inl a => exact (H.lower_nonnegative s).trans (H.dominates s)
  | inr b => exact H.lower_nonnegative s

/-- A lower-profile vertex cannot parent a higher-profile vertex. -/
theorem top_parent (u v : σ → ℚ) (H : TwoProfiles u v)
    (p : α ⊕ β → Option (α ⊕ β)) (hp : Feasible (twoFreq u v) p) (a : α) :
    embedTop (topPart p a) = p (.inl a) := by
  cases he : p (.inl a) with
  | none => simp [topPart, topProj, embedTop, he]
  | some x =>
    cases x with
    | inl c => simp [topPart, topProj, embedTop, he]
    | inr b =>
      obtain ⟨s, hs⟩ := H.distinct
      have hh := localSC_edge (twoFreq u v) p (two_nonnegative u v H) hp.2 (.inl a) s
      simp only [he, twoFreq] at hh
      exact False.elim (not_le_of_gt hs hh)

/-- Every top-profile parent fiber has at most one child. -/
theorem top_injective (u v : σ → ℚ) (H : TwoProfiles u v)
    (p : α ⊕ β → Option (α ⊕ β)) (hp : Feasible (twoFreq u v) p) :
    Function.Injective (topPart p) := by
  intro a c he
  by_contra hne
  have hpac : p (.inl a) = p (.inl c) :=
    (top_parent u v H p hp a).symm.trans
      ((congrArg (@embedTop α β) he).trans (top_parent u v H p hp c))
  obtain ⟨s, hs⟩ := H.lower_positive
  have hh := localSC_pair (twoFreq u v) p (two_nonnegative u v H) hp.2
    (.inl a) (.inl c) (fun h => hne (Sum.inl.inj h)) hpac s
  rw [← top_parent u v H p hp a] at hh
  have hu : 0 < u s := hs.trans_le (H.dominates s)
  rw [twoFreq_embed] at hh
  change u s + u s ≤ u s at hh
  linarith

/-- Ordinary fibers in a lower-profile component are singleton. -/
theorem bottom_fiber_unique (u v : σ → ℚ) (H : TwoProfiles u v)
    (p : α ⊕ β → Option (α ⊕ β)) (hp : Feasible (twoFreq u v) p)
    (b c d : β) (hb : bottomPart p b = some d) (hc : bottomPart p c = some d) :
    b = c := by
  by_contra hne
  have hbp : p (.inr b) = some (.inr d) := (bottomProj_some_iff _ d).mp hb
  have hcp : p (.inr c) = some (.inr d) := (bottomProj_some_iff _ d).mp hc
  obtain ⟨s, hs⟩ := H.lower_positive
  have hh := localSC_pair (twoFreq u v) p (two_nonnegative u v H) hp.2
    (.inr b) (.inr c) (fun h => hne (Sum.inr.inj h)) (hbp.trans hcp.symm) s
  simp only [hbp, twoFreq] at hh
  linarith

/-- Every lower chain attaches to the unique terminal top vertex. -/
theorem bottom_attaches_terminal (u v : σ → ℚ) (H : TwoProfiles u v)
    (p : α ⊕ β → Option (α ⊕ β)) (hp : Feasible (twoFreq u v) p)
    (b : β) (hb : bottomPart p b = none) :
    p (.inr b) = embedTop (terminal (topPart p)) := by
  have hex : ∃ t : Option α, p (.inr b) = embedTop t := by
    cases he : p (.inr b) with
    | none => exact ⟨none, rfl⟩
    | some x =>
      cases x with
      | inl a => exact ⟨some a, rfl⟩
      | inr c => simp [bottomPart, bottomProj, he] at hb
  obtain ⟨t, ht⟩ := hex
  have hu : ∀ a, topPart p a ≠ t := by
    intro a ha
    have hpa : p (.inl a) = embedTop t := by
      rw [← top_parent u v H p hp a, ha]
    obtain ⟨s, hs⟩ := H.lower_positive
    have hh := localSC_pair (twoFreq u v) p (two_nonnegative u v H) hp.2
      (.inl a) (.inr b) (by simp) (hpa.trans ht.symm) s
    rw [hpa] at hh
    rw [twoFreq_embed] at hh
    change u s + v s ≤ u s at hh
    linarith
  have he := unused_eq_terminal (topPart p) (top_injective u v H p hp) t hu
  simpa [he] using ht

theorem assemble_parts (u v : σ → ℚ) (H : TwoProfiles u v)
    (p : α ⊕ β → Option (α ⊕ β)) (hp : Feasible (twoFreq u v) p) :
    assemble (topPart p) (bottomPart p) = p := by
  funext x
  cases x with
  | inl a => exact top_parent u v H p hp a
  | inr b =>
    cases hb : bottomPart p b with
    | none =>
      simpa only [assemble, hb] using (bottom_attaches_terminal u v H p hp b hb).symm
    | some c =>
      have he : p (.inr b) = some (.inr c) := (bottomProj_some_iff _ c).mp hb
      simpa only [assemble, hb] using he.symm

theorem fiber_const_le (p : α → β) (y : β) (c : ℚ) (hc : 0 ≤ c)
    (hu : ∀ a b, p a = y → p b = y → a = b) :
    (∑ a, if p a = y then c else 0) ≤ c := by
  by_cases he : ∃ a, p a = y
  · obtain ⟨a, ha⟩ := he
    have hi : ∀ b, p b = y ↔ b = a := by
      intro b
      exact ⟨fun hb => hu b a hb ha, fun hb => by simpa only [hb] using ha⟩
    simp [hi]
  · push_neg at he
    simpa [he] using hc

theorem terminal_mass (u v : σ → ℚ) (f : α → Option α) (g : β → Option β)
    (hi : Function.Injective f) (s : σ) :
    (∑ x : α ⊕ β, if assemble f g x = embedTop (terminal f)
      then twoFreq u v (some x) s else 0) = ∑ b ∈ Roots g, v s := by
  rw [Fintype.sum_sum_type]
  have ha : (∑ a : α, if assemble f g (.inl a) = embedTop (terminal f)
      then twoFreq (α := α) (β := β) u v (some (.inl a)) s else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro a ha
    simp [assemble, terminal_unused f hi a]
  rw [ha, zero_add]
  unfold Roots
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro b hb
  cases hg : g b <;> simp [assemble, hg, twoFreq, eq_comm, ne_comm] <;> exact fun he => (embedTop_ne_bottom _ _ he.symm).elim

theorem other_top_mass (u v : σ → ℚ) (f : α → Option α) (g : β → Option β)
    (t : Option α) (ht : t ≠ terminal f) (s : σ) :
    (∑ x : α ⊕ β, if assemble f g x = embedTop t
      then twoFreq u v (some x) s else 0) =
      ∑ a : α, if f a = t then u s else 0 := by
  rw [Fintype.sum_sum_type]
  have hb : (∑ b : β, if assemble f g (.inr b) = embedTop t
      then twoFreq (α := α) (β := β) u v (some (.inr b)) s else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro b hb
    cases hg : g b <;> simp [assemble, hg, ht, Ne.symm ht, ne_comm] <;> exact fun he => (embedTop_ne_bottom _ _ he.symm).elim
  rw [hb, add_zero]
  simp [assemble, twoFreq]

theorem bottom_mass (u v : σ → ℚ) (f : α → Option α) (g : β → Option β)
    (c : β) (s : σ) :
    (∑ x : α ⊕ β, if assemble f g x = some (.inr c)
      then twoFreq u v (some x) s else 0) =
      ∑ b : β, if g b = some c then v s else 0 := by
  rw [Fintype.sum_sum_type]
  have ha : (∑ a : α, if assemble f g (.inl a) = some (.inr c)
      then twoFreq (α := α) (β := β) u v (some (.inl a)) s else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro a ha
    simp [assemble]
  rw [ha, zero_add]
  apply Finset.sum_congr rfl
  intro b hb
  cases hg : g b <;> simp [assemble, hg, twoFreq]

theorem bottom_capacity (u v : σ → ℚ) (H : TwoProfiles u v)
    (p : α ⊕ β → Option (α ⊕ β)) (hp : Feasible (twoFreq u v) p) :
    RootCapacity u v (bottomPart p) := by
  intro s
  have hs : LocalSC (twoFreq u v) (assemble (topPart p) (bottomPart p)) := by
    rw [assemble_parts u v H p hp]
    exact hp.2
  have hh := hs (embedTop (terminal (topPart p))) s
  simpa only [terminal_mass u v _ _ (top_injective u v H p hp),
    twoFreq_embed] using hh

theorem assemble_feasible (u v : σ → ℚ) (H : TwoProfiles u v)
    (f : Chains α) (g : Bundles (β := β) u v) :
    Feasible (twoFreq u v) (assemble f.val g.val) := by
  refine ⟨assemble_rooted f.val g.val f.property.1 g.property.1.1, ?_⟩
  intro t s
  have htop : ∀ z : Option α,
      (∑ x : α ⊕ β, if assemble f.val g.val x = embedTop z
        then twoFreq u v (some x) s else 0) ≤ u s := by
    intro z
    by_cases he : z = terminal f.val
    · rw [he, terminal_mass u v f.val g.val f.property.2]
      exact g.property.2 s
    · rw [other_top_mass u v f.val g.val z he]
      exact fiber_const_le f.val z (u s)
        ((H.lower_nonnegative s).trans (H.dominates s))
        (fun a b ha hb => f.property.2 (ha.trans hb.symm))
  cases t with
  | none => exact htop none
  | some x =>
    cases x with
    | inl a => exact htop (some a)
    | inr b =>
      rw [bottom_mass u v f.val g.val b]
      exact fiber_const_le g.val (some b) (v s) (H.lower_nonnegative s)
        (fun c d hc hd => g.property.1.2 c d b hc hd)

def splitTwo (u v : σ → ℚ) (H : TwoProfiles u v)
    (p : Trees (α := α ⊕ β) (twoFreq u v)) : Chains α × Bundles (β := β) u v :=
  ⟨⟨topPart p.val, top_rooted p.val p.property.1, top_injective u v H p.val p.property⟩,
   ⟨bottomPart p.val,
    ⟨bottom_rooted p.val p.property.1, bottom_fiber_unique u v H p.val p.property⟩,
    bottom_capacity u v H p.val p.property⟩⟩

def joinTwo (u v : σ → ℚ) (H : TwoProfiles u v)
    (d : Chains α × Bundles (β := β) u v) : Trees (α := α ⊕ β) (twoFreq u v) :=
  ⟨assemble d.1.val d.2.val, assemble_feasible u v H d.1 d.2⟩

/-- Actual two-profile PPM trees are exactly a top chain and bounded path bundle. -/
def twoProfileEquiv (u v : σ → ℚ) (H : TwoProfiles u v) :
    Trees (α := α ⊕ β) (twoFreq u v) ≃ Chains α × Bundles (β := β) u v where
  toFun := splitTwo u v H
  invFun := joinTwo u v H
  left_inv := by
    intro p
    apply Subtype.ext
    exact assemble_parts u v H p.val p.property
  right_inv := by
    intro d
    apply Prod.ext
    · apply Subtype.ext
      exact topPart_assemble d.1.val d.2.val
    · apply Subtype.ext
      exact bottomPart_assemble d.1.val d.2.val

theorem two_profile_equivalence (u v : σ → ℚ) (H : TwoProfiles u v) :
    Nonempty (Trees (α := α ⊕ β) (twoFreq u v) ≃
      Chains α × Bundles (β := β) u v) :=
  ⟨twoProfileEquiv u v H⟩

theorem root_capacity_card (u v : σ → ℚ) (g : β → Option β) :
    RootCapacity u v g ↔ ∀ s, ((Roots g).card : ℚ) * v s ≤ u s := by
  simp [RootCapacity, Finset.sum_const, nsmul_eq_mul]

theorem two_profile_count (u v : σ → ℚ) (H : TwoProfiles u v) :
    Fintype.card (Trees (α := α ⊕ β) (twoFreq u v)) =
      Fintype.card (Chains α) * Fintype.card (Bundles (β := β) u v) := by
  rw [Fintype.card_congr (twoProfileEquiv (α := α) (β := β) u v H),
    Fintype.card_prod]

end
end PPMSubset.Profile
