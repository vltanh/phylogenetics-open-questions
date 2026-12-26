import PPMSubset.ProfileTwo

open scoped BigOperators
namespace PPMSubset.Profile
noncomputable section
attribute [local instance] Classical.propDecidable

variable {α β γ σ : Type*} [Fintype α] [Fintype β] [Fintype γ]
  [DecidableEq α] [DecidableEq β] [DecidableEq γ]

@[simp] theorem zeroExtension_embed (f : Option α → σ → ℚ)
    (t : Option α) (s : σ) : zeroExtension (β := β) f (embedTop t) s = f t s := by
  cases t <;> rfl

@[simp] theorem topPart_joinZero (f : α → Option α) (g : β → Option (α ⊕ β)) :
    topPart (joinZero f g) = f := by
  funext a
  simp [topPart, joinZero]

theorem zero_nonnegative (f : Option α → σ → ℚ)
    (hn : ∀ a s, 0 ≤ f (some a) s) :
    ∀ x : α ⊕ β, ∀ s, 0 ≤ zeroExtension f (some x) s := by
  intro x s
  cases x with
  | inl a => exact hn a s
  | inr b => exact le_rfl

theorem positive_parent (f : Option α → σ → ℚ)
    (hn : ∀ a s, 0 ≤ f (some a) s) (hpos : ∀ a, ∃ s, 0 < f (some a) s)
    (p : α ⊕ β → Option (α ⊕ β)) (hp : Feasible (zeroExtension f) p) (a : α) :
    embedTop (topPart p a) = p (.inl a) := by
  cases he : p (.inl a) with
  | none => simp [topPart, topProj, embedTop, he]
  | some x =>
    cases x with
    | inl c => simp [topPart, topProj, embedTop, he]
    | inr b =>
      obtain ⟨s, hs⟩ := hpos a
      have hh := localSC_edge (zeroExtension f) p (zero_nonnegative f hn) hp.2 (.inl a) s
      simp only [he, zeroExtension] at hh
      linarith

theorem joinZero_parts (f : Option α → σ → ℚ)
    (hn : ∀ a s, 0 ≤ f (some a) s) (hpos : ∀ a, ∃ s, 0 < f (some a) s)
    (p : α ⊕ β → Option (α ⊕ β)) (hp : Feasible (zeroExtension f) p) :
    joinZero (topPart p) (fun b => p (.inr b)) = p := by
  funext x
  cases x with
  | inl a => exact positive_parent f hn hpos p hp a
  | inr b => rfl

theorem joinZero_mass_top (f : Option α → σ → ℚ) (p : α → Option α)
    (g : β → Option (α ⊕ β)) (t : Option α) (s : σ) :
    (∑ x : α ⊕ β, if joinZero p g x = embedTop t
      then zeroExtension f (some x) s else 0) =
      ∑ a : α, if p a = t then f (some a) s else 0 := by
  rw [Fintype.sum_sum_type]
  simp [joinZero, zeroExtension] <;> exact Finset.sum_eq_zero (fun _ _ => ite_self 0)

theorem joinZero_mass_bottom (f : Option α → σ → ℚ) (p : α → Option α)
    (g : β → Option (α ⊕ β)) (b : β) (s : σ) :
    (∑ x : α ⊕ β, if joinZero p g x = some (.inr b)
      then zeroExtension f (some x) s else 0) = 0 := by
  rw [Fintype.sum_sum_type]
  simp [joinZero, zeroExtension] <;> exact Finset.sum_eq_zero (fun _ _ => ite_self 0)

theorem positive_part_feasible (f : Option α → σ → ℚ)
    (hn : ∀ a s, 0 ≤ f (some a) s) (hpos : ∀ a, ∃ s, 0 < f (some a) s)
    (p : α ⊕ β → Option (α ⊕ β)) (hp : Feasible (zeroExtension f) p) :
    Feasible f (topPart p) := by
  refine ⟨top_rooted p hp.1, ?_⟩
  have hs : LocalSC (zeroExtension f) (joinZero (topPart p) (fun b => p (.inr b))) := by
    rw [joinZero_parts f hn hpos p hp]
    exact hp.2
  intro t s
  have hh := hs (embedTop t) s
  simpa only [joinZero_mass_top, zeroExtension_embed] using hh

theorem joinZero_top_reaches (p : α → Option α) (g : β → Option (α ⊕ β))
    (z : Option α) (h : Cyclic.Reaches p z) :
    Cyclic.Reaches (joinZero p g) (embedTop z) := by
  induction h with
  | root => exact Cyclic.Reaches.root
  | step a h ih => exact Cyclic.Reaches.step (p := joinZero p g) (Sum.inl a) ih

theorem joinZero_rooted (p : α → Option α) (g : β → Option (α ⊕ β))
    (hp : RootedMap p) (hg : RootedMap (fun b => bottomProj (g b))) :
    RootedMap (joinZero p g) := by
  have transfer : ∀ t, Cyclic.Reaches (fun b => bottomProj (g b)) t →
      ∀ w : Option (α ⊕ β), bottomProj w = t → Cyclic.Reaches (joinZero p g) w := by
    intro t ht
    induction ht with
    | root =>
      intro w hw
      cases w with
      | none => exact Cyclic.Reaches.root
      | some x =>
        cases x with
        | inl a => exact joinZero_top_reaches p g (some a) (hp a)
        | inr b => simp [bottomProj] at hw
    | step b ht ih =>
      intro w hw
      have he : w = some (.inr b) := (bottomProj_some_iff w b).mp hw
      rw [he]
      apply Cyclic.Reaches.step (p := joinZero p g) (Sum.inr b)
      exact ih (g b) rfl
  intro x
  cases x with
  | inl a => exact joinZero_top_reaches p g (some a) (hp a)
  | inr b => exact transfer (some b) (hg b) (some (.inr b)) rfl

theorem joinZero_feasible (f : Option α → σ → ℚ) (p : Trees f)
    (g : ZeroForests α β) : Feasible (zeroExtension f) (joinZero p.val g.val) := by
  refine ⟨joinZero_rooted p.val g.val p.property.1 g.property, ?_⟩
  intro t s
  cases t with
  | none =>
    change (∑ x : α ⊕ β, if joinZero p.val g.val x = embedTop none
      then zeroExtension f (some x) s else 0) ≤ f none s
    rw [joinZero_mass_top]
    exact p.property.2 none s
  | some x =>
    cases x with
    | inl a =>
      change (∑ x : α ⊕ β, if joinZero p.val g.val x = embedTop (some a)
        then zeroExtension f (some x) s else 0) ≤ f (some a) s
      rw [joinZero_mass_top]
      exact p.property.2 (some a) s
    | inr b =>
      rw [joinZero_mass_bottom]
      exact le_rfl

def splitZero (f : Option α → σ → ℚ)
    (hn : ∀ a s, 0 ≤ f (some a) s) (hpos : ∀ a, ∃ s, 0 < f (some a) s)
    (p : Trees (α := α ⊕ β) (zeroExtension f)) : Trees f × ZeroForests α β :=
  ⟨⟨topPart p.val, positive_part_feasible f hn hpos p.val p.property⟩,
   ⟨fun b => p.val (.inr b), bottom_rooted p.val p.property.1⟩⟩

def joinZeroTree (f : Option α → σ → ℚ) (d : Trees f × ZeroForests α β) :
    Trees (α := α ⊕ β) (zeroExtension f) :=
  ⟨joinZero d.1.val d.2.val, joinZero_feasible f d.1 d.2⟩

/-- Deleting/grafting zero-profile vertices gives an actual product bijection. -/
def zeroGraftEquiv (f : Option α → σ → ℚ)
    (hn : ∀ a s, 0 ≤ f (some a) s) (hpos : ∀ a, ∃ s, 0 < f (some a) s) :
    Trees (α := α ⊕ β) (zeroExtension f) ≃ Trees f × ZeroForests α β where
  toFun := splitZero f hn hpos
  invFun := joinZeroTree f
  left_inv := by
    intro p
    apply Subtype.ext
    exact joinZero_parts f hn hpos p.val p.property
  right_inv := by
    intro d
    apply Prod.ext
    · apply Subtype.ext
      exact topPart_joinZero d.1.val d.2.val
    · apply Subtype.ext
      rfl

theorem zero_graft_equivalence (f : Option α → σ → ℚ)
    (hn : ∀ a s, 0 ≤ f (some a) s) (hpos : ∀ a, ∃ s, 0 < f (some a) s) :
    Nonempty (Trees (α := α ⊕ β) (zeroExtension f) ≃
      Trees f × ZeroForests α β) :=
  ⟨zeroGraftEquiv f hn hpos⟩

theorem zero_graft_count (f : Option α → σ → ℚ)
    (hn : ∀ a s, 0 ≤ f (some a) s) (hpos : ∀ a, ∃ s, 0 < f (some a) s) :
    Fintype.card (Trees (α := α ⊕ β) (zeroExtension f)) =
      Fintype.card (Trees f) * Fintype.card (ZeroForests α β) := by
  rw [Fintype.card_congr (zeroGraftEquiv (β := β) f hn hpos), Fintype.card_prod]

theorem two_positive (u v : σ → ℚ) (H : TwoProfiles u v) :
    ∀ x : α ⊕ β, ∃ s, 0 < twoFreq u v (some x) s := by
  intro x
  obtain ⟨s, hs⟩ := H.lower_positive
  cases x with
  | inl a => exact ⟨s, hs.trans_le (H.dominates s)⟩
  | inr b => exact ⟨s, hs⟩

/-- Full original-model structural decomposition: two positive profiles and zeros. -/
def fullProfileEquiv (u v : σ → ℚ) (H : TwoProfiles u v) :
    Trees (α := (α ⊕ β) ⊕ γ) (zeroExtension (twoFreq u v)) ≃
      (Chains α × Bundles (β := β) u v) × ZeroForests (α ⊕ β) γ :=
  (zeroGraftEquiv (β := γ) (twoFreq u v)
    (two_nonnegative u v H) (two_positive u v H)).trans
      (Equiv.prodCongr (twoProfileEquiv u v H) (Equiv.refl _))

theorem full_profile_equivalence (u v : σ → ℚ) (H : TwoProfiles u v) :
    Nonempty (Trees (α := (α ⊕ β) ⊕ γ) (zeroExtension (twoFreq u v)) ≃
      (Chains α × Bundles (β := β) u v) × ZeroForests (α ⊕ β) γ) :=
  ⟨fullProfileEquiv u v H⟩

theorem full_profile_count (u v : σ → ℚ) (H : TwoProfiles u v) :
    Fintype.card (Trees (α := (α ⊕ β) ⊕ γ) (zeroExtension (twoFreq u v))) =
      (Fintype.card (Chains α) * Fintype.card (Bundles (β := β) u v)) *
        Fintype.card (ZeroForests (α ⊕ β) γ) := by
  rw [Fintype.card_congr (fullProfileEquiv (α := α) (β := β) (γ := γ) u v H)]
  simp only [Fintype.card_prod]

/-- The reciprocal-cardinality identity used by uniform-product sampling.
This algebraic statement does not formalize a probabilistic program. -/
theorem full_profile_uniform_mass (u v : σ → ℚ) (H : TwoProfiles u v) :
    ((1 : ℚ) / Fintype.card (Chains α)) *
      (1 / Fintype.card (Bundles (β := β) u v)) *
      (1 / Fintype.card (ZeroForests (α ⊕ β) γ)) =
      1 / Fintype.card (Trees (α := (α ⊕ β) ⊕ γ) (zeroExtension (twoFreq u v))) := by
  rw [full_profile_count u v H]
  simp only [Nat.cast_mul, one_div, mul_inv_rev]
  ring

end
end PPMSubset.Profile
