import PPMSubset.ProfileDefs

open scoped BigOperators
open Classical
namespace PPMSubset.Profile
noncomputable section
attribute [local instance] Classical.propDecidable

variable {α β γ σ : Type*} [Fintype α] [Fintype β] [Fintype γ]
  [DecidableEq α] [DecidableEq β] [DecidableEq γ]

@[simp] theorem top_embed (v : Option α) :
    topProj (embedTop v : Option (α ⊕ β)) = v := by
  cases v <;> rfl

theorem embedTop_injective : Function.Injective (@embedTop α β) := by
  intro x y h
  have := congrArg (@topProj α β) h
  simpa using this

@[simp] theorem embedTop_eq_iff (x y : Option α) :
    (embedTop x : Option (α ⊕ β)) = embedTop y ↔ x = y :=
  embedTop_injective.eq_iff

@[simp] theorem embedTop_ne_bottom (v : Option α) (b : β) :
    embedTop v ≠ (some (.inr b) : Option (α ⊕ β)) := by
  cases v <;> simp [embedTop]

@[simp] theorem bottom_embed (v : Option α) :
    bottomProj (embedTop v : Option (α ⊕ β)) = none := by
  cases v <;> rfl

@[simp] theorem bottomProj_some_iff (v : Option (α ⊕ β)) (b : β) :
    bottomProj v = some b ↔ v = some (.inr b) := by
  cases v with
  | none => simp [bottomProj]
  | some x => cases x <;> simp [bottomProj]

theorem top_reaches (p : α ⊕ β → Option (α ⊕ β)) (z : Option (α ⊕ β))
    (h : Cyclic.Reaches p z) : Cyclic.Reaches (topPart p) (topProj z) := by
  induction h with
  | root => exact Cyclic.Reaches.root
  | step x h ih =>
    cases x with
    | inl a => exact Cyclic.Reaches.step a ih
    | inr b => exact Cyclic.Reaches.root

theorem bottom_reaches (p : α ⊕ β → Option (α ⊕ β)) (z : Option (α ⊕ β))
    (h : Cyclic.Reaches p z) : Cyclic.Reaches (bottomPart p) (bottomProj z) := by
  induction h with
  | root => exact Cyclic.Reaches.root
  | step x h ih =>
    cases x with
    | inl a => exact Cyclic.Reaches.root
    | inr b => exact Cyclic.Reaches.step b ih

theorem top_rooted (p : α ⊕ β → Option (α ⊕ β)) (h : RootedMap p) :
    RootedMap (topPart p) := fun a => top_reaches p _ (h (.inl a))

theorem bottom_rooted (p : α ⊕ β → Option (α ⊕ β)) (h : RootedMap p) :
    RootedMap (bottomPart p) := fun b => bottom_reaches p _ (h (.inr b))

theorem localSC_edge (f : Option α → σ → ℚ) (p : α → Option α)
    (hn : ∀ x s, 0 ≤ f (some x) s) (h : LocalSC f p) (x : α) (s : σ) :
    f (some x) s ≤ f (p x) s := by
  have ht : f (some x) s ≤ ∑ y, if p y = p x then f (some y) s else 0 := by
    calc
      _ = (if p x = p x then f (some x) s else 0) := by simp
      _ ≤ _ := Finset.single_le_sum (f := fun y => if p y = p x then f (some y) s else 0) (by
        intro y hy
        split_ifs <;> first | exact hn y s | exact le_rfl) (Finset.mem_univ x)
  exact ht.trans (h (p x) s)

theorem localSC_pair (f : Option α → σ → ℚ) (p : α → Option α)
    (hn : ∀ x s, 0 ≤ f (some x) s) (h : LocalSC f p)
    (x y : α) (hne : x ≠ y) (he : p x = p y) (s : σ) :
    f (some x) s + f (some y) s ≤ f (p x) s := by
  have hs : ({x,y} : Finset α) ⊆ Finset.univ := Finset.subset_univ _
  have ht : f (some x) s + f (some y) s ≤
      ∑ z, if p z = p x then f (some z) s else 0 := by
    calc
      _ = ∑ z ∈ ({x,y} : Finset α), if p z = p x then f (some z) s else 0 := by
        simp [hne, he]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hs (by
        intro z hz hnot
        split_ifs <;> first | exact hn z s | exact le_rfl)
  exact ht.trans (h (p x) s)

theorem terminal_exists_unique (p : α → Option α) (hi : Function.Injective p) :
    ∃! v, ∀ x, p x ≠ v := by
  let missing : Finset (Option α) := Finset.univ \ Finset.univ.image p
  have hc : missing.card = 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_image_of_injective _ hi]
    simp
  have hm : ∀ v, v ∈ missing ↔ ∀ x, p x ≠ v := by
    intro v
    simp [missing, eq_comm]
  obtain ⟨v, hv, hu⟩ := Finset.card_eq_one_iff_existsUnique.mp hc
  exact ⟨v, (hm v).mp hv, fun w hw => hu w ((hm w).mpr hw)⟩

theorem terminal_unused (p : α → Option α) (hi : Function.Injective p) :
    ∀ x, p x ≠ terminal p :=
  Classical.epsilon_spec (terminal_exists_unique p hi).exists

theorem unused_eq_terminal (p : α → Option α) (hi : Function.Injective p)
    (v : Option α) (hv : ∀ x, p x ≠ v) : v = terminal p := by
  obtain ⟨w, hw, hu⟩ := terminal_exists_unique p hi
  exact (hu v hv).trans (hu (terminal p) (terminal_unused p hi)).symm

@[simp] theorem topPart_assemble (f : α → Option α) (g : β → Option β) :
    topPart (assemble f g) = f := by
  funext a
  simp [topPart, assemble]

@[simp] theorem bottomPart_assemble (f : α → Option α) (g : β → Option β) :
    bottomPart (assemble f g) = g := by
  funext b
  cases h : g b <;> simp [bottomPart, assemble, h]

theorem assemble_top_reaches (f : α → Option α) (g : β → Option β)
    (z : Option α) (h : Cyclic.Reaches f z) :
    Cyclic.Reaches (assemble f g) (embedTop z) := by
  induction h with
  | root => exact Cyclic.Reaches.root
  | step a h ih => exact Cyclic.Reaches.step (p := assemble f g) (Sum.inl a) ih

theorem assemble_rooted (f : α → Option α) (g : β → Option β)
    (hf : RootedMap f) (hg : RootedMap g) : RootedMap (assemble f g) := by
  have ht : Cyclic.Reaches (assemble f g) (embedTop (terminal f)) := by
    cases h : terminal f with
    | none => exact Cyclic.Reaches.root
    | some a => simpa [h] using assemble_top_reaches f g (some a) (hf a)
  have hb : ∀ z, Cyclic.Reaches g z →
      Cyclic.Reaches (assemble f g)
        (match z with | none => embedTop (terminal f) | some b => some (.inr b)) := by
    intro z hz
    induction hz with
    | root => exact ht
    | step b h ih =>
      apply Cyclic.Reaches.step (p := assemble f g) (Sum.inr b)
      cases he : g b <;> simp [assemble, he] at ih ⊢ <;> exact ih
  intro x
  cases x with
  | inl a => exact assemble_top_reaches f g (some a) (hf a)
  | inr b => exact hb (some b) (hg b)

end
end PPMSubset.Profile
