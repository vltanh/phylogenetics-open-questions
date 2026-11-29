module

public import EditNormalization.BinaryOperations

@[expose] public section

namespace EditNormalization
variable {α : Type*} {w : Costs} {τ : α → α → ℝ}

namespace Restricted

/-- Move a kept letter past the first output of the remaining alignment. A run
of source deletions is handled by relocating which equal letter is deleted. -/
theorem swap_after_keep (hα : BinaryAlphabet α) (hw : w.Nonnegative)
    (ht : ∀ a b : α, a ≠ b → 0 ≤ τ a b)
    (hτ : ∀ a b : α, a ≠ b → swapThreshold w ≤ 2 * τ a b)
    {x y : List α} {c : ℝ} (h : Restricted w τ x y c)
    (a b : α) (r : List α) (hab : a ≠ b) (hy : y = b :: r) :
    ∃ d, Restricted w τ (a :: x) (b :: a :: r) d ∧ d ≤ c + τ a b := by
  cases h with
  | nil => simp at hy
  | @keep k x y c h =>
      obtain ⟨hk, htail⟩ := List.cons.inj hy
      clear hy
      have hy := htail
      clear htail
      subst k
      subst r
      exact ⟨_, .swap a b hab h, by linarith⟩
  | @sub k v x y c h =>
      obtain ⟨hv, htail⟩ := List.cons.inj hy
      clear hy
      have hy := htail
      clear htail
      subst v
      subst r
      rcases hα a b hab k with hk | hk
      · subst k
        exact ⟨_, .sub a b (.keep a h), by linarith [ht a b hab]⟩
      · subst k
        exact ⟨_, .swap a b hab h, by linarith [hw.2.2]⟩
  | @ins v x y c h =>
      obtain ⟨hv, htail⟩ := List.cons.inj hy
      clear hy
      have hy := htail
      clear htail
      subst v
      subst r
      exact ⟨_, .ins b (.keep a h), by linarith [ht a b hab]⟩
  | @del k x y c h =>
      rcases hα a b hab k with hk | hk
      · subst k
        obtain ⟨d, hd, hb⟩ := swap_after_keep hα hw ht hτ h a b r hab hy
        exact ⟨_, .del a hd, by linarith⟩
      · subst k
        obtain ⟨d, hd, hb⟩ := delete_target hw ht h [] b r hy
        exact ⟨_, .swap a b hab hd, by linarith⟩
  | @swap u v huv x y c h =>
      obtain ⟨hv, htail⟩ := List.cons.inj hy
      clear hy
      have hy := htail
      clear htail
      subst v
      subst r
      rcases hα a b hab u with hu | hu
      · subst u
        rcases min_le_iff.mp (hτ a b hab) with hs | hi
        · exact ⟨_, .sub a b (.keep a (.sub b a h)), by linarith⟩
        · exact ⟨_, .ins b (.keep a (.keep a (.del b h))), by linarith⟩
      · exact False.elim (huv hu)
termination_by x.length + y.length

/-- A binary restricted alignment is stable under swapping its first two
output letters at the cost of that directed swap. -/
theorem swap_target_head (hα : BinaryAlphabet α) (hw : w.Nonnegative)
    (ht : ∀ a b : α, a ≠ b → 0 ≤ τ a b)
    (hτ : ∀ a b : α, a ≠ b → swapThreshold w ≤ 2 * τ a b)
    {x y : List α} {c : ℝ} (h : Restricted w τ x y c)
    (a b : α) (r : List α) (hab : a ≠ b) (hy : y = a :: b :: r) :
    ∃ d, Restricted w τ x (b :: a :: r) d ∧ d ≤ c + τ a b := by
  cases h with
  | nil => simp at hy
  | @del k x y c h =>
      obtain ⟨d, hd, hb⟩ := swap_target_head hα hw ht hτ h a b r hab hy
      exact ⟨_, .del k hd, by linarith⟩
  | @keep k x y c h =>
      obtain ⟨hk, htail⟩ := List.cons.inj hy
      clear hy
      have hy := htail
      clear htail
      subst k
      exact swap_after_keep hα hw ht hτ h a b r hab hy
  | @sub k v x y c h =>
      obtain ⟨hv, htail⟩ := List.cons.inj hy
      clear hy
      have hy := htail
      clear htail
      subst v
      rcases hα a b hab k with hk | hk
      · subst k
        obtain ⟨d, hd, hb⟩ := swap_after_keep hα hw ht hτ h a b r hab hy
        exact ⟨d, hd, by linarith [hw.2.2]⟩
      · subst k
        obtain ⟨d, hd, hb⟩ := sub_target hα hw ht h [] b a r hy
        exact ⟨d, .keep b hd, by linarith [ht a b hab]⟩
  | @ins v x y c h =>
      obtain ⟨hv, htail⟩ := List.cons.inj hy
      clear hy
      have hy := htail
      clear htail
      subst v
      obtain ⟨d, hd, hb⟩ := insert_target hα h [b] r a hy
      exact ⟨d, hd, by linarith [ht a b hab]⟩
  | @swap u v huv x y c h =>
      obtain ⟨hv, htail⟩ := List.cons.inj hy
      clear hy
      have hy := htail
      clear htail
      subst v
      obtain ⟨hu, htail⟩ := List.cons.inj hy
      clear hy
      have hy := htail
      clear htail
      subst u
      subst r
      exact ⟨c, .keep b (.keep a h), by linarith [ht b a huv, ht a b hab]⟩
termination_by x.length + y.length

/-- All overlaps of a new target swap with an existing restricted alignment
reduce to one repeated binary letter. Two same-direction swaps are replaced
by two substitutions or by one insertion and one deletion. -/
theorem swap_target (hα : BinaryAlphabet α) (hw : w.Nonnegative)
    (ht : ∀ a b : α, a ≠ b → 0 ≤ τ a b)
    (hτ : ∀ a b : α, a ≠ b → swapThreshold w ≤ 2 * τ a b)
    {x y : List α} {c : ℝ} (h : Restricted w τ x y c)
    (l : List α) (a b : α) (r : List α) (hab : a ≠ b)
    (hy : y = l ++ a :: b :: r) :
    ∃ d, Restricted w τ x (l ++ b :: a :: r) d ∧ d ≤ c + τ a b := by
  cases l with
  | nil => exact swap_target_head hα hw ht hτ h a b r hab hy
  | cons e l =>
      cases h with
      | nil => simp at hy
      | @keep k x y c h =>
          obtain ⟨he, htail⟩ := List.cons.inj hy
          clear hy
          have hy := htail
          clear htail
          subst e
          obtain ⟨d, hd, hb⟩ := swap_target hα hw ht hτ h l a b r hab hy
          exact ⟨d, .keep k hd, hb⟩
      | @sub k v x y c h =>
          obtain ⟨he, htail⟩ := List.cons.inj hy
          clear hy
          have hy := htail
          clear htail
          subst e
          obtain ⟨d, hd, hb⟩ := swap_target hα hw ht hτ h l a b r hab hy
          exact ⟨_, .sub k v hd, by linarith⟩
      | @ins v x y c h =>
          obtain ⟨he, htail⟩ := List.cons.inj hy
          clear hy
          have hy := htail
          clear htail
          subst e
          obtain ⟨d, hd, hb⟩ := swap_target hα hw ht hτ h l a b r hab hy
          exact ⟨_, .ins v hd, by linarith⟩
      | @del k x y c h =>
          obtain ⟨d, hd, hb⟩ := swap_target hα hw ht hτ h (e :: l) a b r hab hy
          exact ⟨_, .del k hd, by linarith⟩
      | @swap u v huv x y c h =>
          obtain ⟨he, htail⟩ := List.cons.inj hy
          clear hy
          have hy := htail
          clear htail
          subst e
          cases l with
          | nil =>
              obtain ⟨hu, htail⟩ := List.cons.inj hy
              clear hy
              have hy := htail
              clear htail
              subst u
              rcases hα a v huv b with hb | hb
              · exact False.elim (hab hb.symm)
              · subst b
                rcases min_le_iff.mp (hτ a v huv) with hs | hi
                · obtain ⟨d, hd, hb⟩ := sub_target hα hw ht h [] v a r hy
                  exact ⟨_, .sub a v (.keep v hd), by linarith⟩
                · obtain ⟨d, hd, hb⟩ := insert_target hα h [v] r a hy
                  exact ⟨_, .del a (.keep v hd), by linarith⟩
          | cons f l =>
              obtain ⟨hf, htail⟩ := List.cons.inj hy
              clear hy
              have hy := htail
              clear htail
              subst f
              obtain ⟨d, hd, hb⟩ := swap_target hα hw ht hτ h l a b r hab hy
              exact ⟨_, .swap u v huv hd, by linarith⟩
termination_by x.length + y.length

/-- Closure under every actual arbitrary-context edit step, not an assumed
triangle inequality for a numerical recurrence. -/
theorem extend_step (hα : BinaryAlphabet α) (hw : w.Nonnegative)
    (ht : ∀ a b : α, a ≠ b → 0 ≤ τ a b)
    (hτ : ∀ a b : α, a ≠ b → swapThreshold w ≤ 2 * τ a b)
    {x y z : List α} {c e : ℝ} (h : Restricted w τ x y c)
    (hs : Step w τ y z e) :
    ∃ d, Restricted w τ x z d ∧ d ≤ c + e := by
  cases hs with
  | sub l r a b => exact sub_target hα hw ht h l a b r rfl
  | del l r a => exact delete_target hw ht h l a r rfl
  | ins l r b => exact insert_target hα h l r b rfl
  | swap l r a b hab => exact swap_target hα hw ht hτ h l a b r hab rfl

/-- Extend an existing restricted alignment along an arbitrary finite script. -/
theorem extend_script (hα : BinaryAlphabet α) (hw : w.Nonnegative)
    (ht : ∀ a b : α, a ≠ b → 0 ≤ τ a b)
    (hτ : ∀ a b : α, a ≠ b → swapThreshold w ≤ 2 * τ a b)
    {x y z : List α} {c e : ℝ} (h : Restricted w τ x y c)
    (hs : Script w τ y z e) :
    ∃ d, Restricted w τ x z d ∧ d ≤ c + e := by
  induction hs generalizing c with
  | refl y => exact ⟨c, h, by simp⟩
  | cons hstep hscript ih =>
      obtain ⟨d, hd, hb⟩ := extend_step hα hw ht hτ h hstep
      obtain ⟨f, hf, hfb⟩ := ih hd
      exact ⟨f, hf, by linarith⟩

end Restricted

/-- Sharp binary sufficiency: no restriction on string length or script length. -/
theorem binary_normalizes_of_threshold (hα : BinaryAlphabet α) (hw : w.Nonnegative)
    (ht : ∀ a b : α, a ≠ b → 0 ≤ τ a b)
    (hτ : ∀ a b : α, a ≠ b → swapThreshold w ≤ 2 * τ a b) :
    Normalizes w τ := by
  intro x y c hc
  obtain ⟨d, hd, hb⟩ := Restricted.extend_script hα hw ht hτ
    (Basic.refl x).restricted hc
  exact ⟨d, hd, by simpa using hb⟩

end EditNormalization
