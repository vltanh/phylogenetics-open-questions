module

public import EditNormalization.Normalization

@[expose] public section

namespace EditNormalization

/-- Every letter is one of the members of any distinct pair. This also allows
empty and singleton alphabets, where the condition is vacuous. -/
def BinaryAlphabet (α : Type*) : Prop :=
  ∀ a b : α, a ≠ b → ∀ c : α, c = a ∨ c = b

namespace Restricted
variable {α : Type*} {w : Costs} {τ : α → α → ℝ}

/-- Inserting inside a binary swapped pair can be moved to one side of the pair. -/
theorem insert_target (hα : BinaryAlphabet α)
    {x y : List α} {c : ℝ} (h : Restricted w τ x y c)
    (l r : List α) (b : α) (hy : y = l ++ r) :
    ∃ d, Restricted w τ x (l ++ b :: r) d ∧ d ≤ c + w.insertion := by
  cases l with
  | nil =>
      simp only [List.nil_append] at hy ⊢
      subst y
      exact ⟨_, .ins b h, by linarith⟩
  | cons a l =>
      cases h with
      | nil => simp at hy
      | @keep k x y c h =>
          obtain ⟨hk, htail⟩ := List.cons.inj hy
          clear hy
          have hy := htail
          clear htail
          subst a
          obtain ⟨d, hd, hb⟩ := insert_target hα h l r b hy
          exact ⟨d, .keep k hd, hb⟩
      | @sub k v x y c h =>
          obtain ⟨hv, htail⟩ := List.cons.inj hy
          clear hy
          have hy := htail
          clear htail
          subst a
          obtain ⟨d, hd, hb⟩ := insert_target hα h l r b hy
          exact ⟨_, .sub k v hd, by linarith⟩
      | @ins v x y c h =>
          obtain ⟨hv, htail⟩ := List.cons.inj hy
          clear hy
          have hy := htail
          clear htail
          subst a
          obtain ⟨d, hd, hb⟩ := insert_target hα h l r b hy
          exact ⟨_, .ins v hd, by linarith⟩
      | @del k x y c h =>
          obtain ⟨d, hd, hb⟩ := insert_target hα h (a :: l) r b hy
          exact ⟨_, .del k hd, by linarith⟩
      | @swap u v huv x y c h =>
          obtain ⟨hv, htail⟩ := List.cons.inj hy
          clear hy
          have hy := htail
          clear htail
          subst a
          cases l with
          | nil =>
              change u :: y = r at hy
              subst r
              rcases hα u v huv b with hb | hb
              · subst b
                exact ⟨_, .swap u v huv (.ins u h), by linarith⟩
              · subst b
                exact ⟨_, .ins v (.swap u v huv h), by linarith⟩
          | cons e l =>
              obtain ⟨he, htail⟩ := List.cons.inj hy
              clear hy
              have hy := htail
              clear htail
              subst e
              obtain ⟨d, hd, hb⟩ := insert_target hα h l r b hy
              exact ⟨_, .swap u v huv hd, by linarith⟩
termination_by x.length + y.length

/-- Removing an output letter from a swapped pair removes that swap as well. -/
theorem delete_target (hw : w.Nonnegative)
    (ht : ∀ a b : α, a ≠ b → 0 ≤ τ a b)
    {x y : List α} {c : ℝ} (h : Restricted w τ x y c)
    (l : List α) (a : α) (r : List α) (hy : y = l ++ a :: r) :
    ∃ d, Restricted w τ x (l ++ r) d ∧ d ≤ c + w.deletion := by
  cases h with
  | nil => cases l <;> simp at hy
  | @del k x y c h =>
      obtain ⟨d, hd, hb⟩ := delete_target hw ht h l a r hy
      exact ⟨_, .del k hd, by linarith⟩
  | @keep k x y c h =>
      cases l with
      | nil =>
          obtain ⟨ha, hr⟩ := List.cons.inj hy
          clear hy
          subst a
          subst r
          exact ⟨_, .del k h, by linarith⟩
      | cons e l =>
          obtain ⟨he, htail⟩ := List.cons.inj hy
          clear hy
          have hy := htail
          clear htail
          subst e
          obtain ⟨d, hd, hb⟩ := delete_target hw ht h l a r hy
          exact ⟨d, .keep k hd, hb⟩
  | @sub k v x y c h =>
      cases l with
      | nil =>
          obtain ⟨ha, hr⟩ := List.cons.inj hy
          clear hy
          subst a
          subst r
          exact ⟨_, .del k h, by linarith [hw.2.2]⟩
      | cons e l =>
          obtain ⟨he, htail⟩ := List.cons.inj hy
          clear hy
          have hy := htail
          clear htail
          subst e
          obtain ⟨d, hd, hb⟩ := delete_target hw ht h l a r hy
          exact ⟨_, .sub k v hd, by linarith⟩
  | @ins v x y c h =>
      cases l with
      | nil =>
          obtain ⟨ha, hr⟩ := List.cons.inj hy
          clear hy
          subst a
          subst r
          exact ⟨c, h, by linarith [hw.1, hw.2.1]⟩
      | cons e l =>
          obtain ⟨he, htail⟩ := List.cons.inj hy
          clear hy
          have hy := htail
          clear htail
          subst e
          obtain ⟨d, hd, hb⟩ := delete_target hw ht h l a r hy
          exact ⟨_, .ins v hd, by linarith⟩
  | @swap u v huv x y c h =>
      cases l with
      | nil =>
          obtain ⟨ha, hr⟩ := List.cons.inj hy
          clear hy
          subst a
          subst r
          exact ⟨_, .keep u (.del v h), by linarith [ht u v huv]⟩
      | cons e l =>
          obtain ⟨he, htail⟩ := List.cons.inj hy
          clear hy
          have hy := htail
          clear htail
          subst e
          cases l with
          | nil =>
              obtain ⟨ha, hr⟩ := List.cons.inj hy
              clear hy
              subst a
              subst r
              exact ⟨_, .del u (.keep v h), by linarith [ht u v huv]⟩
          | cons f l =>
              obtain ⟨hf, htail⟩ := List.cons.inj hy
              clear hy
              have hy := htail
              clear htail
              subst f
              obtain ⟨d, hd, hb⟩ := delete_target hw ht h l a r hy
              exact ⟨_, .swap u v huv hd, by linarith⟩
termination_by x.length + y.length

/-- On a binary alphabet, changing one output of a swap either leaves it alone
or makes both outputs equal, allowing the swap to be discarded. -/
theorem sub_target (hα : BinaryAlphabet α) (hw : w.Nonnegative)
    (ht : ∀ a b : α, a ≠ b → 0 ≤ τ a b)
    {x y : List α} {c : ℝ} (h : Restricted w τ x y c)
    (l : List α) (a b : α) (r : List α) (hy : y = l ++ a :: r) :
    ∃ d, Restricted w τ x (l ++ b :: r) d ∧ d ≤ c + w.substitution := by
  cases h with
  | nil => cases l <;> simp at hy
  | @del k x y c h =>
      obtain ⟨d, hd, hb⟩ := sub_target hα hw ht h l a b r hy
      exact ⟨_, .del k hd, by linarith⟩
  | @keep k x y c h =>
      cases l with
      | nil =>
          obtain ⟨ha, hr⟩ := List.cons.inj hy
          clear hy
          subst a
          subst r
          exact ⟨_, .sub k b h, by linarith⟩
      | cons e l =>
          obtain ⟨he, htail⟩ := List.cons.inj hy
          clear hy
          have hy := htail
          clear htail
          subst e
          obtain ⟨d, hd, hb⟩ := sub_target hα hw ht h l a b r hy
          exact ⟨d, .keep k hd, hb⟩
  | @sub k v x y c h =>
      cases l with
      | nil =>
          obtain ⟨ha, hr⟩ := List.cons.inj hy
          clear hy
          subst a
          subst r
          exact ⟨_, .sub k b h, by linarith [hw.2.2]⟩
      | cons e l =>
          obtain ⟨he, htail⟩ := List.cons.inj hy
          clear hy
          have hy := htail
          clear htail
          subst e
          obtain ⟨d, hd, hb⟩ := sub_target hα hw ht h l a b r hy
          exact ⟨_, .sub k v hd, by linarith⟩
  | @ins v x y c h =>
      cases l with
      | nil =>
          obtain ⟨ha, hr⟩ := List.cons.inj hy
          clear hy
          subst a
          subst r
          exact ⟨_, .ins b h, by linarith [hw.2.2]⟩
      | cons e l =>
          obtain ⟨he, htail⟩ := List.cons.inj hy
          clear hy
          have hy := htail
          clear htail
          subst e
          obtain ⟨d, hd, hb⟩ := sub_target hα hw ht h l a b r hy
          exact ⟨_, .ins v hd, by linarith⟩
  | @swap u v huv x y c h =>
      cases l with
      | nil =>
          obtain ⟨ha, hr⟩ := List.cons.inj hy
          clear hy
          subst a
          subst r
          rcases hα u v huv b with hb | hb
          · subst b
            exact ⟨_, .keep u (.sub v u h), by linarith [ht u v huv]⟩
          · subst b
            exact ⟨_, .swap u v huv h, by linarith [hw.2.2]⟩
      | cons e l =>
          obtain ⟨he, htail⟩ := List.cons.inj hy
          clear hy
          have hy := htail
          clear htail
          subst e
          cases l with
          | nil =>
              obtain ⟨ha, hr⟩ := List.cons.inj hy
              clear hy
              subst a
              subst r
              rcases hα u v huv b with hb | hb
              · subst b
                exact ⟨_, .swap u v huv h, by linarith [hw.2.2]⟩
              · subst b
                exact ⟨_, .sub u v (.keep v h), by linarith [ht u v huv]⟩
          | cons f l =>
              obtain ⟨hf, htail⟩ := List.cons.inj hy
              clear hy
              have hy := htail
              clear htail
              subst f
              obtain ⟨d, hd, hb⟩ := sub_target hα hw ht h l a b r hy
              exact ⟨_, .swap u v huv hd, by linarith⟩
termination_by x.length + y.length

end Restricted
end EditNormalization
