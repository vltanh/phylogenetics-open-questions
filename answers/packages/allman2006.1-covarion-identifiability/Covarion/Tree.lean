import Mathlib.Data.Nat.Basic

/-! Moving the distinguished edge of an unrooted binary tree. Each side of
that edge is a rooted binary tree. A slide moves the distinguished edge into
one of the two child branches. All leaf labels and edges of the underlying
unrooted tree persist under this change of representation. -/
namespace Covarion

inductive Branch (α : Type*) where
  | tip (label : α)
  | fork (left right : Branch α)

namespace Branch
variable {α : Type*}

def leaves : Branch α → ℕ
  | .tip _ => 1
  | .fork u v => u.leaves + v.leaves

theorem leaves_pos (x : Branch α) : 0 < x.leaves := by
  induction x with
  | tip => simp [leaves]
  | fork _ _ ih _ => simp [leaves]; omega

/-- A finite sequence of slides away from the original distinguished edge. -/
inductive Slides : Branch α → Branch α → Branch α → Branch α → Prop where
  | stop (l r) : Slides l r l r
  | left {a b r u v} : Slides a (.fork b r) u v → Slides (.fork a b) r u v
  | right {a b r u v} : Slides b (.fork a r) u v → Slides (.fork a b) r u v

def supports (d : ℕ) : Branch α → Prop
  | .tip _ => False
  | .fork a b => (d ≤ a.leaves ∧ 0 < b.leaves) ∨ (0 < a.leaves ∧ d ≤ b.leaves)

theorem supports_of_size (d : ℕ) (hd : 2 ≤ d) (x : Branch α)
    (h : 2*d ≤ x.leaves + 1) : supports d x := by
  cases x with
  | tip a => simp [leaves] at h; omega
  | fork a b =>
    change 2*d ≤ a.leaves + b.leaves + 1 at h
    have := leaves_pos a
    have := leaves_pos b
    change (d ≤ a.leaves ∧ 0 < b.leaves) ∨ (0 < a.leaves ∧ d ≤ b.leaves)
    omega

private theorem move_to_layout (d : ℕ) (hd : 2 ≤ d) (l r : Branch α)
    (total : 6*d ≤ l.leaves + r.leaves + 5) (large : 2*d ≤ l.leaves+1) :
    ∃ u v, Slides l r u v ∧ supports d u ∧ supports d v := by
  induction l generalizing r with
  | tip a => simp [leaves] at large; omega
  | fork a b leftIH rightIH =>
    by_cases both : 2*d ≤ r.leaves + 1
    · exact ⟨_, _, .stop _ _, supports_of_size d hd _ large, supports_of_size d hd _ both⟩
    change 6*d ≤ a.leaves + b.leaves + r.leaves + 5 at total
    by_cases big : 2*d ≤ a.leaves + 1
    · obtain ⟨u,v,slide,hu,hv⟩ := leftIH (.fork b r) (by simp [leaves]; omega) big
      exact ⟨u,v,.left slide,hu,hv⟩
    · obtain ⟨u,v,slide,hu,hv⟩ := rightIH (.fork a r) (by simp [leaves]; omega) (by omega)
      exact ⟨u,v,.right slide,hu,hv⟩

/-- Every unrooted binary tree with at least 6d-5 leaves has a central
edge with a block of size at least d and an additional leaf on both ends. -/
theorem arrangement (d : ℕ) (hd : 2 ≤ d) (l r : Branch α)
    (total : 6*d ≤ l.leaves + r.leaves + 5) :
    ∃ u v, (Slides l r u v ∨ Slides r l u v) ∧ supports d u ∧ supports d v := by
  by_cases big : 2*d ≤ l.leaves + 1
  · obtain ⟨u,v,h,a,b⟩ := move_to_layout d hd l r total big
    exact ⟨u,v,Or.inl h,a,b⟩
  · obtain ⟨u,v,h,a,b⟩ := move_to_layout d hd r l (by omega) (by omega)
    exact ⟨u,v,Or.inr h,a,b⟩

end Branch
end Covarion
