module

public import RootBlob.TreeDefs
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

@[expose] public section

namespace RootBlob.BinaryTree

theorem triple_clone (T : BinaryTree) (a c : Leaves T) (hne : a ≠ c) :
    triple T a a c = 1 := by
  induction T with
  | leaf => exact (hne (Subsingleton.elim _ _)).elim
  | node l r il ir =>
    cases a with
    | inl a =>
      cases c with
      | inl c => exact il a c (fun h => hne (congrArg Sum.inl h))
      | inr c => rfl
    | inr a =>
      cases c with
      | inl c => rfl
      | inr c => exact ir a c (fun h => hne (congrArg Sum.inr h))

/-- A repeated pair at one leaf resolves against every pair of different leaves. -/
theorem quartet_clone (T : BinaryTree) (a c d : Leaves T) (hc : a ≠ c) (hd : a ≠ d) :
    quartet T a a c d = 1 := by
  induction T with
  | leaf => exact (hc (Subsingleton.elim _ _)).elim
  | node l r il ir =>
    cases a with
    | inl a =>
      cases c with
      | inl c =>
        cases d with
        | inl d =>
          exact il a c d (fun h => hc (congrArg Sum.inl h))
            (fun h => hd (congrArg Sum.inl h))
        | inr d => exact triple_clone l a c (fun h => hc (congrArg Sum.inl h))
      | inr c =>
        cases d with
        | inl d => exact triple_clone l a d (fun h => hd (congrArg Sum.inl h))
        | inr d => rfl
    | inr a =>
      cases c with
      | inl c =>
        cases d with
        | inl d => rfl
        | inr d => exact triple_clone r a d (fun h => hd (congrArg Sum.inr h))
      | inr c =>
        cases d with
        | inl d => exact triple_clone r a c (fun h => hc (congrArg Sum.inr h))
        | inr d =>
          exact ir a c d (fun h => hc (congrArg Sum.inr h))
            (fun h => hd (congrArg Sum.inr h))

theorem triple_bounds (T : BinaryTree) (a b c : Leaves T) :
    0 ≤ triple T a b c ∧ triple T a b c ≤ 1 := by
  induction T with
  | leaf => norm_num [triple]
  | node l r il ir =>
    cases a <;> cases b <;> cases c <;> simp only [triple]
    all_goals first | exact il _ _ _ | exact ir _ _ _ | norm_num

theorem quartet_bounds (T : BinaryTree) (a b c d : Leaves T) :
    0 ≤ quartet T a b c d ∧ quartet T a b c d ≤ 1 := by
  induction T with
  | leaf => norm_num [quartet]
  | node l r il ir =>
    cases a <;> cases b <;> cases c <;> cases d <;> simp only [quartet]
    all_goals first | exact il _ _ _ _ | exact ir _ _ _ _ |
      exact triple_bounds _ _ _ _ | norm_num

theorem quartet_nonneg (T : BinaryTree) (a b c d : Leaves T) :
    0 ≤ quartet T a b c d := (quartet_bounds T a b c d).1

theorem quartet_le_one (T : BinaryTree) (a b c d : Leaves T) :
    quartet T a b c d ≤ 1 := (quartet_bounds T a b c d).2

theorem triple_pair (T : BinaryTree) (a b c : Leaves T) :
    triple T a b c = triple T b a c := by
  induction T with
  | leaf => rfl
  | node l r il ir =>
    cases a <;> cases b <;> cases c <;> simp only [triple]
    · exact il _ _ _
    · exact ir _ _ _

theorem triple_resolution (T : BinaryTree) (a b c : Leaves T) :
    triple T a b c + triple T a c b + triple T b c a = 1 := by
  induction T with
  | leaf => simp only [triple]; ring
  | node l r il ir =>
    cases a <;> cases b <;> cases c <;> simp only [triple]
    · exact il _ _ _
    all_goals first | exact ir _ _ _ | ring

theorem quartet_pair_left (T : BinaryTree) (a b c d : Leaves T) :
    quartet T a b c d = quartet T b a c d := by
  induction T with
  | leaf => rfl
  | node l r il ir =>
    cases a <;> cases b <;> cases c <;> cases d <;> simp only [quartet]
    all_goals first | exact il _ _ _ _ | exact ir _ _ _ _ | exact triple_pair _ _ _ _

theorem quartet_pair_right (T : BinaryTree) (a b c d : Leaves T) :
    quartet T a b c d = quartet T a b d c := by
  induction T with
  | leaf => rfl
  | node l r il ir =>
    cases a <;> cases b <;> cases c <;> cases d <;> simp only [quartet]
    all_goals first | exact il _ _ _ _ | exact ir _ _ _ _ | exact triple_pair _ _ _ _

theorem quartet_pair_swap (T : BinaryTree) (a b c d : Leaves T) :
    quartet T a b c d = quartet T c d a b := by
  induction T with
  | leaf => rfl
  | node l r il ir =>
    cases a <;> cases b <;> cases c <;> cases d <;> simp only [quartet]
    all_goals first | exact il _ _ _ _ | exact ir _ _ _ _ | rfl

theorem quartet_resolution (T : BinaryTree) (a b c d : Leaves T) :
    quartet T a b c d + quartet T a c b d + quartet T a d b c = 1 := by
  induction T with
  | leaf => simp only [quartet]; ring
  | node l r il ir =>
    cases a <;> cases b <;> cases c <;> cases d
    all_goals rename_i a b c d
    all_goals simp only [quartet]
    all_goals first
      | exact il _ _ _ _
      | exact ir _ _ _ _
      | simpa only [add_comm, add_left_comm, add_assoc] using triple_resolution l a b c
      | simpa only [add_comm, add_left_comm, add_assoc] using triple_resolution l a b d
      | simpa only [add_comm, add_left_comm, add_assoc] using triple_resolution l a c d
      | simpa only [add_comm, add_left_comm, add_assoc] using triple_resolution l b c d
      | simpa only [add_comm, add_left_comm, add_assoc] using triple_resolution r a b c
      | simpa only [add_comm, add_left_comm, add_assoc] using triple_resolution r a b d
      | simpa only [add_comm, add_left_comm, add_assoc] using triple_resolution r a c d
      | simpa only [add_comm, add_left_comm, add_assoc] using triple_resolution r b c d
      | ring

/-- Every finite binary genealogy gives the required normalized quartet kernel. -/
theorem quartet_laws (T : BinaryTree) : QuartetLaws (quartet T) where
  pair_left := quartet_pair_left T
  pair_right := quartet_pair_right T
  pair_swap := quartet_pair_swap T
  resolution := quartet_resolution T

end RootBlob.BinaryTree
