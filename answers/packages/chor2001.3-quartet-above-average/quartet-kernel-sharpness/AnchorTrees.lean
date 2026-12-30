module

public import Mathlib.Tactic

@[expose] public section

namespace QuartetSharp

inductive Binary (X : Type*)
  | leaf : X → Binary X
  | fork : Binary X → Binary X → Binary X

def Binary.leaves {X : Type*} : Binary X → List X
  | .leaf x => [x]
  | .fork l r => l.leaves ++ r.leaves

def Binary.map {X Y : Type*} (f : X → Y) : Binary X → Binary Y
  | .leaf x => .leaf (f x)
  | .fork l r => .fork (l.map f) (r.map f)

theorem Binary.map_leaves {X Y : Type*} (f : X → Y) (t : Binary X) :
    (t.map f).leaves = t.leaves.map f := by
  induction t with
  | leaf x => rfl
  | fork l r il ir => simp [map,leaves,il,ir]

theorem branch_with_leaves {X : Type*} (l : List X) (ne : l ≠ []) : ∃ t : Binary X, t.leaves = l := by
  induction l with
  | nil => contradiction
  | cons a l ih =>
    by_cases empty : l=[]
    · subst l; exact ⟨.leaf a,rfl⟩
    · obtain ⟨t,ht⟩ := ih empty
      exact ⟨.fork (.leaf a) t, by simp [Binary.leaves,ht]⟩

/-- The tree is rooted at the pendant edge of the first anchor. The distinguished
leaf 'none' is the second anchor; ordinary leaves are 'some a'. -/
inductive Spine (X : Type*)
  | target : Spine X
  | node : Binary X → Spine X → Spine X

inductive Focus {X : Type*} : Binary (Option X) → Spine X → Prop
  | target : Focus (.leaf none) .target
  | left {t s} (b : Binary X) : Focus t s → Focus (.fork (b.map some) t) (.node b s)
  | right {t s} (b : Binary X) : Focus t s → Focus (.fork t (b.map some)) (.node b s)

variable {X : Type*} [DecidableEq X]

theorem no_anchor (t : Binary (Option X)) (h : t.leaves.count none = 0) :
    ∃ b : Binary X, b.map some = t := by
  induction t with
  | leaf z =>
    cases z with
    | none => simp [Binary.leaves] at h
    | some x => exact ⟨.leaf x,rfl⟩
  | fork l r il ir =>
    simp [Binary.leaves,List.count_append] at h
    obtain ⟨u,hu⟩ := il h.1
    obtain ⟨v,hv⟩ := ir h.2
    exact ⟨.fork u v, by simp [Binary.map,hu,hv]⟩

theorem focus_every_tree (t : Binary (Option X)) (h : t.leaves.count none = 1) :
    ∃ s, Focus t s := by
  induction t with
  | leaf z =>
    cases z with
    | none => exact ⟨.target,.target⟩
    | some x => simp [Binary.leaves] at h
  | fork l r il ir =>
    simp only [Binary.leaves,List.count_append] at h
    by_cases z : l.leaves.count none = 0
    · obtain ⟨b,hb⟩ := no_anchor l z
      obtain ⟨s,hs⟩ := ir (by omega)
      rw [← hb]
      exact ⟨.node b s,.left b hs⟩
    · have zr : r.leaves.count none = 0 := by omega
      obtain ⟨b,hb⟩ := no_anchor r zr
      obtain ⟨s,hs⟩ := il (by omega)
      rw [← hb]
      exact ⟨.node b s,.right b hs⟩

theorem focus_of_permutation (t : Binary (Option X)) (l : List X) (h : t.leaves.Perm (none :: l.map some)) :
    ∃ s, Focus t s := by
  apply focus_every_tree
  rw [h.count_eq none]
  simp [List.count_eq_zero.mpr (show none ∉ l.map some by simp)]

omit [DecidableEq X] in
theorem Focus.has_anchor {t : Binary (Option X)} {s : Spine X} (h : Focus t s) :
    none ∈ t.leaves := by
  induction h with
  | target => simp [Binary.leaves]
  | left b _ ih => simp [Binary.leaves,ih]
  | right b _ ih => simp [Binary.leaves,ih]

inductive Which | tied | before | after deriving DecidableEq

def probe (left right : Bool) (rest : Which) : Which :=
  if left then (if right then .tied else .before) else if right then .after else rest

/-- Compute the quartet displayed by the tree from its root at the first anchor.
The child away from the second anchor either contains both query leaves, one
specified query leaf, or neither. Recurse in the last case. -/
def treeQuartet (a b : X) : Binary (Option X) → Which
  | .leaf _ => .tied
  | .fork l r =>
    if none ∈ l.leaves then
      probe (r.leaves.contains (some a)) (r.leaves.contains (some b)) (treeQuartet a b l)
    else probe (l.leaves.contains (some a)) (l.leaves.contains (some b)) (treeQuartet a b r)

def depth (a : X) : Spine X → ℕ
  | .target => 0
  | .node b s => if a ∈ b.leaves then 0 else (depth a s)+1

def height : Spine X → ℕ
  | .target => 0
  | .node _ s => height s+1

theorem depth_le (a : X) (s : Spine X) : depth a s ≤ height s := by
  induction s with
  | target => rfl
  | node b s ih => simp only [depth,height]; split <;> omega

def position (s : Spine X) (a : X) : Fin (height s+1) := ⟨depth a s,by have := depth_le a s; omega⟩

def relative (i j : ℕ) : Which := if i=j then .tied else if i<j then .before else .after

private theorem step_probe (l r : Bool) (a b : ℕ) :
    probe l r (relative a b) = relative (if l then 0 else a+1) (if r then 0 else b+1) := by
  cases l <;> cases r <;> simp [probe,relative]

theorem tree_reads_position {t : Binary (Option X)} {s : Spine X} (h : Focus t s) (a b : X) :
    treeQuartet a b t = relative (position s a).val (position s b).val := by
  induction h with
  | target => rfl
  | left branch hs ih =>
    simp [treeQuartet,Binary.map_leaves,position,depth] at ih ⊢
    rw [ih]
    simpa using step_probe (decide (a ∈ branch.leaves)) (decide (b ∈ branch.leaves)) _ _
  | right branch hs ih =>
    simp [treeQuartet,hs.has_anchor,Binary.map_leaves,position,depth] at ih ⊢
    rw [ih]
    simpa using step_probe (decide (a ∈ branch.leaves)) (decide (b ∈ branch.leaves)) _ _

end QuartetSharp
