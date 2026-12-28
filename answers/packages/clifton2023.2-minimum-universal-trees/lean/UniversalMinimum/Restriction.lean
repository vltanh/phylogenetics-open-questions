module

public import UniversalMinimum.Basic

@[expose] public section

namespace UniversalMinimum

theorem SameShape.emb {S T : Tree} (h : SameShape S T) : Emb S T := by
  induction h with
  | leaf => exact .leaf _
  | node _ _ h k => exact .branch h k
  | flip _ _ h k => exact .flip k h

theorem restrict_node (a b : Tree) (u : Leaf a → Bool) (v : Leaf b → Bool) :
    restrict (.node a b) (Sum.elim u v) =
      match restrict a u, restrict b v with
      | some x, some y => some (Tree.node x y)
      | some x, none => some x
      | none, some y => some y
      | none, none => none := by
  rw [restrict]
  rfl

theorem restrict_empty (T : Tree) : restrict T (fun _ => false) = none := by
  induction T with
  | leaf => rfl
  | node a b ia ib =>
    have eq : (fun _ : Leaf (.node a b) => false) =
        Sum.elim (fun _ => false) (fun _ => false) := by
      funext x
      change Sum (Leaf a) (Leaf b) at x
      cases x <;> rfl
    rw [eq,restrict_node,ia,ib]

theorem restrict_tip (T : Tree) : ∃ use, restrict T use = some .leaf := by
  induction T with
  | leaf => exact ⟨fun _ => true,rfl⟩
  | node a b ia ib =>
    obtain ⟨use,hu⟩ := ia
    refine ⟨Sum.elim use (fun _ => false),?_⟩
    rw [restrict_node,hu,restrict_empty]

theorem restriction_emb {S H : Tree} {use : Leaf H → Bool}
    (r : restrict H use = some S) : Emb S H := by
  induction H generalizing S with
  | leaf =>
    by_cases h : use () = true
    · simp only [restrict,h,ite_true,Option.some.injEq] at r
      subst S; exact .leaf _
    · simp [restrict,h] at r
  | node a b ia ib =>
    simp only [restrict] at r
    split at r
    · rename_i x y v u
      obtain rfl := Option.some.inj r
      exact .branch (ia v) (ib u)
    · rename_i x v u
      obtain rfl := Option.some.inj r
      exact .left (ia v)
    · rename_i y v u
      obtain rfl := Option.some.inj r
      exact .right (ib u)
    · contradiction

/-- The root recurrence is equivalent to taking a literal subset of the host's
leaves and ignoring daughter order in the resulting restriction. -/
theorem embedding_iff_restriction (S H : Tree) :
    Emb S H ↔ ∃ (use : Leaf H → Bool) (T : Tree), restrict H use = some T ∧ SameShape S T := by
  constructor
  · intro e
    induction e with
    | leaf H =>
      obtain ⟨use,eq⟩ := restrict_tip H
      exact ⟨use,.leaf,eq,.leaf⟩
    | @left s a b _ ih =>
      obtain ⟨use,T,eq,iso⟩ := ih
      exact ⟨Sum.elim use (fun _ => false),T,by
        rw [restrict_node,eq,restrict_empty],iso⟩
    | @right s a b _ ih =>
      obtain ⟨use,T,eq,iso⟩ := ih
      exact ⟨Sum.elim (fun _ => false) use,T,by
        rw [restrict_node,eq,restrict_empty],iso⟩
    | branch _ _ ia ib =>
      obtain ⟨left,x,lx,hx⟩ := ia; obtain ⟨right,y,ry,hy⟩ := ib
      exact ⟨Sum.elim left right,.node x y,by rw [restrict_node,lx,ry],.node hx hy⟩
    | flip _ _ ia ib =>
      obtain ⟨left,x,lx,hx⟩ := ia; obtain ⟨right,y,ry,hy⟩ := ib
      exact ⟨Sum.elim left right,.node x y,by rw [restrict_node,lx,ry],.flip hy hx⟩
  · rintro ⟨use,T,h,sh⟩
    exact sh.emb.trans (restriction_emb h)

end UniversalMinimum
