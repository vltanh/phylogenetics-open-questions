module

public import UniversalMinimum.Defs

@[expose] public section

namespace UniversalMinimum

theorem leaves_pos (T : Tree) : 0 < leaves T := by
  induction T <;> simp_all [leaves]

theorem Emb.refl (T : Tree) : Emb T T := by
  induction T with
  | leaf => exact .leaf _
  | node a b ia ib => exact .branch ia ib

theorem Emb.node_iff {s t a b : Tree} :
    Emb (.node s t) (.node a b) ↔ Emb (.node s t) a ∨ Emb (.node s t) b ∨
      (Emb s a ∧ Emb t b) ∨ (Emb t a ∧ Emb s b) := by
  constructor
  · intro h
    cases h with
    | left h => exact Or.inl h
    | right h => exact Or.inr (Or.inl h)
    | branch h k => exact Or.inr (Or.inr (Or.inl ⟨h, k⟩))
    | flip h k => exact Or.inr (Or.inr (Or.inr ⟨h, k⟩))
  · rintro (h | h | ⟨h,k⟩ | ⟨h,k⟩)
    · exact .left h
    · exact .right h
    · exact .branch h k
    · exact .flip h k

theorem Emb.trans {S T U : Tree} (first : Emb S T) (second : Emb T U) : Emb S U := by
  induction second generalizing S with
  | leaf _ => cases first; exact .leaf _
  | left _ ih => exact .left (ih first)
  | right _ ih => exact .right (ih first)
  | branch h k ih jk =>
    cases first with
    | leaf _ => exact .leaf _
    | left e => exact .left (ih e)
    | right e => exact .right (jk e)
    | branch e f => exact .branch (ih e) (jk f)
    | flip e f => exact .flip (ih e) (jk f)
  | flip h k ih jk =>
    cases first with
    | leaf _ => exact .leaf _
    | left e => exact .right (jk e)
    | right e => exact .left (ih e)
    | branch e f => exact .flip (ih f) (jk e)
    | flip e f => exact .branch (ih f) (jk e)

def pad : ℕ → Tree → Tree
  | 0, t => t
  | k+1, t => .node .leaf (pad k t)

theorem pad_size (k : ℕ) (T : Tree) : leaves (pad k T) = leaves T + k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [pad, leaves, ih]; omega

theorem pad_contains (k : ℕ) (T : Tree) : Emb T (pad k T) := by
  induction k with
  | zero => exact .refl _
  | succ _ h => exact .right h

theorem universal_iff_up_to (n : ℕ) (H : Tree) : Universal n H ↔ UniversalUpTo n H := by
  refine ⟨fun h T ht => ?_, fun h T ht => h T ht.le⟩
  exact (pad_contains (n - leaves T) T).trans (h _ (by rw [pad_size, Nat.add_sub_of_le ht]))

theorem graft_nil (tip : Tree) : graft [] tip = tip := rfl
theorem graft_cons (a : Tree) (ts : List Tree) (tip : Tree) :
    graft (a::ts) tip = .node a (graft ts tip) := rfl

theorem graft_size (ts : List Tree) (tip : Tree) :
    leaves (graft ts tip) = (ts.map leaves).sum + leaves tip := by
  induction ts with
  | nil => simp [graft]
  | cons a ts ih => simp [graft_cons, leaves, ih, Nat.add_assoc]

inductive Dominates {α β : Type*} (r : α → β → Prop) : List α → List β → Prop
  | nil (ys : List β) : Dominates r [] ys
  | skip {xs : List α} {y : β} {ys : List β} :
      Dominates r xs ys → Dominates r xs (y::ys)
  | take {x : α} {xs : List α} {y : β} {ys : List β} :
      r x y → Dominates r xs ys → Dominates r (x::xs) (y::ys)

theorem Dominates.append {α β : Type*} {r : α → β → Prop} {xs zs : List α}
    {ys ws : List β} (a : Dominates r xs ys) (b : Dominates r zs ws) :
    Dominates r (xs ++ zs) (ys ++ ws) := by
  induction a with
  | nil ys =>
    simp only [List.nil_append]
    induction ys with
    | nil => exact b
    | cons _ _ ih => exact .skip ih
  | skip h ih => exact .skip ih
  | take q h ih => exact .take q ih

theorem Dominates.graft {xs ys : List Tree} {terminal host : Tree}
    (h : Dominates Emb xs ys) (t : Emb terminal host) : Emb (graft xs terminal) (graft ys host) := by
  induction h with
  | nil ys =>
    induction ys with
    | nil => exact t
    | cons _ _ ih => exact .right ih
  | skip _ ih => exact .right ih
  | take e _ ih => exact .branch e ih

end UniversalMinimum
