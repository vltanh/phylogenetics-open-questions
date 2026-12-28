module

public import HeadComponents.Defs

@[expose] public section

namespace HeadComponents

variable {α β : Type*}

namespace Tree

/-- The ordinary leaf-preserving isomorphism of non-plane rooted binary trees. -/
inductive Iso : Tree α → Tree α → Prop where
  | leaf (x : α) : Iso (.leaf x) (.leaf x)
  | direct {a b c d} : Iso a c → Iso b d → Iso (.fork a b) (.fork c d)
  | cross {a b c d} : Iso a d → Iso b c → Iso (.fork a b) (.fork c d)

theorem iso_refl (t : Tree α) : Iso t t := by
  induction t with
  | leaf x => exact .leaf x
  | fork a b ha hb => exact .direct ha hb

theorem iso_symm {a b : Tree α} (h : Iso a b) : Iso b a := by
  induction h with
  | leaf x => exact .leaf x
  | direct h k ih ik => exact .direct ih ik
  | cross h k ih ik => exact .cross ik ih

theorem iso_trans {a b c : Tree α} (h : Iso a b) (k : Iso b c) : Iso a c := by
  induction h generalizing c with
  | leaf x => cases k; exact .leaf x
  | direct ha hb ia ib =>
    cases k with
    | direct ka kb => exact .direct (ia ka) (ib kb)
    | cross ka kb => exact .cross (ia ka) (ib kb)
  | cross ha hb ia ib =>
    cases k with
    | direct ka kb => exact .cross (ia kb) (ib ka)
    | cross ka kb => exact .direct (ia kb) (ib ka)

def isoSetoid (α : Type*) : Setoid (Tree α) where
  r := Iso
  iseqv := ⟨iso_refl, iso_symm, iso_trans⟩

end Tree

abbrev UnorderedTree (α : Type*) := Quotient (Tree.isoSetoid α)

noncomputable def unorderedTaxa (t : UnorderedTree α) : Multiset α :=
  t.out.taxa

/-- Each entry is the sibling subtree on the path from cycle top to root.
    The list order is bottom-to-top, while each sibling tree is non-plane. -/
abbrev Exterior (α : Type*) := List (UnorderedTree α)

noncomputable def exteriorTaxa (e : Exterior α) : Multiset α := (e.map unorderedTaxa).sum

/-- Exact cycle coordinates. No network edges outside the unique cycle move. -/
structure Network (α : Type*) where
  exterior : Exterior α
  core : Core α

namespace Network

noncomputable def taxa (N : Network α) : Multiset α := exteriorTaxa N.exterior + N.core.taxa

def Good (N : Network α) : Prop := N.core.Valid ∧ N.taxa.Nodup

def signature (N : Network α) : Exterior α × Multiset α :=
  (N.exterior, N.core.taxa)

/-- The local head move generators in the exact single-cycle normal form. -/
def Adj (N M : Network α) : Prop := N.exterior = M.exterior ∧ Step α N.core M.core

inductive Connected : Network α → Network α → Prop where
  | refl (N) : Connected N N
  | step {N M} : Adj N M → Connected N M
  | symm {N M} : Connected N M → Connected M N
  | trans {N M K} : Connected N M → Connected M K → Connected N K

end Network
end HeadComponents
