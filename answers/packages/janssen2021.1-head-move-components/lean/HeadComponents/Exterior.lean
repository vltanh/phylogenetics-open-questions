import HeadComponents.Connectivity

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

theorem iso_taxa {a b : Tree α} (h : Iso a b) : a.taxa = b.taxa := by
  induction h with
  | leaf x => rfl
  | direct h k ih ik => simp [ih, ik]
  | cross h k ih ik => simp [ih, ik, add_comm]

def isoSetoid (α : Type*) : Setoid (Tree α) where
  r := Iso
  iseqv := ⟨iso_refl, iso_symm, iso_trans⟩

end Tree

abbrev UnorderedTree (α : Type*) := Quotient (Tree.isoSetoid α)

def unorderedTaxa (t : UnorderedTree α) : Multiset α :=
  Quotient.lift Tree.taxa (fun _ _ h => Tree.iso_taxa h) t

/-- Each entry is the sibling subtree on the path from cycle top to root.
    The list order is bottom-to-top, while each sibling tree is non-plane. -/
abbrev Exterior (α : Type*) := List (UnorderedTree α)

def exteriorTaxa (e : Exterior α) : Multiset α := (e.map unorderedTaxa).sum

/-- Exact cycle coordinates. No network edges outside the unique cycle move. -/
structure Network (α : Type*) where
  exterior : Exterior α
  core : Core α

namespace Network

def taxa (N : Network α) : Multiset α := exteriorTaxa N.exterior + N.core.taxa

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

theorem connected_signature {N M : Network α} (h : Connected N M) :
    N.signature = M.signature := by
  induction h with
  | refl N => rfl
  | step h => exact Prod.ext h.1 (step_taxa h.2)
  | symm h ih => exact ih.symm
  | trans h k ih ik => exact ih.trans ik

theorem lift_core (e : Exterior α) {c d : Core α} (h : Reach c d) :
    Connected (⟨e, c⟩ : Network α) ⟨e, d⟩ := by
  induction h with
  | refl c => exact .refl _
  | step h => exact .step ⟨rfl, h⟩
  | symm h ih => exact .symm ih
  | trans h k ih ik => exact .trans ih ik

/-- Complete component classification in the exact one-cycle representation. -/
theorem connected_iff {N M : Network α} (hN : N.Good) (hM : M.Good) :
    Connected N M ↔ N.signature = M.signature := by
  constructor
  · exact connected_signature
  · intro he
    rcases N with ⟨e, c⟩
    rcases M with ⟨f, d⟩
    have hef : e = f := congrArg Prod.fst he
    have hcd : c.taxa = d.taxa := congrArg Prod.snd he
    subst f
    exact lift_core e ((core_connected_iff hN.1 hM.1).mpr hcd)

theorem connected_preserves_taxa {N M : Network α} (h : Connected N M) :
    N.taxa = M.taxa := by
  have hs := connected_signature h
  have he := congrArg Prod.fst hs
  have hc := congrArg Prod.snd hs
  exact congrArg₂ (· + ·) (congrArg exteriorTaxa he) hc

/-- Thus comparison of two finite signatures decides membership in one component. -/
theorem signature_test_correct {N M : Network α} (hN : N.Good) (hM : M.Good) :
    (N.exterior = M.exterior ∧ N.core.taxa = M.core.taxa) ↔ Connected N M := by
  rw [connected_iff hN hM]
  exact Prod.ext_iff.symm

end Network
end HeadComponents
