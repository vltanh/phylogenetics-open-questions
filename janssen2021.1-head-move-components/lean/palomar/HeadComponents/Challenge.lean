import Mathlib


/-!
The exact two-side representation of a single-reticulation blob.  Lists start at
the reticulation end of a side.  A side reversal is a choice of coordinates, not
a paid head move.  No result is asserted here about extracting these coordinates
from an arbitrary graph; that separate boundary is documented in GraphBridge.md.
-/

namespace HeadComponentsChallenge

variable {α β : Type*}

inductive Tree (α : Type*) where
  | leaf : α → Tree α
  | fork : Tree α → Tree α → Tree α
  deriving DecidableEq

namespace Tree

def leaves : Tree α → List α
  | .leaf x => [x]
  | .fork a b => leaves a ++ leaves b

def weight : Tree α → ℕ
  | .leaf _ => 0
  | .fork a b => weight a + weight b + 1

def taxa (t : Tree α) : Multiset α := t.leaves

@[simp] theorem taxa_leaf (x : α) : (leaf x).taxa = {x} := by
  sorry

@[simp] theorem taxa_fork (a b : Tree α) : (fork a b).taxa = a.taxa + b.taxa := by
  sorry

theorem leaves_ne_nil (t : Tree α) : t.leaves ≠ [] := by
  sorry

theorem weight_zero (t : Tree α) : t.weight = 0 ↔ ∃ x, t = leaf x := by
  sorry

end Tree

def forestTaxa (ts : List (Tree α)) : Multiset α := (ts.map Tree.taxa).sum

def forestWeight (ts : List (Tree α)) : ℕ := (ts.map Tree.weight).sum

@[simp] theorem forestTaxa_nil : forestTaxa ([] : List (Tree α)) = 0 := by
  sorry

@[simp] theorem forestTaxa_cons (t : Tree α) (ts : List (Tree α)) :
    forestTaxa (t :: ts) = t.taxa + forestTaxa ts := by
  sorry

@[simp] theorem forestTaxa_append (as bs : List (Tree α)) :
    forestTaxa (as ++ bs) = forestTaxa as + forestTaxa bs := by
  sorry

@[simp] theorem forestTaxa_leaf_map (xs : List α) :
    forestTaxa (xs.map Tree.leaf) = (xs : Multiset α) := by
  sorry

@[simp] theorem forestWeight_nil : forestWeight ([] : List (Tree α)) = 0 := by
  sorry

@[simp] theorem forestWeight_cons (t : Tree α) (ts : List (Tree α)) :
    forestWeight (t :: ts) = t.weight + forestWeight ts := by
  sorry

@[simp] theorem forestWeight_append (as bs : List (Tree α)) :
    forestWeight (as ++ bs) = forestWeight as + forestWeight bs := by
  sorry

structure Core (α : Type*) where
  left : List (Tree α)
  right : List (Tree α)
  focus : Tree α
  deriving DecidableEq

namespace Core

def Valid (c : Core α) : Prop := c.left ≠ [] ∨ c.right ≠ []

def taxa (c : Core α) : Multiset α :=
  forestTaxa c.left + forestTaxa c.right + c.focus.taxa

def forest (c : Core α) : List (Tree α) := c.focus :: (c.left ++ c.right)

def pack (h : Tree α) (ts : List (Tree α)) : Core α := ⟨ts, [], h⟩

def Packed (ts : List (Tree α)) (c : Core α) : Prop :=
  c.right = [] ∧ c.focus :: c.left = ts

@[simp] theorem pack_valid (h : Tree α) (ts : List (Tree α)) :
    (pack h ts).Valid ↔ ts ≠ [] := by
  sorry

theorem packed_taxa {ts : List (Tree α)} {c : Core α} (hc : Packed ts c) :
    c.taxa = forestTaxa ts := by
  sorry

theorem packed_length {ts : List (Tree α)} {c : Core α}
    (hp : Packed ts c) (hc : c.Valid) : 2 ≤ ts.length := by
  sorry

theorem packed_exists {ts : List (Tree α)} (ht : 2 ≤ ts.length) :
    ∃ c : Core α, Packed ts c ∧ c.Valid := by
  sorry

end Core

/-- Positive generators; the equivalence closure also permits inverse merges. -/
inductive Local (α : Type*) : Core α → Core α → Prop where
  | splitLeft (l r : List (Tree α)) (a b : Tree α) (hv : l ≠ [] ∨ r ≠ []) :
      Local α ⟨l, r, .fork a b⟩ ⟨a :: l, r, b⟩
  | splitRight (l r : List (Tree α)) (a b : Tree α) (hv : l ≠ [] ∨ r ≠ []) :
      Local α ⟨l, r, .fork a b⟩ ⟨l, a :: r, b⟩
  | splitLeftRev (l r : List (Tree α)) (a b : Tree α) (hv : l ≠ [] ∨ r ≠ []) :
      Local α ⟨l, r, .fork a b⟩ ⟨b :: l, r, a⟩
  | splitRightRev (l r : List (Tree α)) (a b : Tree α) (hv : l ≠ [] ∨ r ≠ []) :
      Local α ⟨l, r, .fork a b⟩ ⟨l, b :: r, a⟩
  | swapLeft (l r : List (Tree α)) (a h : Tree α) :
      Local α ⟨a :: l, r, h⟩ ⟨h :: l, r, a⟩
  | swapRight (l r : List (Tree α)) (a h : Tree α) :
      Local α ⟨l, a :: r, h⟩ ⟨l, h :: r, a⟩

/-- Reflection exchanges the names of the two sides and is the same graph. -/
inductive Step (α : Type*) : Core α → Core α → Prop where
  | local {c d} : Local α c d → Step α c d
  | mirror (l r : List (Tree α)) (h : Tree α) (hv : l ≠ [] ∨ r ≠ []) :
      Step α ⟨l, r, h⟩ ⟨r, l, h⟩

/-- Finite undirected reachability, with coordinate reflection permitted. -/
inductive Reach {α : Type*} : Core α → Core α → Prop where
  | refl (c) : Reach c c
  | step {c d} : Step α c d → Reach c d
  | symm {c d} : Reach c d → Reach d c
  | trans {c d e} : Reach c d → Reach d e → Reach c e

end HeadComponentsChallenge


namespace HeadComponentsChallenge

variable {α β : Type*}

theorem local_taxa {c d : Core α} (h : Local α c d) : c.taxa = d.taxa := by
  sorry

theorem step_taxa {c d : Core α} (h : Step α c d) : c.taxa = d.taxa := by
  sorry

theorem reach_taxa {c d : Core α} (h : Reach c d) : c.taxa = d.taxa := by
  sorry

theorem local_valid {c d : Core α} (h : Local α c d) : c.Valid ∧ d.Valid := by
  sorry

theorem step_valid {c d : Core α} (h : Step α c d) : c.Valid ∧ d.Valid := by
  sorry

theorem reach_valid_iff {c d : Core α} (h : Reach c d) : c.Valid ↔ d.Valid := by
  sorry

theorem reach_valid {c d : Core α} (h : Reach c d) (hc : c.Valid) : d.Valid := by
  sorry

private theorem loc {c d : Core α} (h : Local α c d) : Reach c d := by
  sorry

/-- A two-move transfer. The guard is exactly the no-parallel-arc guard. -/
theorem transfer_left (l r : List (Tree α)) (a h : Tree α)
    (hv : l ≠ [] ∨ r ≠ []) :
    Reach (⟨a :: l, r, h⟩ : Core α) ⟨l, a :: r, h⟩ := by
  sorry

theorem transfer_right (l r : List (Tree α)) (a h : Tree α)
    (hv : l ≠ [] ∨ r ≠ []) :
    Reach (⟨l, a :: r, h⟩ : Core α) ⟨a :: l, r, h⟩ := by
  sorry

/-- Seven paid head moves swap two adjacent side subtrees. -/
theorem swap_top_left (l r : List (Tree α)) (a b h : Tree α) :
    Reach (⟨a :: b :: l, r, h⟩ : Core α) ⟨b :: a :: l, r, h⟩ := by
  sorry

/-- Side permutations are consequences of local head moves, not extra generators. -/
theorem side_perm {l l' : List (Tree α)} (p : l.Perm l') :
    ∀ (r : List (Tree α)) (h : Tree α),
      Reach (⟨l, r, h⟩ : Core α) ⟨l', r, h⟩ := by
  sorry

private theorem move_front (pre : List β) (x : β) (post : List β) :
    (pre ++ x :: post).Perm (x :: (pre ++ post)) := by
  sorry

/-- Any reordering of the focus and side subtrees can be carried out locally. -/
theorem packed_perm {fs gs : List (Tree α)} (p : fs.Perm gs) :
    ∀ (c d : Core α), Core.Packed fs c → Core.Packed gs d → c.Valid → d.Valid → Reach c d := by
  sorry

theorem collect_right (r : List (Tree α)) :
    ∀ (l : List (Tree α)) (h : Tree α), l ≠ [] →
      Reach (⟨l, r, h⟩ : Core α) ⟨r.reverse ++ l, [], h⟩ := by
  sorry

/-- Every coordinate core reaches a core with all side trees on one side. -/
theorem gather {c : Core α} (hc : c.Valid) :
    ∃ d : Core α, d.right = [] ∧ d.Valid ∧ Reach c d := by
  sorry

theorem zero_weight_forest (fs : List (Tree α)) (hw : forestWeight fs = 0) :
    ∃ xs : List α, fs = xs.map Tree.leaf := by
  sorry

theorem positive_weight_forest (fs : List (Tree α)) (hw : 0 < forestWeight fs) :
    ∃ pre a b post, fs = pre ++ Tree.fork a b :: post := by
  sorry

/-- Removing forks terminates and yields the actual multiset of leaf labels. -/
theorem flatten_packed_aux (k : ℕ) :
    ∀ (fs : List (Tree α)) (c : Core α), forestWeight fs = k →
      Core.Packed fs c → c.Valid →
      ∃ (xs : List α) (d : Core α), 2 ≤ xs.length ∧
        Core.Packed (xs.map Tree.leaf) d ∧ d.Valid ∧ Reach c d := by
  sorry

theorem flatten_core {c : Core α} (hc : c.Valid) :
    ∃ (xs : List α) (d : Core α), 2 ≤ xs.length ∧
      Core.Packed (xs.map Tree.leaf) d ∧ d.Valid ∧ Reach c d := by
  sorry

/-- Complete classification, with no bounded-taxon or fixed-shape assumption. -/
theorem core_connected_iff {c d : Core α} (hc : c.Valid) (hd : d.Valid) :
    Reach c d ↔ c.taxa = d.taxa := by
  sorry

end HeadComponentsChallenge


namespace HeadComponentsChallenge

variable {α β : Type*}

namespace Tree

/-- The ordinary leaf-preserving isomorphism of non-plane rooted binary trees. -/
inductive Iso : Tree α → Tree α → Prop where
  | leaf (x : α) : Iso (.leaf x) (.leaf x)
  | direct {a b c d} : Iso a c → Iso b d → Iso (.fork a b) (.fork c d)
  | cross {a b c d} : Iso a d → Iso b c → Iso (.fork a b) (.fork c d)

theorem iso_refl (t : Tree α) : Iso t t := by
  sorry

theorem iso_symm {a b : Tree α} (h : Iso a b) : Iso b a := by
  sorry

theorem iso_trans {a b c : Tree α} (h : Iso a b) (k : Iso b c) : Iso a c := by
  sorry

theorem iso_taxa {a b : Tree α} (h : Iso a b) : a.taxa = b.taxa := by
  sorry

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
  sorry

theorem lift_core (e : Exterior α) {c d : Core α} (h : Reach c d) :
    Connected (⟨e, c⟩ : Network α) ⟨e, d⟩ := by
  sorry

/-- Complete component classification in the exact one-cycle representation. -/
theorem connected_iff {N M : Network α} (hN : N.Good) (hM : M.Good) :
    Connected N M ↔ N.signature = M.signature := by
  sorry

theorem connected_preserves_taxa {N M : Network α} (h : Connected N M) :
    N.taxa = M.taxa := by
  sorry

/-- Thus comparison of two finite signatures decides membership in one component. -/
theorem signature_test_correct {N M : Network α} (hN : N.Good) (hM : M.Good) :
    (N.exterior = M.exterior ∧ N.core.taxa = M.core.taxa) ↔ Connected N M := by
  sorry

end Network
end HeadComponentsChallenge
