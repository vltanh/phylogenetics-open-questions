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


/-!
Literal directed-edge operations for the hand graph bridge.  The graph is an
actual edge relation on a finite vertex type, not a record containing an assumed
normal-form correspondence.  Fresh subdivision vertices have type `Option V`.
The old reticulation vertex is removed, then the fresh vertex is renamed back.
-/

namespace HeadComponentsChallenge.Literal

variable {V I : Type*}

abbrev Digraph (V : Type*) := V → V → Prop

def deleteArc (E : Digraph V) (a b : V) : Digraph V :=
  fun x y => E x y ∧ ¬ (x = a ∧ y = b)

/-- `none` is a genuinely fresh subdivision vertex. -/
def subdivide (E : Digraph V) (a b : V) : Digraph (Option V)
  | some x, some y => deleteArc E a b x y
  | some x, none => x = a
  | none, some y => y = b
  | none, none => False

def adjacent (E : Digraph V) (x y : V) : Prop := E x y ∨ E y x

def withinTwo (E : Digraph V) (x y : V) : Prop :=
  x = y ∨ adjacent E x y ∨ ∃ z, adjacent E x z ∧ adjacent E z y

@[simp] theorem adjacent_fresh (E : Digraph V) (a b x : V) :
    adjacent (subdivide E a b) (some x) none ↔ x = a ∨ x = b := by
  sorry

theorem adjacent_old (E : Digraph V) (a b x y : V)
    (hxa : x ≠ a) (hxb : x ≠ b) :
    adjacent (subdivide E a b) (some x) (some y) ↔ adjacent E x y := by
  sorry

/-- Exact radius criterion in a literal subdivided graph; no coordinate model is
    used in its hypotheses. -/
theorem radius_iff (E : Digraph V) (v p h a b : V)
    (hn : ∀ x, adjacent E v x ↔ x = p ∨ x = h) :
    withinTwo (subdivide E a b) (some v) none ↔
      v = a ∨ v = b ∨ p = a ∨ p = b ∨ h = a ∨ h = b := by
  sorry

theorem deleted_neighbors (E : Digraph V) (u v p h : V)
    (huv : u ≠ v) (hpu : p ≠ u)
    (hin : ∀ x, E x v ↔ x = u ∨ x = p)
    (hout : ∀ y, E v y ↔ y = h) :
    ∀ x, adjacent (deleteArc E u v) v x ↔ x = p ∨ x = h := by
  sorry

/-- Definition 7's local-radius condition forces the target arc to meet the old
    head, its other parent, or its child.  The reticulation degrees imply this. -/
theorem head_target_exhaustion (E : Digraph V) (u v p h a b : V)
    (huv : u ≠ v) (hpu : p ≠ u)
    (hin : ∀ x, E x v ↔ x = u ∨ x = p)
    (hout : ∀ y, E v y ↔ y = h) :
    withinTwo (subdivide (deleteArc E u v) a b) (some v) none ↔
      v = a ∨ v = b ∨ p = a ∨ p = b ∨ h = a ∨ h = b := by
  sorry

/-- Removing a degree-(1,1) vertex, including the vertex itself. -/
def suppress (E : Digraph V) (v p h : V) : Digraph V :=
  fun x y => x ≠ v ∧ y ≠ v ∧ (E x y ∨ (x = p ∧ y = h))

/-- The literal delete, subdivide, suppress, reattach sequence, with fresh head. -/
def finished (E : Digraph V) (u v p h a b : V) : Digraph (Option V) :=
  fun x y => suppress (subdivide (deleteArc E u v) a b) (some v) (some p) (some h) x y ∨
    (x = some u ∧ y = none)

def reuse [DecidableEq V] (v x : V) : Option V := if x = v then none else some x

/-- The usual three-arc head rewiring, keeping the old name for the fresh head. -/
def headRewire (E : Digraph V) (u v p h a b : V) : Digraph V :=
  fun x y => deleteArc (deleteArc (deleteArc (deleteArc E u v) p v) v h) a b x y ∨
    (x = p ∧ y = h) ∨ (x = u ∧ y = v) ∨
    (x = a ∧ y = v) ∨ (x = v ∧ y = b)

theorem reuse_injective [DecidableEq V] (v : V) : Function.Injective (reuse v) := by
  sorry

theorem reuse_avoids_old [DecidableEq V] (v x : V) : reuse v x ≠ some v := by
  sorry

/-- Reuse covers exactly the vertices remaining after the old head is removed. -/
theorem reuse_range [DecidableEq V] (v : V) (z : Option V) :
    (∃ x, reuse v x = z) ↔ z ≠ some v := by
  sorry

/-- This is an identity of actual edge relations, proved from the local degrees;
    it is not a definition asserting that coordinates represent head moves. -/
theorem literal_rewire_eq [DecidableEq V] (E : Digraph V) (u v p h a b : V)
    (huv : u ≠ v) (hpv : p ≠ v) (hhv : h ≠ v) (hav : a ≠ v) (hbv : b ≠ v)
    (hin : ∀ x, E x v ↔ x = u ∨ x = p)
    (hout : ∀ y, E v y ↔ y = h) :
    (fun x y => finished E u v p h a b (reuse v x) (reuse v y)) =
      headRewire E u v p h a b := by
  sorry

/-- Every edge whose source lies outside the edited source set is unchanged. -/
theorem exterior_unchanged (E : Digraph V) (u v p h a b x y : V)
    (hxu : x ≠ u) (hxp : x ≠ p) (hxv : x ≠ v) (hxa : x ≠ a) :
    headRewire E u v p h a b x y ↔ E x y := by
  sorry

/-- Cardinalities of the actual finite incoming and outgoing neighbor sets. -/
noncomputable def inDegree (E : Digraph V) (x : V) : ℕ := Nat.card {y // E y x}
noncomputable def outDegree (E : Digraph V) (x : V) : ℕ := Nat.card {y // E x y}

theorem outDegree_transport (E F : Digraph V) (x : V) (e : V ≃ V)
    (he : ∀ y, F x y ↔ E x (e y)) : outDegree F x = outDegree E x := by
  sorry

theorem inDegree_transport (E F : Digraph V) (x : V) (e : V ≃ V)
    (he : ∀ y, F y x ↔ E (e y) x) : inDegree F x = inDegree E x := by
  sorry

/-- An increasing natural-number ranking is a concrete acyclicity witness. -/
def Ranked (E : Digraph V) : Prop := ∃ r : V → ℕ, ∀ x y, E x y → r x < r y

/-- The ranking excludes every nonempty directed closed walk. -/
theorem ranked_no_cycle (E : Digraph V) (hr : Ranked E) (x : V) :
    ¬ Relation.TransGen E x x := by
  sorry

/-- Literal rooted graph data; our network statements use finite vertex types. -/
structure Rooted (V A : Type*) where
  edge : Digraph V
  root : V
  taxon : V → Option A

namespace Rooted

variable {A : Type*}

def withEdges (G : Rooted V A) (E : Digraph V) : Rooted V A :=
  ⟨E, G.root, G.taxon⟩

/-- Binary degrees and distinct leaf labels, with exactly the designated
    reticulation. No component or move correspondence is included here. -/
def Shape (G : Rooted V A) (v : V) : Prop :=
  G.root ≠ v ∧ G.taxon G.root = none ∧ G.taxon v = none ∧
  inDegree G.edge G.root = 0 ∧ outDegree G.edge G.root = 1 ∧
  inDegree G.edge v = 2 ∧ outDegree G.edge v = 1 ∧
  (∀ x, x ≠ G.root → x ≠ v → inDegree G.edge x = 1 ∧
    ((G.taxon x = none ∧ outDegree G.edge x = 2) ∨
      (G.taxon x ≠ none ∧ outDegree G.edge x = 0))) ∧
  (∀ x y a, G.taxon x = some a → G.taxon y = some a → x = y)

def IsTierOne (G : Rooted V A) (v : V) : Prop := Ranked G.edge ∧ G.Shape v

/-- The intrinsic ranking and binary degrees imply that every vertex is
    reached from the designated root; reachability is not an assumed field. -/
theorem root_reaches (G : Rooted V A) (v : V) (hG : G.IsTierOne v) (x : V) :
    Relation.ReflTransGen G.edge G.root x := by
  sorry

theorem shape_withEdges (G : Rooted V A) (F : Digraph V) (v : V)
    (hd : ∀ x, inDegree F x = inDegree G.edge x ∧ outDegree F x = outDegree G.edge x) :
    (G.withEdges F).Shape v ↔ G.Shape v := by
  sorry

/-- A literal nontrivial distance-1 head operation between valid tier-one graphs.
    The output is defined by the fresh-vertex procedure, not by coordinate rules. -/
def HeadMove [DecidableEq V] (G H : Rooted V A) : Prop :=
  G.root = H.root ∧ G.taxon = H.taxon ∧
  ∃ u v p h a b,
    G.IsTierOne v ∧ H.IsTierOne v ∧ u ≠ p ∧ u ≠ v ∧ p ≠ v ∧ h ≠ v ∧
    a ≠ v ∧ b ≠ v ∧ deleteArc G.edge u v a b ∧
    (∀ x, G.edge x v ↔ x = u ∨ x = p) ∧
    (∀ y, G.edge v y ↔ y = h) ∧
    H.edge = (fun x y => finished G.edge u v p h a b (reuse v x) (reuse v y)) ∧
    withinTwo (subdivide (deleteArc G.edge u v) a b) (some v) none

end Rooted

/-- Concrete port vertices. `outside` can contain any finite remaining graph. -/
inductive Port (I : Type*) where
  | outside : I → Port I
  | u | p | v | h | a | b
  deriving DecidableEq, Fintype

namespace Port

variable (K : Digraph (Port I))

/-- The background contains neither of the two internal patch vertices. -/
def splitContext : Digraph (Port I) :=
  fun x y => K x y ∧ x ≠ v ∧ x ≠ h ∧ y ≠ v ∧ y ≠ h

def splitBefore : Digraph (Port I) := fun x y =>
  splitContext K x y ∨ (x = u ∧ y = v) ∨ (x = p ∧ y = v) ∨
    (x = v ∧ y = h) ∨ (x = h ∧ y = a) ∨ (x = h ∧ y = b)

def splitAfter : Digraph (Port I) := fun x y =>
  splitContext K x y ∨ (x = u ∧ y = v) ∨ (x = p ∧ y = h) ∨
    (x = h ∧ y = v) ∨ (x = h ∧ y = a) ∨ (x = v ∧ y = b)

/-- The side/focus interchange has no background edges out of p or at v. -/
def swapContext : Digraph (Port I) :=
  fun x y => K x y ∧ x ≠ p ∧ x ≠ v ∧ y ≠ v

def swapBefore : Digraph (Port I) := fun x y =>
  swapContext K x y ∨ (x = u ∧ y = v) ∨ (x = p ∧ y = v) ∨
    (x = p ∧ y = a) ∨ (x = v ∧ y = h)

def swapAfter : Digraph (Port I) := fun x y =>
  swapContext K x y ∨ (x = u ∧ y = v) ∨ (x = p ∧ y = v) ∨
    (x = p ∧ y = h) ∨ (x = v ∧ y = a)

/-- The split patch is extracted from four ordinary raw neighbor equations.
    No hypothesis equates the graph with a coordinate realization. -/
theorem split_extract (E : Digraph (Port I))
    (hinv : ∀ x, E x v ↔ x = u ∨ x = p)
    (houtv : ∀ y, E v y ↔ y = h)
    (hinh : ∀ x, E x h ↔ x = v)
    (houth : ∀ y, E h y ↔ y = a ∨ y = b) :
    E = splitBefore E := by
  sorry

/-- The swap patch is likewise extracted from the raw local neighborhoods. -/
theorem swap_extract (E : Digraph (Port I))
    (hinv : ∀ x, E x v ↔ x = u ∨ x = p)
    (houtv : ∀ y, E v y ↔ y = h)
    (houtp : ∀ y, E p y ↔ y = v ∨ y = a) :
    E = swapBefore E := by
  sorry

/-- A focus split is exactly one literal head rewiring in arbitrary background. -/
theorem split_rewire :
    headRewire (splitBefore K) u v p h h b = splitAfter K := by
  sorry

/-- Interchanging the adjacent pendant and focus is exactly one head rewiring. -/
theorem swap_rewire :
    headRewire (swapBefore K) u v p h p a = swapAfter K := by
  sorry

theorem split_literal [DecidableEq I] :
    (fun x y => finished (splitBefore K) u v p h h b (reuse v x) (reuse v y)) =
      splitAfter K := by
  sorry

theorem swap_literal [DecidableEq I] :
    (fun x y => finished (swapBefore K) u v p h p a (reuse v x) (reuse v y)) =
      swapAfter K := by
  sorry

theorem split_radius :
    withinTwo (subdivide (deleteArc (splitBefore K) u v) h b) (some v) none := by
  sorry

theorem swap_radius :
    withinTwo (subdivide (deleteArc (swapBefore K) u v) p a) (some v) none := by
  sorry

theorem split_ranked [DecidableEq I] (hr : Ranked (splitBefore K)) :
    Ranked (splitAfter K) := by
  sorry

/-- The swap is acyclic under the natural pendant-frontier ranking condition.
    The condition is explicit; general DAG extraction is not silently assumed. -/
theorem swap_ranked (r : Port I → ℕ)
    (hr : ∀ x y, swapBefore K x y → r x < r y) (hva : r v < r a) :
    Ranked (swapAfter K) := by
  sorry

def splitOutPerm [DecidableEq I] : Port I → Equiv.Perm (Port I)
  | p => Equiv.swap v h
  | v => Equiv.swap h b
  | h => Equiv.swap v b
  | _ => Equiv.refl _

def splitInPerm [DecidableEq I] : Port I → Equiv.Perm (Port I)
  | v => Equiv.swap p h
  | h => Equiv.swap v p
  | b => Equiv.swap h v
  | _ => Equiv.refl _

def swapOutPerm [DecidableEq I] : Port I → Equiv.Perm (Port I)
  | p => Equiv.swap a h
  | v => Equiv.swap a h
  | _ => Equiv.refl _

def swapInPerm [DecidableEq I] : Port I → Equiv.Perm (Port I)
  | a => Equiv.swap p v
  | h => Equiv.swap p v
  | _ => Equiv.refl _

theorem split_out_transport [DecidableEq I] (x y : Port I) :
    splitAfter K x y ↔ splitBefore K x (splitOutPerm x y) := by
  sorry

theorem split_in_transport [DecidableEq I] (x y : Port I) :
    splitAfter K y x ↔ splitBefore K (splitInPerm x y) x := by
  sorry

theorem swap_out_transport [DecidableEq I] (x y : Port I) :
    swapAfter K x y ↔ swapBefore K x (swapOutPerm x y) := by
  sorry

theorem swap_in_transport [DecidableEq I] (x y : Port I) :
    swapAfter K y x ↔ swapBefore K (swapInPerm x y) x := by
  sorry

/-- The realization preserves every vertex's incoming and outgoing degrees. -/
theorem split_degrees [DecidableEq I] (x : Port I) :
    inDegree (splitAfter K) x = inDegree (splitBefore K) x ∧
      outDegree (splitAfter K) x = outDegree (splitBefore K) x := by
  sorry

theorem swap_degrees [DecidableEq I] (x : Port I) :
    inDegree (swapAfter K) x = inDegree (swapBefore K) x ∧
      outDegree (swapAfter K) x = outDegree (swapBefore K) x := by
  sorry

theorem split_exterior (x y : Port I) (hxp : x ≠ p) (hxv : x ≠ v) (hxh : x ≠ h) :
    splitAfter K x y ↔ splitBefore K x y := by
  sorry

theorem swap_exterior (x y : Port I) (hxp : x ≠ p) (hxv : x ≠ v) :
    swapAfter K x y ↔ swapBefore K x y := by
  sorry

/-- A split realizes a legal literal distance-1 head move of actual finite
    binary rooted graphs, preserving the fixed root and every leaf label. -/
theorem split_headMove {A : Type*} [Fintype I] [DecidableEq I]
    (G : Rooted (Port I) A) (hE : G.edge = splitBefore K) (hG : G.IsTierOne v) :
    Rooted.HeadMove G (G.withEdges (splitAfter K)) := by
  sorry

/-- The adjacent-side swap realizes a legal move under an explicit increasing
    ranking that places both pendant roots below the reticulation. -/
theorem swap_headMove {A : Type*} [Fintype I] [DecidableEq I]
    (G : Rooted (Port I) A) (hE : G.edge = swapBefore K) (hG : G.IsTierOne v)
    (r : Port I → ℕ) (hr : ∀ x y, G.edge x y → r x < r y) (hva : r v < r a) :
    Rooted.HeadMove G (G.withEdges (swapAfter K)) := by
  sorry

/-- Raw-graph split soundness with neighborhood hypotheses, rather than an
    assumed normal-form/graph correspondence. -/
theorem split_from_neighborhood {A : Type*} [Fintype I] [DecidableEq I]
    (G : Rooted (Port I) A) (hG : G.IsTierOne v)
    (hinv : ∀ x, G.edge x v ↔ x = u ∨ x = p)
    (houtv : ∀ y, G.edge v y ↔ y = h)
    (hinh : ∀ x, G.edge x h ↔ x = v)
    (houth : ∀ y, G.edge h y ↔ y = a ∨ y = b) :
    Rooted.HeadMove G (G.withEdges (splitAfter G.edge)) := by
  sorry

/-- Raw-graph swap soundness with the explicit pendant-frontier ranking. -/
theorem swap_from_neighborhood {A : Type*} [Fintype I] [DecidableEq I]
    (G : Rooted (Port I) A) (hG : G.IsTierOne v)
    (hinv : ∀ x, G.edge x v ↔ x = u ∨ x = p)
    (houtv : ∀ y, G.edge v y ↔ y = h)
    (houtp : ∀ y, G.edge p y ↔ y = v ∨ y = a)
    (r : Port I → ℕ) (hr : ∀ x y, G.edge x y → r x < r y) (hva : r v < r a) :
    Rooted.HeadMove G (G.withEdges (swapAfter G.edge)) := by
  sorry

end Port
end HeadComponentsChallenge.Literal
