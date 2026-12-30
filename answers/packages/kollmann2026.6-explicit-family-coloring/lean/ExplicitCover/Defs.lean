module

public import Mathlib.Tactic

set_option autoImplicit false

@[expose] public section

namespace ExplicitCover

abbrev Pick := ℕ × ℕ
abbrev Position := List Bool
abbrev Orientation := Position → Bool

inductive Tree where
  | tip (label : ℕ)
  | fork (left right : Tree)
  deriving DecidableEq

def Tree.labels : Tree → List ℕ
  | .tip x => [x]
  | .fork a b => a.labels ++ b.labels

def Tree.leaves (T : Tree) : Finset ℕ := T.labels.toFinset

def Tree.restrict : Tree → Finset ℕ → Option Tree
  | .tip x, A => if x ∈ A then some (.tip x) else none
  | .fork a b, A =>
      match a.restrict A, b.restrict A with
      | some U, some V => some (.fork U V)
      | some U, none => some U
      | none, some V => some V
      | none, none => none

def Tree.pick : Tree → Pick → Tree
  | .tip z, _ => .tip z
  | .fork (.tip x) (.tip y), (a, b) =>
      if (x = a ∧ y = b) ∨ (x = b ∧ y = a) then .tip b
      else .fork (.tip x) (.tip y)
  | .fork U V, p => .fork (U.pick p) (V.pick p)

def Tree.reduce (T : Tree) (S : List Pick) : Tree := S.foldl Tree.pick T

def Effective : Tree → List Pick → Prop
  | _, [] => True
  | T, p :: tail => T.pick p ≠ T ∧ Effective (T.pick p) tail

def Minimal (T : Tree) (S : List Pick) : Prop :=
  Effective T S ∧ ∃ x, T.reduce S = .tip x

def Target (T : Tree) (A : Finset ℕ) : Prop := A.Nonempty ∧ A ⊆ T.leaves

def Covers (T : Tree) (S : List Pick) (A : Finset ℕ) (survival : Bool) : Prop :=
  ∃ U x, T.restrict A = some U ∧ U.reduce S = .tip x ∧
    (survival = true → T.reduce S = .tip x)

def Coverable (T : Tree) (F : Finset (Finset ℕ)) (k : ℕ) : Prop :=
  ∃ C : List (List Pick), C.length ≤ k ∧ (∀ S ∈ C, Minimal T S) ∧
    ∀ A ∈ F, ∃ S ∈ C, Covers T S A false

def Tree.profileFrom : Tree → Position → Finset ℕ → Bool → List (Position × Bool)
  | .tip _, _, _, _ => []
  | .fork a b, p, A, survival =>
      if a.leaves ∩ A = ∅ then
        (if survival then [(p, true)] else []) ++ b.profileFrom (p ++ [true]) A survival
      else if b.leaves ∩ A = ∅ then
        (if survival then [(p, false)] else []) ++ a.profileFrom (p ++ [false]) A survival
      else a.profileFrom (p ++ [false]) A true ++ b.profileFrom (p ++ [true]) A true

def Tree.profile (T : Tree) (A : Finset ℕ) (survival : Bool) : List (Position × Bool) :=
  T.profileFrom [] A survival

def Extends (o : Orientation) (req : List (Position × Bool)) : Prop :=
  ∀ q ∈ req, o q.1 = q.2

def Tree.canonicalFrom : Tree → Position → Orientation → List Pick × ℕ
  | .tip x, _, _ => ([], x)
  | .fork a b, p, o =>
      let (s, x) := a.canonicalFrom (p ++ [false]) o
      let (t, y) := b.canonicalFrom (p ++ [true]) o
      if o p then (s ++ t ++ [(x, y)], y) else (s ++ t ++ [(y, x)], x)

def Tree.canonical (T : Tree) (o : Orientation) : List Pick :=
  (T.canonicalFrom [] o).1

def Conflict (T : Tree) (A B : Finset ℕ) : Prop :=
  ∃ p s, (p, s) ∈ T.profile A false ∧ (p, !s) ∈ T.profile B false

def Coloring {α : Type} (V : Finset α) (adj : α → α → Prop) (k : ℕ) : Prop :=
  ∃ c : α → ℕ, (∀ v ∈ V, c v < k) ∧
    ∀ v ∈ V, ∀ w ∈ V, adj v w → c v ≠ c w

def Bucket (T : Tree) (F : Finset (Finset ℕ)) (p : Position) (s : Bool) :
    Finset (Finset ℕ) := F.filter fun A => (p, s) ∈ T.profile A false

def SparseConflict (T : Tree) (choose : Position → Bool → Finset ℕ)
    (A B : Finset ℕ) : Prop :=
  ∃ p s, (p, s) ∈ T.profile A false ∧ (p, !s) ∈ T.profile B false ∧
    (A = choose p s ∨ B = choose p (!s))

def ValidGraph (V : Finset ℕ) (E : List (ℕ × ℕ)) : Prop :=
  E.Nodup ∧ ∀ edge ∈ E, edge.1 ∈ V ∧ edge.2 ∈ V ∧ edge.1 < edge.2

def GraphAdj (E : List (ℕ × ℕ)) (u v : ℕ) : Prop := (u, v) ∈ E ∨ (v, u) ∈ E

def edgeLabels (low high : ℕ → ℕ) : List (ℕ × ℕ) → ℕ → ℕ → Finset ℕ
  | [], _, _ => ∅
  | (u, v) :: es, i, vertex =>
      let tail := edgeLabels low high es (i + 1) vertex
      if vertex = u then insert (low i) tail
      else if vertex = v then insert (high i) tail
      else tail

def combFrom : List (ℕ × ℕ) → ℕ → Tree
  | [], _ => .tip 0
  | _ :: es, i => .fork (.fork (.tip (2*i + 1)) (.tip (2*i + 2))) (combFrom es (i + 1))

def combTree (E : List (ℕ × ℕ)) : Tree := combFrom E 0

def combTarget (E : List (ℕ × ℕ)) (v : ℕ) : Finset ℕ :=
  insert 0 (edgeLabels (fun i => 2*i + 1) (fun i => 2*i + 2) E 0 v)

def perfectFrom : ℕ → ℕ → Tree
  | 0, i =>
      .fork (.fork (.tip (4*i)) (.tip (4*i + 1)))
        (.fork (.tip (4*i + 2)) (.tip (4*i + 3)))
  | h + 1, i => .fork (perfectFrom h i) (perfectFrom h (i + 2^h))

def perfectTarget (h : ℕ) (E : List (ℕ × ℕ)) (v : ℕ) : Finset ℕ :=
  ((Finset.range (2^h)).image fun i => 4*i) ∪
    edgeLabels (fun i => 4*i + 2) (fun i => 4*i + 3) E 0 v

def TreeChildSequence : List Pick → Prop
  | [] => True
  | p :: tail => (∀ q ∈ tail, q.2 ≠ p.1) ∧ TreeChildSequence tail

def sequenceCondition : List Pick → Prop
  | [] => True
  | p :: tail =>
    ((tail.getLast?.map Prod.snd).getD p.2 = p.2 ∨ ∃ q ∈ tail, q.1 = p.2) ∧
      sequenceCondition tail

def CPS (X : Finset ℕ) (S : List Pick) : Prop :=
  (∀ p ∈ S, p.1 ≠ p.2 ∧ p.1 ∈ X ∧ p.2 ∈ X) ∧ sequenceCondition S

def Opposed (U V : List (Position × Bool)) : Prop :=
  ∃ p s, (p, s) ∈ U ∧ (p, !s) ∈ V

def Requests {α : Type} (T : Tree) (F : Finset α) (sets : α → Finset ℕ)
    (survive : α → Bool) (k : ℕ) : Prop :=
  ∃ C : List (List Pick), C.length ≤ k ∧ (∀ S ∈ C, Minimal T S) ∧
    ∀ a ∈ F, ∃ S ∈ C, Covers T S (sets a) (survive a)

def middle (k : ℕ) := Nat.choose k (k / 2)

def darts (E : List Pick) : Finset Pick :=
  E.toFinset ∪ E.toFinset.image Prod.swap

def meets (a b : Pick) : Prop := a.1 = b.2 ∨ a.2 = b.1

def tripleTree (n : ℕ) := combTree (List.replicate n (0,0))

def triple (a : Pick) : Finset ℕ := {0,2*a.1+1,2*a.2+2}

end ExplicitCover

namespace ExplicitCover
open ExplicitCover.Tree Finset

namespace Pairs

abbrev Family := Finset (Finset ℕ)

def crossing (U V : Tree) (F : Family) : Family :=
  F.filter fun A => A ⊆ (fork U V).leaves ∧ U.leaves ∩ A ≠ ∅ ∧ V.leaves ∩ A ≠ ∅

def demand (C : Family) (x : ℕ) : ℕ := Fintype.card {A : ↥C // x ∈ A.val}

abbrev Job (C : Family) (k : ℕ) := ↥C ⊕ Fin (k-C.card)

def Jobs (F : Family) (k : ℕ) : Tree → Type :=
  Tree.rec (motive := fun _ => Type) (fun _ => Empty)
    (fun U V L R => Job (crossing U V F) k ⊕ L ⊕ R)

def Ranks (F : Family) (k : ℕ) : Tree → Prop :=
  Tree.rec (motive := fun _ => Prop) (fun _ => True)
    (fun U V L R => (crossing U V F).card ≤ k ∧ L ∧ R)

abbrev Slot (k : ℕ) := ℕ × Fin k

def Allowed (F : Family) (k : ℕ) :
    (T : Tree) → Jobs F k T → Slot k → Prop :=
  Tree.rec (motive := fun T => Jobs F k T → Slot k → Prop)
    (fun _ => Empty.elim)
    (fun U V L R j p =>
      let C := crossing U V F
      let high := demand C p.1 ≤ p.2.val
      Sum.elim (Sum.elim (fun A => p.1 ∈ A.val)
          (fun _ => p.1 ∈ (fork U V).leaves ∧ high))
        (Sum.elim (fun i => L i p ∧ high) (fun i => R i p ∧ high)) j)

def Slots (T : Tree) (F : Family) (k : ℕ) : Prop :=
  Ranks F k T ∧ ∃ e : Jobs F k T → Slot k, Function.Injective e ∧ ∀ j, Allowed F k T j (e j)

end Pairs

end ExplicitCover

namespace ExplicitCover
open ExplicitCover.Tree Finset

namespace Pairs

def table {k : ℕ} (F : Family) (m : Finset ℕ → Bool)
    (z : Fin k → ℕ) : Tree → (Fin k → ℕ) → Prop
  := Tree.rec (motive := fun _ => (Fin k → ℕ) → Prop)
    (fun x r => ∀ i, r i = x)
    (fun U V L R r => ∃ a b : Fin k → ℕ,
      L a ∧ R b ∧
      (∀ i, r i = a i ∨ r i = b i) ∧
      ∀ A ∈ crossing U V F, ∃ i, A = {a i,b i} ∧ (m A = true → z i ∈ A))

end Pairs

end ExplicitCover

namespace ExplicitCover
open ExplicitCover.Tree Finset

namespace Stars

def hub (u : ℕ) := Nat.pair u 0 + 1

def pin (u v : ℕ) := Nat.pair u (v+1) + 1

def brush (u : ℕ) : ℕ → Tree
  | 0 => .tip (hub u)
  | j+1 => .fork (.tip (pin u j)) (brush u j)

def blocks (n : ℕ) : ℕ → Tree
  | 0 => .tip 0
  | u+1 => .fork (brush u n) (blocks n u)

def path (u v : ℕ) : Finset (Finset ℕ) :=
  {{hub u,pin u v}, {pin u v,pin v u}, {hub v,pin v u}}

def edges (E : List Pick) :=
  E.toFinset.biUnion (fun e => path e.1 e.2)

def VertexCover (V : Finset ℕ) (E : List Pick) (k : ℕ) :=
  ∃ W ⊆ V, W.card ≤ k ∧ ∀ e ∈ E, e.1 ∈ W ∨ e.2 ∈ W

def separate (x : ℕ) (Y : Finset ℕ) : Tree → Prop
  | .tip _ => True
  | .fork U V =>
    (x ∈ U.leaves → (Y ∩ V.leaves).card ≤ 1 ∧ separate x Y U) ∧
    (x ∈ V.leaves → (Y ∩ U.leaves).card ≤ 1 ∧ separate x Y V)

end Stars

end ExplicitCover

namespace ExplicitCover.Raw

abbrev Arc := ℕ × ℕ
abbrev Pair := ℕ × ℕ

structure Network where
  root : ℕ
  arcs : Finset Arc
  deriving DecidableEq

def Network.nodes (N : Network) : Finset ℕ :=
  insert N.root ((N.arcs.image Prod.fst) ∪ (N.arcs.image Prod.snd))

def Network.parents (N : Network) (v : ℕ) : Finset ℕ :=
  (N.arcs.filter fun e => e.2 = v).image Prod.fst

def Network.children (N : Network) (v : ℕ) : Finset ℕ :=
  (N.arcs.filter fun e => e.1 = v).image Prod.snd

def Network.inDegree (N : Network) (v : ℕ) : ℕ := (N.parents v).card

def Network.outDegree (N : Network) (v : ℕ) : ℕ := (N.children v).card

def Network.leaves (N : Network) : Finset ℕ :=
  N.nodes.filter fun v => N.outDegree v = 0

def Network.reticulations (N : Network) : Finset ℕ :=
  N.nodes.filter fun v => N.inDegree v = 2

def arcRel (A : Finset Arc) (u v : ℕ) : Prop := (u, v) ∈ A

def Network.Binary (N : Network) : Prop :=
  N.inDegree N.root = 0 ∧
  (N.outDegree N.root = 2 ∨ N.nodes = {N.root}) ∧
  (∀ v, ¬ Relation.TransGen (arcRel N.arcs) v v) ∧
  (∀ v ∈ N.nodes, v ≠ N.root →
    (N.inDegree v = 1 ∧ (N.outDegree v = 0 ∨ N.outDegree v = 2)) ∨
      (N.inDegree v = 2 ∧ N.outDegree v = 1))

def Network.TreeChild (N : Network) : Prop :=
  N.Binary ∧
    ∀ v ∈ N.nodes, N.outDegree v ≠ 0 →
      ∃ w ∈ N.children v, N.inDegree w = 1

def Network.Normal (N : Network) : Prop :=
  N.TreeChild ∧
    ∀ e ∈ N.arcs, ¬ Relation.TransGen (arcRel (N.arcs.erase e)) e.1 e.2

def Network.Tree (T : Network) : Prop := T.Binary ∧ T.reticulations = ∅

noncomputable def Network.suppress : ℕ → Network → Network
  | 0, N => N
  | k + 1, N =>
    match (N.children N.root).toList with
    | [v] => Network.suppress k ⟨v, N.arcs.erase (N.root, v)⟩
    | _ =>
      match (N.nodes.filter fun v => N.inDegree v = 1 ∧ N.outDegree v = 1).toList with
      | [] => N
      | v :: _ =>
        let u := (N.parents v).toList.headD N.root
        let w := (N.children v).toList.headD N.root
        Network.suppress k ⟨N.root, insert (u, w) ((N.arcs.erase (u, v)).erase (v, w))⟩

noncomputable def Network.pick (N : Network) (p : Pair) : Network :=
  let (x, y) := p
  if x = y ∨ x ∉ N.leaves ∨ y ∉ N.leaves then N else
    match (N.parents x).toList, (N.parents y).toList with
    | [u], [v] =>
      if u = v then
        Network.suppress N.nodes.card ⟨N.root, N.arcs.erase (u, x)⟩
      else if N.inDegree u = 2 ∧ (v, u) ∈ N.arcs then
        Network.suppress N.nodes.card ⟨N.root, N.arcs.erase (v, u)⟩
      else N
    | _, _ => N

noncomputable def Network.reduce (N : Network) (S : List Pair) : Network :=
  S.foldl Network.pick N

def Effective : Network → List Pair → Prop
  | _, [] => True
  | N, p :: tail => N.pick p ≠ N ∧ Effective (N.pick p) tail

def MinimalReduction (N : Network) (S : List Pair) : Prop :=
  CPS N.leaves S ∧ Effective N S ∧ (N.reduce S).arcs = ∅

def Network.PartialSwitching (N : Network) (A : Finset Arc) : Prop :=
  A ⊆ N.arcs ∧
    (∀ e ∈ N.arcs, e.2 ∉ N.reticulations → e ∈ A) ∧
    (∀ h ∈ N.reticulations, 1 ≤ (A.filter fun e => e.2 = h).card)

noncomputable def Network.prune (N : Network) (A : Finset Arc) (Y : Finset ℕ) : Network := by
  classical
  let B := A.filter fun e => ∃ y ∈ Y, Relation.ReflTransGen (arcRel A) e.2 y
  exact Network.suppress N.nodes.card ⟨N.root, B⟩

def IsoOnLeaves (N M : Network) : Prop :=
  ∃ f : ℕ → ℕ, f N.root = M.root ∧
    (∀ x ∈ N.nodes, ∀ y ∈ N.nodes, f x = f y → x = y) ∧
    (∀ x ∈ N.leaves, f x = x) ∧
    N.nodes.image f = M.nodes ∧
    (N.arcs.image fun e => (f e.1, f e.2)) = M.arcs

def Subnetwork (N M : Network) : Prop :=
  M.Binary ∧ M.leaves.Nonempty ∧ M.leaves ⊆ N.leaves ∧
    ∃ A : Finset Arc, N.PartialSwitching A ∧
      IsoOnLeaves (N.prune A M.leaves) M

def Reduced (N M : Network) (S : List Pair) (survival : Bool) : Prop :=
  (M.reduce S).arcs = ∅ ∧ (survival = true → (N.reduce S).root = (M.reduce S).root)

open Finset Relation
noncomputable section
open scoped Classical
namespace Network

abbrev E (N : Network) := arcRel N.arcs

abbrev Reaches (N : Network) := ReflTransGen N.E

abbrev Before (N : Network) := TransGen N.E

structure Clean (N : Network) : Prop where
  root (v : ℕ) : ¬ N.E v N.root
  acyc (v : ℕ) : ¬ N.Before v v

def remap (x y v : ℕ) := if v = x then y else v

def splice (N : Network) (x y : ℕ) : Network :=
  ⟨remap x y N.root, (N.arcs.filter (fun a => a.1 ≠ x)).image fun a => (a.1, remap x y a.2)⟩

structure Can (N : Network) (x y : ℕ) : Prop where
  out : N.children x = {y}
  incoming : x = N.root ∨ N.inDegree x = 1

structure Rooted (N : Network) : Prop extends N.Clean where
  conn (v : ℕ) : v ∈ N.nodes → N.Reaches N.root v

def Step (N M : Network) : Prop := N.Rooted ∧ ∃ x y, N.Can x y ∧ M = N.splice x y

abbrev Moves (N M : Network) := ReflTransGen Step N M

def Stable (N : Network) : Prop := ∀ x y, ¬N.Can x y

def Below (N M : Network) : Prop := N.root = M.root ∧ N.arcs ⊆ M.arcs

def trim (N : Network) (p : Arc) : Network := ⟨N.root,N.arcs.erase p⟩

structure Part (N P : Network) : Prop where
  below : P.Below N
  reach : P.Rooted
  leaves : P.leaves ⊆ N.leaves

def Display (N M : Network) : Prop := M.Stable ∧ ∃ P, N.Part P ∧ P.Moves M

def switchings (N : Network) := N.arcs.powerset.filter N.PartialSwitching

def outputs (N : Network) : Finset Network :=
  N.switchings.biUnion fun A => ((N.leaves.powerset.erase ∅).image (N.prune A))

/-- Substitute a network for the leaf x. The root of H may change during a reduction. -/
def fill (B : Network) (x : ℕ) (H : Network) : Network :=
  ⟨remap x H.root B.root, (B.arcs.image fun e => (e.1,remap x H.root e.2)) ∪ H.arcs⟩

/-- The attachment vertex is the only allowed overlap. -/
structure Link (B : Network) (x : ℕ) (H : Network) : Prop where
  hole : x ∈ B.leaves
  apart (u : ℕ) : u ∈ B.nodes → u ∈ H.nodes → u = x

def words (X : Finset ℕ) : ℕ → Finset (List Pair)
  | 0 => {[]}
  | k+1 => insert [] ((X ×ˢ X).biUnion fun p => (words X k).image (p :: ·))

def SequenceOK (N : Network) (tc : Bool) (S : List Pair) :=
  MinimalReduction N S ∧ (tc = true → TreeChildSequence S)

def candidates (N : Network) (tc : Bool) :=
  (words N.leaves N.arcs.card).filter (SequenceOK N tc)

end Network
end
end ExplicitCover.Raw

namespace ExplicitCover
open Finset Relation

namespace Raw
namespace Network
noncomputable section
open scoped Classical

def combine (r : ℕ) (G H : Network) : Network :=
  ⟨r,{(r,G.root),(r,H.root)} ∪ G.arcs ∪ H.arcs⟩

structure Apart (r : ℕ) (G H : Network) : Prop where
  left : r ∉ G.nodes
  right : r ∉ H.nodes
  sep : Disjoint G.nodes H.nodes

inductive Represents : ExplicitCover.Tree → Network → Prop
  | tip (x : ℕ) : Represents (.tip x) ⟨x,∅⟩
  | fork {U V : ExplicitCover.Tree} {r : ℕ} {G H : Network} :
      Represents U G → Represents V H → Apart r G H → Represents (.fork U V) (combine r G H)

def Entries {α : Type} (N : Network) (F : Finset α) (target : α → Network)
    (mode : α → Bool) (tc : Bool) (k : ℕ) :=
  ∃ C : Finset (List Pair), C.card ≤ k ∧ (∀ S ∈ C, N.SequenceOK tc S) ∧
    ∀ a ∈ F, ∃ S ∈ C, Reduced N (target a) S (mode a)

def serves {α : Type} (N : Network) (F : Finset α) (target : α → Network)
    (mode : α → Bool) (C : Finset (List Pair)) :=
  ∀ a ∈ F, ∃ S ∈ C, Reduced N (target a) S (mode a)

def options {α : Type} (N : Network) (F : Finset α) (target : α → Network)
    (mode : α → Bool) (tc : Bool) (k : ℕ) :=
  (N.candidates tc).powerset.filter fun C =>
    C.card ≤ min k F.card ∧ N.serves F target mode C

def Decorates (T : ExplicitCover.Tree) (G : Network)
    (A : Finset ℕ) (M : Network) :=
  G.Display M ∧ ∃ U, T.restrict A = some U ∧ Represents U M

def clean (B : Network) (x : ℕ) (T : ExplicitCover.Tree) :=
  x ∈ B.leaves ∧ Disjoint (B.nodes.erase x) T.leaves

end
end Network
end Raw

end ExplicitCover

namespace ExplicitCover
open Finset Relation

namespace Raw
namespace Network
section

/-- A deterministic suppression order for evaluating finite instances. -/
def unarySet (N : Network) : Finset ℕ :=
  N.nodes.filter fun v => N.outDegree v = 1 ∧ (v = N.root ∨ N.inDegree v = 1)

def contract : ℕ → Network → Network
  | 0, N => N
  | k+1, N =>
    if N.unarySet = ∅ then N else
    let x := N.unarySet.sup id
    contract k (N.splice x ((N.children x).sup id))

def cut (N : Network) (p : Pair) : Option Arc :=
  let u := (N.parents p.1).sup id
  let v := (N.parents p.2).sup id
  if p.1 ≠ p.2 ∧ p.1 ∈ N.leaves ∧ p.2 ∈ N.leaves ∧ N.parents p.1 = {u} ∧
      N.parents p.2 = {v} then
    if u = v then some (u,p.1)
    else if 2 ≤ N.inDegree u ∧ (v,u) ∈ N.arcs then some (v,u)
    else none
  else none

def play (N : Network) (p : Pair) : Network :=
  match N.cut p with
  | none => N
  | some e => contract N.nodes.card (N.trim e)

def run (N : Network) (S : List Pair) := S.foldl play N

def live : Network → List Pair → Bool
  | N, [] => decide (N.arcs = ∅)
  | N, p::S => (N.cut p).isSome && live (N.play p) S

def tcCheck : List Pair → Bool
  | [] => true
  | p :: S => decide (∀ q ∈ S, q.2 ≠ p.1) && tcCheck S

def tailCheck : List Pair → Bool
  | [] => true
  | p :: S =>
    decide ((S.getLast?.map Prod.snd).getD p.2 = p.2 ∨ ∃ q ∈ S, q.1 = p.2) && tailCheck S

def cpsCheck (X : Finset ℕ) (S : List Pair) :=
  decide (∀ p ∈ S, p.1 ≠ p.2 ∧ p.1 ∈ X ∧ p.2 ∈ X) && tailCheck S

def passes (N : Network) (t : Bool) (S : List Pair) :=
  N.live S && cpsCheck N.leaves S && (!t || tcCheck S)

def changing : Network → List Pair → Prop
  | _, [] => True
  | N, p::S => N.play p ≠ N ∧ changing (N.play p) S

def AllowedRow (N : Network) (tc : Bool) (S : List Pair) :=
  CPS N.leaves S ∧ N.changing S ∧ (N.run S).arcs = ∅ ∧
    (tc = true → TreeChildSequence S)

def Hit (N M : Network) (S : List Pair) (s : Bool) :=
  (M.run S).arcs = ∅ ∧ (s = true → (N.run S).root = (M.run S).root)

def General {α : Type} (N : Network) (F : Finset α) (f : α → Network)
    (m : α → Bool) (tc : Bool) (k : ℕ) :=
  ∃ C : Finset (List Pair), C.card ≤ k ∧ (∀ S ∈ C, N.AllowedRow tc S) ∧
    ∀ i ∈ F, ∃ S ∈ C, N.Hit (f i) S (m i)

def verify {α : Type} (N : Network) (F : Finset α) (f : α → Network)
    (m : α → Bool) (tc : Bool) (k : ℕ) (C : Finset (List Pair)) : Bool :=
  decide (C.card ≤ min k F.card ∧
    (∀ S ∈ C, N.passes tc S = true) ∧
    ∀ i ∈ F, ∃ S ∈ C, ((f i).run S).arcs = ∅ ∧
      (m i = true → (N.run S).root = ((f i).run S).root))

def search {α : Type} (N : Network) (F : Finset α) (f : α → Network)
    (m : α → Bool) (tc : Bool) (k : ℕ) : Bool :=
  let Q := (words N.leaves N.arcs.card).filter fun S => N.passes tc S = true
  decide (((range (min k F.card + 1)).filter fun j =>
    ((Q.powersetCard j).filter fun C => N.verify F f m tc k C).Nonempty).Nonempty)

end
end Network
end Raw

end ExplicitCover

namespace ExplicitCover.Pairs
open Finset ExplicitCover.Tree

def boundary (F : Family) (T : Tree) : Finset ℕ :=
  T.leaves.filter fun x => ∃ A ∈ F, x ∈ A ∧ ¬ A ⊆ T.leaves

def mask (F : Family) (T : Tree) (x : ℕ) : Option ℕ :=
  if x ∈ boundary F T then some x else none

def thin (F : Family) (T : Tree) (x : Option ℕ) : Option ℕ :=
  x.bind (mask F T)

abbrev Marks (k : ℕ) := Fin k → Prop
abbrev Names (k : ℕ) := Fin k → Option ℕ

def compact {k : ℕ} (F : Family) (m : Finset ℕ → Bool) :
    Tree → Marks k → Names k → Prop :=
  Tree.rec (motive := fun _ => Marks k → Names k → Prop)
    (fun x _ s => (boundary F (tip x)).card ≤ k ∧ ∀ i, s i = mask F (tip x) x)
    (fun U V L R q s =>
      (boundary F (fork U V)).card ≤ k ∧ (crossing U V F).card ≤ k ∧
      ∃ (d : Fin k → Bool) (a b : Names k),
        L (fun i => q i ∧ d i = true) a ∧
        R (fun i => q i ∧ d i = false) b ∧
        (∀ i, s i = thin F (fork U V) (if d i then a i else b i)) ∧
        ∀ A ∈ crossing U V F, ∃ i x y,
          a i = some x ∧ b i = some y ∧ A = {x,y} ∧ (m A = true → q i))

end ExplicitCover.Pairs

namespace ExplicitCover.Pairs
open Finset ExplicitCover.Tree

def roster {k : ℕ} (F : Family) (m : Finset ℕ → Bool) (d : ℕ → ℕ) :
    Tree → (Fin k → ℕ) → Prop :=
  Tree.rec (motive := fun _ => (Fin k → ℕ) → Prop)
    (fun x r => ∀ i, r i = x)
    (fun U V L R r => ∃ (a b : Fin k → ℕ) (W : Finset (Fin k)),
      L a ∧ R b ∧ (∀ i, r i = a i ∨ r i = b i) ∧
      (∀ A ∈ crossing U V F, ∃ i, A = {a i,b i} ∧ (m A = true → i ∈ W)) ∧
      ∀ x, Nat.card {i : Fin k // r i = x ∧ i ∈ W} ≤ d x)

end ExplicitCover.Pairs
