module

public import Mathlib.Tactic

set_option autoImplicit false

@[expose] public section

namespace LevelOneCover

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

def Network.Switching (N : Network) (A : Finset Arc) : Prop :=
  A ⊆ N.arcs ∧
    (∀ e ∈ N.arcs, N.inDegree e.2 ≠ 2 → e ∈ A) ∧
    (∀ v ∈ N.reticulations, (A.filter fun e => e.2 = v).card = 1)

noncomputable def Network.hierarchy (N : Network) (A : Finset Arc) (Y : Finset ℕ) :
    Finset (Finset ℕ) := by
  classical
  exact (N.nodes.image fun u =>
    Y.filter (Relation.ReflTransGen (arcRel A) u)).erase ∅

def Network.Displays (N T : Network) : Prop :=
  T.Tree ∧ T.leaves ⊆ N.leaves ∧
    ∃ A, N.Switching A ∧
      N.hierarchy A T.leaves = T.hierarchy T.arcs T.leaves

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

def sequenceCondition : List Pair → Prop
  | [] => True
  | p :: tail =>
    ((tail.getLast?.map Prod.snd).getD p.2 = p.2 ∨ ∃ q ∈ tail, q.1 = p.2) ∧
      sequenceCondition tail

def CPS (X : Finset ℕ) (S : List Pair) : Prop :=
  (∀ p ∈ S, p.1 ≠ p.2 ∧ p.1 ∈ X ∧ p.2 ∈ X) ∧ sequenceCondition S

def Effective : Network → List Pair → Prop
  | _, [] => True
  | N, p :: tail => N.pick p ≠ N ∧ Effective (N.pick p) tail

def CommonReduction (N T : Network) (S : List Pair) : Prop :=
  CPS N.leaves S ∧ (N.reduce S).arcs = ∅ ∧ (T.reduce S).arcs = ∅

def CommonMinimal (N T : Network) : Prop :=
  ∃ S, CommonReduction N T S ∧ Effective N S

def undirected (A : Finset Arc) (u v : ℕ) : Prop :=
  (u,v) ∈ A ∨ (v,u) ∈ A

def Bridge (N : Network) (e : Arc) : Prop :=
  e ∈ N.arcs ∧ ¬Relation.TransGen (undirected (N.arcs.erase e)) e.1 e.2

noncomputable def cycleArcs (N : Network) : Finset Arc := by
  classical
  exact N.arcs.filter fun e => ¬Bridge N e

def LevelOne (N : Network) : Prop :=
  N.Binary ∧
    ∀ x ∈ N.reticulations, ∀ y ∈ N.reticulations, x ≠ y →
      ¬Relation.TransGen (undirected (cycleArcs N)) x y

def LongShortcut (N : Network) : Prop :=
  ∃ (e : Arc) (path : List ℕ), e ∈ N.arcs ∧
    path.head? = some e.1 ∧ path.getLast? = some e.2 ∧ 5 ≤ path.length ∧
    path.Nodup ∧ path.IsChain (arcRel (N.arcs.erase e))

def MinimalReduction (N : Network) (S : List Pair) : Prop :=
  CPS N.leaves S ∧ Effective N S ∧ (N.reduce S).arcs = ∅

def FiniteCover (N : Network) : Prop :=
  ∃ cover : Finset (List Pair),
    (∀ S ∈ cover, MinimalReduction N S) ∧
    ∀ T : Network, N.Displays T → ∃ S ∈ cover, (T.reduce S).arcs = ∅

def TripleCover (N : Network) : Prop :=
  ∀ T : Network, N.Displays T → T.leaves.card = 3 → CommonMinimal N T

def CommonSurvives (N T : Network) : Prop :=
  ∃ S : List Pair, MinimalReduction N S ∧ (T.reduce S).arcs = ∅ ∧
    (N.reduce S).root = (T.reduce S).root

def TreeChildSequence : List Pair → Prop
  | [] => True
  | p :: tail => (∀ q ∈ tail, q.2 ≠ p.1) ∧ TreeChildSequence tail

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

def Reduced (N M : Network) (S : List Pair) (survival : Bool) : Prop :=
  (M.reduce S).arcs = ∅ ∧ (survival = true → (N.reduce S).root = (M.reduce S).root)

end LevelOneCover

namespace LevelOneCover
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
end LevelOneCover
