module

public import Mathlib.Tactic

set_option autoImplicit false

@[expose] public section

namespace ReticulateTargets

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

def TreeChildSequence : List Pair → Prop
  | [] => True
  | p :: tail => (∀ q ∈ tail, q.2 ≠ p.1) ∧ TreeChildSequence tail

def MinimalReduction (N : Network) (S : List Pair) : Prop :=
  CPS N.leaves S ∧ Effective N S ∧ (N.reduce S).arcs = ∅

inductive Shape where
  | tip (x : ℕ)
  | fork (root : ℕ) (a b : Shape)
  | triangle (root side hybrid : ℕ) (a h : Shape)
  | shortcut (root outer inner hybrid : ℕ) (a b h : Shape)
  | diamond (root left right hybrid : ℕ) (a b h : Shape)

def Shape.root : Shape → ℕ
  | .tip v | .fork v _ _ | .triangle v _ _ _ _ |
      .shortcut v _ _ _ _ _ _ | .diamond v _ _ _ _ _ _ => v

def Shape.vertices : Shape → List ℕ
  | .tip x => [x]
  | .fork r a b => [r] ++ a.vertices ++ b.vertices
  | .triangle r s v a h => [r, s, v] ++ a.vertices ++ h.vertices
  | .shortcut r s t v a b h | .diamond r s t v a b h =>
      [r, s, t, v] ++ a.vertices ++ b.vertices ++ h.vertices

def Shape.edges : Shape → Finset Arc
  | .tip _ => ∅
  | .fork r a b => {(r, a.root), (r, b.root)} ∪ a.edges ∪ b.edges
  | .triangle r s v a h =>
      {(r, v), (r, s), (s, v), (s, a.root), (v, h.root)} ∪ a.edges ∪ h.edges
  | .shortcut r s t v a b h =>
      {(r, v), (r, s), (s, t), (t, v), (s, a.root), (t, b.root), (v, h.root)} ∪
        a.edges ∪ b.edges ∪ h.edges
  | .diamond r s t v a b h =>
      {(r, s), (r, t), (s, v), (t, v), (s, a.root), (t, b.root), (v, h.root)} ∪
        a.edges ∪ b.edges ∪ h.edges

def Shape.graph (P : Shape) : Network := ⟨P.root, P.edges⟩

def Shape.ports : Shape → List Shape
  | .tip _ => []
  | .fork _ a b | .triangle _ _ _ a b => [a, b]
  | .shortcut _ _ _ _ a b h | .diamond _ _ _ _ a b h => [a, b, h]

def Shape.weight : Shape → ℕ
  | .tip _ => 1
  | .fork _ a b => max (a.weight * b.weight) (a.weight + b.weight)
  | .triangle _ _ _ a h => a.weight * h.weight + h.weight
  | .shortcut _ _ _ _ a b h =>
      h.weight + max (a.weight * b.weight * h.weight) (b.weight * h.weight + a.weight)
  | .diamond _ _ _ _ a b h =>
      h.weight + max (a.weight * b.weight * h.weight) (a.weight + b.weight)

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

def Cover (N : Network) (F : Finset (List Pair)) (survival tc : Bool) : Prop :=
  (∀ S ∈ F, MinimalReduction N S ∧ (tc = true → TreeChildSequence S)) ∧
    ∀ M : Network, Subnetwork N M → ∃ S ∈ F, Reduced N M S survival

def FiniteCover (N : Network) (tc : Bool) : Prop :=
  ∃ F : Finset (List Pair), Cover N F false tc

def Optimal (N : Network) (survival tc : Bool) (k : ℕ) : Prop :=
  (∃ F : Finset (List Pair), Cover N F survival tc ∧ F.card = k) ∧
    ∀ F : Finset (List Pair), Cover N F survival tc → k ≤ F.card

def ShortArms (N : Network) : Prop :=
  ∀ r h : ℕ, h ∈ N.reticulations →
    ((cycleArcs N).filter fun e => e.1 = r).card = 2 →
    ∀ path : List ℕ, path.head? = some r → path.getLast? = some h →
      path.Nodup → path.IsChain (arcRel (cycleArcs N)) → path.length ≤ 3

def RootTriangleOnly (N : Network) : Prop :=
  ∃ a h : ℕ, N.reticulations = {h} ∧
    (N.root, a) ∈ N.arcs ∧ (N.root, h) ∈ N.arcs ∧ (a, h) ∈ N.arcs

def Shape.OnlyTriangles : Shape → Prop
  | .tip _ => True
  | .fork _ a b | .triangle _ _ _ a b => a.OnlyTriangles ∧ b.OnlyTriangles
  | .shortcut _ _ _ _ _ _ _ | .diamond _ _ _ _ _ _ _ => False

def Shape.ValueDomain (P : Shape) : Prop :=
  P.OnlyTriangles ∨
    match P with
    | .diamond _ _ _ _ a b h => a.OnlyTriangles ∧ b.OnlyTriangles ∧ h.OnlyTriangles
    | _ => False

def GridValue (x y z : ℕ) : ℕ :=
  x*y*z + z*max x y + (if z = 1 then min x y else if x = 1 ∧ y = 1 then 1 else 0)

def Shape.subnetworkValue (P : Shape) : ℕ :=
  match P with
  | .diamond _ _ _ _ a b h => GridValue a.weight b.weight h.weight
  | _ => (P.ports.map Shape.weight).prod

end ReticulateTargets

namespace ReticulateTargets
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

inductive Family
  | all
  | orchard
  | treeChild
  deriving DecidableEq

def Family.accept : Family → Network → Prop
  | .all, _ => True
  | .orchard, M => ∃ S, MinimalReduction M S
  | .treeChild, M => M.TreeChild

def queries (N : Network) (q : Family) := N.outputs.filter q.accept

def Covers (N : Network) (q : Family) (F : Finset (List Pair)) (surv tc : Bool) : Prop :=
  (∀ S ∈ F, N.SequenceOK tc S) ∧
    ∀ T, Subnetwork N T → q.accept T → ∃ S ∈ F, Reduced N T S surv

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
    else if N.inDegree u = 2 ∧ (v,u) ∈ N.arcs then some (v,u)
    else none
  else none

def play (N : Network) (p : Pair) : Network :=
  match N.cut p with
  | none => N
  | some e => contract N.nodes.card (N.trim e)

def run (N : Network) (S : List Pair) := S.foldl play N

def plays (N : Network) := (N.leaves ×ˢ N.leaves).filter fun p => (N.cut p).isSome

def rows : ℕ → Network → Finset (List Pair)
  | 0, N => if N.arcs = ∅ then {[]} else ∅
  | k+1, N => if N.arcs = ∅ then {[]} else
    N.plays.biUnion fun p => (rows k (N.play p)).image (List.cons p)

def game (N : Network) := rows N.arcs.card N

def viable (N M : Network) : Bool :=
  decide ((∀ u ∈ M.nodes, u ≠ M.root → (M.parents u).Nonempty) ∧ M.leaves ⊆ N.leaves)

def instances (N : Network) :=
  (N.arcs.powerset.filter (fun A => N.viable ⟨N.root,A⟩)).image
    (fun A => contract N.nodes.card ⟨N.root,A⟩)

def serves (N M : Network) (S : List Pair) (s : Bool) : Bool :=
  decide ((M.run S).arcs = ∅ ∧ (s = true → (N.run S).root = (M.run S).root))

def tcCheck : List Pair → Bool
  | [] => true
  | p :: S => decide (∀ q ∈ S, q.2 ≠ p.1) && tcCheck S

def eligible (N : Network) (tc : Bool) :=
  N.game.filter fun S => tc = true → tcCheck S

def accepts : Family → Network → Bool
  | .all, _ => true
  | .orchard, M => decide M.game.Nonempty
  | .treeChild, M => decide (∀ v ∈ M.nodes, M.outDegree v ≠ 0 →
      ∃ w ∈ M.children v, M.inDegree w = 1)

def demands (N : Network) (q : Family) := N.instances.filter fun M => accepts q M

def remaining (N : Network) (s : Bool) (S : List Pair) (T : Finset Network) :=
  T.filter fun M => ¬N.serves M S s

def solve (N : Network) (s tc : Bool) : ℕ → Finset Network → Bool
  | 0, T => decide (T.card = 0)
  | k+1, T => decide (T.card = 0 ∨ ∃ M ∈ T, ∃ S ∈ N.eligible tc,
      N.serves M S s ∧ N.solve s tc k (N.remaining s S T))

def test (N : Network) (q : Family) (s tc : Bool) (k : ℕ) :=
  N.solve s tc k (N.demands q)

end Network

open Network

def residual (N : Network) (S : List Pair) (T : Finset Network) (surv : Bool) :=
  T.filter fun M => ¬Reduced N M S surv

def feasible (N : Network) (surv tc : Bool) : ℕ → Finset Network → Prop
  | 0, T => T = ∅
  | k+1, T => T = ∅ ∨ ∃ M ∈ T, ∃ S ∈ N.candidates tc, Reduced N M S surv ∧
      feasible N surv tc k (residual N S T surv)

def Matches (B H : Network) (x : ℕ) (S I O : List Pair) : Prop :=
  (∀ T, B.Display T → x ∉ T.leaves → ∀ s, Reduced (B.fill x H) T S s ↔ Reduced B T O s) ∧
  (∀ U, H.Display U → ∀ s, Reduced (B.fill x H) U S s ↔
    Reduced H U I s ∧ (s = true → (B.reduce O).root = x)) ∧
  (∀ T U, B.Display T → H.Display U → x ∈ T.leaves → T.arcs ≠ ∅ →
    ∀ s, Reduced (B.fill x H) (T.fill x U) S s ↔ Reduced B T O s ∧ Reduced H U I true)

namespace Shape

def Short : Shape → Prop
  | .tip _ => True
  | .fork _ a b | .triangle _ _ _ a b => a.Short ∧ b.Short
  | .diamond _ _ _ _ a b h => a.Short ∧ b.Short ∧ h.Short
  | .shortcut _ _ _ _ _ _ _ => False

def survivalCost : Shape → ℕ
  | .tip _ => 1
  | .fork _ a b => max (a.survivalCost*b.survivalCost) (a.survivalCost+b.survivalCost)
  | .triangle _ _ _ a h => a.survivalCost*h.survivalCost + h.survivalCost
  | .diamond _ _ _ _ a b h => GridValue a.survivalCost b.survivalCost h.survivalCost
  | .shortcut _ _ _ _ _ _ _ => 0

def ordinaryCost : Shape → ℕ
  | .tip _ => 1
  | .fork _ a b | .triangle _ _ _ a b => a.survivalCost*b.survivalCost
  | .diamond _ _ _ _ a b h => GridValue a.survivalCost b.survivalCost h.survivalCost
  | .shortcut _ _ _ _ _ _ _ => 0

end Shape
end
end ReticulateTargets
