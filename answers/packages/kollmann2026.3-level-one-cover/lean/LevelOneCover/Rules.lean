module

public import LevelOneCover.Defs

set_option autoImplicit false

@[expose] public section

namespace LevelOneCover
open Finset Relation

namespace Network

section

variable {N M B H T U P Q : Network} {x y z u v w a b r : ℕ}
variable {A : Finset Arc} {Y Z K : Finset ℕ} {p : Pair} {e : Arc} {S I O : List Pair}

def OneParent (N : Network) : Prop := ∀ ⦃x y z⦄, N.E x z → N.E y z → x = y

def TreeDisplay (N T : Network) : Prop :=
  T.Stable ∧ ∃ P, N.Part P ∧ P.OneParent ∧ P.Moves T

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

def viable (N M : Network) : Bool :=
  decide ((∀ u ∈ M.nodes, u ≠ M.root → (M.parents u).Nonempty) ∧ M.leaves ⊆ N.leaves)


def thin (P : Network) : Bool := decide (∀ u ∈ P.nodes, P.inDegree u ≤ 1)

def localTrees (N : Network) :=
  (N.arcs.powerset.filter (fun A => N.viable ⟨N.root,A⟩ && thin ⟨N.root,A⟩)).image
    (fun A => contract N.nodes.card ⟨N.root,A⟩)

def pairTest : ℕ → Network → Network → Bool
  | 0, N, T => decide (N.arcs = ∅ ∧ T.arcs = ∅)
  | k+1, N, T =>
    if N.arcs = ∅ then decide (T.arcs = ∅)
    else decide ((T.arcs = ∅ ∨ T.leaves ⊆ N.leaves) ∧
        ∃ p ∈ N.plays, pairTest k (N.play p) (T.play p))

def localTest (N : Network) : Bool :=
  decide (∀ T ∈ N.localTrees, pairTest N.arcs.card N T)

inductive Generated : Network → Prop
| base {N : Network} : N.Binary → (∀ e, Bridge N e → e.2 ∈ N.leaves) →
    N.localTest = true → Generated N
| join {B H : Network} {x : ℕ} :
    B.Link x H → Generated B → Generated H → Generated (B.fill x H)

end
end Network

def BoundedCover (N : Network) (k : ℕ) :=
  ∀ T, N.Displays T → T.leaves.card ≤ k → CommonMinimal N T

end LevelOneCover
