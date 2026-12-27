module

public import LevelOneCover.Rules

set_option autoImplicit false

@[expose] public section

namespace LevelOneCover
open Finset Relation

namespace Network

section

variable {N M B H T U P Q : Network} {x y z u v w a b r : ℕ}
variable {A : Finset Arc} {Y Z K : Finset ℕ} {p : Pair} {e : Arc} {S I O : List Pair}

structure Phylo (N : Network) : Prop extends N.Rooted where
  normal : N.Stable
  hybrid (v : ℕ) : v ∈ N.nodes → 2 ≤ N.inDegree v → N.outDegree v = 1

/-- A horizontal cut may use the reference root precisely in the permissive convention. -/
structure Slot (b : Bool) (N : Network) (p : Pair) (e : Arc) : Prop where
  ne : p.1 ≠ p.2
  first : p.1 ∈ N.leaves
  second : p.2 ∈ N.leaves
  bases : ∃ u v, N.parents p.1 = {u} ∧ N.parents p.2 = {v} ∧
    ((u = v ∧ e = (u,p.1)) ∨ (u ≠ v ∧ 2 ≤ N.inDegree u ∧ N.E v u ∧
      (b = true ∨ v ≠ N.root) ∧ e = (v,u)))

def chooseCut (b : Bool) (N : Network) (p : Pair) : Option Arc :=
  let u := (N.parents p.1).sup id
  let v := (N.parents p.2).sup id
  if p.1 ≠ p.2 ∧ p.1 ∈ N.leaves ∧ p.2 ∈ N.leaves ∧ N.parents p.1 = {u} ∧
      N.parents p.2 = {v} then
    if u = v then some (u,p.1)
    else if 2 ≤ N.inDegree u ∧ (v,u) ∈ N.arcs ∧ (b = true ∨ v ≠ N.root) then some (v,u)
    else none
  else none

def advance (b : Bool) (N : Network) (p : Pair) : Network :=
  match chooseCut b N p with
  | none => N
  | some e => contract N.nodes.card (N.trim e)

def advanceAll (b : Bool) (N : Network) (S : List Pair) := S.foldl (advance b) N

def effective (b : Bool) : Network → List Pair → Prop
  | _, [] => True
  | N, p::S => advance b N p ≠ N ∧ effective b (advance b N p) S

def Row (b : Bool) (N : Network) (S : List Pair) :=
  CPS N.leaves S ∧ effective b N S ∧ (advanceAll b N S).arcs = ∅

def Joint (b : Bool) (N T : Network) := ∃ S, Row b N S ∧ (advanceAll b T S).arcs = ∅

def Aligned (b : Bool) (N T : Network) :=
  ∃ S, Row b N S ∧ (advanceAll b T S).arcs = ∅ ∧
    (advanceAll b N S).root = (advanceAll b T S).root

def Cover (b : Bool) (N : Network) :=
  ∃ F : Finset (List Pair), (∀ S ∈ F, Row b N S) ∧
    ∀ T, N.TreeDisplay T → ∃ S ∈ F, (advanceAll b T S).arcs = ∅

def residuals (N : Network) :=
  (N.arcs.powerset.filter fun A => N.viable ⟨N.root,A⟩).image
    (fun A => contract N.nodes.card ⟨N.root,A⟩)

def Arrow (b : Bool) (M : Network) (p : Pair) (Q : Network) : Prop :=
  Q.Stable ∧ ∃ e, Slot b M p e ∧ (M.trim e).Moves Q

def Exposed (D : Finset (Finset ℕ)) (Y : Finset ℕ) (p : Pair) : Prop :=
  p.1 ≠ p.2 ∧ p.1 ∈ Y ∧ p.2 ∈ Y ∧
    ∀ C ∈ D, 2 ≤ (C ∩ Y).card → (p.1 ∈ C ↔ p.2 ∈ C)

noncomputable def mark (T : Network) (Y : Finset ℕ) (p : Pair) : Finset ℕ := by
  classical
  exact if Exposed (T.hierarchy T.arcs T.leaves) Y p then Y.erase p.1 else Y

/-- A finite forward-closed set of marked vertices avoiding successful terminals. -/
structure Trap (b : Bool) (N T : Network) (Z : Finset ℕ) (F : Finset (Network × Finset ℕ)) : Prop where
  start : (N,Z) ∈ F
  valid : F ⊆ N.residuals ×ˢ T.leaves.powerset
  avoid : ∀ M Y, (M,Y) ∈ F → M.arcs = ∅ → Y.card ≠ 1
  closed : ∀ M Y, (M,Y) ∈ F → ∀ p Q, Q ∈ N.residuals → Arrow b M p Q →
    (Q,T.mark Y p) ∈ F

def options (b : Bool) (N : Network) :=
  (N.leaves ×ˢ N.leaves).filter fun p => (chooseCut b N p).isSome

def reachTest (b : Bool) : ℕ → Network → Network → Bool
  | 0, N, T => decide (N.arcs = ∅ ∧ T.arcs = ∅)
  | k+1, N, T =>
    if N.arcs = ∅ then decide (T.arcs = ∅)
    else decide (∃ p ∈ options b N, reachTest b k (advance b N p) (advance b T p))

def coverTest (b : Bool) (N : Network) :=
  decide (∀ T ∈ N.localTrees, reachTest b N.arcs.card N T)

def Routing (N : Network) (A : Finset Arc) :=
  A ⊆ N.arcs ∧ ∀ v ∈ N.nodes, v ≠ N.root → ∃! u, (u,v) ∈ A

def Shows (N T : Network) :=
  T.Phylo ∧ T.OneParent ∧ T.leaves ⊆ N.leaves ∧
    ∃ A, N.Routing A ∧ N.hierarchy A T.leaves = T.hierarchy T.arcs T.leaves

def FiniteOrchardCover (b : Bool) (N : Network) :=
  ∃ F : Finset (List Pair), (∀ S ∈ F, Row b N S) ∧
    ∀ T, N.Shows T → ∃ S ∈ F, (advanceAll b T S).arcs = ∅

def ambiguous (N : Network) := N.arcs.filter fun e => 2 ≤ N.inDegree e.2

def routings (N : Network) :=
  ((N.ambiguous.powerset.image fun A => (N.arcs \ N.ambiguous) ∪ A).filter fun A =>
    ∀ v ∈ N.nodes, v ≠ N.root → (Network.parents ⟨N.root,A⟩ v).card = 1)

def back (A : Finset Arc) (Z : Finset ℕ) :=
  Z ∪ (A.filter fun e => e.2 ∈ Z).image Prod.fst

def ancestry (A : Finset Arc) : ℕ → Finset ℕ → Finset ℕ
  | 0, Z => Z
  | k+1, Z => if back A Z = Z then Z else ancestry A k (back A Z)

def readout (N : Network) (A : Finset Arc) (Y : Finset ℕ) :=
  let Z := ancestry A N.nodes.card Y
  contract N.nodes.card ⟨N.root,A.filter fun e => e.2 ∈ Z⟩

def byRouting (N : Network) :=
  N.routings.biUnion fun A => (N.leaves.powerset.erase ∅).image (N.readout A)

def routedTest (b : Bool) (N : Network) :=
  decide (∀ T ∈ N.byRouting, reachTest b N.arcs.card N T)

def table (N : Network) (Y : Finset ℕ) :=
  (N.nodes.image fun u => Y.filter fun v => u ∈ ancestry N.arcs N.nodes.card {v}).erase ∅

def action (D : Finset (Finset ℕ)) (Y : Finset ℕ) (p : Pair) :=
  if p.1 ≠ p.2 ∧ p.1 ∈ Y ∧ p.2 ∈ Y ∧
    (∀ C ∈ D, 2 ≤ (C ∩ Y).card → (p.1 ∈ C ↔ p.2 ∈ C)) then Y.erase p.1 else Y

def accepts (b : Bool) (D : Finset (Finset ℕ)) : ℕ → Network → Finset ℕ → Bool
  | 0, M, Y => decide (M.arcs = ∅ ∧ Y.card = 1)
  | k+1, M, Y => if M.arcs = ∅ then decide (Y.card = 1)
    else decide (∃ p ∈ options b M, accepts b D k (advance b M p) (action D Y p))

def maskTest (b : Bool) (N : Network) :=
  decide (∀ A ∈ N.routings, ∀ Y ∈ N.leaves.powerset.erase ∅,
    accepts b ((N.readout A N.leaves).table N.leaves) N.arcs.card N Y)

def Obstructed (b : Bool) (N : Network) :=
  ∃ A ∈ N.routings, ∃ Y ∈ N.leaves.powerset.erase ∅,
    ∃ F, Trap b N (N.readout A N.leaves) Y F

inductive Assembled : Bool → Network → Prop
| base {b : Bool} {N : Network} : N.Phylo → (∀ e, Bridge N e → e.2 ∈ N.leaves) →
    ¬Obstructed b N → Assembled b N
| join {b : Bool} {B H : Network} {x : ℕ} : B.Link x H → B.root ≠ x →
    Assembled b B → Assembled true H → Assembled b (B.fill x H)

def Supplies (b : Bool) (N : Network) (k : ℕ) :=
  ∀ T, N.TreeDisplay T → T.leaves.card ≤ k → Aligned b N T

def TestedThrough (b : Bool) (N : Network) (k : ℕ) :=
  ∀ T, N.Shows T → T.leaves.card ≤ k →
    ∃ S, Row b N S ∧ (advanceAll b T S).arcs = ∅

inductive Width (k : ℕ) : Network → Prop
| base {N : Network} : N.Phylo → (∀ e, Bridge N e → e.2 ∈ N.leaves) →
    N.leaves.card ≤ k → Width k N
| join {B H : Network} {x : ℕ} : B.Link x H → B.root ≠ x →
    Width k B → Width k H → Width k (B.fill x H)

end
end Network
end LevelOneCover
