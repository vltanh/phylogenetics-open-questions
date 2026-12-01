import Mathlib

/-!
Definitions for the all-root transfer. An unrooted binary tree is represented
by cutting one distinguished edge, giving two literal rooted components.
The rootings list subsequently visits that edge and every other edge once.
Repeated labels are permitted. No injectivity of leaf labels is assumed.
-/
namespace AllRoot

inductive Tree (Label : Type*) where
  | leaf : Label → Tree Label
  | fork : Tree Label → Tree Label → Tree Label
deriving Repr, DecidableEq

def Tree.nodes {L : Type*} : Tree L → ℕ
  | .leaf _ => 1
  | .fork a b => 1 + a.nodes + b.nodes

def Tree.leaves {L : Type*} : Tree L → ℕ
  | .leaf _ => 1
  | .fork a b => a.leaves + b.leaves

structure Algebra (L R : Type*) where
  atom : L → R
  join : R → R → R

def evaluate {L R : Type*} (A : Algebra L R) : Tree L → R
  | .leaf x => A.atom x
  | .fork a b => A.join (evaluate A a) (evaluate A b)

/- Annotated components retain the input shape and each inward message. -/
inductive Ann (L R : Type*) where
  | leaf : L → R → Ann L R
  | fork : Ann L R → Ann L R → R → Ann L R

def Ann.value {L R : Type*} : Ann L R → R
  | .leaf _ r => r
  | .fork _ _ r => r

def Ann.erase {L R : Type*} : Ann L R → Tree L
  | .leaf x _ => .leaf x
  | .fork a b _ => .fork a.erase b.erase

def annotate {L R : Type*} (A : Algebra L R) : Tree L → Ann L R
  | .leaf x => .leaf x (A.atom x)
  | .fork a b =>
      let a' := annotate A a
      let b' := annotate A b
      .fork a' b' (A.join a'.value b'.value)

/- All edges strictly inside t, with the actual component on their far side. -/
def rootingsBelow {L : Type*} : Tree L → Tree L → List (Tree L × Tree L)
  | .leaf _, _ => []
  | .fork a b, outside =>
      (a, .fork b outside) ::
      (rootingsBelow a (.fork b outside) ++
      (b, .fork a outside) :: rootingsBelow b (.fork a outside))

def rootings {L : Type*} (a b : Tree L) : List (Tree L × Tree L) :=
  (a,b) :: (rootingsBelow a b ++ rootingsBelow b a)

/- The two outward messages at a fork use the other inward message and
the already available outward message. No component tree is rebuilt. -/
def fastBelow {L R C : Type*} (A : Algebra L R) (score : R → R → C) :
    Ann L R → R → List C
  | .leaf _ _, _ => []
  | .fork a b _, outside =>
      let oa := A.join b.value outside
      let ob := A.join a.value outside
      score a.value oa ::
      (fastBelow A score a oa ++ score b.value ob :: fastBelow A score b ob)

def fastProfile {L R C : Type*} (A : Algebra L R) (score : R → R → C)
    (a b : Tree L) : List C :=
  let aa := annotate A a
  let bb := annotate A b
  score aa.value bb.value ::
  (fastBelow A score aa bb.value ++ fastBelow A score bb aa.value)

def slowProfile {L R C : Type*} (A : Algebra L R) (score : R → R → C)
    (a b : Tree L) : List C :=
  (rootings a b).map (fun p => score (evaluate A p.1) (evaluate A p.2))

def outwardRows {L : Type*} : Tree L → ℕ
  | .leaf _ => 0
  | .fork a b => 2 + outwardRows a + outwardRows b

def messageRows {L : Type*} (a b : Tree L) : ℕ :=
  a.nodes + b.nodes + outwardRows a + outwardRows b

def rootEdgeCount {L : Type*} (a b : Tree L) : ℕ := a.nodes + b.nodes - 1

/- The following is the source paper's literal row algebra. Node indices
increase toward the root. A host is a finite DAG, not its exponential unfold.
The tree-child and single-root restrictions enter the published semantic
theorem; the row computation itself needs only well-founded child indices. -/
inductive HostKind (L : Type*) (n : ℕ) where
  | leaf : L → HostKind L n
  | tree : Fin n → Fin n → HostKind L n
  | retic : Fin n → HostKind L n

def HostKind.children {L : Type*} {n : ℕ} : HostKind L n → List (Fin n)
  | .leaf _ => []
  | .tree a b => [a,b]
  | .retic a => [a]

structure Host (L : Type*) (n : ℕ) where
  kind : Fin n → HostKind L n
  child_lt : ∀ s c, c ∈ (kind s).children → c.val < s.val

abbrev Cost := WithTop ℕ
abbrev Row (n : ℕ) := Fin n → Cost

def tau {L : Type*} {n : ℕ} (H : Host L n) (s : Fin n) : Cost :=
  match H.kind s with
  | .retic _ => 0
  | _ => 1

def upper {L : Type*} {n : ℕ} (H : Host L n) (d : Row n) (s : Fin n) : Cost :=
  match hs : H.kind s with
  | .leaf _ => d s
  | .retic c => 1 + upper H d c
  | .tree a b => min (d s) (tau H a * tau H b + min (upper H d a) (upper H d b))
termination_by s.val
decreasing_by
  all_goals apply H.child_lt s
  all_goals simp [hs, HostKind.children]

def extend {L : Type*} {n : ℕ} (H : Host L n) (d : Row n) (s : Fin n) : Cost :=
  match H.kind s with
  | .leaf _ => d s
  | .retic _ => ⊤
  | .tree a b => min (d s) (min (tau H a + upper H d a) (tau H b + upper H d b))

def atomBase {L : Type*} [DecidableEq L] {n : ℕ} (H : Host L n) (x : L) : Row n :=
  fun s => match H.kind s with
    | .leaf y => if x = y then 0 else ⊤
    | _ => ⊤

def forkBase {L : Type*} {n : ℕ} (H : Host L n) (a b : Row n) : Row n :=
  fun s => match H.kind s with
    | .retic _ => ⊤
    | _ => a s + b s

def hostAlgebra {L : Type*} [DecidableEq L] {n : ℕ} (H : Host L n) : Algebra L (Row n) :=
  ⟨fun x => extend H (atomBase H x), fun a b => extend H (forkBase H a b)⟩

def rootVisits {L : Type*} {n : ℕ} (H : Host L n) (a b : Row n) : Cost :=
  Finset.univ.inf (fun s => forkBase H a b s)

/- Literal finite reticulation requirements. A conflict means both incoming
choices were demanded at one coordinate. -/
abbrev Demand (r : ℕ) := Fin r → Finset Bool

def Regular {r : ℕ} (d : Demand r) : Prop :=
  ∀ j, ¬(false ∈ d j ∧ true ∈ d j)

def Completion {r : ℕ} (d : Demand r) (s : Fin r → Bool) : Prop :=
  ∀ j b, b ∈ d j → s j = b

def complete {r : ℕ} (d : Demand r) (j : Fin r) : Bool :=
  if true ∈ d j then true else false

def unionDemand {I : Type*} [Fintype I] {r : ℕ} (active : Finset I)
    (d : I → Demand r) : Demand r :=
  fun j => active.biUnion (fun i => d i j)

def IsMinimum {S : Type*} (admissible : S → Prop) (cost : S → ℝ) (x : S) : Prop :=
  admissible x ∧ ∀ y, admissible y → cost x ≤ cost y

def maxCalls : ℕ → ℕ
  | 0 => 1
  | k+1 => 1 + 2 * maxCalls k

inductive SearchShape where
  | leaf : SearchShape
  | branch : SearchShape → SearchShape → SearchShape

def searchCalls : SearchShape → ℕ
  | .leaf => 1
  | .branch a b => 1 + searchCalls a + searchCalls b

def searchDepth : SearchShape → ℕ
  | .leaf => 0
  | .branch a b => 1 + max (searchDepth a) (searchDepth b)

end AllRoot
