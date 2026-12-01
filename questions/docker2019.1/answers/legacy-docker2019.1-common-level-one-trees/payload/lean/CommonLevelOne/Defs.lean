import Mathlib

/-!
Concrete binary-tree substitution blocks and their three-taxon restrictions.
This is an uncompiled Lean draft. No theorem in the proof library is admitted.
The reduction takes block decompositions; raw-graph decomposition is background.
-/
namespace CommonLevelOne

inductive RState where
  | empty | a | b | c | ab | ac | bc | ab_c | ac_b | bc_a
  deriving DecidableEq, Fintype, Repr

namespace RState

def mask : RState → Finset (Fin 3)
  | .empty => ∅
  | .a => {0}
  | .b => {1}
  | .c => {2}
  | .ab => {0, 1}
  | .ac => {0, 2}
  | .bc => {1, 2}
  | .ab_c | .ac_b | .bc_a => Finset.univ

/-- Unary suppression and unordered binary joining of restrictions.
The idempotent cases only totalize the operation on invalid repeated labels. -/
def join (s t : RState) : RState :=
  if s = .empty then t else if t = .empty then s else if s = t then s else
  if mask s ∪ mask t = {0, 1} then .ab else
  if mask s ∪ mask t = {0, 2} then .ac else
  if mask s ∪ mask t = {1, 2} then .bc else
  if s = .ab ∨ t = .ab then .ab_c else
  if s = .ac ∨ t = .ac then .ac_b else .bc_a

end RState

inductive Tree (α : Type) where
  | leaf (x : α)
  | fork (left right : Tree α)
  deriving Repr

namespace Tree

def leaves : Tree α → List α
  | .leaf x => [x]
  | .fork l r => leaves l ++ leaves r

def eval (tag : α → RState) : Tree α → RState
  | .leaf x => tag x
  | .fork l r => RState.join (eval tag l) (eval tag r)

def support (tag : α → Finset (Fin 3)) : Tree α → Finset (Fin 3)
  | .leaf x => tag x
  | .fork l r => support tag l ∪ support tag r

def bind (t : Tree α) (f : α → Tree β) : Tree β :=
  match t with
  | .leaf x => f x
  | .fork l r => .fork (bind l f) (bind r f)

end Tree

/-- A two-frame substitution block. Its two frames have the same child ports.
A rooted level-one gall is one such block. Ordinary forks have equal frames.
Switch names may be shared; independence is not needed by the reduction. -/
inductive Network (α V : Type) where
  | leaf (x : α)
  | node (k : Nat) (switch : V) (zero one : Tree (Fin k))
      (child : Fin k → Network α V)

namespace Network

variable {α V : Type}

noncomputable def labels [DecidableEq α] : Network α V → Finset α :=
  Network.rec (fun x => {x})
    (fun k _ _ _ _ children => Finset.univ.biUnion children)

noncomputable def support (tag : α → RState) : Network α V → Finset (Fin 3) :=
  Network.rec (fun x => RState.mask (tag x))
    (fun k _ _ _ _ children => Finset.univ.biUnion children)

noncomputable def eval (tag : α → RState) (σ : V → Bool) : Network α V → RState :=
  Network.rec (fun x => tag x)
    (fun _ v f0 f1 _ children => if σ v then f1.eval children else f0.eval children)

/-- An actual rooted binary tree, obtained by substitution, with no query data. -/
noncomputable def realize (σ : V → Bool) : Network α V → Tree α :=
  Network.rec (fun x => .leaf x)
    (fun _ v f0 f1 _ children => (if σ v then f1 else f0).bind children)

/-- Standard legality of the recursive block representation. -/
def Valid [DecidableEq α] : Network α V → Prop :=
  Network.rec (fun _ => True)
    (fun k _ f0 f1 child valid =>
      (∀ i, i ∈ f0.leaves) ∧ (∀ i, i ∈ f1.leaves) ∧
      f0.leaves.Nodup ∧ f1.leaves.Nodup ∧
      (∀ i, valid i) ∧
      (∀ i j, i ≠ j → Disjoint (labels (child i)) (labels (child j))))

/-- Query-local legality: no queried taxon lies in two different child blocks.
This condition is derived from `Valid` for every three-taxon tagging. -/
def QueryValid (tag : α → RState) : Network α V → Prop :=
  Network.rec (fun _ => True)
    (fun _ _ f0 f1 child valid =>
      (∀ i, i ∈ f0.leaves) ∧ (∀ i, i ∈ f1.leaves) ∧
      (∀ i, valid i) ∧
      (∀ i j, i ≠ j → Disjoint (support tag (child i)) (support tag (child j))))

end Network

/-- A constant or a function of exactly one named Boolean variable. -/
inductive Expr (V : Type) where
  | const (s : RState)
  | switch (v : V) (zero one : RState)
  deriving Repr

namespace Expr

def eval (σ : V → Bool) : Expr V → RState
  | .const s => s
  | .switch v s t => if σ v then t else s

def Active (family : Q → Expr V) (v : V) : Prop :=
  ∃ q s t, family q = .switch v s t ∧ s ≠ t

end Expr

namespace Network

/-- The first block that separates the three query taxa supplies the only switch.
The choice of a full child is unique for valid queries; classical choice here
can be replaced by a scan of the finite child list, as in the executable. -/
noncomputable def compile (tag : α → RState) : Network α V → Expr V :=
  Network.rec (fun x => .const (tag x))
    (fun _ v f0 f1 child compiled =>
      if h : ∃ i, support tag (child i) = Finset.univ then
        compiled (Classical.choose h)
      else
        .switch v (f0.eval (fun i => eval tag (fun _ => false) (child i)))
          (f1.eval (fun i => eval tag (fun _ => false) (child i))))

end Network

/-- Boolean affine expressions. `none` is a distinguished variable fixed to false. -/
structure Atom (V : Type) where
  vertex : Option V
  offset : Bool

namespace Atom

def vertexValue (σ : V → Bool) : Option V → Bool
  | none => false
  | some v => σ v

def eval (σ : V → Bool) (a : Atom V) : Bool :=
  Bool.xor (vertexValue σ a.vertex) a.offset

end Atom

namespace Expr

/-- Indicator of the event that a unary restriction equals a specified state. -/
def indicator (e : Expr V) (s : RState) : Atom V :=
  match e with
  | .const t => ⟨none, decide (t = s)⟩
  | .switch v t u =>
      if decide (t = s) = decide (u = s) then ⟨none, decide (t = s)⟩
      else ⟨some v, decide (t = s)⟩

end Expr

structure Equation (V : Type) where
  left : Option V
  right : Option V
  parity : Bool

namespace Equation

def Holds (σ : V → Bool) (e : Equation V) : Prop :=
  Bool.xor (Atom.vertexValue σ e.left) (Atom.vertexValue σ e.right) = e.parity

def compare (a b : Atom V) : Equation V :=
  ⟨a.vertex, b.vertex, Bool.xor a.offset b.offset⟩

end Equation

/-- Ten explicit parity equations compare two restriction states. Only three
can be nonconstant for a full three-taxon query. -/
def Checks (σ : V → Bool) (e f : Expr V) : Prop :=
  ∀ s : RState, (Equation.compare (e.indicator s) (f.indicator s)).Holds σ

/-- Equality to one reference network suffices for any finite family. -/
def CommonReadout (N₀ : Network α V) (N : I → Network α V)
    (tags : Q → α → RState) (σ : V → Bool) : Prop :=
  ∀ i q, Tree.eval (tags q) (N₀.realize σ) = Tree.eval (tags q) ((N i).realize σ)

def ParitySystem (N₀ : Network α V) (N : I → Network α V)
    (tags : Q → α → RState) (σ : V → Bool) : Prop :=
  ∀ i q, Checks σ (N₀.compile (tags q)) ((N i).compile (tags q))

/-- Literal tagging of an ordered triple; repeated inputs simply give a smaller query. -/
def tripleTag [DecidableEq α] (q : α × α × α) (x : α) : RState :=
  if x = q.1 then .a else if x = q.2.1 then .b else if x = q.2.2 then .c else .empty

/-- Undirected use of one signed constraint. -/
def Adjacent (E : W → Equation V) (u v : Option V) (p : Bool) : Prop :=
  ∃ e, (u = (E e).left ∧ v = (E e).right ∧ p = (E e).parity) ∨
    (u = (E e).right ∧ v = (E e).left ∧ p = (E e).parity)

inductive SignedWalk (E : W → Equation V) : Option V → Option V → Bool → Prop where
  | nil (v) : SignedWalk E v v false
  | step {u v w p q} : Adjacent E u v p → SignedWalk E v w q →
      SignedWalk E u w (Bool.xor p q)

end CommonLevelOne
