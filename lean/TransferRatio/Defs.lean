module
public import Mathlib

/-! Rooted, unordered, leaf-labelled binary trees are represented by fork expressions.
Equality of topologies is tested by their cluster families, independently of child order. -/

@[expose] public section

namespace TransferRatio

inductive Tree where
  | leaf (x : ℕ)
  | fork (l r : Tree)
deriving DecidableEq

def Tree.leaves : Tree → List ℕ
  | .leaf x => [x]
  | .fork l r => l.leaves ++ r.leaves

abbrev Block := Finset ℕ
abbrev Forest := Finset Block

def Tree.labels (t : Tree) : Block := t.leaves.toFinset

def Tree.clusters : Tree → Forest
  | .leaf x => {{x}}
  | .fork l r => insert (l.labels ∪ r.labels) (l.clusters ∪ r.clusters)

def Tree.onTaxa (t : Tree) (n : ℕ) : Prop :=
  t.leaves.Nodup ∧ t.labels = Finset.range n

def Tree.mark (t : Tree) (newLabel : ℕ) : Tree := .fork t (.leaf newLabel)

/-- Nonempty distinct intersections give exactly the clusters after restriction and suppression. -/
def Tree.restriction (t : Tree) (b : Block) : Forest :=
  (t.clusters.image (fun c => c ∩ b)).erase ∅

/-- A vertex in the unsuppressed minimal span meets the block and lies below its LCA. -/
def InSpan (t : Tree) (b c : Block) : Prop :=
  c ∈ t.clusters ∧ (c ∩ b).Nonempty ∧ ∀ d ∈ t.clusters, b ⊆ d → c ⊆ d

def IsAF (t u : Tree) (p : Forest) : Prop :=
  t.labels = u.labels ∧ p.biUnion id = t.labels ∧
  (∀ b ∈ p, b.Nonempty ∧ t.restriction b = u.restriction b) ∧
  ∀ b ∈ p, ∀ c ∈ p, b ≠ c →
    Disjoint b c ∧ (∀ v, InSpan t b v → ¬ InSpan t c v) ∧
      (∀ v, InSpan u b v → ¬ InSpan u c v)

def Visible (t : Tree) (p : Forest) (b : Block) : Prop :=
  ∀ c ∈ p, c ≠ b → ∀ v, InSpan t c v → ¬ b ⊆ v

def attach (p : Forest) (b : Block) (label : ℕ) : Forest :=
  insert (insert label b) (p.erase b)

noncomputable def optimum (t u : Tree) : ℕ :=
  sInf {k : ℕ | ∃ p : Forest, IsAF t u p ∧ k = p.card - 1}

/-- Detach the same proper pendant clade and preserve its topology and the residual topology.
Reattachment may use the edge above the residual root. -/
def Transfer (n : ℕ) (t u : Tree) : Prop :=
  t.onTaxa n ∧ u.onTaxa n ∧ t.clusters ≠ u.clusters ∧
    ∃ b ∈ t.clusters, b ∈ u.clusters ∧ b ≠ t.labels ∧
      t.restriction b = u.restriction b ∧
      t.restriction (t.labels \ b) = u.restriction (u.labels \ b)

inductive Steps (n : ℕ) : Tree → Tree → ℕ → Prop where
  | zero {t u : Tree} : t.onTaxa n → u.onTaxa n → t.clusters = u.clusters → Steps n t u 0
  | succ {s t u : Tree} {k : ℕ} : Steps n s t k → Transfer n t u → Steps n s u (k+1)

noncomputable def distance (n : ℕ) (t u : Tree) : ℕ :=
  sInf {k : ℕ | Steps n t u k}

/-- The exact specification of the published guarantee on a returned partition. -/
def TwoApproxOutput (t u : Tree) (p : Forest) : Prop :=
  IsAF t u p ∧ p.card - 1 ≤ 2 * optimum t u

/-- Prefix encoding. Zero introduces a fork and leaf labels are shifted by one. -/
def Tree.encode : Tree → List ℕ
  | .leaf x => [x + 1]
  | .fork l r => 0 :: (l.encode ++ r.encode)

inductive Op where
  | add | sub | mul | div | mod | band | bor | bxor | shl | shr

def Op.eval : Op → ℕ → ℕ → ℕ
  | .add => Nat.add
  | .sub => Nat.sub
  | .mul => Nat.mul
  | .div => Nat.div
  | .mod => Nat.mod
  | .band => Nat.land
  | .bor => Nat.lor
  | .bxor => Nat.xor
  | .shl => Nat.shiftLeft
  | .shr => Nat.shiftRight

inductive Inst where
  | literal (dst value : ℕ)
  | calc (op : Op) (dst a b : ℕ)
  | load (dst address : ℕ)
  | store (address src : ℕ)
  | branchLT (a b target : ℕ)
  | jump (target : ℕ)
  | halt

structure State where
  pc : ℕ
  reg : ℕ → ℕ
  mem : ℕ → ℕ

def step (program : List Inst) (modulus : ℕ) (s : State) : State :=
  let next := {s with pc := s.pc + 1}
  match program[s.pc]? with
  | none => s
  | some (.literal d v) => {next with reg := Function.update s.reg d (v % modulus)}
  | some (.calc op d a b) =>
      {next with reg := Function.update s.reg d (op.eval (s.reg a) (s.reg b) % modulus)}
  | some (.load d a) => {next with reg := Function.update s.reg d (s.mem (s.reg a))}
  | some (.store a r) => {next with mem := Function.update s.mem (s.reg a) (s.reg r)}
  | some (.branchLT a b target) => if s.reg a < s.reg b then {s with pc := target} else next
  | some (.jump target) => {s with pc := target}
  | some .halt => {s with pc := program.length}

def run (program : List Inst) (n wordFactor steps : ℕ) (input : List ℕ) : State :=
  let modulus := 2 ^ (wordFactor * ((n + 2).log2 + 1))
  let start : State := ⟨0, fun _ => 0, fun i => input[i]?.getD 0 % modulus⟩
  (step program modulus)^[steps] start

/-- Blocks of the equivalence relation on label positions with equal output integers. -/
def colors (n : ℕ) (atIndex : ℕ → ℕ) : Forest :=
  (Finset.range n).image fun i => (Finset.range n).filter fun j => atIndex j = atIndex i

def treeInput (n : ℕ) (t u : Tree) : List ℕ :=
  n :: (t.encode ++ u.encode)

end TransferRatio
