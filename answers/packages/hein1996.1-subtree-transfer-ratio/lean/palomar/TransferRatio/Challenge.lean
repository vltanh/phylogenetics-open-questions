module
public import Mathlib.Data.Finset.Lattice.Union
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Range
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Logic.Function.Iterate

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

abbrev Signal := Option (Block × ℕ)

def combine : Signal → Signal → Signal
  | none, y => y
  | x, none => x
  | some (b,i), some (_,j) => some (b,i+j)

def passUp : Signal → Signal
  | none => none
  | some (b,i) => if i < b.card then some (b,i) else none

structure View where
  paint : Signal
  visible : Forest

def scan (f : ℕ → Block) : Tree → View
  | .leaf x => ⟨some (f x,1),{f x}⟩
  | .fork l r =>
    let a := scan f l
    let b := scan f r
    let color := combine (passUp a.paint) (passUp b.paint)
    ⟨color, match color with
      | none => a.visible ∪ b.visible
      | some (c,_) => {c}⟩

def Indexes (t : Tree) (p : Forest) (f : ℕ → Block) :=
  ∀ x ∈ t.labels, f x ∈ p ∧ x ∈ f x

namespace MachineGoals

/-- A uniform word-RAM realization of the Red-Blue algorithm's guarantee. -/
def quadratic_approximation : Prop :=
    ∃ (program : List Inst) (wordFactor timeFactor : ℕ), 0 < wordFactor ∧
      ∀ (n : ℕ) (t u : Tree), t.onTaxa n → u.onTaxa n →
        let s := run program n wordFactor (timeFactor * (n + 1)^2) (treeInput n t u)
        let p := colors (n + 1) s.mem
        program.length ≤ s.pc ∧ IsAF (t.mark n) (u.mark n) p ∧
          distance n t u ≤ p.card - 1 ∧ p.card - 1 ≤ 2 * distance n t u

/-- A uniform word-RAM implementation of the receiver test. -/
def linear_receivers : Prop :=
    ∃ (program : List Inst) (wordFactor timeFactor : ℕ), 0 < wordFactor ∧
      ∀ (n : ℕ) (t u : Tree) (f : ℕ → ℕ), t.onTaxa n → u.onTaxa n →
        (∀ i < n, f i < n) → IsAF t u (colors n f) →
        let input := treeInput n t u ++ (List.range n).map f
        let s := run program n wordFactor (timeFactor * (n + 1)) input
        program.length ≤ s.pc ∧ ∀ i < n,
          let b := (Finset.range n).filter fun j => f j = f i
          (s.mem i ≠ 0 ↔ IsAF (t.mark n) (u.mark n) (attach (colors n f) b n))

end MachineGoals

def QuadraticOutput (program : List Inst) (w c : ℕ) : Prop :=
  ∀ (n : ℕ) (t u : Tree), t.onTaxa n → u.onTaxa n →
    let s := run program n w (c * (n+1)^2) (treeInput n t u)
    program.length ≤ s.pc ∧ TwoApproxOutput (t.mark n) (u.mark n) (colors (n+1) s.mem)

def classAt (n : ℕ) (f : ℕ → ℕ) (x : ℕ) := (Finset.range n).filter fun y => f y = f x

def ScanOutput (program : List Inst) (w c : ℕ) : Prop :=
  ∀ (n : ℕ) (t u : Tree) (f : ℕ → ℕ), t.onTaxa n → u.onTaxa n →
    (∀ i < n, f i < n) → IsAF t u (colors n f) →
    let s := run program n w (c * (n+1)) (treeInput n t u ++ (List.range n).map f)
    program.length ≤ s.pc ∧ ∀ i < n, (s.mem i ≠ 0 ↔
      classAt n f i ∈ (scan (classAt n f) t).visible ∩ (scan (classAt n f) u).visible)

end TransferRatio

namespace TransferRatioChallenge
open TransferRatio

theorem marked_distance (n : ℕ) (t u : Tree) (ht : t.onTaxa n) (hu : u.onTaxa n) :
    distance n t u = optimum (t.mark n) (u.mark n) := by
  sorry

theorem forest_path (n : ℕ) (t u : Tree) (ht : t.onTaxa n) (hu : u.onTaxa n)
    (p : Forest) (h : IsAF (t.mark n) (u.mark n) p) :
    ∃ k, Steps n t u k ∧ k ≤ p.card - 1 := by
  sorry

theorem approximation (n : ℕ) (t u : Tree) (ht : t.onTaxa n) (hu : u.onTaxa n)
    (p : Forest) (h : TwoApproxOutput (t.mark n) (u.mark n) p) :
    distance n t u ≤ p.card - 1 ∧ p.card - 1 ≤ 2 * distance n t u := by
  sorry

theorem approximation_path (n : ℕ) (t u : Tree) (ht : t.onTaxa n) (hu : u.onTaxa n)
    (p : Forest) (h : TwoApproxOutput (t.mark n) (u.mark n) p) :
    ∃ k, Steps n t u k ∧ distance n t u ≤ k ∧ k ≤ p.card - 1 ∧ p.card - 1 ≤ 2 * distance n t u := by
  sorry

theorem attach_iff (n : ℕ) (t u : Tree) (ht : t.onTaxa n) (hu : u.onTaxa n)
    (p : Forest) (hp : IsAF t u p) (b : Block) (hb : b ∈ p) :
    IsAF (t.mark n) (u.mark n) (attach p b n) ↔ Visible t p b ∧ Visible u p b := by
  sorry

theorem receivers (n : ℕ) (t u : Tree) (ht : t.onTaxa n) (hu : u.onTaxa n)
    (p : Forest) (hp : IsAF t u p) (f : ℕ → Block) (m : Indexes t p f) (b : Block) (hb : b ∈ p) :
    b ∈ (scan f t).visible ∩ (scan f u).visible ↔
      IsAF (t.mark n) (u.mark n) (attach p b n) := by
  sorry

theorem marker_cost (n : ℕ) (t u : Tree) (ht : t.onTaxa n) (hu : u.onTaxa n) :
    optimum t u ≤ distance n t u ∧ distance n t u ≤ optimum t u + 1 := by
  sorry

theorem zero_gap_iff (n : ℕ) (t u : Tree) (ht : t.onTaxa n) (hu : u.onTaxa n) :
    distance n t u = optimum t u ↔
      ∃ p : Forest, IsAF t u p ∧ p.card - 1 = optimum t u ∧
        ∃ b ∈ p, Visible t p b ∧ Visible u p b := by
  sorry

theorem quadratic_transfer (program : List Inst) (w c : ℕ) (hw : 0 < w)
    (out : QuadraticOutput program w c) : MachineGoals.quadratic_approximation := by
  sorry

theorem linear_transfer (program : List Inst) (w c : ℕ) (hw : 0 < w)
    (out : ScanOutput program w c) : MachineGoals.linear_receivers := by
  sorry

end TransferRatioChallenge
