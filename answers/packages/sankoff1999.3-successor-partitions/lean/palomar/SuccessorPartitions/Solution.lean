import Mathlib

open scoped BigOperators

noncomputable section

namespace SuccessorPartitionsChallenge

local instance (p : Prop) : Decidable p := Classical.propDecidable p

structure Partition (n : Nat) where
  blocks : Finset (Finset (Fin n))
  blocks_nonempty : ∀ block ∈ blocks, block.Nonempty
  covers : blocks.biUnion id = Finset.univ
  disjoint : ∀ a ∈ blocks, ∀ b ∈ blocks, a ≠ b → Disjoint a b

variable {n vertices edges : Nat}

def Refines (fine coarse : Partition n) : Prop :=
  ∀ block ∈ fine.blocks, ∃ larger ∈ coarse.blocks, block ⊆ larger

def mobius (fine coarse : Partition n) : ℝ := by
  classical
  exact if Refines fine coarse then
    ∏ block ∈ coarse.blocks,
      let exponent := (fine.blocks.filter fun smaller => smaller ⊆ block).card - 1
      (-1 : ℝ) ^ exponent * (Nat.factorial exponent : ℝ)
  else 0

def configurations (all : Finset (Partition n)) (K : Nat)
    (forest : Partition n → ℝ) (sigma : Partition n) : ℝ := by
  classical
  exact ∑ pi ∈ all.filter (fun pi => Refines pi sigma),
    (K : ℝ) ^ (-(pi.blocks.card : ℤ)) * forest pi

def inverted (all : Finset (Partition n)) (p : Partition n → ℝ)
    (pi : Partition n) : ℝ :=
  ∑ sigma ∈ all, mobius sigma pi * p sigma

theorem inversion (all : Finset (Partition n)) (complete : ∀ pi, pi ∈ all)
    (K : Nat) (alphabet : n ≤ K) (positive : 0 < K)
    (forest : Partition n → ℝ) (pi : Partition n) :
    inverted all (configurations all K forest) pi =
      (K : ℝ) ^ (-(pi.blocks.card : ℤ)) * forest pi := by
  sorry

structure Topology (n vertices edges : Nat) where
  leaf : Fin n ↪ Fin vertices
  ends : Fin edges → Fin vertices × Fin vertices

def Adjacent (tree : Topology n vertices edges) (mask : Finset (Fin edges))
    (a b : Fin vertices) : Prop :=
  ∃ e ∈ mask, tree.ends e = (a, b) ∨ tree.ends e = (b, a)

def Connected (tree : Topology n vertices edges) (mask : Finset (Fin edges))
    (a b : Fin vertices) : Prop :=
  Relation.ReflTransGen (Adjacent tree mask) a b

def IsTree (tree : Topology n vertices edges) : Prop :=
  (∀ a b, Connected tree Finset.univ a b) ∧
  (∀ e, ¬ Connected tree (Finset.univ.erase e) (tree.ends e).1 (tree.ends e).2)

def IsBinary (tree : Topology n vertices edges) : Prop :=
  ∀ v,
    (Finset.univ.filter fun e => (tree.ends e).1 = v ∨ (tree.ends e).2 = v).card =
      if v ∈ Set.range tree.leaf then 1 else 3

def Induces (tree : Topology n vertices edges) (mask : Finset (Fin edges))
    (pi : Partition n) : Prop :=
  ∀ i j,
    Connected tree mask (tree.leaf i) (tree.leaf j) ↔
      ∃ block ∈ pi.blocks, i ∈ block ∧ j ∈ block

def Supported (tree : Topology n vertices edges) (pi : Partition n) : Prop :=
  ∃ mask, Induces tree mask pi

def BlockSpan (tree : Topology n vertices edges) (block : Finset (Fin n))
    (v : Fin vertices) : Prop :=
  ∃ i ∈ block, ∃ j ∈ block,
    ¬ Connected tree
      (Finset.univ.filter fun e => (tree.ends e).1 ≠ v ∧ (tree.ends e).2 ≠ v)
      (tree.leaf i) (tree.leaf j) ∨ v = tree.leaf i ∨ v = tree.leaf j

theorem support_iff_disjoint_spans (tree : Topology n vertices edges) (isTree : IsTree tree)
    (pi : Partition n) :
    Supported tree pi ↔
      ∀ a ∈ pi.blocks, ∀ b ∈ pi.blocks, a ≠ b →
        ∀ v, ¬ (BlockSpan tree a v ∧ BlockSpan tree b v) := by
  sorry

def forestWeight (tree : Topology n vertices edges) (u : Fin edges → ℝ)
    (pi : Partition n) : ℝ := by
  classical
  exact ∑ mask ∈ (Finset.univ.powerset.filter fun mask => Induces tree mask pi),
    ∏ e : Fin edges, if e ∈ mask then u e else 1 - u e

theorem invariant_basis (all : Finset (Partition n)) (complete : ∀ pi, pi ∈ all)
    (K : Nat) (alphabet : n ≤ K) (positive : 0 < K)
    (tree : Topology n vertices edges) (isTree : IsTree tree)
    (linear : (Partition n → ℝ) →ₗ[ℝ] ℝ) :
    (∀ u : Fin edges → ℝ, (∀ e, 0 < u e ∧ u e < 1) →
      linear (configurations all K (forestWeight tree u)) = 0) ↔
    (∃! coeff : Partition n → ℝ,
      (∀ pi, Supported tree pi → coeff pi = 0) ∧
      ∀ p, linear p = ∑ pi ∈ all, coeff pi * inverted all p pi) := by
  sorry

theorem binary_basis_count (all : Finset (Partition n)) (complete : ∀ pi, pi ∈ all)
    (tree : Topology n vertices edges) (isTree : IsTree tree)
    (binary : IsBinary tree) (enoughLeaves : 3 ≤ n) :
    (by
      classical
      exact (all.filter (fun pi => ¬ Supported tree pi)).card) =
      all.card - Nat.fib (2 * n - 1) := by
  sorry

structure RootState (n : Nat) where
  closed : Finset (Finset (Fin n))
  rootBlock : Finset (Fin n)
  deriving DecidableEq

def join (retain : Bool) (parent child : RootState n) : RootState n :=
  if retain then
    ⟨parent.closed ∪ child.closed, parent.rootBlock ∪ child.rootBlock⟩
  else
    ⟨parent.closed ∪ child.closed ∪
      (if child.rootBlock.Nonempty then {child.rootBlock} else ∅), parent.rootBlock⟩

def finish (state : RootState n) : Finset (Finset (Fin n)) :=
  if state.rootBlock.Nonempty then insert state.rootBlock state.closed else state.closed

inductive Rooted (n : Nat)
  | singleton (root : Option (Fin n))
  | attach (parent child : Rooted n) (u : ℝ)

def weightedStates : Rooted n → List (RootState n × ℝ)
  | .singleton leaf =>
    [(⟨∅, if let some i := leaf then {i} else ∅⟩, 1)]
  | .attach parent child u =>
    (weightedStates parent).flatMap fun (a, wa) =>
      (weightedStates child).flatMap fun (b, wb) =>
        [(join true a b, wa * wb * u), (join false a b, wa * wb * (1 - u))]

def rootStateMass (root : Rooted n) (state : RootState n) : ℝ :=
  ((weightedStates root).map fun (s, w) => if s = state then w else 0).sum

theorem subtree_recurrence (parent child : Rooted n) (u : ℝ)
    (states : Finset (RootState n)) (allStates : ∀ state, state ∈ states)
    (target : RootState n) :
    rootStateMass (.attach parent child u) target =
      ∑ a ∈ states, ∑ b ∈ states,
        rootStateMass parent a * rootStateMass child b *
          ((if join true a b = target then u else 0) +
            (if join false a b = target then 1 - u else 0)) := by
  sorry

def Displays (tree : Topology n vertices edges) (a b c d : Fin n) : Prop :=
  ∃ e, let mask := Finset.univ.erase e
       Connected tree mask (tree.leaf a) (tree.leaf b) ∧
       Connected tree mask (tree.leaf c) (tree.leaf d) ∧
       ¬ Connected tree mask (tree.leaf a) (tree.leaf c)

def quartetContrast (p : Finset (Finset (Fin 4)) → ℝ) : ℝ :=
  p {{0, 1}, {2, 3}} - p {{0, 1}, {2}, {3}} -
    p {{0}, {1}, {2, 3}} + p {{0}, {1}, {2}, {3}}

def transition (K : Nat) (u : ℝ) (a b : Fin K) : ℝ :=
  (if a = b then u else 0) + (1 - u) / (K : ℝ)

theorem path_composition (K : Nat) (positive : 0 < K) (u v : ℝ) (a c : Fin K) :
    (∑ b : Fin K, transition K u a b * transition K v b c) =
      transition K (u * v) a c := by
  sorry

def inducedRetention (u : Fin edges → ℝ) (path : Finset (Fin edges)) : ℝ :=
  ∏ e ∈ path, u e

def quartetExpression (K : Nat) (ua ub uc ud ui : ℝ) : ℝ :=
  (K : ℝ) ^ (-2 : ℤ) * ua * ub * uc * ud * (1 - ui)

theorem quartet_contrast (all : Finset (Partition 4)) (complete : ∀ pi, pi ∈ all)
    (K : Nat) (alphabet : 4 ≤ K)
    (tree : Topology 4 6 5) (isTree : IsTree tree) (binary : IsBinary tree)
    (u : Fin 5 → ℝ)
    (internal : Fin 5)
    (internalEdge : (tree.ends internal).1 ∉ Set.range tree.leaf ∧
      (tree.ends internal).2 ∉ Set.range tree.leaf)
    (p : Finset (Finset (Fin 4)) → ℝ)
    (law : ∀ pi : Partition 4, p pi.blocks = configurations all K (forestWeight tree u) pi) :
    quartetContrast p =
      if Displays tree 0 1 2 3 then
        (K : ℝ) ^ (-2 : ℤ) * (∏ e ∈ Finset.univ.erase internal, u e) * (1 - u internal)
      else 0 := by
  classical
  sorry

theorem quartet_positive_mixture (K : Nat) (alphabet : 4 ≤ K)
    (slots : Finset Nat) (w ua ub uc ud ui : Nat → ℝ)
    (sameTopology : Fin 3) (contrast : Nat → Fin 3 → ℝ)
    (law : ∀ s ∈ slots, ∀ q, contrast s q =
      if q = sameTopology then quartetExpression K (ua s) (ub s) (uc s) (ud s) (ui s) else 0)
    (meanPositive : 0 < ∑ s ∈ slots,
      w s * quartetExpression K (ua s) (ub s) (uc s) (ud s) (ui s)) (q : Fin 3) :
    (0 < ∑ s ∈ slots, w s * contrast s q) ↔ q = sameTopology := by
  sorry

def Cherry (tree : Topology n vertices edges) (a b : Fin n) : Prop :=
  a ≠ b ∧ ∃ v,
    Adjacent tree Finset.univ (tree.leaf a) v ∧
    Adjacent tree Finset.univ (tree.leaf b) v

theorem cherry_from_quartets (tree : Topology n vertices edges)
    (isTree : IsTree tree) (binary : IsBinary tree) (enoughLeaves : 4 ≤ n)
    (a b : Fin n) (distinct : a ≠ b) :
    Cherry tree a b ↔
      ∀ c d, a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d → Displays tree a b c d := by
  sorry

theorem topology_from_quartets {v' e' : Nat}
    (tree : Topology n vertices edges) (other : Topology n v' e')
    (isTree : IsTree tree) (otherTree : IsTree other)
    (binary : IsBinary tree) (otherBinary : IsBinary other) (enoughLeaves : 3 ≤ n)
    (sameQuartets : ∀ a b c d, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      (Displays tree a b c d ↔ Displays other a b c d)) :
    ∃ iso : Fin vertices ≃ Fin v',
      (∀ i, iso (tree.leaf i) = other.leaf i) ∧
      ∀ a b, Adjacent tree Finset.univ a b ↔ Adjacent other Finset.univ (iso a) (iso b) := by
  sorry

end SuccessorPartitionsChallenge
