import Mathlib

/-! Independent Challenge: only model definitions and elementary
well-definedness proofs are copied. Each target below is intentionally open. -/

-- BEGIN SHARED DEFINITIONS

-- Definitions from RareRoute/Graph.lean
namespace RareRoute.Graph
inductive Vertex (k : ℕ) where
  | root : Fin (k+1) → Vertex k
  | hybrid : Fin (k+1) → Vertex k
  | side : Fin k → Vertex k
  | z : Fin k → Vertex k
  | u | aNode | cNode | a | b | c | x
  deriving DecidableEq, Fintype, Repr
inductive CoreArc (k : ℕ) where
  | ru | rc | ua | ah | ch
  | up : Fin k → CoreArc k
  | side : Fin k → CoreArc k
  | down : Fin k → CoreArc k
  | chain : Fin k → CoreArc k
  deriving DecidableEq, Fintype, Repr
inductive Arc (k : ℕ) where
  | core : CoreArc k → Arc k
  | a | b | c | x
  | z : Fin k → Arc k
  deriving DecidableEq, Fintype, Repr
variable {k : ℕ}
def CoreArc.src : CoreArc k → Vertex k
  | .ru => .root 0
  | .rc => .root 0
  | .ua => .u
  | .ah => .aNode
  | .ch => .cNode
  | .up i => .root i.succ
  | .side i => .root i.succ
  | .down i => .side i
  | .chain i => .hybrid i.castSucc
def CoreArc.dst : CoreArc k → Vertex k
  | .ru => .u
  | .rc => .cNode
  | .ua => .aNode
  | .ah => .hybrid 0
  | .ch => .hybrid 0
  | .up i => .root i.castSucc
  | .side i => .side i
  | .down i => .hybrid i.succ
  | .chain i => .hybrid i.succ
def CoreArc.stage : CoreArc k → ℕ
  | .ru | .rc | .ua | .ah | .ch => 0
  | .up i | .side i | .down i | .chain i => i.val+1
def Arc.src : Arc k → Vertex k
  | .core e => e.src
  | .a => .aNode
  | .b => .u
  | .c => .cNode
  | .x => .hybrid (Fin.last k)
  | .z i => .side i
def Arc.dst : Arc k → Vertex k
  | .core e => e.dst
  | .a => .a
  | .b => .b
  | .c => .c
  | .x => .x
  | .z i => .z i
def Directed (u v : Vertex k) : Prop :=
  ∃ e : Arc k, e.src = u ∧ e.dst = v
def CoreAdj (u v : Vertex k) : Prop :=
  ∃ e : CoreArc k, (e.src = u ∧ e.dst = v) ∨ (e.src = v ∧ e.dst = u)
def Adj (u v : Vertex k) : Prop :=
  ∃ e : Arc k, (e.src = u ∧ e.dst = v) ∨ (e.src = v ∧ e.dst = u)
def DeletedCoreAdj (bad : CoreArc k) (u v : Vertex k) : Prop :=
  ∃ e : CoreArc k, e ≠ bad ∧
    ((e.src = u ∧ e.dst = v) ∨ (e.src = v ∧ e.dst = u))
def IsCore : Vertex k → Prop
  | .root _ | .hybrid _ | .side _ | .u | .aNode | .cNode => True
  | _ => False
def IsLeaf : Vertex k → Prop
  | .a | .b | .c | .x | .z _ => True
  | _ => False
def rank : Vertex k → ℕ
  | .root i => k - i.val
  | .u => k+1
  | .aNode | .cNode => k+2
  | .side _ => k+1
  | .hybrid i => k+3+i.val
  | _ => 2*k+5
inductive Reach {V : Type*} (R : V → V → Prop) : V → V → Prop
  | refl (v) : Reach R v v
  | tail {u v w} : Reach R u v → R v w → Reach R u w
namespace Reach
end Reach
def vertexCode : Vertex k ≃
    (Fin 7 ⊕ (Fin (k+1) ⊕ (Fin (k+1) ⊕ (Fin k ⊕ Fin k)))) where
  toFun
    | .u => .inl 0
    | .aNode => .inl 1
    | .cNode => .inl 2
    | .a => .inl 3
    | .b => .inl 4
    | .c => .inl 5
    | .x => .inl 6
    | .root i => .inr (.inl i)
    | .hybrid i => .inr (.inr (.inl i))
    | .side i => .inr (.inr (.inr (.inl i)))
    | .z i => .inr (.inr (.inr (.inr i)))
  invFun
    | .inl i => match i with
      | 0 => .u | 1 => .aNode | 2 => .cNode | 3 => .a
      | 4 => .b | 5 => .c | 6 => .x
    | .inr (.inl i) => .root i
    | .inr (.inr (.inl i)) => .hybrid i
    | .inr (.inr (.inr (.inl i))) => .side i
    | .inr (.inr (.inr (.inr i))) => .z i
  left_inv v := by cases v <;> rfl
  right_inv c := by
    rcases c with i | i | i | i | i
    · fin_cases i <;> rfl
    all_goals rfl
def coreArcCode : CoreArc k ≃ (Fin 5 ⊕ (Fin 4 × Fin k)) where
  toFun
    | .ru => .inl 0 | .rc => .inl 1 | .ua => .inl 2
    | .ah => .inl 3 | .ch => .inl 4
    | .up i => .inr (0,i) | .side i => .inr (1,i)
    | .down i => .inr (2,i) | .chain i => .inr (3,i)
  invFun
    | .inl i => match i with
      | 0 => .ru | 1 => .rc | 2 => .ua | 3 => .ah | 4 => .ch
    | .inr (i,j) => match i with
      | 0 => .up j | 1 => .side j | 2 => .down j | 3 => .chain j
  left_inv e := by cases e <;> rfl
  right_inv c := by
    rcases c with i | ⟨i,j⟩ <;> fin_cases i <;> rfl
def arcCode : Arc k ≃ (CoreArc k ⊕ (Fin 4 ⊕ Fin k)) where
  toFun
    | .core e => .inl e
    | .a => .inr (.inl 0) | .b => .inr (.inl 1)
    | .c => .inr (.inl 2) | .x => .inr (.inl 3)
    | .z i => .inr (.inr i)
  invFun
    | .inl e => .core e
    | .inr (.inl i) => match i with
      | 0 => .a | 1 => .b | 2 => .c | 3 => .x
    | .inr (.inr i) => .z i
  left_inv e := by cases e <;> rfl
  right_inv c := by
    rcases c with e | i | i
    · rfl
    · fin_cases i <;> rfl
    · rfl
 def incoming (v : Vertex k) : Finset (Arc k) :=
  Finset.univ.filter (fun e => e.dst = v)
 def outgoing (v : Vertex k) : Finset (Arc k) :=
  Finset.univ.filter (fun e => e.src = v)
 def IsPendant : Arc k → Prop
  | .core _ => False
  | _ => True
 def DeletedAdj (bad : Arc k) (u v : Vertex k) : Prop :=
  ∃ e : Arc k, e ≠ bad ∧
    ((e.src = u ∧ e.dst = v) ∨ (e.src = v ∧ e.dst = u))
 def Leaf (k : ℕ) := Fin 4 ⊕ Fin k
 def leafVertex : Leaf k → Vertex k
  | .inl i => match i with
    | 0 => .a | 1 => .b | 2 => .c | 3 => .x
  | .inr i => .z i
 def selectedParentArc (bits : Fin (k+1) → Bool) (i : Fin (k+1)) : Arc k :=
  Fin.cases (if bits 0 then .core .ah else .core .ch)
    (fun j => if bits j.succ then .core (.chain j) else .core (.down j)) i
 def clockAge : Vertex k → ℕ
  | .root i => k+5+i.val
  | .u => k+4
  | .aNode | .cNode | .side _ => k+3
  | .hybrid i => k+2-i.val
  | _ => 0
 def Arc.coalescentUnits : Arc k → ℕ
  | .b => 2
  | _ => 1
end RareRoute.Graph

-- Definitions from RareRoute/Trees.lean
namespace RareRoute
inductive MTree where
  | leaf : ℕ → MTree
  | node : ℕ → MTree → ℕ → MTree → MTree
  deriving DecidableEq
namespace MTree
inductive Same : MTree → MTree → Prop where
  | refl (t) : Same t t
  | symm {s t} : Same s t → Same t s
  | trans {s t u} : Same s t → Same t u → Same s u
  | node (a b : ℕ) {s s' t t'} :
      Same s s' → Same t t' → Same (node a s b t) (node a s' b t')
  | swap (a b : ℕ) (s t) : Same (node a s b t) (node b t a s)
instance treeSetoid : Setoid MTree where
  r := Same
  iseqv := ⟨Same.refl, Same.symm, Same.trans⟩
def Display := Quotient treeSetoid
def display (t : MTree) : Display := Quotient.mk' t
def specialLabel (second : Bool) : ℕ := if second then 1 else 0
def otherLabel (second : Bool) : ℕ := if second then 0 else 1
def cherryBase (second : Bool) : MTree :=
  node 2 (leaf (specialLabel second)) 2 (leaf (otherLabel second))

/-- The source number is 0 for A, 1 for C, and i+1 for S_i. -/
def base (second : Bool) (k source : ℕ) : MTree :=
  if source = 0 then
    node 1
      (node 1 (node 1 (leaf (specialLabel second)) (k+2) (leaf 3))
        2 (leaf (otherLabel second)))
      2 (leaf 2)
  else if source = 1 then
    node 1 (cherryBase second) 1 (node 1 (leaf 2) (k+2) (leaf 3))
  else
    node 1 (cherryBase second) 2 (leaf 2)

/-- Add the first j side taxa above the base. The selected source receives x;
all unselected side paths contract to an edge of length 2. -/
def grow (k source : ℕ) : ℕ → MTree → MTree
  | 0, t => t
  | j+1, t =>
      node 1 (grow k source j t)
        (if source = j+2 then 1 else 2)
        (if source = j+2 then
          node 1 (leaf (j+4)) (k+1-j) (leaf 3)
        else leaf (j+4))
def emittedRaw (second : Bool) (k source : ℕ) : MTree :=
  grow k source k (base second k source)
def emitted (second : Bool) (k source : ℕ) : Display :=
  display (emittedRaw second k source)
def leafLabel : MTree → Option ℕ
  | leaf a => some a
  | node _ _ _ _ => none
def topPair (s t : MTree) : Finset (Finset ℕ) :=
  match leafLabel s, leafLabel t with
  | some a, some b => {{a,b}}
  | _, _ => ∅
def cherries : MTree → Finset (Finset ℕ)
  | leaf _ => ∅
  | node _ s _ t => cherries s ∪ cherries t ∪ topPair s t
theorem same_leafLabel {s t : MTree} (h : Same s t) : leafLabel s = leafLabel t := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | node => rfl
  | swap => rfl
theorem topPair_swap (s t : MTree) : topPair s t = topPair t s := by
  cases s <;> cases t <;> simp [topPair, leafLabel, Finset.pair_comm]
theorem same_cherries {s t : MTree} (h : Same s t) : cherries s = cherries t := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | node a b h₁ h₂ ih₁ ih₂ =>
      simp only [cherries, ih₁, ih₂, topPair, same_leafLabel h₁, same_leafLabel h₂]
  | swap a b s t =>
      simp only [cherries, topPair_swap s t, Finset.union_comm (cherries s) (cherries t)]
def displayCherries : Display → Finset (Finset ℕ) :=
  Quotient.lift cherries (fun _ _ h => same_cherries h)
end MTree
end RareRoute

-- Definitions from RareRoute/Trace.lean
namespace RareRoute.Graph
variable {k : ℕ}

/-- 0 denotes A, 1 denotes C, and i+2 denotes S_(i+1).
The recursion inspects the source of the selected *literal graph arc*. -/
def prefixExit (bits : Fin (k+1) → Bool) : (n : ℕ) → n ≤ k → ℕ
  | 0, _ => match (selectedParentArc bits 0).src with
    | .aNode => 0
    | _ => 1
  | n+1, hn =>
    let i : Fin k := ⟨n, by omega⟩
    match (selectedParentArc bits i.succ).src with
    | .hybrid _ => prefixExit bits n (by omega)
    | _ => n+2
def BackwardSelected (bits : Fin (k+1) → Bool) (u v : Vertex k) : Prop :=
  ∃ i : Fin (k+1), u = .hybrid i ∧ v = (selectedParentArc bits i).src
def ExitOf (q : ℕ) (v : Vertex k) : Prop :=
  (q = 0 ∧ v = .aNode) ∨ (q = 1 ∧ v = .cNode) ∨
    ∃ i : Fin k, q = i.val+2 ∧ v = .side i
end RareRoute.Graph

-- Definitions from RareRoute/Contraction.lean
namespace RareRoute.Graph
open RareRoute.MTree
variable {k : ℕ}

/-- The tree remaining after x has exited above the current prefix. -/
def bare (second : Bool) : ℕ → RareRoute.MTree
  | 0 => .node 1 (cherryBase second) 2 (.leaf 2)
  | n+1 => .node 1 (bare second n) 2 (.leaf (n+4))

/-- Contract a prefix with its pending x-stem of length `stem`.
The branch is chosen by the actual retained incoming arc of H_n. -/
def pruneContract (second : Bool) (bits : Fin (k+1) → Bool) :
    (n : ℕ) → n ≤ k → ℕ → RareRoute.MTree
  | 0, _, stem =>
    match (selectedParentArc bits 0).src with
    | .aNode =>
      .node 1 (.node 1 (.node 1 (.leaf (specialLabel second))
        (stem+1) (.leaf 3)) 2 (.leaf (otherLabel second))) 2 (.leaf 2)
    | _ => .node 1 (cherryBase second) 1 (.node 1 (.leaf 2) (stem+1) (.leaf 3))
  | n+1, hn, stem =>
    let i : Fin k := ⟨n, by omega⟩
    match (selectedParentArc bits i.succ).src with
    | .hybrid _ =>
      .node 1 (pruneContract second bits n (by omega) (stem+1)) 2 (.leaf (n+4))
    | _ => .node 1 (bare second n) 1 (.node 1 (.leaf (n+4)) (stem+1) (.leaf 3))
def contractedDisplay (second : Bool) (bits : Fin (k+1) → Bool) : Display :=
  display (pruneContract second bits k le_rfl 1)
end RareRoute.Graph

-- Definitions from RareRoute/Distances.lean
namespace RareRoute.MTree
def present (a : ℕ) : MTree → Bool
  | .leaf b => decide (a=b)
  | .node _ s _ t => present a s || present a t
def separates (p q : Bool) : ℕ := if p=q then 0 else 1
def pairDistance (a b : ℕ) : MTree → ℕ
  | .leaf _ => 0
  | .node x s y t => pairDistance a b s + pairDistance a b t +
      x * separates (present a s) (present b s) +
      y * separates (present a t) (present b t)
def fourSums (t : MTree) : ℕ × ℕ × ℕ :=
  (pairDistance 0 1 t + pairDistance 2 3 t,
   pairDistance 0 3 t + pairDistance 1 2 t,
   pairDistance 1 3 t + pairDistance 0 2 t)
def baseDepth (a : ℕ) : ℕ := if a=2 then 2 else 3
end RareRoute.MTree

-- Definitions from RareRoute/Routing.lean
namespace RareRoute
open Finset

/-- Source 0 is A; source 1 is C; source i+1 is S_i. -/
def sourceWeight (i : ℕ) : ℝ := if i = 0 then 1 else (2:ℝ)^(i-1)
def sourceMass (r : ℕ) (i : Fin (r+1)) : ℝ := sourceWeight i.val / (2:ℝ)^r
def epsilon (r : ℕ) : ℝ := 1 / (2:ℝ)^r
def productMass {Ω : Type*} (p : Ω → ℝ) {m : ℕ} (w : Fin m → Ω) : ℝ :=
  ∏ j, p (w j)
def commonMass (r : ℕ) (i : Fin (r+1)) : ℝ := if i = 0 then 0 else sourceMass r i
end RareRoute

-- Definitions from RareRoute/BitLaw.lean
namespace RareRoute.BitLaw
open Finset RareRoute.Graph
noncomputable section

/-- Uniform averaging over all assignments of `n` independent fair bits. -/
def bitAverage (n : ℕ) (f : (Fin n → Bool) → ℝ) : ℝ :=
  (∑ bits : Fin n → Bool, f bits) / (2:ℝ)^n
end
end RareRoute.BitLaw

-- Definitions from RareRoute/Testing.lean
namespace RareRoute
open Finset
noncomputable section

/-- A randomized decision procedure returns the first network with this
conditional probability. The channel may include arbitrary further data. -/
def decisionRisk {D : Type*} (r m : ℕ) (left right : Fin (r+1) → D)
    (test : (Fin m → D) → ℝ) : ℝ :=
  (∑ w : Fin m → Fin (r+1), productMass (sourceMass r) w *
    ((1-test (fun j => left (w j))) + test (fun j => right (w j)))) / 2
def networkRisk (k m : ℕ) (test : (Fin m → MTree.Display) → ℝ) : ℝ :=
  decisionRisk (k+1) m
    (fun i => MTree.emitted false k i.val)
    (fun i => MTree.emitted true k i.val) test

/-- Actual ladder emissions instantiate the general testing inequality. -/
def displayedTest {m : ℕ} (data : Fin m → MTree.Display) : ℝ :=
  if ∃ j, ({0,3} : Finset ℕ) ∈ MTree.displayCherries (data j) then 1
  else if ∃ j, ({1,3} : Finset ℕ) ∈ MTree.displayCherries (data j) then 0
  else 1/2
end
end RareRoute

-- Definitions from RareRoute/Quartet.lean
namespace RareRoute.Quartet
open Finset
noncomputable section
def baseline (e : ℝ) : ℝ := 1/6-e/12
def gap (e : ℝ) : ℝ := e/2
def common (e : ℝ) : ℝ := 2/3-e/3
def p (e : ℝ) : Fin 3 → ℝ := ![common e, baseline e+gap e, baseline e]
def q (e : ℝ) : Fin 3 → ℝ := ![common e, baseline e, baseline e+gap e]
def treeCF (u : ℝ) (split j : Fin 3) : ℝ := if j = split then 1-2*u/3 else u/3

/-- Standard MSC quartet kernel applied to the split and internal length
read from the actual metric tree. The unit length is log 2. -/
def metricCF (t : MTree) (j : Fin 3) : ℝ :=
  let s := MTree.fourSums t
  if s.1 < s.2.1 ∧ s.1 < s.2.2 then
    treeCF ((1/2:ℝ)^((s.2.1-s.1)/2)) 0 j
  else if s.2.1 < s.1 ∧ s.2.1 < s.2.2 then
    treeCF ((1/2:ℝ)^((s.1-s.2.1)/2)) 1 j
  else
    treeCF ((1/2:ℝ)^((s.1-s.2.2)/2)) 2 j

/-- The three route classes are A, C, and the S_i exits. -/
def routeCF (second : Bool) (k : ℕ) (source : Fin (k+2)) (j : Fin 3) : ℝ :=
  if source = 0 then treeCF (1/2) (if second then 2 else 1) j
  else if source = 1 then treeCF (1/4) 0 j
  else treeCF (1/2) 0 j
def routedCF (second : Bool) (k : ℕ) (j : Fin 3) : ℝ :=
  ∑ i, sourceMass (k+1) i * routeCF second k i j
def affinity {Ω : Type*} [Fintype Ω] (P Q : Ω → ℝ) : ℝ :=
  ∑ i, Real.sqrt (P i)*Real.sqrt (Q i)
def overlap {Ω : Type*} [Fintype Ω] (P Q : Ω → ℝ) : ℝ := ∑ i, min (P i) (Q i)
def optimalRisk {Ω : Type*} [Fintype Ω] (P Q : Ω → ℝ) : ℝ := overlap P Q / 2
def risk {Ω : Type*} [Fintype Ω] (P Q test : Ω → ℝ) : ℝ :=
  (∑ i, P i*(1-test i)+Q i*test i)/2
def likelihoodTest {Ω : Type*} (P Q : Ω → ℝ) (i : Ω) : ℝ :=
  if Q i ≤ P i then 1 else 0
def rho (e : ℝ) : ℝ :=
  common e + 2*Real.sqrt (baseline e)*Real.sqrt (baseline e+gap e)
def sampleRisk (e : ℝ) (m : ℕ) : ℝ :=
  optimalRisk (fun w : Fin m → Fin 3 => productMass (p e) w)
    (fun w : Fin m → Fin 3 => productMass (q e) w)
end
end RareRoute.Quartet
-- END SHARED DEFINITIONS

namespace RareRouteChallenge

open RareRoute RareRoute.Graph RareRoute.MTree RareRoute.Quartet RareRoute.BitLaw
variable {k : ℕ}

/-- Theorem 1: acyclicity certificate. -/
theorem arc_rank_increases (e : Arc k) : rank e.src < rank e.dst := by
  sorry

/-- Theorem 1: vertex count. -/
theorem vertex_count : Fintype.card (Vertex k) = 4*k+9 := by
  sorry

/-- Theorem 1: arc count. -/
theorem arc_count : Fintype.card (Arc k) = 5*k+9 := by
  sorry

/-- Theorem 1: leaf count. -/
theorem leaf_count : Fintype.card (Leaf k) = k+4 := by
  sorry

/-- Theorem 1: level. -/
theorem cyclomatic_count :
    Fintype.card (Arc k) + 1 - Fintype.card (Vertex k) = k+1 := by
  sorry

/-- Theorem 1: connected core. -/
theorem core_connected (u v : Vertex k) (hu : IsCore u) (hv : IsCore v) :
    Reach CoreAdj u v := by
  sorry

/-- Theorem 1: exact bridge classification. -/
theorem bridge_iff_pendant (e : Arc k) :
    (¬Reach (DeletedAdj e) e.src e.dst) ↔ IsPendant e := by
  sorry

/-- Equation 3: chronological realization. -/
theorem arc_clock_decreases (e : Arc k) : clockAge e.dst < clockAge e.src := by
  sorry

/-- Theorem 2: rare route. -/
theorem terminalExit_eq_zero_iff (bits : Fin (k+1) → Bool) :
    prefixExit bits k le_rfl = 0 ↔ ∀ i, bits i = true := by
  sorry

/-- Theorem 2: actual graph contraction. -/
theorem full_contraction_is_emittedRaw (second : Bool) (bits : Fin (k+1) → Bool) :
    pruneContract second bits k le_rfl 1 =
      emittedRaw second k (prefixExit bits k le_rfl) := by
  sorry

/-- Theorem 2: identical common metric trees. -/
theorem nonrare_literal_contractions_agree (bits : Fin (k+1) → Bool)
    (h : ¬∀ i, bits i = true) :
    contractedDisplay false bits = contractedDisplay true bits := by
  sorry

/-- Theorem 2: distinct special trees. -/
theorem rare_literal_contractions_distinct (bits : Fin (k+1) → Bool)
    (h : ∀ i, bits i = true) :
    contractedDisplay false bits ≠ contractedDisplay true bits := by
  sorry

/-- Theorem 2: fair continuation recursion. -/
theorem sourceMass_continue (r : ℕ) (i : Fin (r+1)) :
    sourceMass (r+1) i.castSucc = sourceMass r i / 2 := by
  sorry

/-- Theorem 2: fair exit recursion. -/
theorem sourceMass_exit (r : ℕ) : sourceMass (r+1) (Fin.last (r+1)) = 1/2 := by
  sorry

/-- Theorem 2: normalized routing law. -/
theorem sourceMass_total (r : ℕ) : ∑ i, sourceMass r i = 1 := by
  sorry

/-- Theorem 3: arbitrary-channel lower bound. -/
theorem ladder_testing_bound (k m : ℕ)
    (test : (Fin m → MTree.Display) → ℝ)
    (range : ∀ d, 0 ≤ test d ∧ test d ≤ 1) :
    (1-epsilon (k+1))^m/2 ≤ networkRisk k m test := by
  sorry

/-- Theorem 3: exact displayed-tree optimum. -/
theorem displayed_exact_risk (k m : ℕ) :
    networkRisk k m displayedTest = (1-epsilon (k+1))^m/2 := by
  sorry

/-- Theorem 3: necessary number of loci. -/
theorem loci_lower_bound (k m : ℕ)
    (test : (Fin m → MTree.Display) → ℝ)
    (range : ∀ d, 0 ≤ test d ∧ test d ≤ 1)
    (accuracy : networkRisk k m test ≤ 1/4) :
    (2:ℝ)^k ≤ m := by
  sorry

/-- Section 5: literal rare-A quartet distances. -/
theorem fourSums_rareA (k : ℕ) :
    fourSums (emittedRaw false k 0) = (k+10,k+8,k+10) := by
  sorry

/-- Section 5: literal rare-B quartet distances. -/
theorem fourSums_rareB (k : ℕ) :
    fourSums (emittedRaw true k 0) = (k+10,k+10,k+8) := by
  sorry

/-- Section 5: literal C quartet distances. -/
theorem fourSums_C (second : Bool) (k : ℕ) :
    fourSums (emittedRaw second k 1) = (k+7,k+11,k+11) := by
  sorry

/-- Section 5: literal side-exit quartet distances. -/
theorem fourSums_side (second : Bool) (k source : ℕ)
    (hs : 2 ≤ source) (hupper : source ≤ k+1) :
    fourSums (emittedRaw second k source) = (k+9,k+11,k+11) := by
  sorry

/-- Theorem 4: standard MSC kernel on actual metric trees. -/
theorem metricCF_route (second : Bool) (k : ℕ) (source : Fin (k+2)) (j : Fin 3) :
    metricCF (MTree.emittedRaw second k source.val) j = routeCF second k source j := by
  sorry

/-- Theorem 4: left quartet law. -/
theorem routed_left (k : ℕ) : routedCF false k = p (epsilon (k+1)) := by
  sorry

/-- Theorem 4: right quartet law. -/
theorem routed_right (k : ℕ) : routedCF true k = q (epsilon (k+1)) := by
  sorry

/-- Theorem 5: affinity separation. -/
theorem rho_bounds {e : ℝ} (he : 0 ≤ e) (heh : e ≤ 1/2) :
    1-e^2/2 ≤ rho e ∧ rho e ≤ 1-e^2/6 := by
  sorry

/-- Theorem 5: product testing bounds. -/
theorem sample_bounds {e : ℝ} (he : 0 ≤ e) (heh : e ≤ 1/2) (m : ℕ) :
    (rho e^m)^2/4 ≤ sampleRisk e m ∧ sampleRisk e m ≤ rho e^m/2 := by
  sorry

/-- Theorem 5: explicit finite-sample bounds. -/
theorem sample_bounds_explicit {e : ℝ} (he : 0 ≤ e) (heh : e ≤ 1/2) (m : ℕ) :
    (1-(m:ℝ)*e^2)/4 ≤ sampleRisk e m ∧
      sampleRisk e m ≤ (1-e^2/6)^m/2 := by
  sorry

/-- Theorem 5: quadratic necessary number of loci. -/
theorem quartet_loci_lower (k m : ℕ)
    (accuracy : sampleRisk (epsilon (k+1)) m ≤ 1/8) :
    (2:ℝ)^(2*k+1) ≤ m := by
  sorry

/-- Theorem 5: sufficient number of loci. -/
theorem sufficient_loci {e δ : ℝ} (he : 0 < e) (heh : e ≤ 1/2)
    (hd : 0 < δ) (m : ℕ)
    (hm : Real.log (1/(2*δ))/(e^2/6) ≤ m) : sampleRisk e m ≤ δ := by
  sorry

/-- Theorem 2: uniform literal switch expectation. -/
theorem literal_exit_expectation (k : ℕ) (f : ℕ → ℝ) :
    bitAverage (k+1) (fun bits => f (prefixExit bits k le_rfl)) =
      ∑ i : Fin (k+2), sourceMass (k+1) i * f i.val := by
  sorry

/-- Theorem 2: exact literal switch law. -/
theorem uniform_bit_pushforward (k : ℕ) (i : Fin (k+2)) :
    (∑ bits : Fin (k+1) → Bool,
      if prefixExit bits k le_rfl = i.val then (1:ℝ) else 0) / (2:ℝ)^(k+1) =
        sourceMass (k+1) i := by
  sorry

/-- Section 5: direct graph-to-four-point bridge. -/
theorem fourSums_literal {k : ℕ} (second : Bool) (bits : Fin (k+1) → Bool) :
    fourSums (Graph.pruneContract second bits k le_rfl 1) =
      if Graph.prefixExit bits k le_rfl = 0 then
        if second then (k+10,k+10,k+8) else (k+10,k+8,k+10)
      else if Graph.prefixExit bits k le_rfl = 1 then
        (k+7,k+11,k+11)
      else (k+9,k+11,k+11) := by
  sorry

/-- Theorem 4: left coordinates at least 1/8. -/
theorem p_coordinate_lower {e : ℝ} (he : 0 ≤ e) (heh : e ≤ 1/2) (i : Fin 3) :
    1/8 ≤ p e i := by
  sorry

/-- Theorem 4: right coordinates at least 1/8. -/
theorem q_coordinate_lower {e : ℝ} (he : 0 ≤ e) (heh : e ≤ 1/2) (i : Fin 3) :
    1/8 ≤ q e i := by
  sorry

/-- Theorem 4: the specified laws differ. -/
theorem laws_distinct {e : ℝ} (he : 0 < e) : p e ≠ q e := by
  sorry

/-- Theorem 5: explicit logarithmic sufficient locus count. -/
theorem ladder_sufficient_loci {δ : ℝ} (hd : 0 < δ) (k m : ℕ)
    (hm : 6*(4:ℝ)^(k+1)*Real.log (1/(2*δ)) ≤ m) :
    sampleRisk (epsilon (k+1)) m ≤ δ := by
  sorry

end RareRouteChallenge
