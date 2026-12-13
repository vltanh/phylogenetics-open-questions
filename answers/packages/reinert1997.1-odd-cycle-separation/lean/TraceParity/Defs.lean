import Mathlib

open scoped BigOperators

namespace TraceParityChallenge

noncomputable section

abbrev Conflicts (n : ℕ) := Finset (Fin n × Fin n)

def edgeKey {n : ℕ} (u v : Fin n) : Fin n × Fin n := (min u v, max u v)

def orderedEdges {n : ℕ} (edges : Conflicts n) : Prop :=
  ∀ p ∈ edges, p.1 < p.2

inductive Node (n : ℕ) where
  | left (v : Fin n)
  | right (v : Fin n)
  | first (u v : Fin n)
  | second (u v : Fin n)
  deriving DecidableEq

inductive Match (n : ℕ) where
  | vertex (v : Fin n)
  | tail (u v : Fin n)
  | head (u v : Fin n)
  deriving DecidableEq, Fintype

def ends {n : ℕ} : Match n → Node n × Node n
  | .vertex v => (.left v, .right v)
  | .tail u v => (.left u, .first u v)
  | .head u v => (.second u v, .right v)

def attachments {n : ℕ} (p : Fin n × Fin n) : Finset (Match n) :=
  {.tail p.1 p.2, .head p.1 p.2, .tail p.2 p.1, .head p.2 p.1}

def allAttachments {n : ℕ} (edges : Conflicts n) : Finset (Match n) :=
  edges.biUnion attachments

def traceVariables {n : ℕ} (edges : Conflicts n) : Finset (Match n) :=
  Finset.univ.image Match.vertex ∪ allAttachments edges

def trace {n : ℕ} (edges : Conflicts n) (chosen : Finset (Match n)) : Prop :=
  chosen ⊆ traceVariables edges ∧
  ∃ column : Node n → ℕ,
    (∀ u v, edgeKey u v ∈ edges → column (.first u v) < column (.second u v)) ∧
    (∀ m ∈ chosen, column (ends m).1 = column (ends m).2)

def walk {α : Type*} (arc : α → α → Prop) : α → List α → Prop
  | _, [] => True
  | first, next :: rest => arc first next ∧ walk arc next rest

def acyclic {α : Type*} (arc : α → α → Prop) : Prop :=
  ¬ ∃ (root : α) (tail : List α), walk arc root (tail ++ [root])

def activeArc {n : ℕ} (edges : Conflicts n) (chosen : Finset (Match n)) (u v : Fin n) : Prop :=
  edgeKey u v ∈ edges ∧ Match.vertex u ∈ chosen ∧ Match.vertex v ∈ chosen ∧
    Match.tail u v ∈ chosen ∧ Match.head u v ∈ chosen

def stable {n : ℕ} (edges : Conflicts n) (vertices : Finset (Fin n)) : Prop :=
  ∀ p ∈ edges, ¬ (p.1 ∈ vertices ∧ p.2 ∈ vertices)

def chosenWithAttachments {n : ℕ} (edges : Conflicts n) (vertices : Finset (Fin n)) :
    Finset (Match n) := vertices.image Match.vertex ∪ allAttachments edges

def stabilityNumber {n : ℕ} (vertices : Finset (Fin n)) (edges : Conflicts n) : ℕ := by
  classical
  exact (vertices.powerset.filter (stable edges)).sup Finset.card

def support {n : ℕ} (vertices : Finset (Fin n)) (edges : Conflicts n) :
    Finset (Match n) := vertices.image Match.vertex ∪ allAttachments edges

def allBetween {n : ℕ} (edges : Conflicts n) (vertices : Finset (Fin n)) : Prop :=
  ∀ p ∈ edges, p.1 ∈ vertices ∧ p.2 ∈ vertices

def restrictEdges {n : ℕ} (edges : Conflicts n) (vertices : Finset (Fin n)) :
    Conflicts n := edges.filter (fun p => p.1 ∈ vertices ∧ p.2 ∈ vertices)

def maxStableIncidence {n : ℕ} (vertices : Finset (Fin n)) (edges : Conflicts n) :
    Set (Fin n → ℝ) :=
  { x | ∃ s : Finset (Fin n), s ⊆ vertices ∧ stable edges s ∧
      s.card = stabilityNumber vertices edges ∧
      x = (fun v => if v ∈ s then 1 else 0) }

def rankFaceFull {n : ℕ} (vertices : Finset (Fin n)) (edges : Conflicts n) : Prop :=
  Module.finrank ℝ (affineSpan ℝ (maxStableIncidence vertices edges)).direction + 1 =
    vertices.card

def inc {n : ℕ} (chosen : Finset (Match n)) (m : Match n) : ℝ :=
  if m ∈ chosen then 1 else 0

def tracePolytope {n : ℕ} (edges : Conflicts n) : Set (Match n → ℝ) :=
  convexHull ℝ { p | ∃ chosen : Finset (Match n), trace edges chosen ∧ p = inc chosen }

def score {n : ℕ} (point : Match n → ℝ) («matches» : Finset (Match n)) : ℝ :=
  ∑ m ∈ «matches», point m

def traceCutFace {n : ℕ} (ambient : Conflicts n) (cut : Finset (Match n))
    (rhs : ℝ) : Set (Match n → ℝ) :=
  { p ∈ tracePolytope ambient | score p cut = rhs }

def cutFacet {n : ℕ} (ambient : Conflicts n) (cut : Finset (Match n)) (rhs : ℝ) : Prop :=
  (∀ p ∈ tracePolytope ambient, score p cut ≤ rhs) ∧
    Module.finrank ℝ (affineSpan ℝ (traceCutFace ambient cut rhs)).direction + 1 =
      (traceVariables ambient).card

def cyclePairs {n : ℕ} (cycle : List (Fin n)) : List (Fin n × Fin n) :=
  cycle.zip (cycle.drop 1 ++ cycle.take 1)

def cycleConflicts {n : ℕ} (cycle : List (Fin n)) : Conflicts n :=
  ((cyclePairs cycle).map (fun p => edgeKey p.1 p.2)).toFinset

def oddCycle {n : ℕ} (edges : Conflicts n) (cycle : List (Fin n)) : Prop :=
  cycle.Nodup ∧ 3 ≤ cycle.length ∧ cycle.length % 2 = 1 ∧ cycleConflicts cycle ⊆ edges

def clique {n : ℕ} (edges : Conflicts n) (vertices : Finset (Fin n)) : Prop :=
  ∀ u ∈ vertices, ∀ v ∈ vertices, u ≠ v → edgeKey u v ∈ edges

def unitBox {n : ℕ} (edges : Conflicts n) (point : Match n → ℝ) : Prop :=
  (∀ m ∈ traceVariables edges, 0 ≤ point m ∧ point m ≤ 1) ∧
    ∀ m, m ∉ traceVariables edges → point m = 0

def deficit {n : ℕ} (point : Match n → ℝ) (e : Fin n × Fin n) : ℝ :=
  ∑ f ∈ attachments e, (1 - point f)

def pairBounds {n : ℕ} (edges : Conflicts n) (point : Match n → ℝ) : Prop :=
  ∀ p ∈ edges, point (.vertex p.1) + point (.vertex p.2) ≤ 1 + deficit point p

def edgeLength {n : ℕ} (point : Match n → ℝ) (u v : Fin n) : ℝ :=
  1 - point (.vertex u) - point (.vertex v) + 2 * deficit point (edgeKey u v)

def cycleLength {n : ℕ} (point : Match n → ℝ) (cycle : List (Fin n)) : ℝ :=
  ((cyclePairs cycle).map (fun p => edgeLength point p.1 p.2)).sum

def cycleRhs {n : ℕ} (cycle : List (Fin n)) : ℝ :=
  ((cycle.length / 2 + 4 * cycle.length : ℕ) : ℝ)

def parityCoverPath {n : ℕ} (edges : Conflicts n) (root : Fin n)
    (tail : List (Fin n × Bool)) : Prop :=
  tail.getLast? = some (root, true) ∧
    walk (fun a b => edgeKey a.1 b.1 ∈ edges ∧ a.2 ≠ b.2) (root, false) tail

def parityPathLength {n : ℕ} (point : Match n → ℝ) (root : Fin n)
    (tail : List (Fin n × Bool)) : ℝ :=
  let path := root :: tail.map Prod.fst
  ((path.zip (path.drop 1)).map (fun p => edgeLength point p.1 p.2)).sum

def mixedCycleSupport {n : ℕ} (cycle : List (Fin n)) : Finset (Match n) :=
  cycle.toFinset.image Match.vertex ∪
    ((cyclePairs cycle).flatMap (fun p => [Match.tail p.1 p.2, Match.head p.1 p.2])).toFinset

def boxAndMixedCycles {n : ℕ} (edges : Conflicts n) (point : Match n → ℝ) : Prop :=
  unitBox edges point ∧
    ∀ cycle : List (Fin n), cycle.Nodup → 2 ≤ cycle.length → cycleConflicts cycle ⊆ edges →
      score point (mixedCycleSupport cycle) ≤ ((mixedCycleSupport cycle).card : ℝ) - 1

def halfPoint {n : ℕ} (edges : Conflicts n) (m : Match n) : ℝ :=
  match m with
  | .vertex _ => 1 / 2
  | _ => if m ∈ allAttachments edges then 1 else 0

end

end TraceParityChallenge
