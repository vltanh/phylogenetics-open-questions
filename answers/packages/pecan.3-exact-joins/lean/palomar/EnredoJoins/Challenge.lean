import Mathlib

set_option autoImplicit false

open scoped BigOperators

namespace EnredoJoinsChallenge

abbrev Port := Nat × Bool
abbrev Endpoint (m : Nat) := Fin m × Bool
abbrev Word := List Port

def opposite (p : Port) : Port := (p.1, !p.2)

/-- The finite exposed-end incidence data of a fixed graph snapshot. -/
structure Snapshot (m : Nat) where
  port : Endpoint m → Port
  copies : Endpoint m → Finset Nat
  nonempty : ∀ e, (copies e).Nonempty
  uniquePhysicalEnd :
    ∀ e f copy, port e = port f → copy ∈ copies e → copy ∈ copies f → e = f

def Compatible {m : Nat} (S : Snapshot m) (e f : Endpoint m) : Prop :=
  S.port f = opposite (S.port e) ∧ S.copies e = S.copies f

/-- Ports in a chosen orientation around a compatibility path or cycle.
    Unused indices on paths are irrelevant. -/
structure Component where
  size : Nat
  positive : 0 < size
  circular : Bool
  left : Nat → Port
  right : Nat → Port
  neighboring : ∀ i, i + 1 < size → left (i + 1) = opposite (right i)
  closing : circular = true → left 0 = opposite (right (size - 1))

def Component.position (C : Component) (i : Nat) : Nat :=
  if C.circular then i % C.size else i

def Component.leftAt (C : Component) (i : Nat) : Port := C.left (C.position i)

def Component.rightAt (C : Component) (i : Nat) : Port := C.right (C.position i)

def Component.legal (C : Component) (i k j : Nat) : Bool :=
  decide ([C.leftAt i, C.rightAt (k - 1), C.leftAt k, C.rightAt (j - 1)] : List Port).Nodup

/-- A tree of legal joins in the linearized interval [i,j). -/
inductive Joinable (C : Component) : Nat → Nat → Prop where
  | single (i : Nat) : Joinable C i (i + 1)
  | combine {i k j : Nat} (leftNonempty : i < k) (rightNonempty : k < j)
      (left : Joinable C i k) (right : Joinable C k j)
      (legal : C.legal i k j = true) : Joinable C i j

/-- Unmemoized statement of the interval recurrence, with fuel for interval width. -/
def feasible (C : Component) : Nat → Nat → Nat → Bool
  | 0, _, _ => false
  | Nat.succ depth, i, j =>
      if j = i + 1 then true
      else (List.range j).any fun k =>
        decide (i < k) && feasible C depth i k && feasible C depth k j && C.legal i k j

/-- Partitions into joinable intervals, counted by the number of remaining bundles. -/
inductive Cover (C : Component) (start : Nat) : Nat → Nat → Prop where
  | empty : Cover C start start 0
  | append {i j k : Nat} (nonempty : i < j) (prior : Cover C start i k)
      (last : Joinable C i j) : Cover C start j (k + 1)

def windowCount (C : Component) (start : Nat) : Nat → Nat → Nat
  | 0, j => if start = j then 0 else C.size + 1
  | Nat.succ depth, j =>
      if start = j then 0
      else ((List.range j).filter fun i =>
        decide (start ≤ i) && feasible C (j - i) i j).foldl
        (fun best i => min best (windowCount C start depth i + 1)) (C.size + 1)

def starts (C : Component) : List Nat :=
  if C.circular then List.range C.size else [0]

def algorithm (C : Component) : Nat :=
  (starts C).foldl (fun best s => min best (windowCount C s C.size (s + C.size))) (C.size + 1)

def achievable (C : Component) (count : Nat) : Prop :=
  ∃ start ∈ starts C, Cover C start (start + C.size) count

def threeEdges (i : Nat) : Port × Port :=
  if i = 0 then ((0, true), (1, false))
  else if i = 1 then ((1, true), (0, false))
  else ((0, true), (2, false))

/-- Latent templates are deletion sources, are mutually incomparable, and are observed. -/
structure Explains {n : Nat} (words : Fin n → Word) (templates : Finset Word) : Prop where
  generated : ∀ i, ∃ t ∈ templates, List.Sublist (words i) t
  antichain : ∀ a ∈ templates, ∀ b ∈ templates, List.Sublist a b → a = b
  visible : ∀ t ∈ templates, ∃ i, words i = t

def MaximalObserved {n : Nat} (words : Fin n → Word) (t : Word) : Prop :=
  (∃ i, words i = t) ∧ ∀ j, List.Sublist t (words j) → t = words j

def Candidate {n : Nat} (words : Fin n → Word) (i : Fin n) (t : Word) : Prop :=
  MaximalObserved words t ∧ List.Sublist (words i) t

def Assignment {n : Nat} (words : Fin n → Word) (templates : Finset Word)
    (assign : Fin n → Word) : Prop :=
  (∀ i, assign i ∈ templates ∧ List.Sublist (words i) (assign i)) ∧
  ∀ t ∈ templates, ∃ i, words i = t ∧ assign i = t


theorem unique_compatible_partner {m : Nat} (S : Snapshot m) {e f g : Endpoint m}
    (h₁ : Compatible S e f) (h₂ : Compatible S e g) : f = g := by
  sorry

theorem feasible_iff_joinable (C : Component) {i j : Nat} (h : i < j) :
    feasible C (j - i) i j = true ↔ Joinable C i j := by
  sorry

theorem path_cycle_minimum (C : Component) :
    achievable C (algorithm C) ∧ ∀ k, achievable C k → algorithm C ≤ k := by
  sorry

theorem distinct_ports_compress (C : Component)
    (h : (List.ofFn fun e : Fin C.size => [C.left e.val, C.right e.val]).flatten.Nodup) :
    achievable C 1 := by
  sorry

theorem greedy_obstruction (C : Component)
    (left : C.left = (fun i => (threeEdges i).1))
    (right : C.right = (fun i => (threeEdges i).2))
    (path : C.circular = false) (size : C.size = 3) :
    algorithm C = 1 ∧ C.legal 0 1 2 = true ∧ C.legal 0 2 3 = false ∧
      C.legal 1 2 3 = true ∧ C.legal 0 1 3 = true := by
  sorry

theorem templates_are_maximal {n : Nat} (words : Fin n → Word) (templates : Finset Word)
    (h : Explains words templates) (t : Word) :
    t ∈ templates ↔ MaximalObserved words t := by
  sorry

theorem all_assignments {n : Nat} (words : Fin n → Word) (templates : Finset Word)
    (h : Explains words templates) (assign : Fin n → Word) :
    Assignment words templates assign ↔ ∀ i, Candidate words i (assign i) := by
  sorry

theorem forced_mergers {n : Nat} (words : Fin n → Word) (templates : Finset Word)
    (h : Explains words templates) {i j : Fin n} (distinct : i ≠ j) :
    (∀ assign : Fin n → Word, Assignment words templates assign → assign i = assign j) ↔
      ∃ t : Word, (∀ u, Candidate words i u ↔ u = t) ∧
        (∀ u, Candidate words j u ↔ u = t) := by
  sorry

end EnredoJoinsChallenge
