import Mathlib

/-!
Concrete rooted-cactus representation of binary undirected level-1 networks.
A fresh anchor leaf is attached to the root port.  A cycle with k child ports
has k+1 cycle vertices, including its root port.  Children are in cyclic order.

These are source-reviewed draft proofs; Lean compilation was not performed.
-/

namespace AnchoredCycle

universe u
variable {α : Type u}

structure Triple (α : Type u) where
  left : α
  middle : α
  right : α
  deriving DecidableEq

mutual
  inductive Cactus (α : Type u) where
    | leaf : α → Cactus α
    | fork : Cactus α → Cactus α → Cactus α
    | cycle : Grove α → Cactus α
  inductive Grove (α : Type u) where
    | nil : Grove α
    | cons : Cactus α → Grove α → Grove α
end

mutual
  def frontier : Cactus α → List α
    | .leaf a => [a]
    | .fork l r => frontier l ++ frontier r
    | .cycle g => groveFrontier g
  def groveFrontier : Grove α → List α
    | .nil => []
    | .cons n g => frontier n ++ groveFrontier g
end

def groveLength : Grove α → ℕ
  | .nil => 0
  | .cons _ g => groveLength g + 1

mutual
  inductive WellFormed : Cactus α → Prop where
    | leaf (a : α) : WellFormed (.leaf a)
    | fork {l r} : WellFormed l → WellFormed r → WellFormed (.fork l r)
    | cycle {g} : GroveWellFormed g → 2 ≤ groveLength g → WellFormed (.cycle g)
  inductive GroveWellFormed : Grove α → Prop where
    | nil : GroveWellFormed .nil
    | cons {n g} : WellFormed n → GroveWellFormed g → GroveWellFormed (.cons n g)
end

inductive Occurs (n : Cactus α) : Grove α → Prop where
  | head {g} : Occurs n (.cons n g)
  | tail {m g} : Occurs n g → Occurs n (.cons m g)

/-- Choose at most one taxon from each child port, in the order of the ports. -/
inductive PortPick : Grove α → List α → Prop where
  | nil {g} : PortPick g []
  | skip {n g s} : PortPick g s → PortPick (.cons n g) s
  | take {n g s a} : a ∈ frontier n → PortPick g s → PortPick (.cons n g) (a :: s)

/-- Literal rooted-cactus restriction to a pure four-cycle with the anchor.
A branching fork cannot create such a cycle. A cycle can either disappear
when all three taxa lie below one port, or survive with three distinct ports. -/
inductive Displays : Cactus α → Triple α → Prop where
  | forkLeft {l r t} : Displays l t → Displays (.fork l r) t
  | forkRight {l r t} : Displays r t → Displays (.fork l r) t
  | cycleInside {g n t} : Occurs n g → Displays n t → Displays (.cycle g) t
  | cycleForward {g t} : PortPick g [t.left, t.middle, t.right] → Displays (.cycle g) t
  | cycleReverse {g t} : PortPick g [t.right, t.middle, t.left] → Displays (.cycle g) t

def Between (l : List α) (t : Triple α) : Prop :=
  [t.left, t.middle, t.right] <+ l ∨ [t.right, t.middle, t.left] <+ l

instance [DecidableEq α] (l : List α) (t : Triple α) : Decidable (Between l t) :=
  inferInstanceAs (Decidable
    ([t.left, t.middle, t.right] <+ l ∨ [t.right, t.middle, t.left] <+ l))

def leafGrove : List α → Grove α
  | [] => .nil
  | a :: l => .cons (.leaf a) (leafGrove l)

def singleCycle (l : List α) : Cactus α := .cycle (leafGrove l)

def On [DecidableEq α] (U : Finset α) (n : Cactus α) : Prop :=
  WellFormed n ∧ (frontier n).Nodup ∧ (frontier n).toFinset = U

noncomputable def networkScore (F : Finset (Triple α)) (w : Triple α → ℚ)
    (n : Cactus α) : ℚ := by
  classical
  exact F.sum (fun t => if Displays n t then w t else 0)

noncomputable def orderScore (F : Finset (Triple α)) (w : Triple α → ℚ)
    (l : List α) : ℚ := by
  classical
  exact F.sum (fun t => if Between l t then w t else 0)

/-- Four-cycle data use the leaf labels at the four ports as vertices.
The pair set is invariant under rotation and reversal. -/
structure CycleQ (α : Type u) [DecidableEq α] where
  support : Finset α
  pairs : Finset (Finset α)
  deriving DecidableEq

def cycleQ [DecidableEq α] (a b c d : α) : CycleQ α :=
  ⟨{a,b,c,d}, {{a,b},{b,c},{c,d},{d,a}}⟩

/-- The exact cyclic inference rule CL3 in Huber--Moulton--Semple--Wu (2018).
CL1 and CL2 require a non-cycle qnet premise and cannot start on cycle-only data. -/
def CL3Closed [DecidableEq α] (F : Finset (CycleQ α)) : Prop :=
  ∀ a b c d e : α, [a,b,c,d,e].Nodup →
    cycleQ a b c d ∈ F → cycleQ e a c d ∈ F → cycleQ a b d e ∈ F

inductive Qnet (α : Type u) [DecidableEq α] where
  | cyclic : CycleQ α → Qnet α
  | cut : Finset (Finset α × Bool) → Qnet α
  deriving DecidableEq

/-- The two Boolean flags record the presence of the two possible triangles
on a qnet with a nontrivial cut edge; the unordered pair of sides handles flips. -/
def cutQ [DecidableEq α] (a b c d : α) (s t : Bool) : Qnet α :=
  .cut {({a,b},s), ({c,d},t)}

def liftCycles [DecidableEq α] (F : Finset (CycleQ α)) : Finset (Qnet α) :=
  F.image Qnet.cyclic

/-- All three literal HMSW inference rules, including all flag choices in CL1
and all three circular orders in CL2. -/
def QnetClosed [DecidableEq α] (F : Finset (Qnet α)) : Prop :=
  (∀ a b c d e : α, [a,b,c,d,e].Nodup → ∀ s t u : Bool,
    cutQ a b c d s t ∈ F → cutQ b c d e t u ∈ F → cutQ a b c e s t ∈ F) ∧
  (∀ a b c d e : α, [a,b,c,d,e].Nodup → ∀ s : Bool,
    cutQ a b c d true s ∈ F →
    (Qnet.cyclic (cycleQ a c e b) ∈ F ∨ Qnet.cyclic (cycleQ a c b e) ∈ F ∨
      Qnet.cyclic (cycleQ a e c b) ∈ F) → cutQ a e c d true s ∈ F) ∧
  (∀ a b c d e : α, [a,b,c,d,e].Nodup →
    Qnet.cyclic (cycleQ a b c d) ∈ F → Qnet.cyclic (cycleQ e a c d) ∈ F →
      Qnet.cyclic (cycleQ a b d e) ∈ F)

def SparseSupport [DecidableEq α] (F : Finset (CycleQ α)) : Prop :=
  ∀ q ∈ F, ∀ r ∈ F, q ≠ r → (q.support ∩ r.support).card ≤ 2

def fanoTriple (i : Fin 7) : Triple (Fin 7) :=
  ⟨⟨(i.val + 1) % 7, Nat.mod_lt _ (by decide)⟩, i,
    ⟨(i.val + 3) % 7, Nat.mod_lt _ (by decide)⟩⟩

def fanoLabels : List (Fin 7) := [0,1,2,3,4,5,6]

def fanoInput (i : Fin 7) : CycleQ (Fin 8) :=
  cycleQ 7 ⟨(i.val + 1) % 7, by omega⟩ ⟨i.val, by omega⟩
    ⟨(i.val + 3) % 7, by omega⟩

def fanoSystem : Finset (CycleQ (Fin 8)) := Finset.univ.image fanoInput

def fanoWeight : Triple (Fin 7) → ℚ := fun _ => 1

def fanoConstraints : Finset (Triple (Fin 7)) := Finset.univ.image fanoTriple

def fanoWitness : List (Fin 7) := [0,4,1,3,2,5,6]

end AnchoredCycle

namespace AnchoredCycleChallenge
open AnchoredCycle
variable {α : Type*}

theorem displayed_implies_between {n : Cactus α} {t : Triple α}
    (h : Displays n t) : Between (frontier n) t := by
  sorry

theorem singleCycle_displays_iff (l : List α) (t : Triple α) :
    Displays (singleCycle l) t ↔ Between l t := by
  sorry

theorem single_cycle_normal_form [DecidableEq α] {U : Finset α}
    (n : Cactus α) (hn : On U n) (hsize : 3 ≤ U.card) :
    On U (singleCycle (frontier n)) ∧
    ∀ t : Triple α, Displays n t → Displays (singleCycle (frontier n)) t := by
  sorry

theorem compatibility_iff_betweenness [DecidableEq α]
    (U : Finset α) (F : Finset (Triple α)) (hsize : 3 ≤ U.card) :
    (∃ n : Cactus α, On U n ∧ ∀ t ∈ F, Displays n t) ↔
    (∃ l : List α, l.Nodup ∧ l.toFinset = U ∧ ∀ t ∈ F, Between l t) := by
  sorry

theorem weighted_threshold_equivalence [DecidableEq α]
    (U : Finset α) (F : Finset (Triple α)) (w : Triple α → ℚ)
    (hw : ∀ t ∈ F, 0 ≤ w t) (hsize : 3 ≤ U.card) (v : ℚ) :
    (∃ n : Cactus α, On U n ∧ v ≤ networkScore F w n) ↔
    (∃ l : List α, l.Nodup ∧ l.toFinset = U ∧ v ≤ orderScore F w l) := by
  sorry

theorem sparse_support_closed [DecidableEq α] {F : Finset (CycleQ α)}
    (hs : SparseSupport F) : CL3Closed F := by
  sorry

theorem lift_closed_iff [DecidableEq α] (F : Finset (CycleQ α)) :
    QnetClosed (liftCycles F) ↔ CL3Closed F := by
  sorry

theorem fano_support_injective :
    Function.Injective (fun i : Fin 7 => (fanoInput i).support) := by
  sorry

theorem fano_support_intersection (i j : Fin 7) (h : i ≠ j) :
    ((fanoInput i).support ∩ (fanoInput j).support).card = 2 := by
  sorry

theorem fano_size : fanoSystem.card = 7 := by
  sorry

theorem fano_all_rules_closed : QnetClosed (liftCycles fanoSystem) := by
  sorry

theorem fano_no_network (n : Cactus (Fin 7)) (hn : On Finset.univ n) :
    ¬ ∀ i : Fin 7, Displays n (fanoTriple i) := by
  sorry

theorem fano_exact_maximum :
    IsGreatest {s : ℕ | ∃ l : List (Fin 7), l.Perm fanoLabels ∧
      (Finset.univ.filter (fun i : Fin 7 => Between l (fanoTriple i))).card = s} 5 := by
  sorry

theorem fano_network_exact_maximum :
    IsGreatest {s : ℚ | ∃ n : Cactus (Fin 7), On Finset.univ n ∧
      networkScore fanoConstraints fanoWeight n = s} 5 := by
  sorry

end AnchoredCycleChallenge
