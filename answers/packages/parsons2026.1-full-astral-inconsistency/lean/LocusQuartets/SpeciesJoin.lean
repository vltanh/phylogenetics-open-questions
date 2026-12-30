module

public import LocusQuartets.KingmanBoundedSchedule

set_option autoImplicit false

@[expose] public noncomputable section

namespace LocusQuartets.Species

open Kingman.Bounded

variable {α : Type*}

/-- A population history restricted to marked species. A singleton
records only the number accompanying the marked lineage. A pair carries
its resolving path. A triple retains the path between its first common
population and the next join. -/
inductive Cut (α : Type*)
  | empty (lineages : ℕ)
  | single (neutral : ℕ)
  | pair (side : Finset α) (l : Limb) (enough : 2 ≤ l.initial)
  | triple (side : Finset α) (l : Limb) (enough : 2 ≤ l.initial) (neutral : ℕ) (p : Path)
  | quartet (side : Finset α) (s : Schedule)
  | overflow

namespace Cut

def arity : Cut α → ℕ
  | empty _ => 0
  | single _ => 1
  | pair .. => 2
  | triple .. => 3
  | quartet .. => 4
  | overflow => 5

def chosen : Cut α → Option (Finset α)
  | pair A .. | triple A .. | quartet A .. => some A
  | _ => none

def distance : Cut α → ℝ
  | pair _ l _ | triple _ l .. => length l.path
  | quartet _ s => s.internal
  | _ => 0

def budget : Cut α → ℕ
  | empty n => n
  | single k => k+1
  | pair _ l _ => l.bound
  | triple _ l _ k p => l.bound + (k+1) + arrivals p
  | quartet _ s => s.capacity.val
  | overflow => 0

def addTop (x : Segment) : Crown → Crown
  | .balanced p => .balanced (p ++ [x])
  | .sequential q k p => .sequential q k (p ++ [x])
  | .triple p => .triple (p ++ [x])

theorem addTop_marks (x : Segment) (c : Crown) : (addTop x c).marks = c.marks := by
  cases c <;> rfl

def extend (s : Schedule) (x : Segment) : Schedule where
  left := s.left
  right := s.right
  above := addTop x s.above
  pair := s.pair
  meeting := by rw [addTop_marks]; exact s.meeting

/-- Append one step to the population path, in order from leaves to root. -/
def step (x : Segment) : Cut α → Cut α
  | pair A l h => pair A ⟨l.initial,l.path ++ [x]⟩ h
  | triple A l h k p => triple A l h k (p ++ [x])
  | quartet A s => quartet A (extend s x)
  | u => u

/-- The top join of a rooted triple. -/
def third (l : Limb) (h : 2 ≤ l.initial) (k : ℕ) (p : Path) : Schedule where
  left := l
  right := ⟨k+1,[]⟩
  above := .triple p
  pair := h
  meeting := .inl ⟨rfl, Nat.succ_pos _, rfl⟩

/-- Conditional on incoming lineage counts in subtrees with at most
one mark, join the two child populations. A neutral subtree contributes
its lineages at the join, before the next shared population interval. -/
def join (A : Finset α) (n : ℕ) : Cut α → Cut α → Cut α
  | empty _, empty _ => empty n
  | empty _, single _ | single _, empty _ => single (n-1)
  | empty m, q | q, empty m => q.step ⟨m,0⟩
  | single a, single b => pair A ⟨a+1+(b+1),[]⟩ (by dsimp; omega)
  | pair B l h, single k | single k, pair B l h => triple B l h k []
  | pair B l h, pair _ r g => quartet B ⟨l,r,.balanced [],h,.inr ⟨rfl,g⟩⟩
  | triple B l h k p, single j | single j, triple B l h k p =>
      quartet B ⟨l,⟨k+1,[]⟩,.sequential p j [],h,.inl ⟨rfl,Nat.succ_pos _,rfl⟩⟩
  | _, _ => overflow

theorem length_step (p : Path) (x : Segment) : length (p ++ [x]) = length p + x.duration := by
  induction p with
  | nil => simp [length]
  | cons y p ih => simp [length,ih,add_assoc]

theorem arrivals_step (p : Path) (x : Segment) :
    arrivals (p ++ [x]) = arrivals p + x.arrivals := by
  induction p with
  | nil => simp [arrivals]
  | cons y p ih => simp [arrivals,ih,add_assoc]

theorem addTop_incoming (x : Segment) (c : Crown) :
    (addTop x c).incoming = c.incoming + x.arrivals := by
  cases c <;> simp [addTop, Crown.incoming, arrivals_step, add_assoc]

theorem step_arity (x : Segment) (u : Cut α) : (u.step x).arity = u.arity := by
  cases u <;> rfl

theorem step_chosen (x : Segment) (u : Cut α) : (u.step x).chosen = u.chosen := by
  cases u <;> rfl

theorem step_budget (x : Segment) (u : Cut α) : (u.step x).budget ≤ u.budget + x.arrivals := by
  cases u <;> simp [step,budget,Schedule.capacity,Limb.bound,arrivals_step,
    extend,addTop_incoming,add_assoc]

theorem step_distance (x : Segment) (u : Cut α) :
    (u.step x).distance = u.distance + if u.arity = 2 then (x.duration : ℝ) else 0 := by
  cases u <;> simp [step,arity,distance,length_step,extend,Schedule.internal]

variable {u v : Cut α} (A : Finset α) {n : ℕ}

theorem join_arity (h : u.arity + v.arity ≤ 4) (n : ℕ) :
    (join A n u v).arity = u.arity + v.arity := by
  cases u <;> cases v <;> simp [arity,join,step] at *

theorem join_chosen {B : Finset α} (n : ℕ) (hc : (join A n u v).chosen = some B) :
    (u.arity + v.arity = 2 ∧ B = A) ∨ u.chosen = some B ∨ v.chosen = some B := by
  cases u <;> cases v <;> simp [arity,join,step,chosen] at * <;> grind

theorem join_budget {i j : ℕ} (ha : u.budget ≤ i) (hb : v.budget ≤ j)
    (hn : 1 ≤ n) (hh : n ≤ i+j) :
    (join A n u v).budget ≤ i+j := by
  cases u <;> cases v <;>
    simp only [join,step,extend,budget,Schedule.capacity,Limb.bound,arrivals_step,addTop_incoming] at *
  all_goals first | omega | (simp only [Crown.incoming,arrivals]; omega)

theorem join_distance (h : u.arity + v.arity ≤ 4) (n : ℕ) :
    (join A n u v).distance = u.distance + v.distance := by
  cases u <;> cases v <;> simp [arity,join,step,extend,distance,length_step,
    Schedule.internal,Kingman.Bounded.distance,length] at *

end Cut

end LocusQuartets.Species
