module
public import Mathlib
public noncomputable section

namespace GreedyLoose

abbrev Feature := Finset ℕ × Finset ℕ
abbrev System := Finset Feature
abbrev Profile := List System

def base (X : Finset ℕ) : System :=
  insert (X,∅) (X.image (fun x => ({x},∅)))

def close (X : Finset ℕ) (P : System) : System :=
  base X ∪ P ∪ (P.filter (fun q => q.2.Nonempty)).image (fun q => (q.2,∅))

def below (p q : Feature) : Prop :=
  p ≠ q ∧ (p.1 ∪ p.2 ⊆ q.1 ∨ p.1 ∪ p.2 ⊆ q.2 ∨ (p.1 ⊂ q.1 ∧ p.2=q.2 ∧ p.2.Nonempty))

def pairOK (p q : Feature) : Prop :=
  let tests : Fin 4 → Prop := ![below p q, below q p, Disjoint (p.1 ∪ p.2) (q.1 ∪ q.2),
    Disjoint p.1 q.1 ∧ p.2=q.2 ∧ p.2.Nonempty]
  ∃! i, tests i

def badTriple (p q r : Feature) : Prop :=
  p.2=q.2 ∧ q.2=r.2 ∧ p.2.Nonempty ∧ Disjoint p.1 q.1 ∧
    (p.1 ∪ q.1 ⊆ r.1 ∨ Disjoint (p.1 ∪ q.1) r.1)

def compatible (X : Finset ℕ) (A : System) : Prop :=
  close X A = A ∧
  (∀ p ∈ A, p.1.Nonempty ∧ Disjoint p.1 p.2 ∧ p.1 ∪ p.2 ⊆ X) ∧
  (∀ p ∈ A, ∀ q ∈ A, p ≠ q → pairOK p q) ∧
  ∀ p ∈ A, ∀ q ∈ A, ∀ r ∈ A, ¬badTriple p q r

def pool (C : Profile) : System := C.foldl (fun a b => a ∪ b) ∅
def vertices (X : Finset ℕ) (C : Profile) : System := pool C \ base X
def valid (X : Finset ℕ) (C : Profile) : Prop :=
  X.Nonempty ∧ C ≠ [] ∧ ∀ A ∈ C, compatible X A

def feasible (X : Finset ℕ) (P : System) : Prop := compatible X (close X P)

def edges (X : Finset ℕ) (C : Profile) : Finset System := by
  classical
  exact (vertices X C).powerset.filter (fun E =>
    ¬feasible X E ∧ ∀ D ∈ E.powerset, D ≠ E → feasible X D)

def independent (E : Finset System) (A : System) : Prop := ∀ e ∈ E, ¬e ⊆ A

def loose (X : Finset ℕ) (C : Profile) : System := by
  classical
  exact base X ∪ (vertices X C).filter (fun p => ∀ e ∈ edges X C, p ∉ e)

def maximalSystem (X : Finset ℕ) (C : Profile) (A : System) : Prop :=
  A ⊆ pool C ∧ compatible X A ∧ ∀ T ⊆ pool C, compatible X T → A ⊆ T → A = T

def extension (X : Finset ℕ) (C : Profile) (seed A : System) : Prop :=
  seed ⊆ A ∧ A ⊆ pool C ∧ compatible X A

def greedy (X : Finset ℕ) (C : Profile) (seed : System) (order : List Feature) : System := by
  classical
  exact order.foldl (fun A p =>
    if independent (edges X C) (insert p A) then close X (insert p A) else A) seed

def lexAtLeast (order : List Feature) (A T : System) : Prop :=
  A=T ∨ ∃ p ∈ order, p ∈ A ∧ p ∉ T ∧
    ∀ q ∈ order, order.idxOf q < order.idxOf p → (q ∈ A ↔ q ∈ T)

def support (C : Profile) (p : Feature) : ℕ := (C.filter (fun row => p ∈ row)).length

def defaultSeed (C : Profile) : System :=
  (pool C).filter fun p => if p.2.Nonempty then 2*C.length < 3*support C p else C.length < 2*support C p

def omitted (C : Profile) (w : Feature → ℕ) (A : System) : ℕ := ∑ p ∈ pool C \ A, w p

def search (X : Finset ℕ) (C : Profile) (w : Feature → ℕ) :
    ℕ → ℕ → System → Finset System
  | fuel,budget,deleted => by
    classical
    let live := (edges X C).filter (fun e => Disjoint e deleted)
    match live.toList.head? with
    | none => exact {close X (pool C \ deleted)}
    | some e =>
      match fuel with
      | 0 => exact ∅
      | f+1 => exact (e.filter (fun p => w p ≤ budget)).biUnion
          (fun p => search X C w f (budget-w p) (insert p deleted))
termination_by fuel budget deleted => fuel

abbrev GraphEdges := List (ℕ × ℕ)
def original (N : ℕ) (E : GraphEdges) : Prop := E.Nodup ∧ ∀ e ∈ E, e.1 < e.2 ∧ e.2 < N
def graphIndependent (E : GraphEdges) (S : Finset ℕ) : Prop := ∀ e ∈ E, ¬(e.1 ∈ S ∧ e.2 ∈ S)

def subdiv (N : ℕ) (E : GraphEdges) : GraphEdges :=
  (List.range E.length).flatMap (fun i =>
    let e := E[i]!
    let a := N+2*i
    [(e.1,a),(a,a+1),(a+1,e.2)])

def diagramSize (N : ℕ) (E : GraphEdges) := N+2*E.length

def cluster (v size : ℕ) (E : GraphEdges) : Feature :=
  ({2*v,2*v+1} ∪ ((Finset.range E.length).filter fun j => (E[j]!).1=v ∨ (E[j]!).2=v).image
    (fun j => 2*size+j),∅)

def hardTaxa (N : ℕ) (E : GraphEdges) :=
  Finset.range (2*diagramSize N E + (subdiv N E).length + 1)

def color (N v : ℕ) := if v<N then 0 else 1+(v-N)%2

def hardRows (N : ℕ) (E : GraphEdges) : Profile :=
  let t := diagramSize N E
  (List.range 3).map (fun c => base (hardTaxa N E) ∪
    ((Finset.range t).filter (fun v => color N v = c)).image (fun v => cluster v t (subdiv N E)))

end GreedyLoose

namespace GreedyLooseChallenge
open GreedyLoose Filter

theorem obstruction_card {X : Finset ℕ} {C : Profile} (h : valid X C) {e : System}
    (he : e ∈ edges X C) : e.card = 2 ∨ e.card = 3 := by
  sorry

theorem obstruction_test {X : Finset ℕ} {C : Profile} (h : valid X C) {A : System}
    (ha : A ⊆ vertices X C) : feasible X A ↔ independent (edges X C) A := by
  sorry

theorem universal_loose {X : Finset ℕ} {C : Profile} (h : valid X C) :
    compatible X (loose X C) ∧ ∀ p ∈ pool C,
      (p ∈ loose X C ↔ ∀ A, maximalSystem X C A → p ∈ A) := by
  sorry

theorem default_protection {X : Finset ℕ} {C : Profile} (h : valid X C) :
    compatible X (defaultSeed C) ∧ defaultSeed C ⊆ pool C := by
  sorry

theorem greedy_optimal {X : Finset ℕ} {C : Profile} (h : valid X C) (seed : System)
    (hs : compatible X seed) (hp : seed ⊆ pool C) (order : List Feature)
    (ho : order.Nodup ∧ order.toFinset = vertices X C) :
    extension X C seed (greedy X C seed order) ∧
    ∀ T, extension X C seed T → lexAtLeast order (greedy X C seed order) T := by
  sorry

theorem bounded_loss {X : Finset ℕ} {C : Profile} (h : valid X C) (w : Feature → ℕ)
    (hw : ∀ p ∈ vertices X C, 0 < w p) (b : ℕ) :
    (∀ A ∈ search X C w b b ∅, extension X C (base X) A ∧ omitted C w A ≤ b) ∧
    ((search X C w b b ∅).Nonempty ↔ ∃ A, extension X C (base X) A ∧ omitted C w A ≤ b) := by
  sorry

theorem three_tree_reduction (N : ℕ) (E : GraphEdges) (h : original N E) (threshold : ℕ) :
    valid (hardTaxa N E) (hardRows N E) ∧ (hardRows N E).length = 3 ∧
    (∀ p ∈ vertices (hardTaxa N E) (hardRows N E), p.2 = ∅ ∧ support (hardRows N E) p = 1) ∧
    ((∃ S ⊆ Finset.range N, graphIndependent E S ∧ threshold ≤ S.card) ↔
      ∃ A, extension (hardTaxa N E) (hardRows N E) (base (hardTaxa N E)) A ∧
        E.length+threshold ≤ (A \ base (hardTaxa N E)).card) := by
  sorry

end GreedyLooseChallenge
