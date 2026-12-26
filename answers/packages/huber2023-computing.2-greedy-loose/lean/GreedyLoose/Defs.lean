module
public import Mathlib
@[expose] public section

namespace GreedyLoose

abbrev Feature := Finset ℕ × Finset ℕ
abbrev System := Finset Feature
abbrev Profile := List System

noncomputable def base (X : Finset ℕ) : System :=
  insert (X,∅) (X.image (fun x => ({x},∅)))

noncomputable def close (X : Finset ℕ) (P : System) : System :=
  base X ∪ P ∪ (P.filter (fun q => q.2.Nonempty)).image (fun q => (q.2,∅))

noncomputable def below (p q : Feature) : Prop :=
  p ≠ q ∧ (p.1 ∪ p.2 ⊆ q.1 ∨ p.1 ∪ p.2 ⊆ q.2 ∨ (p.1 ⊂ q.1 ∧ p.2=q.2 ∧ p.2.Nonempty))

noncomputable def pairOK (p q : Feature) : Prop :=
  let tests : Fin 4 → Prop := ![below p q, below q p, Disjoint (p.1 ∪ p.2) (q.1 ∪ q.2),
    Disjoint p.1 q.1 ∧ p.2=q.2 ∧ p.2.Nonempty]
  ∃! i, tests i

noncomputable def badTriple (p q r : Feature) : Prop :=
  p.2=q.2 ∧ q.2=r.2 ∧ p.2.Nonempty ∧ Disjoint p.1 q.1 ∧
    (p.1 ∪ q.1 ⊆ r.1 ∨ Disjoint (p.1 ∪ q.1) r.1)

noncomputable def compatible (X : Finset ℕ) (A : System) : Prop :=
  close X A = A ∧
  (∀ p ∈ A, p.1.Nonempty ∧ Disjoint p.1 p.2 ∧ p.1 ∪ p.2 ⊆ X) ∧
  (∀ p ∈ A, ∀ q ∈ A, p ≠ q → pairOK p q) ∧
  ∀ p ∈ A, ∀ q ∈ A, ∀ r ∈ A, ¬badTriple p q r

noncomputable def pool (C : Profile) : System := C.foldr (fun a b => a ∪ b) ∅
noncomputable def vertices (X : Finset ℕ) (C : Profile) : System := pool C \ base X
noncomputable def valid (X : Finset ℕ) (C : Profile) : Prop :=
  X.Nonempty ∧ C ≠ [] ∧ ∀ A ∈ C, compatible X A

noncomputable def feasible (X : Finset ℕ) (P : System) : Prop := compatible X (close X P)

noncomputable def edges (X : Finset ℕ) (C : Profile) : Finset System := by
  classical
  exact (vertices X C).powerset.filter (fun E =>
    ¬feasible X E ∧ ∀ D ∈ E.powerset, D ≠ E → feasible X D)

noncomputable def independent (E : Finset System) (A : System) : Prop := ∀ e ∈ E, ¬e ⊆ A

noncomputable def loose (X : Finset ℕ) (C : Profile) : System := by
  classical
  exact base X ∪ (vertices X C).filter (fun p => ∀ e ∈ edges X C, p ∉ e)

noncomputable def maximalSystem (X : Finset ℕ) (C : Profile) (A : System) : Prop :=
  A ⊆ pool C ∧ compatible X A ∧ ∀ T ⊆ pool C, compatible X T → A ⊆ T → A = T

noncomputable def extension (X : Finset ℕ) (C : Profile) (seed A : System) : Prop :=
  seed ⊆ A ∧ A ⊆ pool C ∧ compatible X A

noncomputable def greedyStep (X : Finset ℕ) (C : Profile) (A : System) (p : Feature) : System := by
  classical
  exact if independent (edges X C) (insert p A) then close X (insert p A) else A

noncomputable def greedy (X : Finset ℕ) (C : Profile) (seed : System) (order : List Feature) : System :=
  order.foldl (greedyStep X C) seed

noncomputable def lexAtLeast (order : List Feature) (A T : System) : Prop :=
  A=T ∨ ∃ p ∈ order, p ∈ A ∧ p ∉ T ∧
    ∀ q ∈ order, order.idxOf q < order.idxOf p → (q ∈ A ↔ q ∈ T)

noncomputable def support (C : Profile) (p : Feature) : ℕ := (C.filter (fun row => p ∈ row)).length

noncomputable def defaultSeed (C : Profile) : System :=
  (pool C).filter fun p => if p.2.Nonempty then 2*C.length < 3*support C p else C.length < 2*support C p

noncomputable def omitted (C : Profile) (w : Feature → ℕ) (A : System) : ℕ := ∑ p ∈ pool C \ A, w p

noncomputable def search (X : Finset ℕ) (C : Profile) (w : Feature → ℕ) :
    ℕ → ℕ → System → Finset System
  | fuel,budget,deleted => by
    classical
    let live := (edges X C).filter (fun e => Disjoint e deleted)
    match live.toList.head? with
    | none => exact {close X (pool C \ deleted)}
    | some e =>
      match fuel with
      | 0 => exact ∅
      | f+1 => exact (e.filter (fun p => w p ≤ budget)).biUnion (
          fun p => search X C w f (budget-w p) (insert p deleted))
termination_by fuel _ _ => fuel

abbrev GraphEdges := List (ℕ × ℕ)
noncomputable def original (N : ℕ) (E : GraphEdges) : Prop := E.Nodup ∧ ∀ e ∈ E, e.1 < e.2 ∧ e.2 < N
noncomputable def graphIndependent (E : GraphEdges) (S : Finset ℕ) : Prop := ∀ e ∈ E, ¬(e.1 ∈ S ∧ e.2 ∈ S)

noncomputable def subdiv (N : ℕ) (E : GraphEdges) : GraphEdges :=
  (List.range E.length).flatMap (fun i =>
    let e := E[i]!
    let a := N+2*i
    [(e.1,a),(a,a+1),(a+1,e.2)])

noncomputable def diagramSize (N : ℕ) (E : GraphEdges) := N+2*E.length

noncomputable def cluster (v size : ℕ) (E : GraphEdges) : Feature :=
  ({2*v,2*v+1} ∪ ((Finset.range E.length).filter fun j => (E[j]!).1=v ∨ (E[j]!).2=v).image
    (fun j => 2*size+j),∅)

noncomputable def hardTaxa (N : ℕ) (E : GraphEdges) :=
  Finset.range (2*diagramSize N E + (subdiv N E).length + 1)

noncomputable def color (N v : ℕ) := if v<N then 0 else 1+(v-N)%2

noncomputable def hardRows (N : ℕ) (E : GraphEdges) : Profile :=
  let t := diagramSize N E
  (List.range 3).map (fun c => base (hardTaxa N E) ∪
    ((Finset.range t).filter (fun v => color N v = c)).image (fun v => cluster v t (subdiv N E)))

end GreedyLoose
