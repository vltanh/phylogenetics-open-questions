module
public import QuartetApprox.MachineWordRangeFold
@[expose] public section
namespace QuartetApprox.TreeWordEnumerate
open WordProgram
variable {K : Nat}

/-- One literal unary loop, with a read-only saved bound. Bounds in distinct
layers may coincide; every layer has its own three work words. -/
structure Layer (K : Nat) where
  bound : Fin (K+1)
  index : Fin (K+1)
  counter : Fin (K+1)
  temp : Fin (K+1)

def workRegisters : List (Layer K) → List (Fin (K+1))
  | [] => []
  | l::ls => l.index::l.counter::l.temp::workRegisters ls

def mutable (layers : List (Layer K)) (writes : Finset (Fin (K+1))) :=
  (workRegisters layers).toFinset ∪ writes

structure WellFormed (layers : List (Layer K)) (writes : Finset (Fin (K+1))) : Prop where
  distinct : (workRegisters layers).Nodup
  boundWork : ∀ l∈layers,∀ i∈workRegisters layers,l.bound≠i
  boundWrites : ∀ l∈layers,l.bound∉writes
  workWrites : ∀ i∈workRegisters layers,i∉writes

theorem mem_work_tail (l : Layer K) (ls : List (Layer K)) {i : Fin (K+1)}
    (h : i∈workRegisters ls) : i∈workRegisters (l::ls) := by
  simp only [workRegisters,List.mem_cons]
  exact Or.inr (Or.inr (Or.inr h))

theorem WellFormed.tail {l : Layer K} {ls : List (Layer K)} {writes : Finset (Fin (K+1))}
    (h : WellFormed (l::ls) writes) : WellFormed ls writes := by
  refine ⟨h.distinct.of_cons.of_cons.of_cons,?_,?_,?_⟩
  · intro a ha i hi
    exact h.boundWork a (List.mem_cons_of_mem l ha) i (mem_work_tail l ls hi)
  · intro a ha
    exact h.boundWrites a (List.mem_cons_of_mem l ha)
  · intro i hi
    exact h.workWrites i (mem_work_tail l ls hi)

/-- Exact original unary values held in each saved bound word. -/
def Bounds (layers : List (Layer K)) (ns : List Nat) (r : RegisterFile K) : Prop :=
  List.Forall₂ (fun l n => r l.bound=List.replicate n true) layers ns

/-- Exact current loop tuple, in outside-first coordinate order. -/
def Indices (layers : List (Layer K)) (tuple : List Nat) (r : RegisterFile K) : Prop :=
  List.Forall₂ (fun l n => r l.index=List.replicate n true) layers tuple

theorem Bounds.update {layers : List (Layer K)} {ns : List Nat} {r : RegisterFile K}
    (h : Bounds layers ns r) (i : Fin (K+1)) (word : List Bool)
    (sep : ∀ l∈layers,i≠l.bound) : Bounds layers ns (Function.update r i word) := by
  induction h with
  | nil => exact List.Forall₂.nil
  | @cons l n ls ns hhead htail ih =>
    exact List.Forall₂.cons ((Function.update_of_ne (Ne.symm (sep l (by simp))) word r).trans hhead)
      (ih (fun a ha => sep a (List.mem_cons_of_mem l ha)))

theorem Bounds.frame {layers : List (Layer K)} {ns : List Nat} {r final : RegisterFile K}
    (h : Bounds layers ns r) (writes : Finset (Fin (K+1))) (frame : StreamFrame writes final r)
    (sep : ∀ l∈layers,l.bound∉writes) : Bounds layers ns final := by
  induction h with
  | nil => exact List.Forall₂.nil
  | @cons l n ls ns hhead htail ih =>
    exact List.Forall₂.cons ((frame l.bound (sep l (by simp))).trans hhead)
      (ih (fun a ha => sep a (List.mem_cons_of_mem l ha)))

/-- The actual fixed finite controller, packaged with its state type. This
recursion expands to the existing proved rangeProgram at every layer. -/
def nested {Q : Type} (P : WordProgram K Q) : List (Layer K) → (Σ Q : Type,WordProgram K Q)
  | [] => ⟨Q,P⟩
  | l::ls =>
    let inner := nested P ls
    let loop := rangeProgram inner.2 ![l.bound,l.counter,l.temp] l.index
    ⟨Control loop,loop⟩

def clock : Nat → Nat → Nat → Nat
  | 0,_,T => T
  | w+1,S,T => S*(clock w S T+15)+16

end QuartetApprox.TreeWordEnumerate
