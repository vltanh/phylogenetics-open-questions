module
public import HogewegCycle.Defs
import Mathlib.Tactic
@[expose] public noncomputable section
namespace HogewegCycle
open Finset
open scoped Classical

def outcomeScore (cols : List (List ℕ)) (w : List ℕ → ℕ) (p : Pair) :=
  (cols.map fun col => loadCount p col * w col).sum

def Admissible (plan : Plan) (f : Forest) (p : Pair) : Prop :=
  ∃ w : List ℕ → ℕ,
    (∀ x ∈ rawColumns,
      let r := bounds x (if f.length == 4 then plan ++ [p] else plan)
      r.1 ≤ w x ∧ w x ≤ r.2) ∧
    ∀ q ∈ pairs f, outcomeScore rawColumns w q ≤ outcomeScore rawColumns w p

inductive Run : ℕ → Plan → Forest → Prop
  | stop (a f) : Run 0 a f
  | take {a f p n} : p ∈ pairs f → Admissible a f p →
      Run n (a ++ [p]) (after p f) → Run (n+1) a f

inductive Completion {α : Type} [DecidableEq α] : List (Finset α) → ℕ → Prop
  | root (s : Finset α) : s.Nonempty → Completion [s] 0
  | shared {a b : Finset α} {r c} : (a ∩ b).Nonempty →
      Completion ((a ∩ b)::r) c → Completion (a::b::r) c
  | distinct {a b : Finset α} {r c} : a.Nonempty → b.Nonempty → Disjoint a b →
      Completion ((a ∪ b)::r) c → Completion (a::b::r) (c+1)
  | perm {l r c} : l.Perm r → Completion r c → Completion l c

def hits {α : Type} (s : Finset α) (l : List (Finset α)) :=
  ∀ t ∈ l, ∃ i ∈ s, i ∈ t

def absent {α : Type} [DecidableEq α] (z : α) (l : List (Finset α)) :=
  (l.map fun t => if z ∈ t then 0 else 1 : List ℕ).sum

end HogewegCycle
