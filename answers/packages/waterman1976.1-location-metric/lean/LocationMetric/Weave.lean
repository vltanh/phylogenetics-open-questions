module
public import LocationMetric.Charges
import Mathlib.Tactic
@[expose] public noncomputable section
namespace LocationMetric
open Finset
open scoped ENNReal NNReal

variable {α : Type} [DecidableEq α]

namespace Join

def emit (a b : Option α) (A : List (Column α)) : List (Column α) :=
  if a = none ∧ b = none then A else (a,b) :: A

def put (a : Option α) (x : List α) : List α := a.toList ++ x

inductive Weave : List (Column α) → List (Column α) → Prop
  | empty : Weave [] []
  | step (a b c : Option α) {A B : List (Column α)}
    (live : ¬(a = none ∧ b = none ∧ c = none))
    (tail : Weave A B) : Weave (emit a b A) (emit b c B)

omit [DecidableEq α] in
theorem glue (A B : List (Column α))
    (ha : ∀ p ∈ A, p ≠ (none,none)) (hb : ∀ p ∈ B, p ≠ (none,none))
    (h : A.filterMap Prod.snd = B.filterMap Prod.fst) : Weave A B := by
  induction A generalizing B with
  | nil =>
    induction B with
    | nil => exact .empty
    | cons q B ih =>
      obtain ⟨b,c⟩ := q
      cases b with
      | some _ => simp at h
      | none =>
        cases c with
        | none => exact (hb _ (by simp) rfl).elim
        | some c =>
          have step := Weave.step none none (some c) (by simp)
            (ih (List.forall_mem_cons.mp hb).2 (by simpa using h))
          exact step
  | cons p A ih =>
    obtain ⟨a,b⟩ := p
    obtain ⟨ok,rest⟩ := List.forall_mem_cons.mp ha
    cases b with
    | none =>
      cases a with
      | none => exact (ok rfl).elim
      | some a =>
        exact Weave.step (some a) none none (by simp)
          (ih B rest hb (by simpa using h))
    | some b =>
      induction B with
      | nil => simp at h
      | cons q B ihB =>
        obtain ⟨b',c⟩ := q
        obtain ⟨front,tail⟩ := List.forall_mem_cons.mp hb
        cases b' with
        | none =>
          cases c with
          | none => exact (front rfl).elim
          | some c =>
            exact Weave.step none none (some c) (by simp) (ihB tail (by simpa using h))
        | some b' =>
          simp at h
          obtain ⟨rfl,eq⟩ := h
          simpa [emit] using (Weave.step a (some b) c (by simp) (ih B rest tail eq))

omit [DecidableEq α] in
theorem sides (a b : Option α) (A : List (Column α)) :
    (emit a b A).filterMap Prod.fst = put a (A.filterMap Prod.fst) ∧
    (emit a b A).filterMap Prod.snd = put b (A.filterMap Prod.snd) := by
  cases a <;> cases b <;> simp [emit,put]

omit [DecidableEq α] in
theorem cons_ok {x y : List α} {A : List (Column α)} (ok : IsAlignment x y A)
    (a b : Option α) (valid : (a,b) ≠ (none,none)) :
    IsAlignment (put a x) (put b y) ((a,b) :: A) := by
  obtain ⟨rfl,rfl,good⟩ := ok
  refine ⟨?_,?_,List.forall_mem_cons.mpr ⟨valid,good⟩⟩
  · cases a <;> simp [put]
  · cases b <;> simp [put]

end Join

end LocationMetric
