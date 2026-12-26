module

public import Mathlib

@[expose] public section

open scoped BigOperators

namespace OrderedParallelGA

variable {α σ : Type}

structure Commit (α : Type) where
  children : List α
  consumed : ℕ

structure BatchCommit (α : Type) extends Commit α where
  evaluated : ℕ

/-- Commit at most `quota` fresh candidates from a finite proposal tape. -/
def serial [DecidableEq α] (seen : List α) (quota : ℕ) :
    List (Option α) → Commit α
  | [] => ⟨[], 0⟩
  | candidate :: rest =>
      if quota = 0 then ⟨[], 0⟩ else
      match candidate with
      | none =>
          let result := serial seen quota rest
          ⟨result.children, result.consumed + 1⟩
      | some child =>
          if child ∈ seen then
            let result := serial seen quota rest
            ⟨result.children, result.consumed + 1⟩
          else
            let result := serial (child :: seen) (quota - 1) rest
            ⟨child :: result.children, result.consumed + 1⟩

/-- Workers evaluate a whole block; the coordinator visits it in attempt order. -/
def batched [DecidableEq α] (seen : List α) (quota : ℕ) :
    List (List (Option α)) → BatchCommit α
  | [] => ⟨⟨[], 0⟩, 0⟩
  | block :: blocks =>
      if quota = 0 then ⟨⟨[], 0⟩, 0⟩ else
      let here := serial seen quota block
      if here.children.length = quota then
        ⟨here, block.length⟩
      else
        let later := batched (seen ++ here.children) (quota - here.children.length) blocks
        ⟨⟨here.children ++ later.children, here.consumed + later.consumed⟩,
          block.length + later.evaluated⟩

def freshAt [DecidableEq α] (elites : List α) (tape : List (Option α)) (i : ℕ) :
    Option (ℕ × α) :=
  match tape[i]? with
  | some (some child) =>
      if child ∈ elites ∨ some child ∈ tape.take i then none else some (i, child)
  | _ => none

/-- A child's first global attempt index, restricted to children absent from elites. -/
def firstFresh [DecidableEq α] (elites : List α) (tape : List (Option α)) :
    List (ℕ × α) := (List.range tape.length).filterMap (freshAt elites tape)

/-- The pool state includes whatever the deterministic next-generation policy needs. -/
def trajectory (advance : ℕ → σ → σ) (first : ℕ) (steps : ℕ) (state : σ) : List σ :=
  match steps with
  | 0 => []
  | steps + 1 =>
      let next := advance first state
      next :: trajectory advance (first + 1) steps next

/-- Greedy list scheduling on each block bounds its maximal processor load. -/
def load {p : ℕ} (tasks : List ℕ) (assignment : Fin tasks.length → Fin p)
    (worker : Fin p) : ℕ :=
  ∑ i : Fin tasks.length, if assignment i = worker then tasks.get i else 0

/-- Remove the gap markers from an aligned row. -/
def ungap (row : List (Option α)) : List α := row.filterMap id

end OrderedParallelGA
