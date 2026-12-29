module

public import OrderedParallelGA.Model

set_option autoImplicit false

public section

namespace OrderedParallelGA

open scoped BigOperators
variable {α σ : Type}

theorem first_fresh_characterization [DecidableEq α] (elites : List α) (quota : ℕ)
    (tape : List (Option α)) :
    let accepted := (firstFresh elites tape).take quota
    let result := serial elites quota tape
    result.children = accepted.map Prod.snd ∧
      result.consumed = if quota = 0 then 0 else
        if accepted.length = quota then
          ((accepted.getLast?).map (fun hit => hit.1 + 1)).getD 0
        else tape.length := by
  sorry

theorem batch_replay [DecidableEq α] (elites : List α) (quota : ℕ)
    (blocks : List (List (Option α))) :
    (batched elites quota blocks).toCommit = serial elites quota blocks.flatten := by
  sorry

theorem batch_overhead [DecidableEq α] (elites : List α) (quota bound : ℕ)
    (blocks : List (List (Option α)))
    (h : ∀ block ∈ blocks, block.length ≤ bound) :
    let result := batched elites quota blocks
    result.consumed ≤ result.evaluated ∧
      result.evaluated ≤ min blocks.flatten.length (result.consumed + (bound - 1)) := by
  sorry

theorem batch_overhead_tight [DecidableEq α] (child : α) (bound : ℕ)
    (positive : 0 < bound) :
    let result := batched [] 1 [some child :: List.replicate (bound - 1) none]
    result.consumed = 1 ∧ result.evaluated = bound := by
  sorry

theorem trajectory_congr (left right : ℕ → σ → σ) (first steps : ℕ) (state : σ)
    (h : ∀ t s, left t s = right t s) :
    trajectory left first steps state = trajectory right first steps state := by
  sorry

theorem block_worker_load (p : ℕ) (hp : 0 < p) (tasks : List ℕ) (longest : ℕ)
    (h : ∀ work ∈ tasks, work ≤ longest) :
    ∃ assignment : Fin tasks.length → Fin p, ∀ worker,
      p * load tasks assignment worker ≤ tasks.sum + (p-1)*longest := by
  sorry

theorem splice_preserves_ungapped_row (a b : List (Option α)) (i j : ℕ)
    (whole : ungap a = ungap b) (cut : ungap (a.take i) = ungap (b.take j)) :
    ungap (a.take i ++ b.drop j) = ungap a := by
  sorry

end OrderedParallelGA
