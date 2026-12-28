module

public import ReticulateTargets.Formula

set_option autoImplicit false

@[expose] public section

namespace ReticulateTargets
open Finset Relation

noncomputable section

open scoped Classical

open Network

namespace Network

variable {N M : Network} {s tc : Bool} {T : Finset Network}

lemma eligible_eq (b : N.Binary) (tc : Bool) : N.eligible tc = N.candidates tc := by
  ext S
  rw [eligible,mem_filter,game_iff b,tc_iff,mem_candidates]
  rfl

lemma accepts_iff (b : M.Binary) (q : Family) : accepts q M ↔ q.accept M := by
  cases q with
  | all => simp [accepts,Family.accept]
  | treeChild => simp [accepts,Family.accept,TreeChild,b]
  | orchard => simp [accepts,Family.accept,Finset.Nonempty,game_iff b]

lemma demands_eq (b : N.Binary) (q : Family) : N.demands q = N.queries q := by
  ext M
  rw [demands,queries,mem_filter,mem_filter,instances_iff b,mem_outputs b]
  exact and_congr_right fun d => accepts_iff (d.binary b) q

lemma solve_iff (b : N.Binary) (ht : ∀ M ∈ T, M.Binary) (k : ℕ) :
    N.solve s tc k T ↔ feasible N s tc k T := by
  induction k generalizing T with
  | zero => simp [solve,feasible]
  | succ k ih =>
    rw [solve,feasible,decide_eq_true_eq,card_eq_zero,eligible_eq b]
    refine or_congr_right' fun _ => (exists_congr fun M => and_congr_right fun m =>
      exists_congr fun S => and_congr_right fun _ => ?_)
    have e : N.remaining s S T = residual N S T s := by
      ext X
      rw [remaining,residual,mem_filter,mem_filter]
      exact and_congr_right fun hx => not_congr (serves_iff b (ht X hx) _ _)
    rw [serves_iff b (ht _ m),e,ih (T := residual N S T s) (fun M h => ht M (mem_filter.mp h).1)]

end Network

namespace Proof

/-- Executable budget decision (`thm:algorithm`). -/
theorem decision_spec (N : Network) (h : N.Binary) (q : Family) (s tc : Bool) (k : ℕ) :
    N.test q s tc k = true ↔ ∃ F, N.Covers q F s tc ∧ F.card ≤ k := by
  rw [test,demands_eq h,solve_iff h,exact_search N h]
  intro M hm
  exact ((mem_outputs h).mp (mem_filter.mp hm).1).binary h

/-- Termination bound for the budget search (`thm:algorithm`). -/
theorem search_limit (N : Network) (h : N.Binary) (q : Family) (s tc : Bool) :
    N.test q s tc (N.eligible tc).card = true ↔ ∃ F, N.Covers q F s tc := by
  rw [decision_spec N h,eligible_eq h]
  exact ⟨fun ⟨F,f,_⟩ => ⟨F,f⟩,fun ⟨F,f⟩ =>
    ⟨F,f,card_le_card ((covers_iff h q F s tc).mp f).1⟩⟩

end Proof

end
end ReticulateTargets
