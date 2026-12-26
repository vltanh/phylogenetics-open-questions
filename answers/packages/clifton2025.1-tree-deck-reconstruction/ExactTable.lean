module
public import Numbers
public import Order16
import Mathlib.Tactic
@[expose] public section
namespace TreeReconstruction
open _root_.TreeReconstruction.Finite

/-- Each row gives host size, least ordinary deck size, and least multideck size. -/
def thresholds : List (ℕ×ℕ×ℕ) := [(4,4,4), (5,5,4), (6,5,4), (7,6,4), (8,7,5), (9,8,6), (10,8,6), (11,10,6), (12,10,6), (13,10,6), (14,11,7), (15,12,7), (16,12,9)]

theorem exact_thresholds {n s m : ℕ} (row : (n,s,m)∈thresholds) :
    number false n=s ∧ number true n=m := by
  have pair {N S M:ℕ} (x:Exact false N S) (y:Exact true N M)
      (a:0<S) (b:S≤N) (c:0<M) (d:M≤N) := And.intro (finite_number a b x) (finite_number c d y)
  simp only [thresholds,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at row
  rcases row with h|h|h|h|h|h|h|h|h|h|h|h|h
  all_goals rcases h with ⟨rfl,rfl,rfl⟩
  all_goals first
    | exact pair exact40 exact41 (by decide) (by decide) (by decide) (by decide)
    | exact pair exact50 exact51 (by decide) (by decide) (by decide) (by decide)
    | exact pair exact60 exact61 (by decide) (by decide) (by decide) (by decide)
    | exact pair exact70 exact71 (by decide) (by decide) (by decide) (by decide)
    | exact pair exact80 exact81 (by decide) (by decide) (by decide) (by decide)
    | exact pair exact90 exact91 (by decide) (by decide) (by decide) (by decide)
    | exact pair exact100 exact101 (by decide) (by decide) (by decide) (by decide)
    | exact pair exact110 exact111 (by decide) (by decide) (by decide) (by decide)
    | exact pair exact120 exact121 (by decide) (by decide) (by decide) (by decide)
    | exact pair exact130 exact131 (by decide) (by decide) (by decide) (by decide)
    | exact pair exact140 exact141 (by decide) (by decide) (by decide) (by decide)
    | exact pair exact150 exact151 (by decide) (by decide) (by decide) (by decide)
    | exact pair exact160 exact161 (by decide) (by decide) (by decide) (by decide)

end TreeReconstruction
