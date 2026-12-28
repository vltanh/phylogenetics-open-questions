module
public import TreeChoice.Threshold
public import TreeChoice.Weighted
import Mathlib.Tactic
@[expose] public noncomputable section
namespace TreeChoice
open Finset
open scoped Classical

theorem specific :
    let f := fun p => votes p (2/8) (4/8) (6/8) (7/8) (6/8)
    (∀ j, j ≠ 2 → f (evens 1) j < f (evens 1) 2) ∧
    (∀ j, j ≠ 0 → f (odds 1) j < f (odds 1) 0) := by
  constructor <;> intro j <;> fin_cases j <;>
    norm_num [evens,odds,votes,model,cherry]

theorem single (n : ℕ) (pos : 0 < n) :
    let p : Profile := ⟨0,0,0,0,n,0,0,0⟩
    let f := votes p (1/2) (1/4) (1/2) (1/2) (1/2)
    let g := votes p (1/2) (1/2) (1/4) (1/2) (1/2)
    ∀ i, ¬ (leader f i ∧ leader g i) := by
  intro p f g i
  have first : ∀ j, j ≠ 0 → f j < f 0 := by
    intro j ne
    fin_cases j
    · exact (ne rfl).elim
    all_goals
      norm_num [f,p,votes,model,cherry]
      exact pow_lt_pow_left₀ (by norm_num) (by norm_num) pos.ne'
  have second : g 0 < g 1 := by
    norm_num [g,p,votes,model,cherry]
    exact pow_lt_pow_left₀ (by norm_num) (by norm_num) pos.ne'
  rintro ⟨l,r⟩
  by_cases h : i = 0
  · subst i; exact second.not_ge (r 1)
  exact (first i h).not_ge (l 0)

theorem flip (a b c d t : ℝ) (i : Fin 3) :
    model i (-a) (-b) (-c) (-d) t = model i a b c d t := by
  fin_cases i <;> norm_num [model,cherry] <;> ring

end TreeChoice
