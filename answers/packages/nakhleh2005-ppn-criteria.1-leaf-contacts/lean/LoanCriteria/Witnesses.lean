module

public import LoanCriteria.ExampleDefs
public import LoanCriteria.GridLower

@[expose] public section

namespace LoanCriteria

theorem six_clock (t : Fin 3) :
    geneticSix t 10 = 10 ∧ (∀ x, x ≠ 10 → datesSix t (geneticSix t x) < datesSix t x) ∧
    (contactsSix t).card = 2 ∧ ∀ i, historySix t i 10 = 10 := by
  fin_cases t <;> decide

theorem six_histories (t : Fin 3) (i : Fin 4) : validSix t i := by
  unfold validSix startsSix
  fin_cases t <;> fin_cases i <;> decide

theorem witness_realization (t : Fin 3) :
    ∃ G : Genetic (Fin 11), G.parent = geneticSix t ∧ G.date = datesSix t ∧
      (contactsSix t).card = 2 ∧ ∀ i,
        ConvexHistory G (historySix t i) (colorsSix t i) ∧
        (transmissions G (historySix t i) (colorsSix t i)).card = loansSix t i ∧
        (∀ x, historySix t i x ≠ G.parent x →
          (x,historySix t i x) ∈ contactsSix t ∨ (historySix t i x,x) ∈ contactsSix t) := by
  obtain ⟨fixed,earlier,cost,root⟩ := six_clock t
  let G : Genetic (Fin 11) := ⟨10,geneticSix t,datesSix t,fixed,earlier⟩
  refine ⟨G,rfl,rfl,cost,?_⟩
  intro i
  obtain ⟨arc,inj,size⟩ := six_histories t i
  refine ⟨⟨⟨root i,fun x => if historySix t i x = geneticSix t x then 0 else 1,?_⟩,
    ?_⟩,?_,fun x hx => (arc x hx).2.2.2⟩
  · intro x hx
    change historySix t i x ≠ geneticSix t x at hx
    exact ⟨(arc x hx).1,by simp [hx,(arc x hx).2.1]⟩
  · intro x hx y hy
    exact inj x y (mem_starts.mp hx) (mem_starts.mp hy)
  · rw [← size]
    apply congrArg Finset.card
    ext x
    simp only [mem_transmissions,Finset.mem_filter,Finset.mem_univ,true_and]
    exact ⟨And.left, fun h => ⟨h,(arc x h).2.2.1⟩⟩

theorem witness_totals (t : Fin 3) :
    weightedBad (loansSix t 0) (loansSix t 1) (loansSix t 2) (loansSix t 3) =
      ![7,9,10] t ∧
    2 * loansSix t 0 + 5 * loansSix t 1 + 6 * loansSix t 2 + 2 * loansSix t 3 =
      ![12,11,10] t := by
  fin_cases t <;> decide

end LoanCriteria
