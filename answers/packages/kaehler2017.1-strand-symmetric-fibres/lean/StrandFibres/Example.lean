module

public import StrandFibres.ExampleDefs
public import StrandFibres.Label
public import StrandFibres.Threshold

@[expose] public section

noncomputable section
open scoped Classical BigOperators

namespace StrandFibres

theorem edge_regular : Regular edgeDNA := by
  refine ⟨?_,?_,?_⟩
  · intro i
    fin_cases i <;> norm_num [Fin.sum_univ_four,edgeDNA]
  · intro v hv i
    have h₀ := hv 0
    have h₁ := hv 1
    have h₂ := hv 2
    have h₃ := hv 3
    norm_num [Fin.sum_univ_four,edgeDNA] at h₀ h₁ h₂ h₃
    have h : v 0 = 0 ∧ v 1 = 0 ∧ v 2 = 0 ∧ v 3 = 0 := by
      refine ⟨?_,?_,?_,?_⟩ <;> linarith
    fin_cases i
    · exact h.1
    · exact h.2.1
    · exact h.2.2.1
    · exact h.2.2.2
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [edgeDNA]

/-- `ex:strict` A positive symmetric channel with diagonal column maxima reaches a collision. -/
theorem edge_witness :
    Probability initialDNA ∧ CompositionallyAsymmetric initialDNA ∧
    Simple complement initialDNA ∧ Regular edgeDNA ∧
    (∀ i j, 0 < edgeDNA i j) ∧ Mixing edgeDNA ∧ SymmetricUnder complement edgeDNA ∧
    DiagonallyLargest edgeDNA ∧ Collision (flow initialDNA edgeDNA) ∧
    ¬ CompositionallyAsymmetric (flow initialDNA edgeDNA) := by
  have hp : Probability initialDNA := by
    constructor
    · intro i
      fin_cases i <;> norm_num [initialDNA]
    · norm_num [initialDNA,Fin.sum_univ_four]
  have hs : CompositionallyAsymmetric initialDNA := by
    norm_num [CompositionallyAsymmetric,initialDNA]
  have hc : flow initialDNA edgeDNA 0 = flow initialDNA edgeDNA 3 := by
    norm_num [flow,initialDNA,edgeDNA,Fin.sum_univ_four]
  refine ⟨hp,hs,(dna_simple _ hp.1).mp hs,edge_regular,?_,?_,?_,?_,Or.inl hc,fun h => h.1 hc⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [edgeDNA]
  · exact ⟨0,1,0,by decide,by norm_num [edgeDNA],by norm_num [edgeDNA]⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [edgeDNA,complement,Equiv.swap_apply_def]
  · intro i j hn
    fin_cases i <;> fin_cases j <;> norm_num [edgeDNA] at *

end StrandFibres
