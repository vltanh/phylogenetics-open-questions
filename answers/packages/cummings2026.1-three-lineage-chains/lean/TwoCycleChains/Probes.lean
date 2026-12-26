module

public import TwoCycleChains.Response

@[expose] public noncomputable section
namespace TwoCycleChains
open scoped BigOperators

theorem graft3_eq (ps : List Segment) :
    graft3 ps = (summary ps 0/48,107 * summary ps 1/327680) := by
  unfold graft3 edge3
  rw [chain_triple,kernel_multiplication,kernel_multiplication]
  norm_num [kernel3,quintetScore,Fin.sum_univ_succ,edge4,edgeRow4,lift4,middleWeight]
  constructor <;> ring

lemma root_profile : middleWeight = profile (-2/15) := by
  funext i
  fin_cases i <;> norm_num [profile,middleWeight]

theorem graft4_eq (ps : List Segment) (z : ℝ) :
    graft4 ps z = 19/96 + (summary ps 3 - (2/15)*summary ps 2*z^6)/1024 := by
  unfold graft4
  rw [root_profile,act_mul,act_mul,edge_response,chain_response,edge_response]
  norm_num [lowerABC,edge3,kernel3,profile,middleWeight,read4]
  ring

theorem tests_iff (ps qs : List Segment) :
    tests ps = tests qs ↔ Equivalent ps qs := by
  rw [summary_iff]
  simp only [tests,Prod.mk.injEq,graft3_eq,graft4_eq]
  constructor
  · rintro ⟨⟨ha,hb⟩,hc,hd⟩
    norm_num at hc hd
    funext i
    fin_cases i <;> norm_num <;> linarith
  intro h
  simp [h]

theorem replace_by_edge (ps : List Segment) (z : ℝ) :
    Equivalent ps [.edge z] ↔
      summary ps 0 = z ∧ summary ps 1 = z^3 ∧ summary ps 2 = z^6 ∧ summary ps 3 = 0 := by
  rw [summary_iff]
  constructor
  · intro h
    simp [h,summary,signature,combine]
  rintro ⟨h₀,h₁,h₂,h₃⟩
  funext i
  fin_cases i <;> simp [summary,signature,combine,h₀,h₁,h₂,h₃]

end TwoCycleChains
