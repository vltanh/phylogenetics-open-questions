import QuintetImages.Fibres

noncomputable section
namespace QuintetImages

theorem linear_constraints_insufficient :
    StrictLaw linearWitness ∧ BHull linearWitness ∧
      BalancedOrders linearWitness ∧ ¬ BModel ClosedUnit linearWitness := by
  refine ⟨⟨?_,?_⟩,?_,?_,?_⟩
  · intro i
    fin_cases i <;> norm_num [linearWitness,bEncode]
  · norm_num [linearWitness,bEncode,Fin.sum_univ_succ]
  · simp [BHull,linearWitness,b_decode_encode]
  · norm_num [BalancedOrders,linearWitness,bEncode]
  · intro h
    have hc := ((balanced_closed_image linearWitness).mp h).2
    norm_num [linearWitness,b_decode_encode,BClosed,ClosedUnit] at hc

theorem polynomial_equations_insufficient :
    StrictLaw algebraicWitness ∧ BHull algebraicWitness ∧
      BalancedOrders algebraicWitness ∧
      (bDecode algebraicWitness).m = (bDecode algebraicWitness).x*(bDecode algebraicWitness).r ∧
      ¬ BModel ClosedUnit algebraicWitness := by
  refine ⟨⟨?_,?_⟩,?_,?_,?_,?_⟩
  · intro i
    fin_cases i <;> norm_num [algebraicWitness,bEncode]
  · norm_num [algebraicWitness,bEncode,Fin.sum_univ_succ]
  · simp [BHull,algebraicWitness,b_decode_encode]
  · norm_num [BalancedOrders,algebraicWitness,bEncode]
  · norm_num [algebraicWitness,b_decode_encode]
  · intro h
    have hc := ((balanced_closed_image algebraicWitness).mp h).2
    norm_num [algebraicWitness,b_decode_encode,BClosed,ClosedUnit] at hc

theorem algebraic_witness_extended_parameterization :
    algebraicWitness = balanced (1/2) (1/5) (5/2) := by
  apply congrArg bEncode
  apply BData.ext <;> norm_num [bParam]

end QuintetImages
