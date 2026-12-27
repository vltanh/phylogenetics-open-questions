module

public import GeneratorEnumeration.Defs

@[expose] public noncomputable section

namespace GeneratorEnumeration

open scoped Classical BigOperators

set_option maxHeartbeats 2000000 in
theorem rank_three_cleared_numerator :
    (rankThreeSignatures.map clearedSignature).sum = numeratorPolynomial := by
  norm_num [rankThreeSignatures, clearedSignature, numeratorPolynomial, rankThreeNumerator,
    Finset.sum_range_succ, Nat.choose_succ_succ, Nat.choose_zero_right, Polynomial.C_add,
    Polynomial.C_mul, Polynomial.C_neg]
  ring

end GeneratorEnumeration
