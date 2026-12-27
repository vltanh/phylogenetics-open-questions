module
public import F81Alignment.GTRLower
public import F81Alignment.GTRK2P

@[expose] public section
noncomputable section
open scoped BigOperators NNReal
namespace GTRAlignment

/-- Every branch of the concrete witness has strictly positive finite length. -/
def QuartetLengths.StrictlyPositive (l : QuartetLengths) : Prop :=
  0 < l.left₀ ∧ 0 < l.left₂ ∧ 0 < l.middle ∧ 0 < l.right₁ ∧ 0 < l.right₃

def witnessLengths : QuartetLengths := equalPendantLengths K2P.central K2P.pendant

theorem witness_lengths_positive : witnessLengths.StrictlyPositive :=
  ⟨K2P.pendant_pos, K2P.pendant_pos, K2P.central_pos, K2P.pendant_pos, K2P.pendant_pos⟩

/-- The upper theorem applies to the actual matrix exponential of every GTR rate matrix. -/
theorem gtr_wrong_quartet_bound (G : Generator) (l : QuartetLengths)
    (A : Alignment) (hf : Fits A) : likelihood G.toSemigroup l A ≤ 15 / 1024 :=
  wrong_quartet_bound G.toSemigroup l A hf

/-- Explicit feasible likelihood, without zero edges or a limiting parameter argument. -/
theorem witness_score_lower :
    (253 / 2048 : ℝ) ^ 2 * (255 / 256) ^ 8 ≤
      goodLikelihood K2P.model witnessLengths witnessAlignment := by
  simpa only [witnessLengths, show (253 / 512 : ℝ) / 4 = 253 / 2048 by norm_num] using
    witness_likelihood_lower K2P.model K2P.central K2P.pendant
      (255 / 256) (253 / 512) (by norm_num) (by norm_num)
      K2P.freq_uniform K2P.diagonal_lower K2P.transition_AG_lower K2P.transition_CT_lower

/-- A single positive-rate, positive-length model on the matching topology beats
 every alignment and every GTR parameter choice on the incompatible topology. -/
theorem gtr_strict_topology_separation (G : Generator) (l : QuartetLengths)
    (A : Alignment) (hf : Fits A) :
    likelihood G.toSemigroup l A < goodLikelihood K2P.model witnessLengths witnessAlignment :=
  lt_of_le_of_lt (gtr_wrong_quartet_bound G l A hf)
    (lt_of_lt_of_le explicit_lower_exceeds_upper witness_score_lower)

/-- The wrong topology has an upper bound that is violated by a feasible model
 on the other topology, so their optimized likelihood upper-bound sets differ. -/
theorem optimization_bounds_differ :
    (∀ (G : Generator) (l : QuartetLengths) (A : Alignment),
      Fits A → likelihood G.toSemigroup l A ≤ 15 / 1024) ∧
    Fits witnessAlignment ∧ NoAllGapColumns witnessAlignment ∧
    witnessLengths.StrictlyPositive ∧
    (∀ a b : State, a ≠ b → 0 < K2P.generator.rate a b) ∧
    15 / 1024 < goodLikelihood K2P.model witnessLengths witnessAlignment := by
  exact ⟨gtr_wrong_quartet_bound, witness_fits, witness_no_allgap, witness_lengths_positive,
    K2P.rates_positive, lt_of_lt_of_le explicit_lower_exceeds_upper witness_score_lower⟩

end GTRAlignment
