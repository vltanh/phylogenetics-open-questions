module
public import F81Alignment.GTRSeparation

@[expose] public section
noncomputable section
open scoped BigOperators NNReal Matrix.Norms.Operator
namespace GTRAlignment
namespace Generator

-- BEGIN RAW PRUNING DEFINITIONS
/-- Direct observations under the matrix exponential, without semigroup proof fields. -/
def rawEmission (G : Generator) (t : ℝ≥0) (x : State) : Option State → ℝ
  | none => 1
  | some a => G.transition t x a

/-- Direct matrix-exponential pruning on split {0,2}|{1,3}. -/
def pruningSite (G : Generator) (l : QuartetLengths) (c : Column) : ℝ :=
  ∑ x, G.freq.prob x *
    (G.rawEmission l.left₀ x (c (canonicalIndex 0)) * G.rawEmission l.left₂ x (c (canonicalIndex 2))) *
    (∑ y, G.transition l.middle x y *
      (G.rawEmission l.right₁ y (c (canonicalIndex 1)) * G.rawEmission l.right₃ y (c (canonicalIndex 3))))

/-- Direct matrix-exponential pruning on split {0,1}|{2,3}. -/
def pruningGoodSite (G : Generator) (l : QuartetLengths) (c : Column) : ℝ :=
  ∑ x, G.freq.prob x *
    (G.rawEmission l.left₀ x (c (canonicalIndex 0)) * G.rawEmission l.left₂ x (c (canonicalIndex 1))) *
    (∑ y, G.transition l.middle x y *
      (G.rawEmission l.right₁ y (c (canonicalIndex 2)) * G.rawEmission l.right₃ y (c (canonicalIndex 3))))

def pruningLikelihood (G : Generator) (l : QuartetLengths) (A : Alignment) : ℝ :=
  (A.map (G.pruningSite l)).prod

def pruningGoodLikelihood (G : Generator) (l : QuartetLengths) (A : Alignment) : ℝ :=
  (A.map (G.pruningGoodSite l)).prod
-- END RAW PRUNING DEFINITIONS

/-- The verified semigroup bridge changes no probability expression. -/
theorem pruningLikelihood_eq (G : Generator) (l : QuartetLengths) (A : Alignment) :
    G.pruningLikelihood l A = likelihood G.toSemigroup l A := rfl

theorem pruningGoodLikelihood_eq (G : Generator) (l : QuartetLengths) (A : Alignment) :
    G.pruningGoodLikelihood l A = goodLikelihood G.toSemigroup l A := rfl

end Generator

/-- The pair bound also holds directly for the matrix exponential of a GTR generator. -/
theorem raw_pair_bound (G : Generator) (t : ℝ≥0) (a b : State) (hab : a ≠ b) :
    G.freq.prob a * G.transition t a b ≤
      G.freq.prob a * G.freq.prob b / (G.freq.prob a + G.freq.prob b) :=
  G.toSemigroup.pair_bound t a b hab

/-- Palomar target stated directly in ordinary GTR generator coordinates. -/
theorem raw_wrong_quartet_bound (G : Generator) (l : QuartetLengths)
    (A : Alignment) (hf : Fits A) : G.pruningLikelihood l A ≤ 15 / 1024 := by
  rw [Generator.pruningLikelihood_eq]
  exact gtr_wrong_quartet_bound G l A hf

/-- The concrete feasible score is also stated directly through the matrix exponential. -/
theorem raw_witness_score_lower :
    (253 / 2048 : ℝ) ^ 2 * (255 / 256) ^ 8 ≤
      K2P.generator.pruningGoodLikelihood witnessLengths witnessAlignment := by
  rw [Generator.pruningGoodLikelihood_eq]
  exact witness_score_lower

/-- Full model-level negative answer: all alignments and all GTR parameters on one
 topology are bounded below a valid positive-rate, positive-edge example on another. -/
theorem raw_optimization_bounds_differ :
    (∀ (G : Generator) (l : QuartetLengths) (A : Alignment),
      Fits A → G.pruningLikelihood l A ≤ 15 / 1024) ∧
    Fits witnessAlignment ∧ NoAllGapColumns witnessAlignment ∧
    witnessLengths.StrictlyPositive ∧
    (∀ a b : State, a ≠ b → 0 < K2P.generator.rate a b) ∧
    15 / 1024 < K2P.generator.pruningGoodLikelihood witnessLengths witnessAlignment := by
  exact ⟨raw_wrong_quartet_bound, witness_fits, witness_no_allgap, witness_lengths_positive,
    K2P.rates_positive, lt_of_lt_of_le explicit_lower_exceeds_upper raw_witness_score_lower⟩

end GTRAlignment
