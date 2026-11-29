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

-- BEGIN PURE WITNESS DEFINITIONS
/-- Raw matrix-exponential emission, taking only numerical rate and time data. -/
def matrixEmission (Q : RateMatrix) (t : ℝ) (x : State) : Option State → ℝ
  | none => 1
  | some a => NormedSpace.exp (t • Q) x a

/-- Standard matching-quartet pruning with one internal and four equal pendant times. -/
def matrixGoodSite (prob : State → ℝ) (Q : RateMatrix) (m p : ℝ) (c : Column) : ℝ :=
  ∑ x, prob x *
    (matrixEmission Q p x (c (canonicalIndex 0)) * matrixEmission Q p x (c (canonicalIndex 1))) *
    (∑ y, NormedSpace.exp (m • Q) x y *
      (matrixEmission Q p y (c (canonicalIndex 2)) * matrixEmission Q p y (c (canonicalIndex 3))))

def matrixGoodLikelihood (prob : State → ℝ) (Q : RateMatrix) (m p : ℝ)
    (A : Alignment) : ℝ := (A.map (matrixGoodSite prob Q m p)).prod

def witnessFrequencies : State → ℝ := fun _ => 1 / 4
def witnessCentral : ℝ := 1 / 256
def witnessPendant : ℝ := 1 / (256 * 2052)

def witnessRawScore : ℝ :=
  matrixGoodLikelihood witnessFrequencies K2P.rates witnessCentral witnessPendant witnessAlignment
-- END PURE WITNESS DEFINITIONS

/-- The pure numerical witness expression is exactly the verified tree likelihood. -/
theorem witnessRawScore_eq : witnessRawScore =
    goodLikelihood K2P.model witnessLengths witnessAlignment := rfl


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

/-- The concrete feasible score uses pure matrix and numerical data in its statement. -/
theorem raw_witness_score_lower :
    (253 / 2048 : ℝ) ^ 2 * (255 / 256) ^ 8 ≤ witnessRawScore := by
  rw [witnessRawScore_eq]
  exact witness_score_lower

/-- Full model-level negative answer. All admissibility properties of the pure-data
 witness are conclusions, while the upper bound quantifies over every GTR generator. -/
theorem raw_optimization_bounds_differ :
    (∀ (G : Generator) (l : QuartetLengths) (A : Alignment),
      Fits A → G.pruningLikelihood l A ≤ 15 / 1024) ∧
    Fits witnessAlignment ∧ NoAllGapColumns witnessAlignment ∧
    (∀ a, 0 < witnessFrequencies a) ∧ (∑ a, witnessFrequencies a) = 1 ∧
    (∀ a b : State, a ≠ b → 0 < K2P.rates a b) ∧
    (∀ a, ∑ b, K2P.rates a b = 0) ∧
    (∀ a b, K2P.rates a b = K2P.rates b a) ∧
    0 < witnessCentral ∧ 0 < witnessPendant ∧ 15 / 1024 < witnessRawScore := by
  refine ⟨raw_wrong_quartet_bound, witness_fits, witness_no_allgap,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a
    norm_num [witnessFrequencies]
  · norm_num [witnessFrequencies, Fin.sum_univ_succ]
  · exact K2P.rates_positive
  · exact K2P.generator.row_sum
  · intro a b
    have h := K2P.generator.reversible a b
    change (1 / 4 : ℝ) * K2P.rates a b = (1 / 4 : ℝ) * K2P.rates b a at h
    linarith
  · norm_num [witnessCentral]
  · norm_num [witnessPendant]
  · exact lt_of_lt_of_le explicit_lower_exceeds_upper raw_witness_score_lower

end GTRAlignment
