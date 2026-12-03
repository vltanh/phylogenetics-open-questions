module

public import Mathlib

@[expose] public section

-- BEGIN SHARED DEFINITIONS
namespace GuideDuration

open scoped BigOperators

inductive Choice where
  | worst | guide | best
  deriving DecidableEq, Fintype

abbrev Law := Choice → ℚ

def IsLaw (p : Law) : Prop :=
  (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1

def exampleLaw : Law
  | .worst => 1 / 10
  | .guide => 3 / 10
  | .best => 3 / 5

/-- A same-column residue pair is either one of the fixed common pairs or the
unique pair selected in one ambiguity block. -/
inductive Pair where
  | common (index : ℕ)
  | localPair (block : ℕ) (choice : Choice)
  deriving DecidableEq

abbrev Alignment (blocks : ℕ) := Fin blocks → Choice

def pairs (common : ℕ) {blocks : ℕ} (alignment : Alignment blocks) : Finset Pair :=
  (Finset.range common).image Pair.common ∪
    Finset.univ.image (fun block => Pair.localPair block.val (alignment block))

def loss (predicted truth : Finset Pair) : ℚ :=
  (((truth \ predicted).card : ℚ) / truth.card +
   ((predicted \ truth).card : ℚ) / predicted.card) / 2

def uniformAlignment (blocks : ℕ) (choice : Choice) : Alignment blocks :=
  fun _ => choice

/-- A path through the block selects one two-residue column and two bare singletons. -/
def scoreBlock (f : Law) (i : Choice) : ℚ :=
  2 * f i + ∑ j ∈ (Finset.univ.erase i), (1 - f j)

def benchmarkDifference (a b c : ℚ) : ℚ :=
  (430 * a + 78 * b - 33 * c) / 1000

def riskDifference (common blocks : ℕ) (p d : Law) : ℚ :=
  let risk := fun i =>
    ∑ truth, p truth * loss (pairs common (uniformAlignment blocks i))
      (pairs common (uniformAlignment blocks truth))
  (∑ i, d i * risk i) - risk .guide

def kernel (p : Law) (r : ℚ) (i j : Choice) : ℚ :=
  (if i = j then 1 - r else 0) + r * p j

def historyWeight (p : Law) (r : ℚ) {steps : ℕ} (path : Fin steps → Choice) : ℚ :=
  ∏ i : Fin steps, kernel p r
    (if i.val = 0 then .worst
     else path ⟨i.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩) (path i)

abbrev Decoder (burn samples blocks : ℕ) :=
  (Fin (burn + samples) → Choice) → Alignment blocks

def frequency {burn samples : ℕ} (path : Fin (burn + samples) → Choice)
    (choice : Choice) : ℕ :=
  (Finset.univ.filter fun (j : Fin samples) =>
    path ⟨burn + j.val, Nat.add_lt_add_left j.isLt burn⟩ = choice).card

def ModalDecoder {burn samples blocks : ℕ} (decode : Decoder burn samples blocks) : Prop :=
  ∀ path j i, frequency (burn := burn) (samples := samples) path i ≤
    frequency (burn := burn) (samples := samples) path (decode path j)

def FullRisk (common burn samples blocks : ℕ) (p : Law) (r : ℚ)
    (decode : Decoder burn samples blocks) : ℚ :=
  ∑ path : Fin (burn + samples) → Choice,
    historyWeight p r path * ∑ choice, p choice *
      loss (pairs common (decode path)) (pairs common (uniformAlignment blocks choice))

def GuidedRisk (common blocks : ℕ) (p : Law) : ℚ :=
  ∑ choice, p choice *
    loss (pairs common (uniformAlignment blocks .guide))
      (pairs common (uniformAlignment blocks choice))

end GuideDuration
-- END SHARED DEFINITIONS

namespace GuideDurationChallenge

open GuideDuration

open scoped BigOperators

/-- The boundary obtained by reweighting the three reported Table 1 cases. -/
theorem benchmark_boundary (a b c : ℚ) (weights : a + b + c = 1) :
    benchmarkDifference a b c < 0 ↔ 463 * a + 111 * b < 33 := by
  sorry

/-- The rounding region for displayed Table 1 differences. -/
theorem benchmark_rounding_certificates (a b c observed : ℚ) (weights : a + b + c = 1)
    (rounding : |observed - benchmarkDifference a b c| ≤ 1 / 1000) :
    (463 * a + 111 * b < 32 → observed < 0) ∧
    (34 < 463 * a + 111 * b → 0 < observed) := by
  sorry

/-- Lemma 1, the score of each path through an ambiguity block. -/
theorem weighted_decoder_block_score (f : Law) (normalized : IsLaw f) (i : Choice) :
    scoreBlock f i = 1 + 3 * f i := by
  sorry

/-- Lemma 1, both SP error denominators are common pairs plus one per block. -/
theorem sp_loss_eq_block_disagreements (common blocks : ℕ) (nonempty : 0 < common)
    (prediction : Alignment blocks) (truth : Choice) :
    loss (pairs common prediction) (pairs common (uniformAlignment blocks truth)) =
      ((Finset.univ.filter fun j => prediction j ≠ truth).card : ℚ) /
        ((common + blocks : ℕ) : ℚ) := by
  sorry

/-- Theorem 2, the contribution of both alternatives relative to the fixed guide. -/
theorem comparison_formula (common blocks : ℕ) (p d : Law) (normalized : IsLaw d) :
    riskDifference common blocks p d =
      (blocks : ℚ) / ((common + blocks : ℕ) : ℚ) *
        ((p .guide - p .worst) * d .worst - (p .best - p .guide) * d .best) := by
  sorry

/-- Theorem 3, the kernels have the same reversible stationary law. -/
theorem refresh_reversible (p : Law) (normalized : IsLaw p) (r : ℚ) (i j : Choice) :
    p i * kernel p r i j = p j * kernel p r j i ∧
      (∑ k, p k * kernel p r k j) = p j := by
  sorry

/-- Theorem 3, changing only the refresh rate reverses the finite-run comparison. -/
theorem opposite_finite_run_orderings (common burn samples blocks : ℕ)
    (commonPositive : 0 < common) (blocksPositive : 0 < blocks)
    (enoughSamples : 3 ≤ samples) (decode : Decoder burn samples blocks)
    (modal : ModalDecoder decode) :
    GuidedRisk common blocks exampleLaw <
      FullRisk common burn samples blocks exampleLaw ((1 : ℚ) / (10 * ((burn + samples : ℕ) : ℚ))) decode ∧
    FullRisk common burn samples blocks exampleLaw 1 decode <
      GuidedRisk common blocks exampleLaw := by
  sorry

end GuideDurationChallenge
