import Collinear.StatementTreeModel

open scoped NNReal

-- BEGIN RISK DEFINITIONS
namespace Collinear.JC
noncomputable section

abbrev MarkerPair := DNA × DNA

def pairP (x : MarkerPair) : ℚ≥0 := rowX true x.1 * rowY true x.2
def pairQ (x : MarkerPair) : ℚ≥0 := rowY true x.1 * rowX true x.2

def budget (a : DNA) : ℚ≥0 :=
  if a = 0 then 91 / 264 else if a = 1 then 73 / 264 else 46 / 264

def pairEnvelope (x : MarkerPair) : ℚ≥0 := budget x.1 * budget x.2

def repeatedP (m : ℕ) (word : Fin m → MarkerPair) : ℚ≥0 :=
  ∏ i : Fin m, pairP (word i)

def repeatedQ (m : ℕ) (word : Fin m → MarkerPair) : ℚ≥0 :=
  ∏ i : Fin m, pairQ (word i)

def repeatedEnvelope (m : ℕ) (word : Fin m → MarkerPair) : ℚ≥0 :=
  ∏ i : Fin m, pairEnvelope (word i)

def backgroundLikelihood (n : ℕ) (word : Fin n → DNA) : ℚ≥0 :=
  ∏ i : Fin n, background true (word i)

/- A full read is reindexed into its ordered marker pairs and its B sites.
   These coordinates retain every observed base; n=(2m+1)(k-1) in the alignment. -/
def fullReadP (m n : ℕ) (word : (Fin m → MarkerPair) × (Fin n → DNA)) : ℚ≥0 :=
  repeatedP m word.1 * backgroundLikelihood n word.2

def fullReadQ (m n : ℕ) (word : (Fin m → MarkerPair) × (Fin n → DNA)) : ℚ≥0 :=
  repeatedQ m word.1 * backgroundLikelihood n word.2

def bayesRisk {Ω : Type*} [Fintype Ω] (p q : Ω → ℚ≥0) : ℚ≥0 :=
  (∑ x : Ω, min (p x) (q x)) / 2

/- true predicts P, so its conditional error mass is q; false predicts Q. -/
def decisionRisk {Ω : Type*} [Fintype Ω] (p q : Ω → ℚ≥0)
    (decision : Ω → Bool) : ℚ≥0 :=
  (∑ x : Ω, if decision x then q x else p x) / 2

def bayesDecision {Ω : Type*} (p q : Ω → ℚ≥0) (x : Ω) : Bool :=
  decide (q x ≤ p x)

def independentTieRisk {Ω : Type*} [Fintype Ω] (p q : Ω → ℚ≥0) (α : ℚ≥0) : ℚ≥0 :=
  α * decisionRisk p q (fun _ => true) + (1 - α) * decisionRisk p q (fun _ => false)

end
end Collinear.JC
-- END RISK DEFINITIONS
