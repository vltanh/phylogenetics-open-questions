import Mathlib

namespace SpeciesPrior

abbrev Topology := Fin 3
abbrev Count := Topology → ℕ
abbrev Reports (n : ℕ) := Fin n → Topology

def count {n : ℕ} (data : Reports n) (q : Topology) : ℕ :=
  (Finset.univ.filter fun i => data i = q).card

def concordant (x : ℚ) : ℚ := 1 - 2 * x / 3

def discordant (x : ℚ) : ℚ := x / 3

def siteProb (x : ℚ) (tree obs : Topology) : ℚ :=
  if tree = obs then concordant x else discordant x

def wordProbability {n : ℕ} (x : ℚ) (tree : Topology) (data : Reports n) : ℚ :=
  ∏ i, siteProb x tree (data i)

def factor (n c : ℕ) (x : ℚ) : ℚ :=
  concordant x ^ c * discordant x ^ (n - c)

def evidence (support : Finset ℚ) (weight : ℚ → ℚ) (n c : ℕ) : ℚ :=
  ∑ x ∈ support, weight x * factor n c x

def IsPrior (support : Finset ℚ) (weight : ℚ → ℚ) (lo hi : ℚ) : Prop :=
  (∀ x ∈ support, lo ≤ x ∧ x ≤ hi ∧ 0 ≤ weight x) ∧
    ∑ x ∈ support, weight x = (1 : ℚ)

def modalSet (c : Count) : Finset Topology :=
  Finset.univ.filter fun i => ∀ j, c j ≤ c i

def decisionProb (s : Finset Topology) (j : Topology) : ℚ :=
  if j ∈ s then (s.card : ℚ)⁻¹ else 0

def exactAccuracy {n : ℕ} (x : ℚ) (tree : Topology)
    (rule : Reports n → Topology → ℚ) : ℚ :=
  ∑ data : Reports n, wordProbability x tree data * rule data tree

def countRule {n : ℕ} (data : Reports n) : Topology → ℚ :=
  decisionProb (modalSet (count data))

def atomOdds (x : ℚ) : ℚ := 3 / x - 2

def endpointOdds (lo hi : ℚ) (difference : ℤ) : ℚ :=
  min (atomOdds lo ^ difference) (atomOdds hi ^ difference)

def rising (a n : ℕ) : ℚ :=
  ∏ i ∈ Finset.range n, (a + i : ℕ)

def betaShift (a b i j : ℕ) : ℚ :=
  rising a i * rising b j / rising (a + b) (i + j)

def betaEvidence (a b n c : ℕ) : ℚ :=
  ∑ j ∈ Finset.range (c + 1),
    (c.choose j : ℚ) * betaShift a b (n - c + j) (c - j) / 3 ^ (n - c + j)

def alternatingEvidence (a b n c : ℕ) : ℚ :=
  ∑ j ∈ Finset.range (c + 1),
    (c.choose j : ℚ) * (-2 : ℚ) ^ j * betaShift a b (n - c + j) 0 /
      3 ^ (n - c + j)

def betaPosteriorMean (a b n c : ℕ) : ℚ :=
  (∑ j ∈ Finset.range (c + 1),
    (c.choose j : ℚ) * betaShift a b (n - c + j) (c - j) / 3 ^ (n - c + j) *
      ((a + (n - c + j) : ℕ) : ℚ) / ((a + b + n : ℕ) : ℚ)) /
    betaEvidence a b n c

def countsFrom (c j r : ℕ) : Count :=
  fun i => if i = 0 then c else if i = 1 then j else r

def binomialAccuracy (n : ℕ) (x : ℚ) : ℚ :=
  ∑ c ∈ Finset.range (n + 1),
    (n.choose c : ℚ) * concordant x ^ c * (1 - concordant x) ^ (n - c) *
      (∑ j ∈ Finset.range (n - c + 1),
        ((n - c).choose j : ℚ) / 2 ^ (n - c) *
          decisionProb (modalSet (countsFrom c j (n - c - j))) 0)

end SpeciesPrior
