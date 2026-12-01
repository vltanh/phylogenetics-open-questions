module
public import NetworkBalance.Main
public noncomputable section
namespace NetworkBalanceChallenge
open NetworkBalance Filter Topology
open scoped BigOperators

theorem twoEntropySums {k : ℕ} (g : Net k) :
    R g = reverseSum g ∧ R g = forwardSum g - bTwo g := by
  apply NetworkBalance.twoEntropySums <;> assumption

theorem zeroExactlyTrees {k : ℕ} (g : Net k) :
    0 ≤ R g ∧ (R g = 0 ↔ IsTree g) := by
  apply NetworkBalance.zeroExactlyTrees <;> assumption

theorem sharpLocalBound {k : ℕ} (g : Net k) :
    R g ≤ reverseBound g ∧ (R g = reverseBound g ↔ EqualIncoming g) := by
  apply NetworkBalance.sharpLocalBound <;> assumption

theorem starMaximum {k : ℕ} (g : Net k) (hn : 2 ≤ (leaves g).card) (lam : ℝ) (hl : 0 < lam) :
    K g lam ≤ -1 ∧ (K g lam = -1 ↔ Star g) := by
  apply NetworkBalance.starMaximum <;> assumption

theorem treeMinimum {k : ℕ} (g : Net k) (ht : reducedTree g) (n : ℕ)
    (hn : (leaves g).card = n) (h : 2 ≤ n) (lam : ℝ) :
    -(((n:ℝ)-1)*(n+2))/(2*n) ≤ K g lam ∧
    (K g lam = -(((n:ℝ)-1)*(n+2))/(2*n) ↔ Comb g) := by
  apply NetworkBalance.treeMinimum <;> assumption

theorem feasible (normal : Bool) (n r : ℕ) :
    (∃ d (t : Shape d), admissible normal t ∧ (law t).length = n ∧ galls t = r) ↔
      slots normal r ≤ n := by
  apply NetworkBalance.feasible <;> assumption

theorem greedyUpper (normal : Bool) {d : ℕ} (t : Shape d) (h : admissible normal t) :
    score t ≤ greedy normal (galls t) := by
  apply NetworkBalance.greedyUpper <;> assumption

theorem greedyAttained (normal : Bool) (n r : ℕ) (h : slots normal r ≤ n) :
    ∃ d (t : Shape d), admissible normal t ∧ (law t).length = n ∧ galls t = r ∧
      score t = greedy normal r := by
  apply NetworkBalance.greedyAttained <;> assumption

theorem logarithmicBounds (normal : Bool) (r : ℕ) :
    gain normal / H (exitWeights normal) * (bit (slots normal r)+bit (1/4)) ≤ greedy normal r ∧
    greedy normal r ≤ gain normal / H (exitWeights normal) * bit (slots normal r) := by
  apply NetworkBalance.logarithmicBounds <;> assumption
end NetworkBalanceChallenge
