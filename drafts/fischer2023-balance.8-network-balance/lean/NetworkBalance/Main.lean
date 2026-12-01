module
public import NetworkBalance.Defs
public noncomputable section

namespace NetworkBalance

theorem twoEntropySums {k : ℕ} (g : Net k) :
    R g = reverseSum g ∧ R g = forwardSum g - bTwo g := by
  sorry

theorem zeroExactlyTrees {k : ℕ} (g : Net k) :
    0 ≤ R g ∧ (R g = 0 ↔ IsTree g) := by
  sorry

theorem sharpLocalBound {k : ℕ} (g : Net k) :
    R g ≤ reverseBound g ∧ (R g = reverseBound g ↔ EqualIncoming g) := by
  sorry

theorem starMaximum {k : ℕ} (g : Net k) (hn : 2 ≤ (leaves g).card) (lam : ℝ) (hl : 0 < lam) :
    K g lam ≤ -1 ∧ (K g lam = -1 ↔ Star g) := by
  sorry

theorem treeMinimum {k : ℕ} (g : Net k) (ht : reducedTree g) (n : ℕ)
    (hn : (leaves g).card = n) (h : 2 ≤ n) (lam : ℝ) :
    -(((n:ℝ)-1)*(n+2))/(2*n) ≤ K g lam ∧
    (K g lam = -(((n:ℝ)-1)*(n+2))/(2*n) ↔ Comb g) := by
  sorry

theorem feasible (normal : Bool) (n r : ℕ) :
    (∃ d (t : Shape d), admissible normal t ∧ (law t).length = n ∧ galls t = r) ↔
      slots normal r ≤ n := by
  sorry

theorem greedyUpper (normal : Bool) {d : ℕ} (t : Shape d) (h : admissible normal t) :
    score t ≤ greedy normal (galls t) := by
  sorry

theorem greedyAttained (normal : Bool) (n r : ℕ) (h : slots normal r ≤ n) :
    ∃ d (t : Shape d), admissible normal t ∧ (law t).length = n ∧ galls t = r ∧
      score t = greedy normal r := by
  sorry

theorem logarithmicBounds (normal : Bool) (r : ℕ) :
    gain normal / H (exitWeights normal) * (bit (slots normal r)+bit (1/4)) ≤ greedy normal r ∧
    greedy normal r ≤ gain normal / H (exitWeights normal) * bit (slots normal r) := by
  sorry

end NetworkBalance
