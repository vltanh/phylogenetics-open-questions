module
public import I2Min.Defs
public noncomputable section
namespace I2Min

theorem table_exists (N : ℕ) (hN : 1 ≤ N) : ∃ b g, tables N b g := by
  sorry

theorem minimum_value (N n : ℕ) (b g : ℕ → ℕ) (ht : tables N b g) (hn : 3≤n ∧ n≤N) :
    ∃ t : Tree, t.size=n ∧ isMinimum t ∧ t.score=(b n : ℚ)/(unit N*(n-2) : ℕ) := by
  sorry

theorem all_minimizers (N : ℕ) (b g : ℕ → ℕ) (ht : tables N b g) (t : Tree)
    (hn : t.size≤N) : isMinimum t ↔ grammar N b t := by
  sorry

theorem minimizer_count (N n : ℕ) (b g : ℕ → ℕ) (ht : tables N b g) (hn : 1≤n ∧ n≤N) :
    minimizingCount n=g n := by
  sorry

theorem certificates (N n : ℕ) (b g : ℕ → ℕ) (ht : tables N b g) (hn : 1≤n ∧ n≤N) :
    lowerCertificate n (fun s => (b s : ℚ)/unit N) ∧
    ∀ x, lowerCertificate n x → ∀ t : Tree, t.size=n → x n≤t.raw := by
  sorry

theorem imperfect_bound (t : Tree) (hn : 3≤t.size) (hp : ∀ k : ℕ, t.size≠2^k) :
    (t.size : ℚ)/(3*(t.size-2) : ℕ) ≤ t.raw := by
  sorry

theorem imperfect_equality (t : Tree) (hn : 3≤t.size) (hp : ∀ k : ℕ, t.size≠2^k) :
    t.raw=(t.size : ℚ)/(3*(t.size-2) : ℕ) ↔
      ∃ k, t.code=(Tree.fork (perfect k) (perfect (k+1))).code := by
  sorry

theorem odd_bound (t : Tree) (hn : 3≤t.size) (ho : Odd t.size) : 1≤t.raw := by
  sorry

theorem odd_equality (t : Tree) (hn : 3≤t.size) (ho : Odd t.size) :
    t.raw=1 ↔ ∃ k, t.code=(Tree.fork .leaf (perfect k)).code := by
  sorry

theorem ten_ties : minimizingCount 10=2 ∧
    ∀ t : Tree, t.size=10 → isMinimum t → t.score=3/32 := by
  sorry

end I2Min
