module
public import B2Max.Results
public noncomputable section

namespace B2MaxChallenge
open B2Max

theorem code_iff (s t : Tree) : code s = code t ↔ Iso s t := by
  exact B2Max.code_iff s t

theorem finite_max_codes (binary : Bool) (n : ℕ) : (maxCodes binary n).Finite := by
  exact B2Max.finite_max_codes binary n

theorem maximum_iff_same {t : Tree} (ht : valid false t) :
    IsMax false (leaves t) t ↔ same t := by
  exact B2Max.maximum_iff_same ht

theorem count_one (binary : Bool) : count binary 1 = 1 := by
  exact B2Max.count_one binary

theorem count_step (n : ℕ) (hn : 1 < n) : count false n = divisorSum (count false) n := by
  exact B2Max.count_step n hn

theorem height_one (H : ℕ) : countLE 1 H = 1 := by
  exact B2Max.height_one H

theorem height_zero (n : ℕ) (hn : 1 < n) : countLE n 0 = 0 := by
  exact B2Max.height_zero n hn

theorem height_step (n H : ℕ) (hn : 1 < n) :
    countLE n (H+1) = divisorSum (fun m => countLE m H) n := by
  exact B2Max.height_step n H hn

theorem height_support (n H : ℕ) (hn : 1 < n) :
    (∃ t, IsMax false n t ∧ height t = H) ↔ 1 ≤ H ∧ H ≤ n.primeFactorsList.length := by
  exact B2Max.height_support n H hn

theorem unique_iff (n : ℕ) (hn : 0 < n) : count false n = 1 ↔ n = 1 ∨ n.Prime := by
  exact B2Max.unique_iff n hn

theorem semiprime_count (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
    count false (p*q) = 3 := by
  exact B2Max.semiprime_count p q hp hq hne

theorem prime_power_counts (p : ℕ) (hp : p.Prime) :
    count false (p^2) = 2 ∧ count false (p^3) = p+3 := by
  exact B2Max.prime_power_counts p hp

theorem binary_closed (n : ℕ) (hn : 0 < n) :
    count true n = closed n.log2 (offset n) := by
  exact B2Max.binary_closed n hn

theorem power_of_two (h : ℕ) : count true (2^h) = 1 := by
  exact B2Max.power_of_two h

end B2MaxChallenge
