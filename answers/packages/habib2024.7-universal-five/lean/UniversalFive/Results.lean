module
public import UniversalFive.Defs
public section

namespace UniversalFive
open Finset
open scoped Classical BigOperators

theorem restriction_upward {n m k : ℕ} (T : Profile n) (f : Fin m ↪ Fin n)
    (hT : binary T) (h : universal k (restrict T f)) : universal k T := by
  sorry

theorem minimal_host_classification {n : ℕ} (T : Profile n) (hn : 5 ≤ n)
    (hT : binary T) : universal 5 T ↔ ∃ H ∈ minimalFive, contains T H := by
  sorry

theorem listed_minimal (H : Shape) (h : H ∈ minimalFive) :
    universal 5 (profileOf H) ∧ ∀ (m : ℕ) (f : Fin m ↪ Fin H.leaves),
      m < H.leaves → ¬ universal 5 (restrict (profileOf H) f) := by
  sorry

theorem first_host (n : ℕ) : hasHost 5 n ↔ 11 ≤ n := by
  sorry

theorem all_hosts (n : ℕ) : everyHost 5 n ↔ 13 ≤ n := by
  sorry

theorem terrace_characterization {n r : ℕ} (T : Profile n) (hT : binary T)
    (m : Fin r → ℕ) (f : ∀ i, Fin (m i) ↪ Fin n) (hm : ∀ i, 5 ≤ m i) :
    geneGuarantee T m f 5 ↔ ∀ i, ∃ H ∈ minimalFive, contains (restrict T (f i)) H := by
  sorry

theorem six_lower (n : ℕ) (hn : n < 18) : ¬ hasHost 6 n := by
  sorry

theorem counting_lower {n k : ℕ} (hk : 4 ≤ k) (h : hasHost k n) :
    unrootedCount k < Nat.choose n k := by
  sorry

theorem caterpillar_upper (k : ℕ) (hk : 4 ≤ k) :
    hasHost k (8^(k-1)+1) := by
  sorry

end UniversalFive
