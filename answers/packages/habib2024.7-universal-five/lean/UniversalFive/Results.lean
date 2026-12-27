module
public import UniversalFive.Classification
public section

namespace UniversalFive
open Finset
open scoped Classical BigOperators

namespace EnumerationGoals

def minimal_host_classification : Prop :=
  ∀ {n : ℕ} (T : Profile n) (_hn : 5 ≤ n)
    (_hT : binary T),
    universal 5 T ↔ ∃ H ∈ minimalFive, contains T H

def listed_minimal : Prop :=
  ∀ (H : Shape) (_h : H ∈ minimalFive),
    universal 5 (profileOf H) ∧ ∀ (m : ℕ) (f : Fin m ↪ Fin H.leaves),
      m < H.leaves → ¬ universal 5 (restrict (profileOf H) f)

def first_host : Prop :=
  ∀ (n : ℕ),
    hasHost 5 n ↔ 11 ≤ n

def all_hosts : Prop :=
  ∀ (n : ℕ),
    everyHost 5 n ↔ 13 ≤ n

def terrace_characterization : Prop :=
  ∀ {n r : ℕ} (T : Profile n) (_hT : binary T)
    (m : Fin r → ℕ) (f : ∀ i, Fin (m i) ↪ Fin n) (_hm : ∀ i, 5 ≤ m i),
    geneGuarantee T m f 5 ↔ ∀ i, ∃ H ∈ minimalFive, contains (restrict T (f i)) H

def six_lower : Prop :=
  ∀ (n : ℕ) (_hn : n < 18),
    ¬ hasHost 6 n

end EnumerationGoals
end UniversalFive
