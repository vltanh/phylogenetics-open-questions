module
public import UniversalFive.Results
public section
namespace UniversalFiveChallenge
open Finset
open scoped Classical BigOperators
open UniversalFive

theorem restriction_upward {n m k : ℕ} (T : Profile n) (f : Fin m ↪ Fin n)
    (hT : binary T) (h : universal k (restrict T f)) : universal k T :=
  UniversalFive.restriction_upward T f hT h

theorem gene_iff {n r : ℕ} (T : Profile n) (hT : binary T)
    (m : Fin r → ℕ) (f : ∀ i, Fin (m i) ↪ Fin n) (k : ℕ) :
    geneGuarantee T m f k ↔ ∀ i, universal k (restrict T (f i)) :=
  UniversalFive.gene_iff T hT m f k

theorem avoidance_iff {n k : ℕ} (T : Profile n) (ht : binary T) :
    universal k T ↔ ¬ spoils k T :=
  UniversalFive.avoidance_iff T ht

theorem listed_from_data (h : FiveData) (H : Shape) (mem : H ∈ minimalFive) :
    universal 5 (profileOf H) ∧ ∀ (m : ℕ) (f : Fin m ↪ Fin H.leaves),
      m < H.leaves → ¬ universal 5 (restrict (profileOf H) f) :=
  UniversalFive.listed_from_data h H mem

theorem first_from_data (h : FiveData) (n : ℕ) : hasHost 5 n ↔ 11 ≤ n :=
  UniversalFive.first_from_data h n

theorem all_from_data (h : FiveData) (n : ℕ) : everyHost 5 n ↔ 13 ≤ n :=
  UniversalFive.all_from_data h n

theorem classification_from_data (h : FiveData) {n : ℕ} (T : Profile n)
    (ht : binary T) : universal 5 T ↔ ∃ H ∈ minimalFive, contains T H :=
  UniversalFive.classification_from_data h T ht

theorem terrace_from_data (h : FiveData) {n r : ℕ} (T : Profile n) (ht : binary T)
    (m : Fin r → ℕ) (f : ∀ i, Fin (m i) ↪ Fin n) :
    geneGuarantee T m f 5 ↔ ∀ i, ∃ H ∈ minimalFive, contains (restrict T (f i)) H :=
  UniversalFive.terrace_from_data h T ht m f

theorem six_from_data (h : SixData) (n : ℕ) (hn : n < 18) : ¬ hasHost 6 n :=
  UniversalFive.six_from_data h n hn

theorem incidence {n k : ℕ} (hk : 4 ≤ k) (h : hasHost k n) :
    (unrootedCount n - 1 + n.choose k) * unrootedCount k ≤ n.choose k * unrootedCount n :=
  UniversalFive.incidence hk h

theorem counting_lower {n k : ℕ} (hk : 4 ≤ k) (h : hasHost k n) :
    unrootedCount k < Nat.choose n k :=
  UniversalFive.counting_lower hk h

theorem scale_bound {n k L : ℕ} (h : hasHost k n) (hn : n ≤ 2^L) (I : Finset ℕ)
    (ip : ∀ t ∈ I, 0 < t) (b : ℕ → ℕ) (cover : L < ∑ t ∈ I, (b t + 1)) :
    k ≤ 1 + ∑ t ∈ I, ((1+2*(L*2^t))*(2*L+4))^(b t + 1) :=
  UniversalFive.scale_bound h hn I ip b cover

theorem power_bound {k n : ℕ} (h : hasHost k n)
    (large : 28 ≤ Nat.clog 2 (Nat.clog 2 n)) :
    k^(Nat.clog 2 (Nat.clog 2 n)) < n^80 :=
  UniversalFive.power_bound h large

theorem superpolynomial (a : ℕ) :
    ∃ K : ℕ, ∀ k ≥ K, ∀ n, hasHost k n → k^a < n :=
  UniversalFive.superpolynomial a

theorem delannoy_le (p q : ℕ) : delannoy p q ≤ 2^p*3^q :=
  UniversalFive.delannoy_le p q

theorem host_upper (k n : ℕ) (hk : 4 ≤ k) (size : delannoy (k-3) (k-2) + 2 ≤ n) :
    hasHost k n :=
  UniversalFive.host_upper k n hk size

theorem caterpillar_upper (k : ℕ) (hk : 4 ≤ k) :
    hasHost k (8^(k-1)+1) :=
  UniversalFive.caterpillar_upper k hk

end UniversalFiveChallenge
