module
public import Mathlib
public section
-- BEGIN SHARED DEFINITIONS
namespace UniversalFive
open Finset
open scoped Classical BigOperators
noncomputable section

/-- A complete thin saturated quartet profile, using the four ordered positions ab|cd. -/
abbrev Profile (n : ℕ) := Fin n → Fin n → Fin n → Fin n → Prop

def distinct {n : ℕ} (a b c d : Fin n) : Prop :=
  a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d

def binary {n : ℕ} (T : Profile n) : Prop :=
  (∀ a b c d, T a b c d → distinct a b c d) ∧
  (∀ a b c d, T a b c d ↔ T b a c d) ∧
  (∀ a b c d, T a b c d ↔ T c d a b) ∧
  (∀ a b c d, distinct a b c d → T a b c d ∨ T a c b d ∨ T a d b c) ∧
  (∀ a b c d, T a b c d → ¬ T a c b d ∧ ¬ T a d b c) ∧
  ∀ a b c d x, T a b c d → x ≠ a → x ≠ b → x ≠ c → x ≠ d →
    T a x c d ∨ T a b c x

def restrict {m n : ℕ} (T : Profile n) (f : Fin m ↪ Fin n) : Profile m :=
  fun a b c d => T (f a) (f b) (f c) (f d)

def agrees {n : ℕ} (k : ℕ) (T S : Profile n) : Prop :=
  ∃ f : Fin k ↪ Fin n, ∀ a b c d,
    restrict T f a b c d ↔ restrict S f a b c d

def universal {n : ℕ} (k : ℕ) (T : Profile n) : Prop :=
  binary T ∧ ∀ S : Profile n, binary S → agrees k T S

def hasHost (k n : ℕ) : Prop := k ≤ n ∧ ∃ T : Profile n, universal k T
def everyHost (k n : ℕ) : Prop :=
  k ≤ n ∧ ∀ T : Profile n, binary T → universal k T

structure Shape where
  leaves : ℕ
  cuts : List ℕ

def profileOf (H : Shape) : Profile H.leaves :=
  fun a b c d => distinct a b c d ∧ ∃ m ∈ H.cuts,
    (m.testBit a.val = true ∧ m.testBit b.val = true ∧
     m.testBit c.val = false ∧ m.testBit d.val = false) ∨
    (m.testBit a.val = false ∧ m.testBit b.val = false ∧
     m.testBit c.val = true ∧ m.testBit d.val = true)

def contains {n : ℕ} (T : Profile n) (H : Shape) : Prop :=
  ∃ f : Fin H.leaves ↪ Fin n, ∀ a b c d,
    restrict T f a b c d ↔ profileOf H a b c d

/-- One edge-side bit mask for each nontrivial split of each enumerated minimal host. -/
def minimalFive : List Shape :=
  [⟨11, [18, 36, 54, 310, 374, 886, 1032, 1918]⟩,
   ⟨11, [18, 36, 274, 1060, 1334, 1846, 1910, 1918]⟩,
   ⟨11, [18, 36, 768, 786, 822, 886, 1032, 1918]⟩,
   ⟨11, [18, 36, 264, 530, 1060, 1590, 1654, 1918]⟩,
   ⟨11, [18, 36, 54, 320, 832, 886, 1032, 1918]⟩,
   ⟨12, [258, 274, 402, 406, 918, 950, 1974, 2056, 4030]⟩,
   ⟨12, [258, 274, 402, 406, 918, 1032, 2080, 2998, 4030]⟩,
   ⟨12, [258, 274, 402, 406, 1032, 2560, 2966, 2998, 4030]⟩,
   ⟨12, [258, 274, 402, 1032, 2052, 2454, 2966, 2998, 4030]⟩,
   ⟨12, [18, 36, 54, 1280, 1334, 2112, 3446, 3958, 3966]⟩,
   ⟨12, [18, 36, 274, 310, 1536, 3584, 3894, 3958, 3966]⟩,
   ⟨12, [514, 530, 786, 2052, 2084, 3108, 3894, 3958, 3966]⟩,
   ⟨12, [36, 514, 530, 786, 3072, 3108, 3894, 3958, 3966]⟩,
   ⟨12, [18, 36, 274, 548, 822, 1088, 3136, 3958, 3966]⟩,
   ⟨13, [258, 274, 402, 406, 918, 950, 1974, 1982, 6078, 6142]⟩,
   ⟨13, [258, 274, 402, 4100, 4502, 5014, 5046, 6070, 6078, 6142]⟩,
   ⟨13, [258, 274, 402, 406, 918, 4128, 5046, 6070, 6078, 6142]⟩,
   ⟨13, [258, 274, 402, 2052, 2454, 4608, 7062, 7094, 8118, 8126]⟩,
   ⟨13, [258, 274, 402, 2052, 2454, 2966, 4128, 7094, 8118, 8126]⟩]

def geneGuarantee {n r : ℕ} (T : Profile n) (m : Fin r → ℕ)
    (f : ∀ i, Fin (m i) ↪ Fin n) (k : ℕ) : Prop :=
  ∀ S : (i : Fin r) → Profile (m i), (∀ i, binary (S i)) →
    ∀ i, agrees k (restrict T (f i)) (S i)

def unrootedCount (k : ℕ) : ℕ :=
  ∏ j ∈ range (k-3), (2*j+3)

end
end UniversalFive
-- END SHARED DEFINITIONS

namespace UniversalFiveChallenge
open Finset
open scoped Classical BigOperators
open UniversalFive

/-- Lemma 1, universality lifts through a labelled restriction. -/
theorem restriction_upward {n m k : ℕ} (T : Profile n) (f : Fin m ↪ Fin n)
    (hT : binary T) (h : universal k (restrict T f)) : universal k T := by
  sorry

/-- Theorem 2, exact restriction criterion using the 19 tabulated shapes. -/
theorem minimal_host_classification {n : ℕ} (T : Profile n) (hn : 5 ≤ n)
    (hT : binary T) : universal 5 T ↔ ∃ H ∈ minimalFive, contains T H := by
  sorry

/-- Theorem 2, universality and restriction minimality of each listed host. -/
theorem listed_minimal (H : Shape) (h : H ∈ minimalFive) :
    universal 5 (profileOf H) ∧ ∀ (m : ℕ) (f : Fin m ↪ Fin H.leaves),
      m < H.leaves → ¬ universal 5 (restrict (profileOf H) f) := by
  sorry

/-- Theorem 2, exact existential host threshold. -/
theorem first_host (n : ℕ) : hasHost 5 n ↔ 11 ≤ n := by
  sorry

/-- Theorem 2, exact universal-pair threshold. -/
theorem all_hosts (n : ℕ) : everyHost 5 n ↔ 13 ≤ n := by
  sorry

/-- Corollary 3, uniformly feasible retention under arbitrary gene taxon sets. -/
theorem terrace_characterization {n r : ℕ} (T : Profile n) (hT : binary T)
    (m : Fin r → ℕ) (f : ∀ i, Fin (m i) ↪ Fin n) (hm : ∀ i, 5 ≤ m i) :
    geneGuarantee T m f 5 ↔ ∀ i, ∃ H ∈ minimalFive, contains (restrict T (f i)) H := by
  sorry

/-- Section 4, explicit six-agreement avoiders on all 17-leaf host shapes. -/
theorem six_lower (n : ℕ) (hn : n < 18) : ¬ hasHost 6 n := by
  sorry

/-- Proposition 4, necessary strict fixed-host counting inequality. -/
theorem counting_lower {n k : ℕ} (hk : 4 ≤ k) (h : hasHost k n) :
    unrootedCount k < Nat.choose n k := by
  sorry

/-- Proposition 4, finite upper bound from Martin and Thatte. -/
theorem caterpillar_upper (k : ℕ) (hk : 4 ≤ k) :
    hasHost k (8^(k-1)+1) := by
  sorry

end UniversalFiveChallenge
