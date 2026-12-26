module
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Mathlib.Data.Nat.Log
@[expose] public section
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

def delannoy : ℕ → ℕ → ℕ
  | 0, _ => 1
  | _+1, 0 => 1
  | i+1, j+1 => delannoy i (j+1) + delannoy (i+1) j + delannoy i j

/-- A witness to every quartet avoidance clause, for one fixed opponent. -/
def spoils {n : ℕ} (k : ℕ) (T : Profile n) : Prop :=
  ∃ S : Profile n, binary S ∧ ∀ f : Fin k ↪ Fin n, ∃ a b c d,
    restrict T f a b c d ∧ ¬ restrict S f a b c d

def deletionBad {n : ℕ} (T : Profile n) :=
  ∀ m, m+1 = n → ∀ f : Fin m ↪ Fin n, spoils 5 (restrict T f)

/-- Finite inputs to the five-leaf reduction, checked by the certificate programs. -/
def FiveData : Prop :=
  (∀ H ∈ minimalFive, binary (profileOf H) ∧ ¬ spoils 5 (profileOf H) ∧
    deletionBad (profileOf H)) ∧
  (∃ T : Profile 12, binary T ∧ spoils 5 T) ∧
  ∀ n, 10 ≤ n → n ≤ 13 → ∀ T : Profile n, binary T → (n = 10 ∨ deletionBad T) →
    (n < 13 ∧ spoils 5 T) ∨ ∃ H ∈ minimalFive, H.leaves = n ∧ contains T H

def SixData : Prop := ∀ T : Profile 17, binary T → spoils 6 T

end
end UniversalFive
-- END SHARED DEFINITIONS

namespace UniversalFiveChallenge
open Finset
open scoped Classical BigOperators
open UniversalFive

theorem restriction_upward {n m k : ℕ} (T : Profile n) (f : Fin m ↪ Fin n)
    (hT : binary T) (h : universal k (restrict T f)) : universal k T := by
  sorry

theorem gene_iff {n r : ℕ} (T : Profile n) (hT : binary T)
    (m : Fin r → ℕ) (f : ∀ i, Fin (m i) ↪ Fin n) (k : ℕ) :
    geneGuarantee T m f k ↔ ∀ i, universal k (restrict T (f i)) := by
  sorry

theorem avoidance_iff {n k : ℕ} (T : Profile n) (ht : binary T) :
    universal k T ↔ ¬ spoils k T := by
  sorry

theorem listed_from_data (h : FiveData) (H : Shape) (mem : H ∈ minimalFive) :
    universal 5 (profileOf H) ∧ ∀ (m : ℕ) (f : Fin m ↪ Fin H.leaves),
      m < H.leaves → ¬ universal 5 (restrict (profileOf H) f) := by
  sorry

theorem first_from_data (h : FiveData) (n : ℕ) : hasHost 5 n ↔ 11 ≤ n := by
  sorry

theorem all_from_data (h : FiveData) (n : ℕ) : everyHost 5 n ↔ 13 ≤ n := by
  sorry

theorem classification_from_data (h : FiveData) {n : ℕ} (T : Profile n)
    (ht : binary T) : universal 5 T ↔ ∃ H ∈ minimalFive, contains T H := by
  sorry

theorem terrace_from_data (h : FiveData) {n r : ℕ} (T : Profile n) (ht : binary T)
    (m : Fin r → ℕ) (f : ∀ i, Fin (m i) ↪ Fin n) :
    geneGuarantee T m f 5 ↔ ∀ i, ∃ H ∈ minimalFive, contains (restrict T (f i)) H := by
  sorry

theorem six_from_data (h : SixData) (n : ℕ) (hn : n < 18) : ¬ hasHost 6 n := by
  sorry

theorem incidence {n k : ℕ} (hk : 4 ≤ k) (h : hasHost k n) :
    (unrootedCount n - 1 + n.choose k) * unrootedCount k ≤ n.choose k * unrootedCount n := by
  sorry

theorem counting_lower {n k : ℕ} (hk : 4 ≤ k) (h : hasHost k n) :
    unrootedCount k < Nat.choose n k := by
  sorry

theorem scale_bound {n k L : ℕ} (h : hasHost k n) (hn : n ≤ 2^L) (I : Finset ℕ)
    (ip : ∀ t ∈ I, 0 < t) (b : ℕ → ℕ) (cover : L < ∑ t ∈ I, (b t + 1)) :
    k ≤ 1 + ∑ t ∈ I, ((1+2*(L*2^t))*(2*L+4))^(b t + 1) := by
  sorry

theorem power_bound {k n : ℕ} (h : hasHost k n)
    (large : 28 ≤ Nat.clog 2 (Nat.clog 2 n)) :
    k^(Nat.clog 2 (Nat.clog 2 n)) < n^80 := by
  sorry

theorem superpolynomial (a : ℕ) :
    ∃ K : ℕ, ∀ k ≥ K, ∀ n, hasHost k n → k^a < n := by
  sorry

theorem delannoy_le (p q : ℕ) : delannoy p q ≤ 2^p*3^q := by
  sorry

theorem host_upper (k n : ℕ) (hk : 4 ≤ k) (size : delannoy (k-3) (k-2) + 2 ≤ n) :
    hasHost k n := by
  sorry

theorem caterpillar_upper (k : ℕ) (hk : 4 ≤ k) :
    hasHost k (8^(k-1)+1) := by
  sorry

end UniversalFiveChallenge
