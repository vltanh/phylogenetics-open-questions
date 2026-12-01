import Mathlib

/-! Exact finite-state definitions. No theorem or unproved proposition occurs in a definition. -/
noncomputable section
namespace Recoding
open scoped BigOperators

variable {S C : Type*} [Fintype S] [DecidableEq S] [DecidableEq C]

def blockMass (x : S → ℝ) (b : S → C) (c : C) : ℝ :=
  ∑ k, if b k = c then x k else 0

def blockRate (Q : S → S → ℝ) (b : S → C) (i : S) (c : C) : ℝ :=
  ∑ k, if b k = c then Q i k else 0

def Lumpable (Q : S → S → ℝ) (b : S → C) : Prop :=
  ∀ i j, b i = b j → ∀ c, blockRate Q b i c = blockRate Q b j c

def BlockZero (x : S → ℝ) (b : S → C) : Prop := ∀ c, blockMass x b c = 0

def ConstantOnBlocks (x : S → ℝ) (b : S → C) : Prop :=
  ∀ i j, b i = b j → x i = x j

def rankOneQ (x : S → ℝ) (e : ℝ) (i j : S) : ℝ :=
  1 + e * x i * x j - if i = j then (Fintype.card S : ℝ) else 0

def IsRateMatrix (Q : S → S → ℝ) : Prop :=
  (∀ i, ∑ j, Q i j = 0) ∧ (∀ i j, i ≠ j → 0 < Q i j)

def ThreeValues (x : S → ℝ) : Prop :=
  ∃ i j k, x i ≠ x j ∧ x i ≠ x k ∧ x j ≠ x k

def subsetSum (a : S → ℝ) (B : ℝ) : Prop :=
  ∃ I : Finset S, ∑ i ∈ I, a i = B

def augmented (a : S → ℝ) (B : ℝ) : S ⊕ Fin 3 → ℝ
  | Sum.inl i => a i
  | Sum.inr k => if k = 0 then (∑ i, a i) + 1
      else if k = 1 then -B else B - (2 * (∑ i, a i) + 1)

def BinaryRecoding (Q : S → S → ℝ) : Prop :=
  ∃ b : S → Bool, Function.Surjective b ∧ Lumpable Q b

def sourceMass (a : S → ℝ) (b : S ⊕ Fin 3 → Bool) (c : Bool) : ℝ :=
  ∑ i, if b (Sum.inl i) = c then a i else 0

/-! The sample space below consists of destination-block sequences, conditional on the observed
source sequence. Sites are distinguishable; hence the conditional law is uniform on a margin
fibre, rather than uniform on count tables. -/

def pairProduct {I : Type*} [Fintype I] (x : I → S) (y : I → C)
    (K : S → C → ℝ) : ℝ := ∏ t, K (x t) (y t)

def margin {I B : Type*} [Fintype I] [DecidableEq I] [DecidableEq B]
    (source : I → B) (target : I → C) (a : B) (c : C) : ℕ :=
  (Finset.univ.filter (fun t => source t = a ∧ target t = c)).card

def tail {Ω : Type*} [DecidableEq Ω] (F : Finset Ω) (T : Ω → ℝ) (x : Ω) : Finset Ω := by
  classical
  exact F.filter (fun y => T x ≤ T y)

def rejected {Ω : Type*} [DecidableEq Ω] (F : Finset Ω) (T : Ω → ℝ)
    (u : ℝ) : Finset Ω := by
  classical
  exact F.filter (fun x => ((tail F T x).card : ℝ) ≤ u * F.card)

def uniformProbability {Ω : Type*} (F A : Finset Ω) : ℝ :=
  (A.card : ℝ) / F.card

def marginFibre {I B : Type*} [Fintype I] [DecidableEq I]
    [Fintype B] [DecidableEq B] [Fintype C]
    (source : I → B) (observed : I → C) : Finset (I → C) := by
  classical
  exact Finset.univ.filter (fun y => ∀ a c, margin source y a c = margin source observed a c)

end Recoding

namespace RecodingChallenge
open scoped BigOperators
open Recoding
variable {S C : Type*} [Fintype S] [DecidableEq S] [DecidableEq C]

theorem rankOne_rate_matrix (x : S → ℝ) (e M : ℝ)
    (he : 0 ≤ e) (hM : 0 ≤ M) (hx : ∀ i, |x i| ≤ M)
    (hsmall : e * M ^ 2 < 1) (hzero : ∑ i, x i = 0) :
    IsRateMatrix (rankOneQ x e)  := by
  sorry

theorem rankOne_entry_error (x : S → ℝ) (e M : ℝ)
    (he : 0 ≤ e) (hM : 0 ≤ M) (hx : ∀ i, |x i| ≤ M) (i j : S) :
    |rankOneQ x e i j - rankOneQ x 0 i j| ≤ e * M ^ 2  := by
  sorry

theorem rankOne_lumpability_iff (x : S → ℝ) (e : ℝ) (he : e ≠ 0) (b : S → C) :
    Lumpable (rankOneQ x e) b ↔ BlockZero x b ∨ ConstantOnBlocks x b  := by
  sorry

theorem positive_close_binary_reduction (a : S → ℝ) (B η : ℝ)
    (ha : ∀ i, 0 < a i) (hB : 0 < B) (hBA : B < ∑ i, a i)
    (hη : 0 < η) (hη1 : η < 1) :
    let H := 2 * (∑ i, a i) + 1
    let e := η / (2 * H ^ 2)
    IsRateMatrix (rankOneQ (augmented a B) e) ∧
      (∀ i j, |rankOneQ (augmented a B) e i j - rankOneQ (augmented a B) 0 i j| ≤ η / 2) ∧
      (BinaryRecoding (rankOneQ (augmented a B) e) ↔ subsetSum a B)  := by
  sorry

theorem phylogenetic_exact_conditional_test
    {I S C : Type*} [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S]
    [Fintype C] [DecidableEq C]
    (P : S → S → ℝ) (b : S → C) (hb : Function.Surjective b) (hl : Lumpable P b)
    (x : I → S) (observed : I → C) (T : (I → C) → ℝ) (u : ℝ) (hu : 0 ≤ u)
    (hpos : pairProduct x observed (fun i c => blockRate P b i c) ≠ 0) :
    (∑ y ∈ rejected (marginFibre (b ∘ x) observed) T u,
       pairProduct x y (fun i c => blockRate P b i c)) /
      (∑ y ∈ marginFibre (b ∘ x) observed,
       pairProduct x y (fun i c => blockRate P b i c)) ≤ u  := by
  sorry

end RecodingChallenge
