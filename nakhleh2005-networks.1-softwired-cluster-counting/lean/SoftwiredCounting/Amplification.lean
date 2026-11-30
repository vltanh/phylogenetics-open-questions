import Mathlib

/-!
Exact integer extraction of the top coefficient of a finite positive polynomial.
These lemmas supply the arithmetic in the one-query cluster-counting reduction.
All sums are over actual finite assignment sets; no complexity axiom is used.
This is a source-reviewed draft and has not been compiled.
-/
namespace SoftwiredAmplification

variable {α : Type*} [DecidableEq α]

def weightedSum (s : Finset α) (score : α → ℕ) (B : ℕ) : ℕ :=
  s.sum (fun a => B ^ score a)

def topCount (s : Finset α) (score : α → ℕ) (D : ℕ) : ℕ :=
  (s.filter (fun a => score a = D)).card

def lowerSum (s : Finset α) (score : α → ℕ) (B D : ℕ) : ℕ :=
  (s.filter (fun a => score a < D)).sum (fun a => B ^ score a)

private theorem power_mono (B i j : ℕ) (hB : 0 < B) (hij : i ≤ j) :
    B ^ i ≤ B ^ j := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [pow_add]
  have hk : 1 ≤ B ^ k := Nat.one_le_pow k B hB
  nlinarith

/-- Split the weight into its highest coefficient and all lower exponents. -/
theorem weightedSum_split (s : Finset α) (score : α → ℕ) (B D : ℕ)
    (hscore : ∀ a ∈ s, score a ≤ D) :
    weightedSum s score B = topCount s score D * B ^ D + lowerSum s score B D := by
  have hterm : ∀ a ∈ s, B ^ score a =
      (if score a = D then B ^ D else 0) +
        (if score a < D then B ^ score a else 0) := by
    intro a ha
    by_cases h : score a = D
    · simp [h]
    · have hlt : score a < D := by have := hscore a ha; omega
      simp [h, hlt]
  have htop : s.sum (fun a => if score a = D then B ^ D else 0) =
      topCount s score D * B ^ D := by
    rw [← Finset.sum_filter]
    simp [topCount]
  have hlow : s.sum (fun a => if score a < D then B ^ score a else 0) =
      lowerSum s score B D := by
    rw [← Finset.sum_filter]
    rfl
  calc
    weightedSum s score B = s.sum (fun a =>
        (if score a = D then B ^ D else 0) +
          (if score a < D then B ^ score a else 0)) := by
      exact Finset.sum_congr rfl hterm
    _ = topCount s score D * B ^ D + lowerSum s score B D := by
      rw [Finset.sum_add_distrib, htop, hlow]

/-- A base exceeding the total assignment count prevents every lower carry. -/
theorem lowerSum_lt (s : Finset α) (score : α → ℕ) (B D : ℕ)
    (hbase : s.card < B) : lowerSum s score B D < B ^ D := by
  have hB : 0 < B := by omega
  cases D with
  | zero => simp [lowerSum]
  | succ d =>
    let low := s.filter (fun a => score a < d + 1)
    have hc : low.card ≤ s.card := by
      apply Finset.card_le_card
      intro a ha
      exact (Finset.mem_filter.mp ha).1
    have hs : lowerSum s score B (d + 1) ≤ low.card * B ^ d := by
      calc
        lowerSum s score B (d + 1) ≤ low.sum (fun _ => B ^ d) := by
          apply Finset.sum_le_sum
          intro a ha
          have hlt := (Finset.mem_filter.mp ha).2
          exact power_mono B (score a) d hB (by omega)
        _ = low.card * B ^ d := by simp
    have hp : 0 < B ^ d := by positivity
    have hcB : low.card < B := lt_of_le_of_lt hc hbase
    have hm : low.card * B ^ d < B ^ (d + 1) := by
      rw [pow_succ]
      nlinarith
    exact lt_of_le_of_lt hs hm

/-- Read the top coefficient with a single integer quotient. -/
theorem top_digit (s : Finset α) (score : α → ℕ) (B D : ℕ)
    (hbase : s.card < B) (hscore : ∀ a ∈ s, score a ≤ D) :
    weightedSum s score B / B ^ D = topCount s score D := by
  have hs := weightedSum_split s score B D hscore
  have hr := lowerSum_lt s score B D hbase
  apply Nat.div_eq_of_lt_le
  · omega
  · nlinarith

/-- If the top coefficient is twice a desired count, divide by twice the place. -/
theorem half_top_digit (s : Finset α) (score : α → ℕ) (B D q : ℕ)
    (hbase : s.card < B) (hscore : ∀ a ∈ s, score a ≤ D)
    (htop : topCount s score D = 2 * q) :
    weightedSum s score B / (2 * B ^ D) = q := by
  have hs := weightedSum_split s score B D hscore
  have hr := lowerSum_lt s score B D hbase
  rw [htop] at hs
  apply Nat.div_eq_of_lt_le
  · nlinarith
  · nlinarith

/-- Parallel replication converts every cut exponent into a base-2 place. -/
theorem replicated_weight (s : Finset α) (score : α → ℕ) (k : ℕ) :
    weightedSum s (fun a => k * score a) 2 =
      weightedSum s score (2 ^ k) := by
  unfold weightedSum
  apply Finset.sum_congr rfl
  intro a _
  exact pow_mul 2 k (score a)

/-- The exact denominator used by the independent-set extraction. -/
theorem binary_half_top_digit (s : Finset α) (score : α → ℕ) (k D q : ℕ)
    (hbase : s.card < 2 ^ k) (hscore : ∀ a ∈ s, score a ≤ D)
    (htop : topCount s score D = 2 * q) :
    weightedSum s (fun a => k * score a) 2 / 2 ^ (k * D + 1) = q := by
  rw [replicated_weight]
  have hden : 2 ^ (k * D + 1) = 2 * (2 ^ k) ^ D := by
    rw [pow_succ, pow_mul]
    omega
  rw [hden]
  exact half_top_digit s score (2 ^ k) D q hbase hscore htop

def cutBit (a b : Bool) : ℕ := if a = b then 0 else 1

def triangleWeight (pivot a b : Bool) : ℕ :=
  cutBit pivot a + cutBit a b + cutBit b pivot

/-- A Boolean triangle has cut weight two unless both endpoints equal its pivot. -/
theorem triangleWeight_formula (pivot a b : Bool) :
    triangleWeight pivot a b = if a = pivot ∧ b = pivot then 0 else 2 := by
  cases pivot <;> cases a <;> cases b <;> decide

theorem triangleWeight_le_two (pivot a b : Bool) :
    triangleWeight pivot a b ≤ 2 := by
  rw [triangleWeight_formula]
  split <;> omega

theorem triangleWeight_eq_two_iff (pivot a b : Bool) :
    triangleWeight pivot a b = 2 ↔ ¬(a = pivot ∧ b = pivot) := by
  rw [triangleWeight_formula]
  split <;> simp_all

/-- Complementing all colors preserves every cut edge. -/
theorem complement_cutBit (a b : Bool) :
    cutBit (!a) (!b) = cutBit a b := by
  cases a <;> cases b <;> decide

end SoftwiredAmplification
