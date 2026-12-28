import HomologyInstability.Counting

namespace HomologyInstability

open Finset
open scoped BigOperators

lemma diagonal_pair_cost {k n q : ℕ} (hk : 0 < k) (i j : Fin k) (hij : i ≤ j) :
    pairCost ((diagonalAlignment hk n q).cell i)
      ((diagonalAlignment hk n q).cell j) = q * (j.val - i.val) := by
  classical
  have hi : i.val ≤ j.val := hij
  have hj : j.val ≤ k - 1 := by omega
  have hqij := Nat.mul_le_mul_left q hi
  have hqj := Nat.mul_le_mul_left q hj
  have he : (univ.filter fun p : Fin (wordLength k n q) =>
      some (word k n q i p) ≠ some (word k n q j p)) =
      univ.filter (fun p => n + q * i.val ≤ p.val ∧ p.val < n + q * j.val) := by
    ext p
    simp only [mem_filter, mem_univ, true_and, ne_eq, Option.some.injEq, word]
    split_ifs <;> simp_all <;> omega
  change (univ.filter fun p : Fin (wordLength k n q) =>
    some (word k n q i p) ≠ some (word k n q j p)).card = _
  rw [he, interval_card _ _ _ (by omega) (by unfold wordLength; omega)]
  have hd : q * j.val = q * i.val + q * (j.val - i.val) := by
    rw [← Nat.mul_add]
    congr 1
    omega
  omega

theorem diagonal_cost {k : ℕ} (hk : 0 < k) (n q : ℕ) :
    spCost (diagonalAlignment hk n q) = optimumCost k q := by
  classical
  unfold spCost optimumCost spread
  rw [mul_sum]
  exact sum_congr rfl (fun p _ => diagonal_pair_cost hk _ _ (le_of_lt p.property))

lemma shifted_boundary {k n q : ℕ} (hq : 0 < q) (i : Fin k) :
    n + q * i.val + (k - 1 - i.val) = n + (k - 1) + (q - 1) * i.val := by
  have hi : i.val ≤ k - 1 := by omega
  have ho : i.val + (k - 1 - i.val) = k - 1 := by omega
  have hq' : q = (q - 1) + 1 := by omega
  have hm := congrArg (fun a : ℕ => a * i.val) hq'
  simp only [Nat.add_mul, Nat.one_mul] at hm
  omega

lemma shifted_bad_iff {k n q : ℕ} (hn : k - 1 ≤ n) (hq : 0 < q)
    (i j : Fin k) (hij : i ≤ j)
    (c : Fin (wordLength k n q + (k - 1))) :
    shiftedCell k n q i c ≠ shiftedCell k n q j c ↔
      (k - 1 - j.val ≤ c.val ∧ c.val < k - 1 - i.val) ∨
      (n + (k - 1) + (q - 1) * i.val ≤ c.val ∧
        c.val < n + (k - 1) + (q - 1) * j.val) ∨
      (wordLength k n q + (k - 1 - j.val) ≤ c.val ∧
        c.val < wordLength k n q + (k - 1 - i.val)) := by
  have hi : i.val ≤ j.val := hij
  have hKi : i.val ≤ k - 1 := by omega
  have hKj : j.val ≤ k - 1 := by omega
  have hqij := Nat.mul_le_mul_left (q - 1) hi
  have hqK := Nat.mul_le_mul_left (q - 1) hKj
  have hqK' : q * (k - 1) = (q - 1) * (k - 1) + (k - 1) := by
    have h : q = (q - 1) + 1 := by omega
    have hm := congrArg (fun a : ℕ => a * (k - 1)) h
    simpa only [Nat.add_mul, Nat.one_mul] using hm
  unfold shiftedCell
  rw [shifted_boundary hq i, shifted_boundary hq j]
  unfold wordLength at *
  split_ifs <;> simp_all <;> omega

theorem shifted_pair_cost {k n q : ℕ} (hk : 0 < k) (hn : k - 1 ≤ n)
    (hq : 0 < q) (i j : Fin k) (hij : i ≤ j) :
    pairCost ((shiftedAlignment (q := q) hk hn).cell i)
      ((shiftedAlignment (q := q) hk hn).cell j) = (q + 1) * (j.val - i.val) := by
  classical
  let W := wordLength k n q + (k - 1)
  let B₁ : Finset (Fin W) := univ.filter fun c =>
    k - 1 - j.val ≤ c.val ∧ c.val < k - 1 - i.val
  let B₂ : Finset (Fin W) := univ.filter fun c =>
    n + (k - 1) + (q - 1) * i.val ≤ c.val ∧
      c.val < n + (k - 1) + (q - 1) * j.val
  let B₃ : Finset (Fin W) := univ.filter fun c =>
    wordLength k n q + (k - 1 - j.val) ≤ c.val ∧
      c.val < wordLength k n q + (k - 1 - i.val)
  have hi : i.val ≤ j.val := hij
  have hKi : i.val ≤ k - 1 := by omega
  have hKj : j.val ≤ k - 1 := by omega
  have hqij := Nat.mul_le_mul_left (q - 1) hi
  have hqK := Nat.mul_le_mul_left (q - 1) hKj
  have hqK' : q * (k - 1) = (q - 1) * (k - 1) + (k - 1) := by
    have h : q = (q - 1) + 1 := by omega
    have hm := congrArg (fun a : ℕ => a * (k - 1)) h
    simpa only [Nat.add_mul, Nat.one_mul] using hm
  have hd : (q - 1) * j.val =
      (q - 1) * i.val + (q - 1) * (j.val - i.val) := by
    rw [← Nat.mul_add]
    congr 1
    omega
  have he : (univ.filter fun c : Fin W =>
      shiftedCell k n q i c ≠ shiftedCell k n q j c) = B₁ ∪ B₂ ∪ B₃ := by
    ext c
    simp only [mem_filter, mem_univ, true_and, mem_union, B₁, B₂, B₃]
    rw [shifted_bad_iff hn hq i j hij c]
    tauto
  have h₁₂ : Disjoint B₁ B₂ := by
    rw [disjoint_left]
    intro c h₁ h₂
    simp only [B₁, B₂, mem_filter, mem_univ, true_and] at h₁ h₂
    omega
  have h₁₃ : Disjoint B₁ B₃ := by
    rw [disjoint_left]
    intro c h₁ h₃
    simp only [B₁, B₃, mem_filter, mem_univ, true_and] at h₁ h₃
    unfold wordLength at *
    omega
  have h₂₃ : Disjoint B₂ B₃ := by
    rw [disjoint_left]
    intro c h₂ h₃
    simp only [B₂, B₃, mem_filter, mem_univ, true_and] at h₂ h₃
    unfold wordLength at *
    omega
  have hc₁ : B₁.card = j.val - i.val := by
    dsimp [B₁]
    rw [interval_card W _ _ (by omega) (by dsimp [W, wordLength]; omega)]
    omega
  have hc₂ : B₂.card = (q - 1) * (j.val - i.val) := by
    dsimp [B₂]
    rw [interval_card W _ _ (by omega) (by dsimp [W, wordLength]; omega)]
    omega
  have hc₃ : B₃.card = j.val - i.val := by
    dsimp [B₃]
    rw [interval_card W _ _ (by omega) (by dsimp [W, wordLength]; omega)]
    omega
  change (univ.filter fun c : Fin W =>
    shiftedCell k n q i c ≠ shiftedCell k n q j c).card = _
  rw [he, card_union_of_disjoint (disjoint_union_left.mpr ⟨h₁₃, h₂₃⟩),
    card_union_of_disjoint h₁₂, hc₁, hc₂, hc₃]
  have hq' : q + 1 = (q - 1) + 2 := by omega
  rw [hq']
  ring

theorem shifted_cost {k n q : ℕ} (hk : 0 < k) (hn : k - 1 ≤ n) (hq : 0 < q) :
    spCost (shiftedAlignment (q := q) hk hn) = (q + 1) * spread k := by
  classical
  unfold spCost spread
  rw [mul_sum]
  exact sum_congr rfl (fun p _ => shifted_pair_cost hk hn hq _ _ (le_of_lt p.property))

theorem shifted_retained_iff {k n q : ℕ} (hk : 0 < k) (hn : k - 1 ≤ n)
    (i j : Fin k) (hij : i ≠ j) (p : Fin (wordLength k n q)) :
    Homologous (shiftedAlignment hk hn) i j p p ↔ False := by
  have hv : i.val ≠ j.val := fun h => hij (Fin.ext h)
  have hi : i.val ≤ k - 1 := by omega
  have hj : j.val ≤ k - 1 := by omega
  change (⟨shiftedPosition k n q i p, _⟩ : Fin _) =
    ⟨shiftedPosition k n q j p, _⟩ ↔ False
  simp only [Fin.mk.injEq, shiftedPosition, iff_false]
  intro h
  have hoff := Nat.add_left_cancel h
  have hi' := Nat.sub_add_cancel hi
  have hj' := Nat.sub_add_cancel hj
  exact hv (by omega)

lemma shifted_retained_card {k n q : ℕ} (hk : 0 < k) (hn : k - 1 ≤ n)
    (p : RowPair k) :
    (univ.filter fun r : Fin (wordLength k n q) =>
      Homologous (shiftedAlignment hk hn) p.val.1 p.val.2 r r).card = 0 := by
  classical
  have he : (univ.filter fun r : Fin (wordLength k n q) =>
      Homologous (shiftedAlignment hk hn) p.val.1 p.val.2 r r) = ∅ := by
    ext r
    simp [shifted_retained_iff hk hn _ _ (ne_of_lt p.property)]
  rw [he]
  rfl

theorem shifted_retained {k n q : ℕ} (hk : 0 < k) (hn : k - 1 ≤ n) :
    retainedPairs (shiftedAlignment (q := q) hk hn) = 0 := by
  classical
  unfold retainedPairs
  exact Finset.sum_eq_zero fun p _ => shifted_retained_card (q := q) hk hn p

theorem shifted_lost {k n q : ℕ} (hk : 0 < k) (hn : k - 1 ≤ n) :
    lostPairs (shiftedAlignment (q := q) hk hn) = referencePairs k n q := by
  rw [lostPairs, shifted_retained, Nat.sub_zero]

theorem spread_positive {k : ℕ} (hk : 2 ≤ k) : 0 < spread k := by
  classical
  let p : RowPair k := ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by change (0 : ℕ) < 1; omega⟩
  have h := single_le_sum (fun r (_ : r ∈ (univ : Finset (RowPair k))) =>
    Nat.zero_le (r.val.2.val - r.val.1.val)) (mem_univ p)
  have hh : 1 ≤ spread k := by simpa [spread, p] using h
  omega

theorem row_pair_card_positive {k : ℕ} (hk : 2 ≤ k) :
    0 < Fintype.card (RowPair k) := by
  apply Fintype.card_pos_iff.mpr
  exact ⟨⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by change (0 : ℕ) < 1; omega⟩⟩

end HomologyInstability
