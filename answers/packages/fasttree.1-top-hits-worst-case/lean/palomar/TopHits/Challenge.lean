import Mathlib

namespace TopHits

open scoped BigOperators

abbrev Alignment (n width : ℕ) := Fin n → Fin width → Bool
abbrev Distance (n : ℕ) := Fin n → Fin n → ℝ
abbrev Ranking (n : ℕ) := Fin n → List (Fin n)

noncomputable def mismatch {n width : ℕ} (X : Alignment n width) (i j : Fin n) : ℕ := by
  classical
  exact (Finset.univ.filter fun site => X i site ≠ X j site).card

noncomputable def raw {n width : ℕ} (X : Alignment n width) : Distance n :=
  fun i j => (mismatch X i j : ℝ) / width

noncomputable def out {n : ℕ} (d : Distance n) (i : Fin n) : ℝ :=
  ∑ j, d i j

noncomputable def criterion {n : ℕ} (d : Distance n) (i j : Fin n) : ℝ :=
  ((n : ℝ) - 2) * d i j - out d i - out d j

def Complete {n : ℕ} (order : List (Fin n)) : Prop :=
  order.Perm (List.finRange n)

def Ranked {n : ℕ} (d : Distance n) (ranking : Ranking n) : Prop :=
  ∀ i, Complete (ranking i) ∧
    (ranking i).Pairwise (fun x y => criterion d i x ≤ criterion d i y)

def SeedOrder {n : ℕ} (d : Distance n) (order : List (Fin n)) : Prop :=
  Complete order ∧ order.Pairwise (fun i j => out d i ≤ out d j)

def trueHits {n : ℕ} (ranking : Ranking n) (m : ℕ) (i : Fin n) : List (Fin n) :=
  ((ranking i).filter fun j => decide (i ≠ j)).take m

def transferPrefix {n : ℕ} (ranking : Ranking n) (m : ℕ) (seed : Fin n) : List (Fin n) :=
  (ranking seed).take (2 * m)

def transferred {n : ℕ} (ranking : Ranking n) (m : ℕ) (seed recipient : Fin n) :
    List (Fin n) :=
  ((ranking recipient).filter fun i =>
    decide (i ≠ recipient ∧ i ∈ transferPrefix ranking m seed)).take m

noncomputable def eligible {n : ℕ}
    (d : Distance n) (ranking : Ranking n) (m : ℕ) (alpha : ℝ) (i : Fin n) :
    Finset (Fin n) := by
  classical
  exact (trueHits ranking m i).toFinset.filter
    (fun j => d i j ≤ alpha * d i ((ranking i)[2 * m - 1]?.getD i))

def scanStep {n : ℕ} (neighbors : Fin n → Finset (Fin n))
    (state : Finset (Fin n) × List (Fin n)) (i : Fin n) :
    Finset (Fin n) × List (Fin n) :=
  if i ∈ state.1 then state else (state.1 ∪ insert i (neighbors i), state.2 ++ [i])

def scan {n : ℕ} (neighbors : Fin n → Finset (Fin n)) (order : List (Fin n)) :
    Finset (Fin n) × List (Fin n) :=
  order.foldl (scanStep neighbors) (∅, [])

def countedEvaluations {n : ℕ} (neighbors : Fin n → Finset (Fin n))
    (order : List (Fin n)) (m : ℕ) : ℕ :=
  (order.foldl (fun (state, count) i =>
    let charge := if i ∈ state.1 then 0 else n + 2 * m * (neighbors i \ state.1).card
    (scanStep neighbors state i, count + charge)) ((∅, []), 0)).2

def leafEvaluations (n m scanned : ℕ) : ℕ :=
  n * scanned + 2 * m * (n - scanned)

def Walsh (k : ℕ) : Alignment (2 ^ k) (2 ^ k) :=
  fun i j => decide ((∑ b : Fin k, if i.val.testBit b.val && j.val.testBit b.val then 1 else 0 : ℕ) % 2 = 1)

def missTaxa (m : ℕ) : ℕ := m * m

def missOther (m : ℕ) : ℕ := missTaxa m - m - 2

def missWidth (m : ℕ) : ℕ :=
  2 * (missOther m - 1) + (m + 1) + (m + 2) + missOther m * (4 * missOther m)

def inC (m : ℕ) (i : Fin (missTaxa m)) : Prop :=
  2 ≤ i.val ∧ i.val < m + 2

noncomputable def missDistance (m : ℕ) (i j : Fin (missTaxa m)) : ℕ := by
  classical
  let q := missOther m
  let cut := fun (side : Fin (missTaxa m) → Prop) (weight : ℕ) =>
    if (side i ↔ side j) then 0 else weight
  let pendant := fun x : Fin (missTaxa m) => if m + 2 ≤ x.val then 4 * q else 1
  exact cut (fun x => 1 ≤ x.val ∧ x.val < m + 2) (q - 1) +
    cut (inC m) (q - 1) + cut (fun x => m + 2 ≤ x.val) (m + 1) +
    (if i = j then 0 else pendant i + pendant j)

def missSeed (m : ℕ) (hm : 4 ≤ m) : Fin (missTaxa m) := ⟨0, by unfold missTaxa; exact Nat.mul_pos (by omega) (by omega)⟩

def missRecipient (m : ℕ) (hm : 4 ≤ m) : Fin (missTaxa m) :=
  ⟨1, by
    have h : 2 ≤ m := by omega
    unfold missTaxa
    have hprod : 2 * 2 ≤ m * m := Nat.mul_le_mul h h
    omega⟩

end TopHits

namespace TopHitsChallenge

open TopHits

theorem ordered_cover {n : ℕ} (neighbors : Fin n → Finset (Fin n))
    (order : List (Fin n)) (complete : Complete order) :
    let seeds := (scan neighbors order).2
    ∀ (chosen : List (Fin n)), chosen.Sublist order →
      ((∀ i, i ∉ chosen → ∃ s ∈ chosen, order.idxOf s < order.idxOf i ∧ i ∈ neighbors s) ∧
      (∀ i ∈ chosen, ∀ j ∈ chosen, order.idxOf i < order.idxOf j → j ∉ neighbors i)) ↔
        chosen = seeds := by
  sorry

theorem scan_bounds {n : ℕ} (neighbors : Fin n → Finset (Fin n))
    (order : List (Fin n)) (complete : Complete order)
    (m : ℕ) (degree : ∀ i, (neighbors i).card ≤ m) (noSelf : ∀ i, i ∉ neighbors i) :
    let result := scan neighbors order
    result.1.card = n ∧
    n ≤ (m + 1) * result.2.length ∧ result.2.length ≤ n ∧
    countedEvaluations neighbors order m = leafEvaluations n m result.2.length := by
  sorry

theorem balanced_groups (m : ℕ) (hm : 4 ≤ m) :
    ∃ X : Alignment (m * (m + 1)) (m * (m + 1) + 4 * m),
      (∀ i j, i ≠ j → mismatch X i j =
        if i.val / (m + 1) = j.val / (m + 1) then 2 else 10) ∧
      ∀ ranking order, Ranked (raw X) ranking → Complete order →
        (scan (eligible (raw X) ranking m (3 / 4)) order).2.length = m := by
  sorry

theorem distance_band {n : ℕ} (d : Distance n) (ranking : Ranking n)
    (m : ℕ) (alpha lo hi : ℝ) (nonnegative : 0 ≤ alpha) (ordered : alpha * hi < lo)
    (hiNonnegative : 0 ≤ hi) (diagonal : ∀ i, d i i = 0)
    (range : ∀ i j, i ≠ j → lo ≤ d i j ∧ d i j ≤ hi) :
    ∀ i, eligible d ranking m alpha i = ∅ := by
  sorry

theorem walsh_all_scan (k m : ℕ) (hk : 4 ≤ k) (hm : 4 ≤ m) (enabled : 2 * m < 2 ^ k)
    (alpha : ℝ) (positive : 0 < alpha) (small : alpha < 1) :
    (∀ i j, i ≠ j → mismatch (Walsh k) i j * 2 = 2 ^ k) ∧
    ∀ ranking order, Ranked (raw (Walsh k)) ranking → Complete order →
      let scanned := (scan (eligible (raw (Walsh k)) ranking m alpha) order).2.length
      scanned = 2 ^ k ∧ leafEvaluations (2 ^ k) m scanned * 2 ^ k = (2 ^ k) ^ 3 := by
  sorry

theorem short_all_scan (n m width : ℕ) (hm : 4 ≤ m) (enabled : 2 * m < n)
    (alpha : ℝ) (positive : 0 < alpha) (small : alpha < 1)
    (long : Real.log n ≤ ((1 - alpha) / 8) ^ 2 * width) :
    ∃ X : Alignment n width,
      (∀ i j, i ≠ j → (1 / 2 : ℝ) - (1 - alpha) / 8 ≤ raw X i j ∧
        raw X i j ≤ 1 / 2 + (1 - alpha) / 8) ∧
      ∀ ranking order, Ranked (raw X) ranking → Complete order →
        (scan (eligible (raw X) ranking m alpha) order).2.length = n := by
  sorry

theorem zero_recall (m : ℕ) (hm : 4 ≤ m) :
    ∃ X : Alignment (missTaxa m) (missWidth m),
      (∀ i j, mismatch X i j = missDistance m i j) ∧
      ∀ ranking order, Ranked (raw X) ranking → SeedOrder (raw X) order →
        let a := missSeed m hm
        let b := missRecipient m hm
        (scan (eligible (raw X) ranking m (3 / 4)) order).2.head? = some a ∧
        b ∈ eligible (raw X) ranking m (3 / 4) a ∧
        (∀ j, j ∈ trueHits ranking m b ↔ inC m j) ∧
        (transferred ranking m a b).length = m ∧
        (∀ j ∈ transferred ranking m a b, j ∉ trueHits ranking m b) := by
  sorry

end TopHitsChallenge
