module

public import RowParallel.Defs

open scoped BigOperators

public section

namespace RowParallel

private theorem sum_partitions {k m : ℕ} {A : Type*} [AddCommMonoid A]
    (groups : Fin m → Finset (Fin k)) (partition : ∀ g, ∃! j, g ∈ groups j)
    (value : Fin k → A) : (∑ j, ∑ g ∈ groups j, value g) = ∑ g, value g := by
  classical
  calc
    (∑ j, ∑ g ∈ groups j, value g) =
        ∑ j, ∑ g, if g ∈ groups j then value g else 0 := by
      apply Finset.sum_congr rfl
      intro j _
      rw [← Finset.sum_filter]
      congr 1
      ext g
      simp
    _ = ∑ g, ∑ j, if g ∈ groups j then value g else 0 := Finset.sum_comm
    _ = ∑ g, value g := by
      apply Finset.sum_congr rfl
      intro g _
      obtain ⟨j, hj, unique⟩ := partition g
      rw [Finset.sum_eq_single j]
      · simp [hj]
      · intro i _ hij
        simp [show g ∉ groups i from fun h => hij (unique i h)]
      · simp

/-- The weighted sum and locus count can be reduced independently before division. -/
theorem mean_from_shards {n k m : ℕ} (trees : Fin k → Tree n)
    (groups : Fin m → Finset (Fin k))
    (partition : ∀ g, ∃! j, g ∈ groups j) (x y : Fin n)
    (walkAgrees : ∀ g, visitedDistance (trees g) x y = leafDistance (trees g) x y) :
    finish (∑ j, (shardStat trees (groups j) x y).1)
      (∑ j, (shardStat trees (groups j) x y).2) = exactMean trees x y := by
  simp only [shardStat, walkAgrees, exactMean]
  rw [sum_partitions groups partition, sum_partitions groups partition]

/-- A farthest vertex starts a diameter when the four-point inequality holds. -/
theorem farthest_from_four_point {X : Type*} (d : X → X → ℝ) (x y a b : X)
    (farthest : ∀ z, d x z ≤ d x y) (diameterBound : ∀ u v, d u v ≤ d a b)
    (fourPoint : d x y + d a b ≤ max (d x a + d y b) (d x b + d y a)) :
    d y a = d a b ∨ d y b = d a b := by
  rcases le_total (d x a + d y b) (d x b + d y a) with h | h
  · rw [max_eq_right h] at fourPoint
    exact Or.inl (le_antisymm (diameterBound y a) (by linarith [farthest b]))
  · rw [max_eq_left h] at fourPoint
    exact Or.inr (le_antisymm (diameterBound y b) (by linarith [farthest a]))

private def loadFrom (width bucket : ℕ) : ℕ → List ℕ → ℕ
  | _, [] => 0
  | offset, cost :: costs =>
      (if offset / width = bucket then cost else 0) +
        loadFrom width bucket (offset + cost) costs

private theorem loadFrom_eq (costs : List ℕ) (width bucket offset : ℕ) :
    loadFrom width bucket offset costs = ∑ j : Fin costs.length,
      if (offset + prefixBefore costs j.val) / width = bucket
      then costs[j.val]'j.isLt else 0 := by
  induction costs generalizing offset with
  | nil => simp [loadFrom]
  | cons cost costs ih =>
    rw [loadFrom, ih]
    simp only [List.length_cons, Fin.sum_univ_succ, Fin.val_zero, prefixBefore,
      List.take_zero, List.sum_nil, Nat.add_zero, List.getElem_cons_zero, Fin.val_succ,
      List.take_succ_cons, List.sum_cons, List.getElem_cons_succ, Nat.add_assoc]
    rfl

private theorem loadFrom_zero (costs : List ℕ) (width bucket offset : ℕ)
    (hwidth : 0 < width) (above : (bucket + 1) * width ≤ offset) :
    loadFrom width bucket offset costs = 0 := by
  induction costs generalizing offset with
  | nil => rfl
  | cons cost costs ih =>
    have h := (Nat.le_div_iff_mul_le hwidth).mpr above
    have ne : offset / width ≠ bucket := by omega
    simp [loadFrom, ne, ih (offset + cost) (by omega)]

private theorem loadFrom_window (costs : List ℕ) (width bucket offset maxJob : ℕ)
    (hwidth : 0 < width) (hcost : ∀ t ∈ costs, t ≤ maxJob) :
    loadFrom width bucket offset costs ≤
      (bucket + 1) * width + maxJob - max offset (bucket * width) := by
  induction costs generalizing offset with
  | nil => simp [loadFrom]
  | cons cost costs ih =>
    have costBound := hcost cost List.mem_cons_self
    have tailBound : ∀ t ∈ costs, t ≤ maxJob :=
      fun t ht => hcost t (List.mem_cons_of_mem _ ht)
    rw [loadFrom]
    split
    next inBucket =>
      have lo : bucket * width ≤ offset :=
        (Nat.le_div_iff_mul_le hwidth).mp (by omega)
      have hi : offset < (bucket + 1) * width :=
        (Nat.div_lt_iff_lt_mul hwidth).mp (by omega)
      rw [max_eq_left lo]
      by_cases above : (bucket + 1) * width ≤ offset + cost
      · rw [loadFrom_zero costs width bucket (offset + cost) hwidth above]
        omega
      · have bound := ih (offset + cost) tailBound
        rw [max_eq_left (by omega : bucket * width ≤ offset + cost)] at bound
        omega
    next =>
      simp only [Nat.zero_add]
      exact (ih (offset + cost) tailBound).trans
        (Nat.sub_le_sub_left (max_le_max_right _ (Nat.le_add_right offset cost)) _)

/-- Only the final job in a starting-prefix bucket can extend past its end. -/
theorem bucket_load_bound (costs : List ℕ) (width bucket maxJob : ℕ)
    (hwidth : 0 < width) (hcost : ∀ t ∈ costs, t ≤ maxJob) :
    bucketLoad costs width bucket ≤ width + maxJob := by
  have bound := loadFrom_window costs width bucket 0 maxJob hwidth hcost
  rw [zero_max, Nat.add_mul, Nat.one_mul] at bound
  have remaining : bucket * width + width + maxJob - bucket * width = width + maxJob := by omega
  rw [remaining] at bound
  simpa [loadFrom_eq, bucketLoad] using bound

private theorem ceilDiv_capacity (total processors : ℕ) (hp : 0 < processors) :
    total ≤ ceilDiv total processors * processors := by
  have split := Nat.mod_add_div' (total + processors - 1) processors
  have remainder := Nat.mod_lt (total + processors - 1) hp
  unfold ceilDiv
  omega

/-- Row sharding needs at most one extra partial row per processor. -/
theorem shard_count_bound {n : ℕ} (costs : Fin n → List ℕ)
    (processors : ℕ) (hp : 0 < processors) (hpn : processors ≤ n) :
    (∑ x, groupCount (costs x) (ceilDiv (work costs) processors)) ≤ n + processors := by
  let width := ceilDiv (work costs) processors
  have cap : work costs ≤ width * processors := ceilDiv_capacity _ _ hp
  have pos : 0 < width := by
    by_contra! zero
    have hw : width = 0 := by omega
    rw [hw, Nat.zero_mul] at cap
    have hn : 0 < n := hp.trans_le hpn
    have hwpos : 0 < work costs := by
      unfold work
      exact (Nat.mul_pos hn hn).trans_le (Nat.le_add_right _ _)
    omega
  have groups : (∑ x, (costs x).sum / width) ≤ processors := by
    apply Nat.le_of_mul_le_mul_right _ pos
    rw [Finset.sum_mul, Nat.mul_comm processors width]
    exact (Finset.sum_le_sum fun x _ => Nat.div_mul_le_self (costs x).sum width).trans
      ((Nat.le_add_left _ _ : (∑ x, (costs x).sum) ≤ work costs).trans cap)
  change (∑ x, groupCount (costs x) width) ≤ n + processors
  simpa [groupCount, Finset.sum_add_distrib, Nat.add_comm] using
    Nat.add_le_add_right groups n

private theorem succ_le_two_pow (w : ℕ) : w + 1 ≤ 2 ^ w := by
  induction w with
  | zero => decide
  | succ w ih =>
    rw [pow_succ]
    omega

/-- The processor-count restriction absorbs the per-row scheduling costs. -/
theorem small_tree_time_bound (n total input maxTree processors c : ℕ)
    (hp : 0 < processors) (hpn : processors ≤ n)
    (hn : n * n ≤ total) (hu : input ≤ total) (hs : maxTree ≤ c * n) :
    ceilDiv total processors + n + maxTree + Nat.log2 (1 + input)
      ≤ (c + 5) * ceilDiv total processors := by
  let w := ceilDiv total processors
  have cap : total ≤ w * processors := ceilDiv_capacity _ _ hp
  have size : n ≤ w := Nat.le_of_mul_le_mul_right
    (hn.trans (cap.trans (Nat.mul_le_mul_left _ hpn))) (hp.trans_le hpn)
  have inputBound : input ≤ w * w := hu.trans
    (cap.trans (Nat.mul_le_mul_left _ (hpn.trans size)))
  have powerBound : 1 + input ≤ 2 ^ (2 * w) := by
    calc
      1 + input ≤ 1 + w * w := Nat.add_le_add_left inputBound _
      _ ≤ (w + 1) * (w + 1) := by nlinarith
      _ ≤ (2 ^ w) * (2 ^ w) := Nat.mul_le_mul (succ_le_two_pow w) (succ_le_two_pow w)
      _ = 2 ^ (2 * w) := by rw [two_mul, pow_add]
  have logBound : Nat.log2 (1 + input) ≤ 2 * w := by
    by_contra! tooLarge
    have lower := (Nat.le_log2 (show 1 + input ≠ 0 by omega)).mp
      (show 2 * w + 1 ≤ Nat.log2 (1 + input) by omega)
    rw [pow_succ] at lower
    have positive : 0 < 2 ^ (2 * w) := by positivity
    omega
  have traversal : maxTree ≤ c * w := hs.trans (Nat.mul_le_mul_left _ size)
  change w + n + maxTree + Nat.log2 (1 + input) ≤ (c + 5) * w
  rw [Nat.add_mul]
  omega

end RowParallel
