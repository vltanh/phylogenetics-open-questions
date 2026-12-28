module
public import GapJoin.Join
public import Mathlib.Data.Finset.Sort
public section
namespace GapJoin

/-- Compacting observed ages into ranks preserves and reflects every strict comparison. -/
theorem compress {I} (ids : List I) (f : I → Nat) :
    ∃ rank : Nat → Nat, (∀ i ∈ ids, rank (f i) < ids.length) ∧
      ∀ i ∈ ids, ∀ j ∈ ids, rank (f i) < rank (f j) ↔ f i < f j := by
  classical
  let levels := (ids.map f).toFinset
  let iso := levels.orderIsoOfFin rfl
  let rank (n : Nat) := if hn : n ∈ levels then (iso.symm ⟨n,hn⟩).val else 0
  have mem (i : I) (hi : i ∈ ids) : f i ∈ levels := List.mem_toFinset.mpr (List.mem_map_of_mem hi)
  refine ⟨rank, ?_, ?_⟩
  · intro i hi
    simp only [rank, dite_eq_left (mem i hi)]
    apply Nat.lt_of_lt_of_le (iso.symm ⟨f i,mem i hi⟩).isLt
    simpa [levels] using (List.toFinset_card_le (ids.map f))
  · intro i hi j hj
    simp only [rank, dite_eq_left (mem i hi), dite_eq_left (mem j hj)]
    exact iso.symm.lt_iff_lt

/-- A compressed, executable profile join computes exactly the saved projected gap openings. -/
theorem gap_join {I} (p s : List (Col I)) (xs ys : List I) (rank : Nat → Nat)
    (weights : I → Nat) (depth : Nat)
    (hr : ∀ i ∈ xs++ys, ∀ j ∈ xs++ys, rank (age p.reverse i) < rank (age p.reverse j) ↔
      age p.reverse i < age p.reverse j)
    (hb : ∀ i ∈ xs++ys, rank (age p.reverse i) < 2^depth) :
    gapTotal xs ys weights (p++s) +
      (join depth (xs.map (profile rank p s weights)) (ys.map (profile rank p s weights))).1 =
    gapTotal xs ys weights p + gapTotal xs ys weights s := by
  let row := profile rank p s weights
  have bound (rs : List I) (sub : ∀ i ∈ rs, i ∈ xs++ys) : bounded 0 (2^depth) (rs.map row) := by
    intro r hr'
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hr'
    exact ⟨Nat.zero_le _, hb _ (sub _ hi)⟩
  have left (i : I) (hi : i ∈ xs) : i ∈ xs++ys := List.mem_append_left _ hi
  have right (i : I) (hi : i ∈ ys) : i ∈ xs++ys := List.mem_append_right _ hi
  have correct := (join_spec depth _ _ (bound _ left) (bound _ right)).1
  have eqDom (i j : I) (hi : i ∈ xs++ys) (hj : j ∈ xs++ys) :
      domCost (row i) (row j) = domCost (profile id p s weights i) (profile id p s weights j) := by
    by_cases a : age p.reverse i < age p.reverse j
    · have b := (hr _ hi _ hj).mpr a
      by_cases t : age s i < age s j <;> simp [row, profile, domCost, a, b, rightCost, t]
    · have b := mt (hr _ hi _ hj).mp a
      simp [row, profile, domCost, a, b]
  change _ + (join depth (xs.map row) (ys.map row)).1 = _
  rw [correct, pairs_map]
  unfold gapTotal
  rw [← pairs_add, ← pairs_add]
  apply pairs_congr
  intro i hi j hj
  rw [eqDom i j (left _ hi) (right _ hj), eqDom j i (right _ hj) (left _ hi)]
  exact pair_join p s weights i j

/-- Explicit logarithmic-depth work bound for compressed ranks. -/
theorem rank_work (xs ys : List Row) (n : Nat) (hn : n = xs.length + ys.length)
    (hx : bounded 0 n xs) (hy : bounded 0 n ys) :
    (join (Nat.log 2 n + 1) xs ys).2 + 2 ≤
      4*(Nat.log 2 n + 1)*n + 8*(max 1 n) := by
  have upper := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
  have wider (rs : List Row) (h : bounded 0 n rs) : bounded 0 (2^(Nat.log 2 n + 1)) rs := by
    intro r hr
    exact ⟨Nat.zero_le _, Nat.lt_trans (h r hr).2 upper⟩
  have hw := (join_spec _ _ _ (wider xs hx) (wider ys hy)).2
  rw [← hn] at hw
  have small : 2^(Nat.log 2 n) ≤ max 1 n := by
    rcases Nat.eq_zero_or_pos n with rfl | pos
    · decide
    · exact (Nat.pow_log_le_self 2 pos.ne').trans (Nat.le_max_right _ _)
  simp only [pow_succ] at hw
  omega

end GapJoin
