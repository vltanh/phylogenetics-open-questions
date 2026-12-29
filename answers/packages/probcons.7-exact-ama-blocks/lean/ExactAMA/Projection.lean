module

public import ExactAMA.Defs

@[expose] public section

set_option autoImplicit false

namespace ExactAMAChallenge

open scoped BigOperators
open ExactAMA

private theorem project_columns {R : Type} (block : R → ℕ) (b : ℕ)
    (a : Alignment R) (c : List R) :
    c ∈ project block b a ↔
      ∃ d ∈ a, d.filter (fun r => block r == b) = c ∧ c ≠ [] := by
  simp [project, List.mem_filter, List.mem_map, and_left_comm, and_comm]

/-- Projection and concatenation keep exactly the pairs whose residues share a block. -/
theorem paired_after_concat {R : Type} (block : R → ℕ) (count : ℕ)
    (a : Alignment R) (u v : R) (h : ∀ r, block r < count) :
    paired (splitThenConcatenate block count a) u v ↔
      paired a u v ∧ block u = block v := by
  constructor
  · rintro ⟨c, hc, hu, hv⟩
    obtain ⟨b, _, hc⟩ := List.mem_flatMap.mp hc
    obtain ⟨d, hd, rfl, _⟩ := (project_columns block b a c).1 hc
    obtain ⟨hu, hbu⟩ := List.mem_filter.mp hu
    obtain ⟨hv, hbv⟩ := List.mem_filter.mp hv
    exact ⟨⟨d, hd, hu, hv⟩, (beq_iff_eq.mp hbu).trans (beq_iff_eq.mp hbv).symm⟩
  · rintro ⟨⟨d, hd, hu, hv⟩, hsame⟩
    let c := d.filter (fun r => block r == block u)
    have hcu : u ∈ c := List.mem_filter.mpr ⟨hu, by simp⟩
    have hcv : v ∈ c := List.mem_filter.mpr ⟨hv, by simp [hsame]⟩
    have hne : c ≠ [] := fun he => by simp [he] at hcu
    exact ⟨c, List.mem_flatMap.mpr
      ⟨block u, List.mem_range.mpr (h u), (project_columns block _ a c).2 ⟨d, hd, rfl, hne⟩⟩,
      hcu, hcv⟩

private theorem project_flatten {R : Type} (block : R → ℕ) (b : ℕ) (a : Alignment R) :
    (project block b a).flatten = a.flatten.filter (fun r => block r == b) := by
  induction a with
  | nil => rfl
  | cons c cs ih =>
    unfold project at ih ⊢
    cases h : c.filter (fun r => block r == b) with
    | nil => simp [List.filter_append, h, ih]
    | cons r rs => simp [List.filter_append, h, ih]

private theorem rowOf_project {R : Type} (row block : R → ℕ) (i b : ℕ) (a : Alignment R) :
    rowOf row i (project block b a) = (rowOf row i a).filter (fun r => block r == b) := by
  simp only [rowOf, project_flatten, List.filter_filter]
  congr 1
  funext r
  rw [Bool.and_comm]

private theorem rowOf_flatMap {R : Type} (row : R → ℕ) (i : ℕ)
    (family : ℕ → Alignment R) (bs : List ℕ) :
    rowOf row i (bs.flatMap family) = bs.flatMap (fun b => rowOf row i (family b)) := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.flatMap_cons]
    have ha (x y : Alignment R) : rowOf row i (x ++ y) = rowOf row i x ++ rowOf row i y := by
      simp [rowOf, List.filter_append]
    rw [ha, ih]

private theorem filter_to_last {R : Type} {block : R → ℕ} {k : ℕ} {l : List R}
    (hr : (l.map block).Pairwise (· ≤ ·)) (h : ∀ r ∈ l, block r ≤ k) :
    l.filter (fun r => decide (block r < k)) ++ l.filter (fun r => block r == k) = l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons, List.pairwise_cons] at hr
    have hx := h x (by simp)
    have ht (r : R) (hm : r ∈ xs) := h r (List.mem_cons_of_mem x hm)
    by_cases hlt : block x < k
    · have hn : block x ≠ k := Nat.ne_of_lt hlt
      simp [hlt, hn, ih hr.2 ht]
    · have he : block x = k := by omega
      have hrest (r : R) (hm : r ∈ xs) : block r = k := by
        have hl := hr.1 (block r) (List.mem_map_of_mem hm)
        have hu := ht r hm
        omega
      have hn : xs.filter (fun r => decide (block r < k)) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro r hm
        simp [hrest r hm]
      have hf : xs.filter (fun r => block r == k) = xs :=
        List.filter_eq_self.mpr (fun r hm => by simp [hrest r hm])
      simp [he, hn, hf]

private theorem block_sort_eq {R : Type} (block : R → ℕ) (l : List R) (count : ℕ)
    (hr : (l.map block).Pairwise (· ≤ ·)) (h : ∀ r ∈ l, block r < count) :
    (List.range count).flatMap (fun b => l.filter (fun r => block r == b)) = l := by
  induction count generalizing l with
  | zero =>
    cases l with
    | nil => rfl
    | cons x xs => exact (Nat.not_lt_zero _ (h x (by simp))).elim
  | succ k ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    let below := l.filter (fun r => decide (block r < k))
    have hp : (below.map block).Pairwise (· ≤ ·) :=
      hr.sublist (List.filter_sublist.map _)
    have hb : ∀ r ∈ below, block r < k :=
      fun r hm => of_decide_eq_true (List.mem_filter.mp hm).2
    have he (b : ℕ) (hm : b ∈ List.range k) :
        l.filter (fun r => block r == b) = below.filter (fun r => block r == b) := by
      have hk := List.mem_range.mp hm
      change _ = (l.filter (fun r => decide (block r < k))).filter _
      rw [List.filter_filter]
      congr 1
      funext r
      by_cases hs : block r = b
      · simp [hs, hk]
      · simp [hs]
    rw [List.flatMap_congr he, ih below hp hb]
    exact filter_to_last hr (fun r hm => Nat.le_of_lt_succ (h r hm))

/-- A weakly increasing block rank lets projections concatenate in the original row order. -/
theorem concat_preserves_order {R : Type} (row block : R → ℕ) (count : ℕ)
    (input : ℕ → List R) (a : Alignment R) (h : ∀ r, block r < count)
    (ha : valid row input a) (hr : ∀ i, ((input i).map block).Pairwise (· ≤ ·)) :
    valid row input (splitThenConcatenate block count a) := by
  refine ⟨?_, ?_⟩
  · intro i
    simp only [splitThenConcatenate, rowOf_flatMap, rowOf_project, ha.1 i]
    exact block_sort_eq block (input i) count (hr i) (fun r _ => h r)
  · intro c hc
    obtain ⟨b, _, hc⟩ := List.mem_flatMap.mp hc
    obtain ⟨d, hd, rfl, hn⟩ := (project_columns block b a c).1 hc
    exact ⟨hn, (ha.2 d hd).2.sublist (List.filter_sublist.map _)⟩

/-- Removing matches of nonpositive increment weakly increases the score. -/
theorem split_score_ge {R : Type} [Fintype R] (row block : R → ℕ)
    (count : ℕ) (w : R → R → ℝ) (a : Alignment R)
    (h : ∀ r, block r < count)
    (hw : ∀ u v, row u < row v → block u ≠ block v → w u v ≤ 0) :
    matchScore row w a ≤ matchScore row w (splitThenConcatenate block count a) := by
  classical
  unfold matchScore
  apply Finset.sum_le_sum
  intro u _
  apply Finset.sum_le_sum
  intro v _
  rw [paired_after_concat block count a u v h]
  by_cases hr : row u < row v <;> by_cases hp : paired a u v <;>
    by_cases hb : block u = block v <;> simp [hr, hp, hb, hw]

private theorem support_of_block_valid {R : Type} {row block : R → ℕ} {b : ℕ}
    {input : ℕ → List R} {a : Alignment R}
    (ha : valid row (fun i => (input i).filter (fun r => block r == b)) a)
    {col : List R} {u : R} (hc : col ∈ a) (hu : u ∈ col) : block u = b := by
  have hr : u ∈ rowOf row (row u) a :=
    List.mem_filter.mpr ⟨List.mem_flatten.mpr ⟨col, hc, hu⟩, beq_self_eq_true _⟩
  rw [ha.1] at hr
  exact beq_iff_eq.mp (List.mem_filter.mp hr).2

private theorem score_of_block_family {R : Type} [Fintype R] (row block : R → ℕ)
    (count : ℕ) (input : ℕ → List R) (w : R → R → ℝ) (family : ℕ → Alignment R)
    (h : ∀ r, block r < count)
    (hf : ∀ b < count, valid row (fun i => (input i).filter (fun r => block r == b)) (family b)) :
    matchScore row w ((List.range count).flatMap family) =
      ∑ b ∈ Finset.range count, matchScore row w (family b) := by
  classical
  have hpair (u v : R) :
      paired ((List.range count).flatMap family) u v ↔
        ∃ b < count, paired (family b) u v := by
    constructor
    · rintro ⟨c, hc, hu, hv⟩
      obtain ⟨b, hb, hc⟩ := List.mem_flatMap.mp hc
      exact ⟨b, List.mem_range.mp hb, c, hc, hu, hv⟩
    · rintro ⟨b, hb, c, hc, hu, hv⟩
      exact ⟨c, List.mem_flatMap.mpr ⟨b, List.mem_range.mpr hb, hc⟩, hu, hv⟩
  have hone {b : ℕ} {u v : R} (hb : b < count) (hp : paired (family b) u v) : block u = b := by
    obtain ⟨c, hc, hu, _⟩ := hp
    exact support_of_block_valid (hf b hb) hc hu
  unfold matchScore
  rw [Finset.sum_comm (s := Finset.range count)]
  apply Finset.sum_congr rfl
  intro u _
  rw [Finset.sum_comm (s := Finset.range count)]
  apply Finset.sum_congr rfl
  intro v _
  rw [Finset.sum_eq_single (block u)]
  · have he : paired ((List.range count).flatMap family) u v ↔ paired (family (block u)) u v := by
      rw [hpair]
      exact ⟨fun ⟨b, hb, hp⟩ => (hone hb hp).symm ▸ hp, fun hp => ⟨block u, h u, hp⟩⟩
    rw [he]
  · intro b hb hn
    have hh : ¬ paired (family b) u v := fun hp => hn (hone (Finset.mem_range.mp hb) hp).symm
    simp [hh]
  · intro hn
    exact (hn (Finset.mem_range.mpr (h u))).elim

private theorem valid_projection {R : Type} (row block : R → ℕ) (input : ℕ → List R)
    (b : ℕ) (a : Alignment R) (ha : valid row input a) :
    valid row (fun i => (input i).filter (fun r => block r == b)) (project block b a) := by
  refine ⟨fun i => by rw [rowOf_project, ha.1 i], ?_⟩
  intro c hc
  obtain ⟨d, hd, rfl, hn⟩ := (project_columns block b a c).1 hc
  exact ⟨hn, (ha.2 d hd).2.sublist (List.filter_sublist.map _)⟩

/-- Independent optima on ordered blocks with nonpositive cross-block weights concatenate optimally. -/
theorem block_optimum {R : Type} [Fintype R] (row block : R → ℕ) (count : ℕ)
    (input : ℕ → List R) (w : R → R → ℝ) (family : ℕ → Alignment R)
    (h : ∀ r, block r < count) (hr : ∀ i, ((input i).map block).Pairwise (· ≤ ·))
    (hw : ∀ u v, row u < row v → block u ≠ block v → w u v ≤ 0)
    (hf : ∀ b < count, valid row (fun i => (input i).filter (fun r => block r == b)) (family b))
    (hopt : ∀ b < count, ∀ a, valid row (fun i => (input i).filter (fun r => block r == b)) a →
      matchScore row w a ≤ matchScore row w (family b)) :
    let best := (List.range count).flatMap family
    valid row input best ∧ ∀ a, valid row input a → matchScore row w a ≤ matchScore row w best := by
  dsimp only
  constructor
  · constructor
    · intro i
      rw [rowOf_flatMap]
      rw [List.flatMap_congr (g := fun b => (input i).filter (fun r => block r == b))
        (fun b hb => (hf b (List.mem_range.mp hb)).1 i)]
      exact block_sort_eq block _ count (hr i) (fun r _ => h r)
    · intro col hc
      obtain ⟨b, hb, hc⟩ := List.mem_flatMap.mp hc
      exact (hf b (List.mem_range.mp hb)).2 col hc
  · intro a ha
    calc
      matchScore row w a ≤ matchScore row w (splitThenConcatenate block count a) :=
        split_score_ge row block count w a h hw
      _ = ∑ b ∈ Finset.range count, matchScore row w (project block b a) :=
        score_of_block_family row block count input w (fun b => project block b a) h
          (fun b _ => valid_projection row block input b a ha)
      _ ≤ ∑ b ∈ Finset.range count, matchScore row w (family b) :=
        Finset.sum_le_sum (fun b hb => hopt b (Finset.mem_range.mp hb) _ (valid_projection row block input b a ha))
      _ = _ := (score_of_block_family row block count input w family h hf).symm

end ExactAMAChallenge
