import NormalizedSP.RowConversion
import NormalizedSP.WeightedBand

namespace NormalizedSP

/-- The band restriction is eliminated from the conclusion: this is ordinary
    unrestricted weighted SP-Hamming alignment on the supplied input words. -/
theorem normalized_weighted_decision {A : Type*} [DecidableEq A] {q : ℕ}
    (weights : Fin q → ℕ) (words : Fin q → List A)
    (hw : ∀ i, 0 < weights i) (hm : 2 ≤ totalWeight weights) (K : ℕ) :
    bellman (latticeProblem weights words (inBand (K / (totalWeight weights - 1))))
        (K + 1) (∑ i, (words i).length) (fun _ => 0) ≤ K ↔
      ∃ cs : List (Fin q → Option A),
        IsColumnAlignment words cs ∧ columnsWeight weights cs ≤ K := by
  rw [banded_alignment_decision]
  constructor
  · rintro ⟨cs, ha, _, hc⟩
    exact ⟨cs, ha, hc⟩
  · rintro ⟨cs, ha, hc⟩
    exact ⟨cs, ha, weighted_alignment_band weights hw K hm cs hc, hc⟩

theorem chosen_get {R : Type*} {groups : List (List R)} {ys : List (ℕ × R)}
    (h : Chosen groups ys) (i : Fin ys.length) :
    (ys.get i).1 = (groups.get ⟨i.val, by simpa [chosen_length h] using i.isLt⟩).length ∧
      (ys.get i).2 ∈ groups.get ⟨i.val, by simpa [chosen_length h] using i.isLt⟩ := by
  induction h with
  | nil => exact Fin.elim0 i
  | @cons g z gs zs hz ht ih =>
      rcases i with ⟨i, hi⟩
      cases i with
      | zero => simpa using hz
      | succ i =>
          have hi' : i < zs.length := by simpa using hi
          simpa using ih ⟨i, hi'⟩

/-- Concrete input copies. Different copies may have entirely different gap placements. -/
def copyGroups {A : Type*} {q n : ℕ} (weights : Fin q → ℕ)
    (rows : (i : Fin q) → Fin (weights i) → Fin n → Option A) :
    List (List (Fin n → Option A)) := List.ofFn fun i => List.ofFn (rows i)

def OriginalFeasible {A : Type*} [DecidableEq A] {q : ℕ}
    (weights : Fin q → ℕ) (words : Fin q → List A) (K : ℕ) : Prop :=
  ∃ n, ∃ rows : (i : Fin q) → Fin (weights i) → Fin n → Option A,
    (∀ i j, decodeRow (rows i j) = words i) ∧
      pairCost hamming (copyGroups weights rows).flatten ≤ K

theorem expand_eq_flatten {R : Type*} (ys : List (ℕ × R)) :
    expand ys = (ys.map fun z => List.replicate z.1 z.2).flatten := by
  induction ys with
  | nil => rfl
  | cons z zs ih => rcases z with ⟨w, x⟩; simp [expand, ih]

theorem constant_copy_expansion {A : Type*} {q n : ℕ}
    (weights : Fin q → ℕ) (rows : Fin q → Fin n → Option A) :
    (copyGroups weights (fun i _ => rows i)).flatten =
      expand (List.ofFn fun i => (weights i, rows i)) := by
  simp [copyGroups, expand_eq_flatten, List.map_ofFn, List.ofFn_const]

theorem copy_groups_positive {A : Type*} {q n : ℕ}
    (weights : Fin q → ℕ) (hw : ∀ i, 0 < weights i)
    (rows : (i : Fin q) → Fin (weights i) → Fin n → Option A) :
    ∀ g ∈ copyGroups weights rows, g ≠ [] := by
  intro g hg
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hg
  intro hnil
  have hlen := congrArg List.length hnil
  simp only [List.length_ofFn, List.length_nil] at hlen
  exact (Nat.ne_of_gt (hw i)) hlen

/-- Extract one padded representative per concrete input class, in the input order. -/
theorem copy_representatives {A : Type*} [DecidableEq A] {q n : ℕ}
    (weights : Fin q → ℕ) (words : Fin q → List A)
    (hw : ∀ i, 0 < weights i)
    (rows : (i : Fin q) → Fin (weights i) → Fin n → Option A)
    (hwords : ∀ i j, decodeRow (rows i j) = words i) :
    ∃ reps : Fin q → Fin n → Option A,
      (∀ i, decodeRow (reps i) = words i) ∧
      weightedCost hamming (List.ofFn fun i => (weights i, reps i)) ≤
        pairCost hamming (copyGroups weights rows).flatten := by
  have hsame : ∀ g ∈ copyGroups weights rows, ∀ x ∈ g, ∀ y ∈ g,
      decodeRow x = decodeRow y := by
    intro g hg x hx y hy
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hg
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hx
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hy
    rw [hwords i j, hwords i k]
  obtain ⟨ys, hc, _, hcost⟩ := compress_alignment (copyGroups weights rows)
    (copy_groups_positive weights hw rows) hsame
  have hlen : ys.length = q := by simpa [copyGroups] using chosen_length hc
  let at : Fin q → Fin ys.length := fun i => ⟨i.val, by simpa [hlen] using i.isLt⟩
  let reps : Fin q → Fin n → Option A := fun i => (ys.get (at i)).2
  have hpoint (i : Fin q) : (ys.get (at i)).1 = weights i ∧
      reps i ∈ List.ofFn (rows i) := by
    simpa [copyGroups, at, reps] using chosen_get hc (at i)
  have he : List.ofFn (fun i => (weights i, reps i)) = ys := by
    calc
      List.ofFn (fun i => (weights i, reps i)) =
          List.ofFn (fun i : Fin q => ys.get (at i)) := by
        congr 1
        funext i
        exact Prod.ext (hpoint i).1.symm rfl
      _ = ys := by
        simpa [at] using (List.ofFn_congr hlen ys.get).symm.trans (List.ofFn_get ys)
  refine ⟨reps, ?_, ?_⟩
  · intro i
    obtain ⟨j, hj⟩ := List.mem_ofFn.mp (hpoint i).2
    rw [← hj]
    exact hwords i j
  · simpa only [he] using hcost

theorem columns_original_feasible {A : Type*} [DecidableEq A] {q : ℕ}
    (weights : Fin q → ℕ) (words : Fin q → List A) (K : ℕ)
    (cs : List (Fin q → Option A)) (ha : IsColumnAlignment words cs)
    (hc : columnsWeight weights cs ≤ K) : OriginalFeasible weights words K := by
  let rows : Fin q → Fin cs.length → Option A := fun i j => (cs.get j) i
  have he : rowsToColumns rows = cs := by
    change List.ofFn (fun j => fun i => (cs.get j) i) = cs
    exact List.ofFn_get cs
  have hw (i : Fin q) : decodeRow (rows i) = words i := by
    rw [← rows_to_columns_spell rows i, he]
    exact ha.2 i
  refine ⟨cs.length, (fun i _ => rows i), (fun i _ => hw i), ?_⟩
  rw [constant_copy_expansion, weighted_expansion hamming hamming_zero,
    ← rows_to_columns_cost, he]
  exact hc

/-- End-to-end correctness on all original copies, without synchronized-row,
    banded-path, or representation-conversion assumptions. -/
theorem normalized_original_decision {A : Type*} [DecidableEq A] {q : ℕ}
    (weights : Fin q → ℕ) (words : Fin q → List A)
    (hw : ∀ i, 0 < weights i) (hm : 2 ≤ totalWeight weights) (K : ℕ) :
    bellman (latticeProblem weights words (inBand (K / (totalWeight weights - 1))))
        (K + 1) (∑ i, (words i).length) (fun _ => 0) ≤ K ↔
      OriginalFeasible weights words K := by
  rw [normalized_weighted_decision weights words hw hm K]
  constructor
  · rintro ⟨cs, ha, hc⟩
    exact columns_original_feasible weights words K cs ha hc
  · rintro ⟨n, rows, hwords, hcost⟩
    obtain ⟨reps, hr, hrcost⟩ := copy_representatives weights words hw rows hwords
    refine ⟨removeGapColumns (rowsToColumns reps), ?_, ?_⟩
    · have h := clean_rows_is_alignment reps
      simpa only [hr] using h
    · rw [clean_rows_cost]
      exact hrcost.trans hcost

/-- The actual number of distinct input words is bounded on every yes-instance. -/
theorem original_class_count {A : Type*} [DecidableEq A] {q : ℕ}
    (weights : Fin q → ℕ) (words : Fin q → List A)
    (hw : ∀ i, 0 < weights i) (hq : 2 ≤ q)
    (hdistinct : Function.Injective words) (K : ℕ)
    (hfeasible : OriginalFeasible weights words K) :
    q ≤ 2 * (K / (totalWeight weights - 1)) + 1 := by
  obtain ⟨n, rows, hwords, hcost⟩ := hfeasible
  obtain ⟨reps, hr, hc⟩ := copy_representatives weights words hw rows hwords
  have hpair : (List.ofFn fun i => (weights i, reps i)).Pairwise
      (fun a b => 1 ≤ hamming a.2 b.2) := by
    rw [List.pairwise_ofFn]
    intro i j hij
    apply distinct_decoding_hamming decodeRow (reps i) (reps j)
    rw [hr i, hr j]
    exact fun h => (ne_of_lt hij) (hdistinct h)
  have hh := synchronized_class_bound hamming (List.ofFn fun i => (weights i, reps i)) K
    (by
      intro z hz
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hz
      exact hw i)
    (by simpa using hq) hpair (hc.trans hcost)
  simpa [totalWeight, List.map_ofFn] using hh

/-- One DP table built for budget K gives the correct answer at every smaller
    threshold k, which certifies its returned minimum value, not just feasibility. -/
theorem normalized_original_value {A : Type*} [DecidableEq A] {q : ℕ}
    (weights : Fin q → ℕ) (words : Fin q → List A)
    (hw : ∀ i, 0 < weights i) (hm : 2 ≤ totalWeight weights)
    (K k : ℕ) (hk : k ≤ K) :
    bellman (latticeProblem weights words (inBand (K / (totalWeight weights - 1))))
        (K + 1) (∑ i, (words i).length) (fun _ => 0) ≤ k ↔
      OriginalFeasible weights words k := by
  rw [bellman_correct _ _ _ k (by omega)]
  constructor
  · rintro ⟨c, n, hp, hc, _⟩
    obtain ⟨cs, hs, hn, _, hcost, _⟩ := path_to_columns weights words
      (inBand (K / (totalWeight weights - 1))) hp (by simp [inBand])
    apply columns_original_feasible weights words k cs
    · exact ⟨hn, fun i => by simpa using (hs i).2.symm⟩
    · simpa only [hcost] using hc
  · rintro ⟨n, rows, hwords, hcost⟩
    obtain ⟨reps, hr, hrcost⟩ := copy_representatives weights words hw rows hwords
    let cs := removeGapColumns (rowsToColumns reps)
    have ha : IsColumnAlignment words cs := by
      simpa only [hr] using clean_rows_is_alignment reps
    have hc : columnsWeight weights cs ≤ k := by
      rw [show cs = removeGapColumns (rowsToColumns reps) from rfl, clean_rows_cost]
      exact hrcost.trans hcost
    have hs : SourceSuffix words (fun _ => 0) cs := by
      intro i
      exact ⟨Nat.zero_le _, by simpa using (ha.2 i).symm⟩
    have hp := columns_to_path weights words (inBand (K / (totalWeight weights - 1)))
      cs (fun _ => 0) hs ha.1 (weighted_alignment_band weights hw K hm cs (hc.trans hk))
    have hlen := lattice_path_fuel weights words (inBand (K / (totalWeight weights - 1))) hp
    exact ⟨columnsWeight weights cs, cs.length, hp, hc, by simpa using hlen⟩

theorem odd_class_bound_tight (t : ℕ) (ht : 0 < t) :
    (t * (2 * t + 1)) / (2 * t) = t := by
  have hm := Nat.mod_lt (t * (2 * t + 1)) (by omega : 0 < 2 * t)
  have hd := Nat.mod_add_div (t * (2 * t + 1)) (2 * t)
  have hqle : (t * (2 * t + 1)) / (2 * t) ≤ t := by
    by_contra h
    have hlt : t + 1 ≤ (t * (2 * t + 1)) / (2 * t) := by omega
    nlinarith
  have hqge : t ≤ (t * (2 * t + 1)) / (2 * t) := by
    by_contra h
    have hlt : (t * (2 * t + 1)) / (2 * t) + 1 ≤ t := by omega
    nlinarith
  omega

end NormalizedSP
