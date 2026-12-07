module

public import QuasiOctree.Projection

public section

open scoped BigOperators

namespace QuasiOctree

noncomputable section

variable {k : ℕ}

private theorem pairs_filter (T : Mask k) :
    pairs T = (pairs Finset.univ).filter (fun ij => ij.1 ∈ T ∧ ij.2 ∈ T) := by
  ext ij
  simp only [mem_pairs_iff, Finset.mem_filter, Finset.mem_univ, and_self, true_and, and_comm]

private theorem partition_column (P : Problem k) (groups : Finset (Mask k))
    (x : Coordinate k) (p a : Mask k) (hg : pairPartition groups) :
    ∑ T ∈ groups, column P T x p a = column P Finset.univ x p a := by
  unfold column
  calc
    _ = ∑ T ∈ groups, ∑ ij ∈ pairs Finset.univ, if ij.1 ∈ T ∧ ij.2 ∈ T then
          P.weight ij.1 ij.2 * pairColumn P x p a ij.1 ij.2 else 0 := by
      apply Finset.sum_congr rfl
      intro T _
      rw [pairs_filter T, Finset.sum_filter]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro ij hij
      rw [← Finset.sum_filter, Finset.sum_const, hg.2 ij.1 ij.2 (mem_pairs_iff.mp hij).2, one_nsmul]

/-- Exact projected costs add to a consistent bound when the groups partition the row pairs. -/
theorem partition_consistency (P : Problem k) (groups : Finset (Mask k))
    (x : Coordinate k) (p a : Mask k) (hg : pairPartition groups)
    (hx : boundedOn P Finset.univ x) (ha : legal P Finset.univ x a)
    (hopen : 0 ≤ P.opening) (hw : ∀ i j, i < j → 0 ≤ P.weight i j) :
    bound P groups x p ≤ column P Finset.univ x p a + bound P groups (advance x a) a := by
  unfold bound
  rw [← partition_column P groups x p a hg, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun T _ => projected_consistency P T x p a hx ha hopen hw

private theorem bound_terminal (P : Problem k) (groups : Finset (Mask k))
    (x : Coordinate k) (p : Mask k) (h : finishedOn P Finset.univ x) :
    bound P groups x p = 0 := by
  unfold bound
  exact Finset.sum_eq_zero fun T _ =>
    suffix_terminal P T x (p ∩ T) fun i _ => h i (Finset.mem_univ i)

private theorem bound_le_completion (P : Problem k) (groups : Finset (Mask k))
    (x : Coordinate k) (p : Mask k) (path : List (Mask k)) (hg : pairPartition groups)
    (hx : boundedOn P Finset.univ x) (hp : completion P Finset.univ x path)
    (hopen : 0 ≤ P.opening) (hw : ∀ i j, i < j → 0 ≤ P.weight i j) :
    bound P groups x p ≤ cost P Finset.univ x p path := by
  induction path generalizing x p with
  | nil => rw [cost, bound_terminal P groups x p hp]
  | cons a path ih =>
    obtain ⟨ha, htail⟩ := hp
    apply (partition_consistency P groups x p a hg hx ha hopen hw).trans
    exact add_le_add_right (ih (advance x a) a ha.2.2 htail) _

/-- A consistent group bound with zero terminal value is an admissible suffix cost bound. -/
theorem bound_admissible (P : Problem k) (groups : Finset (Mask k))
    (x : Coordinate k) (p : Mask k) (hg : pairPartition groups)
    (hx : boundedOn P Finset.univ x) (hopen : 0 ≤ P.opening)
    (hw : ∀ i j, i < j → 0 ≤ P.weight i j) :
    bound P groups x p ≤ suffix P Finset.univ x p := by
  obtain ⟨path, hp, he⟩ := suffix_attained P Finset.univ x p hx
  rw [he]
  exact bound_le_completion P groups x p path hg hx hp hopen hw

private theorem pair_support_singleton {i j : Fin k} (hij : i < j) :
    pairs {i, j} = {(i, j)} := by
  ext ⟨a, b⟩
  simp only [mem_pairs_iff, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨rfl | rfl, rfl | rfl⟩, h⟩
    · exact (lt_irrefl _ h).elim
    · exact ⟨rfl, rfl⟩
    · exact (hij.not_gt h).elim
    · exact (lt_irrefl _ h).elim
  · rintro ⟨rfl, rfl⟩
    exact ⟨⟨Or.inl rfl, Or.inr rfl⟩, hij⟩

private theorem pair_step (P : Problem k) (T : Mask k)
    (x : Coordinate k) (p a : Mask k) (ha : legal P T x a)
    (hx : boundedOn P T x) (hopen : 0 ≤ P.opening)
    (hw : ∀ i j, i < j → 0 ≤ P.weight i j) :
    (∑ ij ∈ pairs T, suffix P {ij.1, ij.2} x p) ≤
      column P T x p a + ∑ ij ∈ pairs T, suffix P {ij.1, ij.2} (advance x a) a := by
  unfold column
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro ij hij
  obtain ⟨⟨hi, hj⟩, horder⟩ := mem_pairs_iff.mp hij
  let U : Mask k := {ij.1, ij.2}
  have hsub : U ⊆ T := by
    intro i hx
    simp only [U, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hi
    · exact hj
  have hh := projected_step P U x p a (fun i hui => hx i (hsub hui))
    (fun i hui => ha.2.2 i (hsub hui)) hopen hw
  rw [suffix_congr_on P U (fun _ _ => rfl) (p := p ∩ U) (q := p)
      (fun i hui => by simp [hui]),
    suffix_congr_on P U (fun _ _ => rfl) (p := a ∩ U) (q := a)
      (fun i hui => by simp [hui])] at hh
  simpa only [U, column, pair_support_singleton horder, Finset.sum_singleton] using hh

private theorem pairs_le_completion (P : Problem k) (T : Mask k) (x : Coordinate k)
    (p : Mask k) (path : List (Mask k)) (hx : boundedOn P T x) (hp : completion P T x path)
    (hopen : 0 ≤ P.opening) (hw : ∀ i j, i < j → 0 ≤ P.weight i j) :
    (∑ ij ∈ pairs T, suffix P {ij.1, ij.2} x p) ≤ cost P T x p path := by
  induction path generalizing x p with
  | nil =>
    rw [cost]
    apply le_of_eq
    apply Finset.sum_eq_zero
    intro ij hij
    apply suffix_terminal
    intro i hi
    obtain ⟨⟨hleft, hright⟩, _⟩ := mem_pairs_iff.mp hij
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl
    · exact hp _ hleft
    · exact hp _ hright
  | cons a path ih =>
    obtain ⟨ha, htail⟩ := hp
    apply (pair_step P T x p a ha hx hopen hw).trans
    exact add_le_add_right (ih (advance x a) a ha.2.2 htail) _

/-- One conditioned group bounds from above the sum of its conditioned pair suffix bounds. -/
theorem triplet_dominates_pairs (P : Problem k) (T : Mask k)
    (x : Coordinate k) (p : Mask k) (hx : boundedOn P T x)
    (hopen : 0 ≤ P.opening) (hw : ∀ i j, i < j → 0 ≤ P.weight i j) :
    (∑ ij ∈ pairs T, suffix P {ij.1, ij.2} x p) ≤ suffix P T x p := by
  obtain ⟨path, hp, he⟩ := suffix_attained P T x p hx
  rw [he]
  exact pairs_le_completion P T x p path hx hp hopen hw

private theorem reduced_completion (P : Problem k) (groups : Finset (Mask k))
    (x : Coordinate k) (p : Mask k) (path : List (Mask k))
    (hc : completion P Finset.univ x path) :
    reducedCost P groups x p path = cost P Finset.univ x p path - bound P groups x p := by
  induction path generalizing x p with
  | nil =>
    rw [cost, reducedCost, bound_terminal P groups x p hc, sub_zero]
  | cons a path ih =>
    rw [cost, reducedCost, ih (advance x a) a hc.2]
    ring

/-- Reweighting by a suffix bound preserves the score ordering of complete alignments. -/
theorem terminal_order_preserved (P : Problem k) (groups : Finset (Mask k))
    (x : Coordinate k) (p : Mask k) (left right : List (Mask k))
    (hl : completion P Finset.univ x left) (hr : completion P Finset.univ x right) :
    reducedCost P groups x p left ≤ reducedCost P groups x p right ↔
      cost P Finset.univ x p left ≤ cost P Finset.univ x p right := by
  rw [reduced_completion P groups x p left hl, reduced_completion P groups x p right hr]
  exact sub_le_sub_iff_right _

end

end QuasiOctree
