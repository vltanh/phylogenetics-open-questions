module

public import QuasiOctree.Suffix

public section

open scoped BigOperators

namespace QuasiOctree

noncomputable section

variable {k : ℕ}

theorem mem_pairs_iff {T : Mask k} {ij : Fin k × Fin k} :
    ij ∈ pairs T ↔ (ij.1 ∈ T ∧ ij.2 ∈ T) ∧ ij.1 < ij.2 := by
  simp [pairs]

private theorem column_congr_on (P : Problem k) (T : Mask k) {x y : Coordinate k}
    {p q a b : Mask k} (hx : ∀ i ∈ T, x i = y i)
    (hp : ∀ i ∈ T, i ∈ p ↔ i ∈ q) (ha : ∀ i ∈ T, i ∈ a ↔ i ∈ b) :
    column P T x p a = column P T y q b := by
  unfold column
  apply Finset.sum_congr rfl
  intro ij hij
  obtain ⟨⟨hi, hj⟩, _⟩ := mem_pairs_iff.mp hij
  simp only [pairColumn, hx _ hi, hx _ hj, hp _ hi, hp _ hj, ha _ hi, ha _ hj]

private theorem advance_congr_on {T : Mask k} {x y : Coordinate k} {a b : Mask k}
    (hx : ∀ i ∈ T, x i = y i) (ha : ∀ i ∈ T, i ∈ a ↔ i ∈ b) :
    ∀ i ∈ T, advance x a i = advance y b i := by
  intro i hi
  simp only [advance, hx i hi, ha i hi]

private theorem bounded_congr_on (P : Problem k) (T : Mask k) {x y : Coordinate k}
    (hx : ∀ i ∈ T, x i = y i) :
    boundedOn P T x ↔ boundedOn P T y := by
  exact ⟨fun h i hi => hx i hi ▸ h i hi, fun h i hi => (hx i hi).symm ▸ h i hi⟩

private theorem completion_congr_on (P : Problem k) (T : Mask k) {x y : Coordinate k}
    (hx : ∀ i ∈ T, x i = y i) (path : List (Mask k)) :
    completion P T x path ↔ completion P T y path := by
  induction path generalizing x y with
  | nil =>
    simp only [completion, finishedOn]
    exact ⟨fun h i hi => hx i hi ▸ h i hi, fun h i hi => (hx i hi).symm ▸ h i hi⟩
  | cons a path ih =>
    have he := advance_congr_on hx (a := a) (b := a) fun _ _ => Iff.rfl
    simp only [completion, legal, bounded_congr_on P T he, ih he]

private theorem cost_congr_on (P : Problem k) (T : Mask k) {x y : Coordinate k}
    {p q : Mask k} (hx : ∀ i ∈ T, x i = y i)
    (hp : ∀ i ∈ T, i ∈ p ↔ i ∈ q) (path : List (Mask k)) :
    cost P T x p path = cost P T y q path := by
  induction path generalizing x y p q with
  | nil => rfl
  | cons a path ih =>
    simp only [cost, column_congr_on P T hx hp (fun _ _ => Iff.rfl)]
    rw [ih (advance_congr_on hx (fun _ _ => Iff.rfl)) (fun _ _ => Iff.rfl)]

theorem suffix_congr_on (P : Problem k) (T : Mask k) {x y : Coordinate k}
    {p q : Mask k} (hx : ∀ i ∈ T, x i = y i) (hp : ∀ i ∈ T, i ∈ p ↔ i ∈ q) :
    suffix P T x p = suffix P T y q := by
  unfold suffix
  congr 1
  ext u
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨path, hc, hv⟩
    exact ⟨path, (completion_congr_on P T hx path).mp hc,
      (cost_congr_on P T hx hp path).symm.trans hv⟩
  · rintro ⟨path, hc, hv⟩
    exact ⟨path, (completion_congr_on P T hx path).mpr hc,
      (cost_congr_on P T hx hp path).trans hv⟩

private theorem column_empty_advances (P : Problem k) (T : Mask k)
    (x : Coordinate k) (p : Mask k) : column P T x p ∅ = 0 := by
  simp [column, pairColumn]

private theorem column_le_empty_predecessor (P : Problem k) (T : Mask k) (x : Coordinate k)
    (p a : Mask k) (hopen : 0 ≤ P.opening)
    (hw : ∀ i j, i < j → 0 ≤ P.weight i j) :
    column P T x p a ≤ column P T x ∅ a := by
  unfold column
  apply Finset.sum_le_sum
  intro ij hij
  apply mul_le_mul_of_nonneg_left _ (hw _ _ (mem_pairs_iff.mp hij).2)
  by_cases hi : ij.1 ∈ a <;> by_cases hj : ij.2 ∈ a
  · simp [pairColumn, hi, hj]
  · simp [pairColumn, hi, hj]
    split <;> simp [hopen]
  · simp [pairColumn, hi, hj]
    split <;> simp [hopen]
  · simp [pairColumn, hi, hj]

/-- Starting with the empty predecessor can only add opening charges to a suffix. -/
theorem empty_predecessor (P : Problem k) (T : Mask k) (x : Coordinate k)
    (p : Mask k) (hx : boundedOn P T x) (hopen : 0 ≤ P.opening)
    (hw : ∀ i j, i < j → 0 ≤ P.weight i j) :
    suffix P T x p ≤ suffix P T x ∅ := by
  obtain ⟨path, hp, he⟩ := suffix_attained P T x ∅ hx
  rw [he]
  apply (suffix_le_cost P T x p hp).trans
  cases path with
  | nil => rfl
  | cons a path =>
    rw [cost, cost]
    exact add_le_add_left (column_le_empty_predecessor P T x p a hopen hw) _

theorem projected_step (P : Problem k) (T : Mask k) (x : Coordinate k) (p a : Mask k)
    (hx : boundedOn P T x) (hy : boundedOn P T (advance x a))
    (hopen : 0 ≤ P.opening) (hw : ∀ i j, i < j → 0 ≤ P.weight i j) :
    suffix P T x (p ∩ T) ≤
      column P T x p a + suffix P T (advance x a) (a ∩ T) := by
  let b := a ∩ T
  have hprev : ∀ i ∈ T, i ∈ p ∩ T ↔ i ∈ p := by simp +contextual
  have hnext : ∀ i ∈ T, i ∈ b ↔ i ∈ a := by simp +contextual [b]
  have hcol := column_congr_on P T (fun _ _ => rfl) hprev hnext (x := x) (y := x)
  have he := advance_congr_on (T := T) (x := x) (y := x) (fun _ _ => rfl) hnext
  change suffix P T x (p ∩ T) ≤ column P T x p a + suffix P T (advance x a) b
  rw [← hcol, ← suffix_congr_on P T he (fun _ _ => Iff.rfl) (p := b)]
  by_cases hn : b.Nonempty
  · have hlegal : legal P T x b :=
      ⟨hn, Finset.inter_subset_right, (bounded_congr_on P T he).mpr hy⟩
    obtain ⟨path, hpath, hval⟩ := suffix_attained P T (advance x b) b hlegal.2.2
    have hfull : completion P T x (b :: path) := ⟨hlegal, hpath⟩
    rw [hval]
    exact suffix_le_cost P T x (p ∩ T) hfull
  · have hb : b = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
    rw [hb, column_empty_advances, zero_add, show advance x ∅ = x by funext i; simp [advance]]
    exact empty_predecessor P T x (p ∩ T) hx hopen hw

/-- The exact conditioned projection is consistent even across a deleted full column. -/
theorem projected_consistency (P : Problem k) (T : Mask k)
    (x : Coordinate k) (p a : Mask k)
    (hx : boundedOn P Finset.univ x) (ha : legal P Finset.univ x a)
    (hopen : 0 ≤ P.opening) (hw : ∀ i j, i < j → 0 ≤ P.weight i j) :
    suffix P T x (p ∩ T) ≤
      column P T x p a + suffix P T (advance x a) (a ∩ T) :=
  projected_step P T x p a (fun i _ => hx i (Finset.mem_univ i))
    (fun i _ => ha.2.2 i (Finset.mem_univ i)) hopen hw

end

end QuasiOctree
