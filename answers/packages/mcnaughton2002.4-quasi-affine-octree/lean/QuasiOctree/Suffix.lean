module

public import QuasiOctree.Core

public section

open scoped BigOperators

namespace QuasiOctree

noncomputable section

variable {k : ℕ}

@[expose] def remaining (P : Problem k) (T : Mask k) (x : Coordinate k) : ℕ :=
  ∑ i ∈ T, (P.lengths i - x i)

theorem remaining_decreases (P : Problem k) (T : Mask k)
    (x : Coordinate k) (a : Mask k) (ha : legal P T x a) :
    remaining P T (advance x a) < remaining P T x := by
  obtain ⟨i, hi⟩ := ha.1
  apply Finset.sum_lt_sum
  · intro j _
    apply Nat.sub_le_sub_left
    simp [advance]
  · refine ⟨i, ha.2.1 hi, ?_⟩
    have hm := ha.2.2 i (ha.2.1 hi)
    simp [advance, hi] at hm ⊢
    omega

theorem completion_length (P : Problem k) (T : Mask k) (x : Coordinate k)
    (path : List (Mask k)) (hp : completion P T x path) :
    path.length ≤ remaining P T x := by
  induction path generalizing x with
  | nil => simp
  | cons a path ih =>
    obtain ⟨ha, htail⟩ := hp
    have h := remaining_decreases P T x a ha
    simp only [List.length_cons]
    exact Nat.succ_le_of_lt ((ih (advance x a) htail).trans_lt h)

private theorem completion_exists (P : Problem k) (T : Mask k) (x : Coordinate k)
    (hx : boundedOn P T x) : ∃ path, completion P T x path := by
  suffices ∀ r : ℕ, ∀ y, remaining P T y = r → boundedOn P T y → ∃ path, completion P T y path from
    this _ x rfl hx
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro y he hy
    by_cases h : finishedOn P T y
    · exact ⟨[], h⟩
    · unfold finishedOn at h
      push Not at h
      obtain ⟨i, hi, hn⟩ := h
      have hlt := lt_of_le_of_ne (hy i hi) hn
      have ha : legal P T y {i} := by
        refine ⟨by simp, by simpa, ?_⟩
        intro j hj
        by_cases e : j = i
        · subst j
          simpa [advance] using Nat.succ_le_of_lt hlt
        · simpa [advance, e] using hy j hj
      have hdecrease := remaining_decreases P T y {i} ha
      obtain ⟨path, hp⟩ := ih _ (he ▸ hdecrease) _ rfl ha.2.2
      exact ⟨{i} :: path, ha, hp⟩

private def boundedPaths (k : ℕ) : ℕ → Finset (List (Mask k))
  | 0 => {[]}
  | r + 1 => insert [] (Finset.univ.biUnion fun a => (boundedPaths k r).image (List.cons a))

private theorem mem_boundedPaths (r : ℕ) (path : List (Mask k)) :
    path ∈ boundedPaths k r ↔ path.length ≤ r := by
  induction r generalizing path with
  | zero => simp [boundedPaths]
  | succ r ih =>
    cases path with
    | nil => simp [boundedPaths]
    | cons a tail => simp [boundedPaths, ih]

private def suffixSet (P : Problem k) (T : Mask k) (x : Coordinate k) (p : Mask k) : Set ℝ :=
  {u | ∃ path, completion P T x path ∧ cost P T x p path = u}

private theorem suffixSet_finite (P : Problem k) (T : Mask k) (x : Coordinate k)
    (p : Mask k) : (suffixSet P T x p).Finite := by
  let candidates := (boundedPaths k (remaining P T x)).image (cost P T x p)
  apply candidates.finite_toSet.subset
  rintro u ⟨path, hp, rfl⟩
  exact Finset.mem_image.mpr ⟨path, (mem_boundedPaths _ _).mpr (completion_length P T x path hp), rfl⟩

/-- A finite feasible suffix has an attaining alignment, including signed substitution costs. -/
theorem suffix_attained (P : Problem k) (T : Mask k) (x : Coordinate k)
    (p : Mask k) (hx : boundedOn P T x) :
    ∃ path, completion P T x path ∧ suffix P T x p = cost P T x p path := by
  obtain ⟨path, hp⟩ := completion_exists P T x hx
  have hn : (suffixSet P T x p).Nonempty := ⟨cost P T x p path, path, hp, rfl⟩
  have hfinite := suffixSet_finite P T x p
  obtain ⟨a, ha, he⟩ := hfinite.isClosed.csInf_mem hn hfinite.bddBelow
  exact ⟨a, ha, he.symm⟩

theorem suffix_le_cost (P : Problem k) (T : Mask k) (x : Coordinate k) (p : Mask k)
    {path : List (Mask k)} (hp : completion P T x path) :
    suffix P T x p ≤ cost P T x p path :=
  csInf_le (suffixSet_finite P T x p).bddBelow ⟨path, hp, rfl⟩

theorem suffix_terminal (P : Problem k) (T : Mask k) (x : Coordinate k) (p : Mask k)
    (h : finishedOn P T x) : suffix P T x p = 0 := by
  obtain ⟨path, hp, he⟩ := suffix_attained P T x p (fun i hi => (h i hi).le)
  have hzero : remaining P T x = 0 := by
    unfold remaining
    apply Finset.sum_eq_zero
    intro i hi
    rw [h i hi, Nat.sub_self]
  have hlen := completion_length P T x path hp
  rw [hzero, Nat.le_zero, List.length_eq_zero_iff] at hlen
  simpa [hlen, cost] using he

end

end QuasiOctree
