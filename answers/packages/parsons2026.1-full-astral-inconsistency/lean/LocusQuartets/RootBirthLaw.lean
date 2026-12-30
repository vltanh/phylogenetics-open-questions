module

public import LocusQuartets.RootBirthSharp

@[expose] public noncomputable section

namespace LocusQuartets.Root

namespace Birth

open scoped Classical

variable {m S : ℕ} {s : Split} {f : ℝ → ℝ}

def oddPart (f : ℝ → ℝ) (x : ℝ) : ℝ := f x - f (-x)

private theorem odd_mono (hf : Monotone f) : Monotone (oddPart f) :=
  fun _ _ h => sub_le_sub (hf h) (hf (neg_le_neg h))

private theorem odd_strict (hf : StrictMono f) : StrictMono (oddPart f) :=
  fun _ _ h => sub_lt_sub (hf h) (hf (neg_lt_neg h))

/-- The law of the maternal contrast restricted to trees admitting
a swap, with value zero elsewhere, is symmetric about zero. -/
theorem centered (hm : lineages 31 ⊆ lineages m) (S : ℕ) (agg : Bool) (s : Split)
    (f : ℝ → ℝ) :
    weighted m (initial m) (fun t =>
      oddPart f (if admits s t then maternalGap S agg s t else 0)) = 0 := by
  have h : ∀ x, oddPart f (-x) = -oddPart f x := by
    intro x
    rw [oddPart,oddPart,neg_neg,neg_sub]
  refine Eq.trans ?_ (maternal_odd hm S agg s _ h)
  apply congrArg (weighted _ _)
  funext t
  split
  · rfl
  · simp [oddPart]

theorem contrast_test (hm : lineages 31 ⊆ lineages m) (S : ℕ)
    (agg : Bool) (s : Split) (f : ℝ → ℝ) :
    rootTest (birth S) m agg .xy s f - rootTest (birth S) m agg s .xy f =
    weighted m (initial m) (fun t => oddPart f (outcome (birth S) agg .xy s id t)) / count m := by
  have hp := positive hm
  rw [rootTest_pairEval _ _ _ _ _ _ hp, rootTest_pairEval _ _ _ _ _ _ hp,
    pairEval_initial _ _ hp, pairEval_initial _ _ hp,← weighted_initial,← weighted_initial,
    ← sub_div,weighted,weighted,weighted,← Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro t _
  simp only [outcome,id_eq,oddPart,neg_sub,mul_sub]

theorem mono_bound (hm : lineages 31 ⊆ lineages m) (hx : 0 ∈ lineages S)
    (hy : 1 ∈ lineages S) (agg : Bool) (s : Split) (hf : Monotone f)
    (t : Tree) (ht : t.On m) :
    oddPart f (if admits s t then maternalGap S agg s t else 0) ≤
      oddPart f (outcome (birth S) agg .xy s id t) :=
  odd_mono hf (gap_lower hm hx hy ht agg s)

theorem strict_bound (hm : lineages 31 ⊆ lineages m) (hx : 0 ∈ lineages S)
    (hy : 1 ∈ lineages S) (hz : 2 ∉ lineages S) (hw : 3 ∉ lineages S)
    (agg : Bool) (hne : s ≠ .xy) (hf : StrictMono f) :
    0 < weighted m (initial m) (fun t => oddPart f (outcome (birth S) agg .xy s id t)) := by
  rw [← centered hm S agg s f,weighted,weighted]
  apply Finset.sum_lt_sum
  · intro z h
    exact mul_le_mul_of_nonneg_left
      (mono_bound hm hx hy agg s hf.monotone z (shapes_iff.mp (List.mem_toFinset.mp h)))
      (Nat.cast_nonneg _)
  · obtain ⟨z,ht,hz⟩ := strict_tree hm hx hy hz hw agg hne
    exact ⟨z,List.mem_toFinset.mpr (shapes_iff.mpr ht),
      mul_lt_mul_of_pos_left (odd_strict hf hz) (Nat.cast_pos.mpr (completions_pos ht))⟩

end Birth

open scoped Classical

/-- The conditional root score difference stochastically dominates its
negative, for both scoring rules and every rival. -/
theorem birth_dominates {m S : ℕ} (hm : lineages 31 ⊆ lineages m)
    (hx : 0 ∈ lineages S) (hy : 1 ∈ lineages S) (agg : Bool) (s : Split)
    {f : ℝ → ℝ} (hf : Monotone f) :
    rootTest (birth S) m agg s .xy f ≤ rootTest (birth S) m agg .xy s f := by
  rw [← sub_nonneg,Birth.contrast_test hm]
  apply div_nonneg _ (Nat.cast_nonneg _)
  rw [← Birth.centered hm S agg s f,weighted,weighted]
  apply Finset.sum_le_sum
  intro t ht
  exact mul_le_mul_of_nonneg_left (Birth.mono_bound hm hx hy agg s hf t
    (shapes_iff.mp (List.mem_toFinset.mp ht))) (Nat.cast_nonneg _)

/-- Any strictly increasing test distinguishes the contrast from its
negative for a duplication involving exactly two focal species. -/
theorem birth_strict {m S : ℕ} (hm : lineages 31 ⊆ lineages m)
    (hx : 0 ∈ lineages S) (hy : 1 ∈ lineages S) (hz : 2 ∉ lineages S) (hw : 3 ∉ lineages S)
    (agg : Bool) {s : Split} (hne : s ≠ .xy) {f : ℝ → ℝ} (hf : StrictMono f) :
    rootTest (birth S) m agg s .xy f < rootTest (birth S) m agg .xy s f := by
  rw [← sub_pos,Birth.contrast_test hm]
  exact div_pos (Birth.strict_bound hm hx hy hz hw agg hne hf)
    (Nat.cast_pos.mpr (count_pos (Birth.positive hm)))

/-- With a third affected species, the root contrast has a symmetric law. -/
theorem birth_symmetric {m S : ℕ} (hm : lineages 31 ⊆ lineages m)
    (hx : 0 ∈ lineages S) (hy : 1 ∈ lineages S) (he : 2 ∈ lineages S ∨ 3 ∈ lineages S)
    (agg : Bool) (s : Split) (f : ℝ → ℝ) :
    rootTest (birth S) m agg .xy s f = rootTest (birth S) m agg s .xy f := by
  rw [← sub_eq_zero,Birth.contrast_test hm]
  have h := Birth.centered hm S agg s f
  refine (congrArg (· / (count m : ℝ)) (Eq.trans ?_ h)).trans (zero_div _)
  rw [weighted,weighted]
  apply Finset.sum_congr rfl
  intro t ht
  rw [Birth.gap_exact hm hx hy he (shapes_iff.mp (List.mem_toFinset.mp ht))]

end LocusQuartets.Root
