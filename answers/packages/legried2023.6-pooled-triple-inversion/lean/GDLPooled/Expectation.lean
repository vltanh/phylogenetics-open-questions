module

public import GDLPooled.Counts

@[expose] public section

namespace GDLPooled

open scoped ENNReal

noncomputable section

theorem block_complete (internal a b c : DiscreteLaw ℕ) :
    (blockLaw internal a b c).supports TripleCounts.complete := by
  apply DiscreteLaw.supports_bind
  intro n _
  apply DiscreteLaw.supports_bind
  intro na _
  apply DiscreteLaw.supports_bind
  intro nb _
  apply DiscreteLaw.supports_map
  intro nc _
  exact TripleCounts.complete_tip na nb nc

theorem stem_complete (p : DiscreteLaw TripleCounts)
    (hp : p.supports TripleCounts.complete) (t : Stem) :
    (stemLaw p t).supports TripleCounts.complete := by
  induction t with
  | empty => exact DiscreteLaw.supports_pure _ _ TripleCounts.complete_zero
  | tip => exact hp
  | join l r hl hr =>
    unfold stemLaw DiscreteLaw.independent DiscreteLaw.map
    apply DiscreteLaw.supports_bind
    intro pair hpair
    apply DiscreteLaw.supports_pure
    have hs : (DiscreteLaw.independent (stemLaw p l) (stemLaw p r)).supports
        (fun pair => TripleCounts.complete pair.1 ∧ TripleCounts.complete pair.2) := by
      apply DiscreteLaw.supports_bind
      intro x hx
      apply DiscreteLaw.supports_map
      intro y hy
      exact ⟨hl x hx, hr y hy⟩
    exact TripleCounts.complete_join (hs pair hpair).1 (hs pair hpair).2

theorem stem_total (internal a b c : DiscreteLaw ℕ) (t : Stem) :
    (stemLaw (blockLaw internal a b c) t).expect (fun s => (s.a : ℝ≥0∞) * s.b * s.c) =
      (summarize (stemLaw (blockLaw internal a b c) t)).ab +
      (summarize (stemLaw (blockLaw internal a b c) t)).ac +
      (summarize (stemLaw (blockLaw internal a b c) t)).bc := by
  have he := (stemLaw (blockLaw internal a b c) t).expect_congr_on_support
    (f := fun s => (s.a : ℝ≥0∞) * s.b * s.c)
    (g := fun s => (s.ab : ℝ≥0∞) + s.ac + s.bc) (by
      intro s hs
      have hc := stem_complete _ (block_complete internal a b c) t s hs
      have hcast := congrArg (fun n : ℕ => (n : ℝ≥0∞)) hc
      simpa only [Nat.cast_add, Nat.cast_mul] using hcast.symm)
  simpa only [DiscreteLaw.expect_add, summarize] using he

theorem summarize_zero : summarize (DiscreteLaw.pure TripleCounts.zero) =
    TripleMoments.zero := by
  simp [summarize, TripleCounts.zero, TripleMoments.zero]

/-- Independence turns the exact genealogical counting recursion into the
corresponding finite collection of moment operations. -/
theorem summarize_join (p q : DiscreteLaw TripleCounts) :
    summarize ((DiscreteLaw.independent p q).map (fun s => TripleCounts.join s.1 s.2)) =
      TripleMoments.join (summarize p) (summarize q) := by
  simp only [summarize, TripleMoments.join, DiscreteLaw.expect_map, TripleCounts.join,
    Nat.cast_add, Nat.cast_mul, DiscreteLaw.independent, DiscreteLaw.expect_bind,
    DiscreteLaw.expect_map, mul_add, add_mul, DiscreteLaw.expect_add,
    DiscreteLaw.expect_const, DiscreteLaw.expect_const_mul, DiscreteLaw.expect_mul_const]
  congr 1 <;> ring1

/-- The one-lineage descendant moments are derived from the actual independent
progeny laws, including terminal extinction. -/
theorem summarize_block (internal a b c : DiscreteLaw ℕ) :
    summarize (blockLaw internal a b c) =
      TripleMoments.tip
        (countMoment internal 1 * countMoment a 1)
        (countMoment internal 1 * countMoment b 1)
        (countMoment c 1)
        (countMoment internal 2 * countMoment a 1 * countMoment b 1) := by
  have h (A B : ℝ≥0∞) :
      internal.expect (fun n => (n : ℝ≥0∞) * (A * ((n : ℝ≥0∞) * B))) =
        internal.expect (fun n => (n : ℝ≥0∞) * n) * (A * B) := by
    calc
      _ = internal.expect (fun n => ((n : ℝ≥0∞) * n) * (A * B)) := by
        apply DiscreteLaw.expect_congr
        intro n
        ring1
      _ = _ := DiscreteLaw.expect_mul_const _ _ _
  simp only [summarize, blockLaw, TripleMoments.tip, DiscreteLaw.expect_bind,
    DiscreteLaw.expect_map, TripleCounts.tip, Nat.cast_mul, Nat.cast_zero,
    DiscreteLaw.expect_const, DiscreteLaw.expect_const_mul, DiscreteLaw.expect_mul_const,
    progeny_mean]
  congr 1
  all_goals simp only [countMoment, pow_one, pow_two, mul_assoc,
    DiscreteLaw.expect_const_mul, DiscreteLaw.expect_mul_const]
  all_goals try rw [h]
  all_goals ring1

/-- The full count law depends on the number of ancestral lineages only through
these explicit polynomial moments, regardless of the ancestral binary shape. -/
theorem summarize_stem (p : DiscreteLaw TripleCounts) (a b c v : ℝ≥0∞)
    (hp : summarize p = TripleMoments.tip a b c v) (t : Stem) :
    summarize (stemLaw p t) = TripleMoments.closed t.size a b c v := by
  induction t with
  | empty => simpa [stemLaw, Stem.size] using summarize_zero
  | tip => simpa [stemLaw, Stem.size] using hp
  | join l r hl hr =>
    simp only [stemLaw, Stem.size, summarize_join, hl, hr, TripleMoments.closed_join]

theorem summarize_GDL_stem (internal a b c : DiscreteLaw ℕ) (t : Stem) :
    summarize (stemLaw (blockLaw internal a b c) t) =
      TripleMoments.closed t.size
        (countMoment internal 1 * countMoment a 1)
        (countMoment internal 1 * countMoment b 1)
        (countMoment c 1)
        (countMoment internal 2 * countMoment a 1 * countMoment b 1) :=
  summarize_stem _ _ _ _ _ (summarize_block internal a b c) t

end

end GDLPooled
