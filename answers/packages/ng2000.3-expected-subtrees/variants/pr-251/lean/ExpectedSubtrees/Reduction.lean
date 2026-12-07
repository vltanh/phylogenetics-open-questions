module

public import ExpectedSubtrees.Probability

@[expose] public section

namespace ExpectedSubtrees

open scoped BigOperators

theorem queryList_length {n : ℕ} (I : Finset (BetweenConstraint n)) :
    (queryList I).length = 8 * I.card := by
  have h : ∀ l : List (BetweenConstraint n), (l.flatMap localQueries).length = 8 * l.length := by
    intro l
    induction l with
    | nil => simp
    | cons t l ih =>
      simp [localQueries, ih, Nat.mul_add, Nat.add_comm]
      omega
  simpa [queryList] using h I.toList

theorem queryList_spec {n : ℕ} (I : Finset (BetweenConstraint n)) (q : Query n) :
    q ∈ queryList I ↔ IsQuery I q := by
  constructor
  · intro h
    obtain ⟨t, ht, hq⟩ := List.mem_flatMap.mp h
    have ht' : t ∈ I := by simpa using ht
    simp only [localQueries, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl ⟨_, _, ⟨t.first_middle, t, ht', Or.inl rfl, Or.inr (Or.inl rfl)⟩, rfl⟩
    · exact Or.inl ⟨_, _, ⟨Ne.symm t.first_middle, t, ht', Or.inr (Or.inl rfl), Or.inl rfl⟩, rfl⟩
    · exact Or.inl ⟨_, _, ⟨t.first_last, t, ht', Or.inl rfl, Or.inr (Or.inr rfl)⟩, rfl⟩
    · exact Or.inl ⟨_, _, ⟨Ne.symm t.first_last, t, ht', Or.inr (Or.inr rfl), Or.inl rfl⟩, rfl⟩
    · exact Or.inl ⟨_, _, ⟨t.middle_last, t, ht', Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)⟩, rfl⟩
    · exact Or.inl ⟨_, _, ⟨Ne.symm t.middle_last, t, ht', Or.inr (Or.inr rfl), Or.inr (Or.inl rfl)⟩, rfl⟩
    · exact Or.inr ⟨t, ht', Or.inl rfl⟩
    · exact Or.inr ⟨t, ht', Or.inr rfl⟩
  · intro h
    rcases h with ⟨a, b, ⟨hab, t, ht, ha, hb⟩, rfl⟩ | ⟨t, ht, hq | hq⟩
    · apply List.mem_flatMap.mpr
      refine ⟨t, by simpa using ht, ?_⟩
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
        simp_all [localQueries]
    · subst q
      apply List.mem_flatMap.mpr
      exact ⟨t, by simpa using ht, by simp [localQueries]⟩
    · subst q
      apply List.mem_flatMap.mpr
      exact ⟨t, by simpa using ht, by simp [localQueries]⟩

theorem generated_proper {n : ℕ} (I : Finset (BetweenConstraint n))
    (q : Query n) (hq : IsQuery I q) :
    q.out ≠ q.left ∧ q.out ≠ q.right ∧ q.left ≠ q.right := by
  rcases hq with ⟨a, b, hab, rfl⟩ | ⟨t, ht, hq | hq⟩
  · simp [anchorQuery, hab.1]
  · subst q
    simp [firstQuery, t.first_middle, t.first_last, t.middle_last]
  · subst q
    simp [lastQuery, Ne.symm t.first_last, Ne.symm t.middle_last, t.first_middle]

theorem caterpillar_displays {n : ℕ} (r : Ranking n) (a b c : Fin n)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Displays (caterpillar r) ⟨some a, some b, some c⟩ ↔
      r.position a < r.position b ∧ r.position a < r.position c := by
  have hab' : rank (caterpillar r) a ≠ rank (caterpillar r) b := by
    simpa only [caterpillar_rank] using fun h => hab (r.injective h)
  have hac' : rank (caterpillar r) a ≠ rank (caterpillar r) c := by
    simpa only [caterpillar_rank] using fun h => hac (r.injective h)
  have hbc' : rank (caterpillar r) b ≠ rank (caterpillar r) c := by
    simpa only [caterpillar_rank] using fun h => hbc (r.injective h)
  rw [rank_triplet_iff _ _ _ _ hab' hac' hbc']
  simp only [caterpillar_rank]

/-- A satisfying order and its reversal give exactly one occurrence of each query. -/
theorem order_two_witnesses {n : ℕ} {I : Finset (BetweenConstraint n)}
    (r : Ranking n) (hr : ∀ t ∈ I, Between r t) :
    ∀ q, IsQuery I q →
      bit (Displays (caterpillar r) q) +
        bit (Displays (caterpillar (reverseRanking r)) q) = 1 := by
  intro q hq
  apply bit_complement
  rcases hq with ⟨a, b, hab, rfl⟩ | ⟨t, ht, hq | hq⟩
  · simp only [anchor_iff, caterpillar_rank, reverse_lt]
    have hne : r.position a ≠ r.position b := fun h => hab.1 (r.injective h)
    omega
  · subst q
    change Displays (caterpillar r) ⟨some t.first, some t.middle, some t.last⟩ ↔
      ¬ Displays (caterpillar (reverseRanking r))
        ⟨some t.first, some t.middle, some t.last⟩
    rw [caterpillar_displays _ _ _ _ t.first_middle t.first_last t.middle_last,
      caterpillar_displays _ _ _ _ t.first_middle t.first_last t.middle_last]
    simp only [reverse_lt]
    have h := hr t ht
    unfold Between at h
    omega
  · subst q
    change Displays (caterpillar r) ⟨some t.last, some t.first, some t.middle⟩ ↔
      ¬ Displays (caterpillar (reverseRanking r))
        ⟨some t.last, some t.first, some t.middle⟩
    rw [caterpillar_displays _ _ _ _ (Ne.symm t.first_last) (Ne.symm t.middle_last)
      t.first_middle, caterpillar_displays _ _ _ _ (Ne.symm t.first_last)
      (Ne.symm t.middle_last) t.first_middle]
    simp only [reverse_lt]
    have h := hr t ht
    unfold Between at h
    omega

theorem satisfiable_implies_two {n : ℕ} {I : Finset (BetweenConstraint n)}
    (h : Satisfiable I) : TwoCoherent I := by
  rcases h with ⟨r, hr⟩
  exact ⟨caterpillar r, caterpillar (reverseRanking r), order_two_witnesses r hr⟩

theorem two_implies_coherent {n : ℕ} {I : Finset (BetweenConstraint n)}
    (h : TwoCoherent I) : Coherent I := by
  classical
  rcases h with ⟨T, U, hTU⟩
  let μ : Mixture n 2 :=
    { tree := fun i => if i = 0 then T else U
      weight := fun _ => 1 / 2
      nonnegative := by intro i; norm_num
      normalized := by norm_num [Fin.sum_univ_two] }
  refine ⟨2, μ, ?_⟩
  intro q hq
  calc
    mass μ q = (1 / 2 : ℝ) * (bit (Displays T q) + bit (Displays U q)) := by
      simp [mass, μ, Fin.sum_univ_two, mul_add]
    _ = 1 / 2 := by rw [hTU q hq]; ring

theorem coherent_implies_satisfiable {n : ℕ} {I : Finset (BetweenConstraint n)}
    (h : Coherent I) : Satisfiable I := by
  rcases h with ⟨k, μ, hm⟩
  obtain ⟨i, hi⟩ := positive_atom μ
  let r : Ranking n :=
    { ceiling := (n + 1) * (((μ.tree i).address none).length + 1)
      position := tieBreak (rank (μ.tree i))
      below := by
        intro a
        have hbound := lcp_le_right ((μ.tree i).address (some a))
          ((μ.tree i).address none)
        have hm := Nat.mul_le_mul_left (n + 1) hbound
        have ha := a.isLt
        simp only [Nat.mul_add, Nat.mul_one]
        dsimp [tieBreak, rank]
        omega
      injective := tieBreak_injective _ }
  refine ⟨r, ?_⟩
  intro t ht
  rcases middle_on_support μ hm t ht i hi with h | h
  · exact Or.inl ⟨tieBreak_lt _ _ _ h.1, tieBreak_lt _ _ _ h.2⟩
  · exact Or.inr ⟨tieBreak_lt _ _ _ h.1, tieBreak_lt _ _ _ h.2⟩

/-- Main reduction, for literal prefix trees and real-valued finite distributions. -/
theorem coherent_iff_between {n : ℕ} (I : Finset (BetweenConstraint n)) :
    Coherent I ↔ Satisfiable I := by
  exact ⟨coherent_implies_satisfiable,
    fun h => two_implies_coherent (satisfiable_implies_two h)⟩

/-- On the reduction family, two equally weighted trees are always enough. -/
theorem coherent_iff_two {n : ℕ} (I : Finset (BetweenConstraint n)) :
    Coherent I ↔ TwoCoherent I := by
  exact ⟨fun h => satisfiable_implies_two (coherent_implies_satisfiable h),
    two_implies_coherent⟩

end ExpectedSubtrees
