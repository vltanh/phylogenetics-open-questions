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

theorem lcp_lower (x y z : List Bool) :
    min (lcp x z) (lcp y z) ≤ lcp x y := by
  by_contra! h
  have he := lcp_of_lt y z x (by rw [lcp_comm y x, lcp_comm z x]; omega)
  rw [lcp_comm y x] at he
  omega

theorem short_penalty {n : ℕ} (T : LeafTree n) (t : BetweenConstraint n) :
    bit (¬ ((rank T t.first < rank T t.middle ∧ rank T t.middle < rank T t.last) ∨
      (rank T t.last < rank T t.middle ∧ rank T t.middle < rank T t.first))) ≤
      6 - (2 * bit (Displays T (anchorQuery t.first t.middle)) +
      3 * bit (Displays T (anchorQuery t.middle t.first)) +
      2 * bit (Displays T (anchorQuery t.middle t.last)) +
      2 * bit (Displays T (firstQuery t)) + 3 * bit (Displays T (lastQuery t))) := by
  classical
  have hd := end_queries_disjoint T t
  have ha : rank T t.first < rank T t.middle → rank T t.middle < rank T t.last →
      Displays T (firstQuery t) := by
    intro x y
    exact (rank_triplet_iff _ _ _ _ x.ne (lt_trans x y).ne y.ne).mpr ⟨x, lt_trans x y⟩
  have hb : rank T t.middle < rank T t.first → rank T t.middle < rank T t.last →
      ¬ Displays T (firstQuery t) := by
    intro x y he
    have eq₁ := lcp_of_lt (T.address (some t.middle)) (T.address (some t.first))
      (T.address none) x
    have eq₂ := lcp_of_lt (T.address (some t.middle)) (T.address (some t.last))
      (T.address none) y
    rw [lcp_comm] at eq₁
    have hh := he.1
    simp only [firstQuery] at hh
    omega
  have hc : rank T t.middle < rank T t.first → Displays T (lastQuery t) →
      rank T t.last < rank T t.middle := by
    intro x he
    have eq := lcp_of_lt (T.address (some t.middle)) (T.address (some t.first))
      (T.address none) x
    rw [lcp_comm] at eq
    have hle := lcp_lower (T.address (some t.last)) (T.address (some t.middle)) (T.address none)
    have hh := he.2
    simp only [lastQuery] at hh
    unfold rank
    omega
  simp only [anchor_iff, bit]
  split_ifs <;> norm_num
  all_goals exfalso; grind

theorem short_error {n k : ℕ} (μ : Mixture n k) (t : BetweenConstraint n)
    {ε : ℝ} (ha : 1 / 2 - ε ≤ mass μ (anchorQuery t.first t.middle))
    (hb : 1 / 2 - ε ≤ mass μ (anchorQuery t.middle t.first))
    (hc : 1 / 2 - ε ≤ mass μ (anchorQuery t.middle t.last))
    (he : 1 / 2 - ε ≤ mass μ (firstQuery t)) (hf : 1 / 2 - ε ≤ mass μ (lastQuery t)) :
    ∑ i, μ.weight i * bit (¬ ((rank (μ.tree i) t.first < rank (μ.tree i) t.middle ∧
        rank (μ.tree i) t.middle < rank (μ.tree i) t.last) ∨
      (rank (μ.tree i) t.last < rank (μ.tree i) t.middle ∧
        rank (μ.tree i) t.middle < rank (μ.tree i) t.first))) ≤ 12 * ε := by
  have h := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => mul_le_mul_of_nonneg_left (short_penalty (μ.tree i) t) (μ.nonnegative i))
  simp only [mul_sub, mul_add, mul_left_comm (μ.weight _) (2 : ℝ),
    mul_left_comm (μ.weight _) (3 : ℝ), Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.sum_mul, μ.normalized] at h
  unfold mass at ha hb hc he hf
  linarith

theorem short_decode {n k : ℕ} (μ : Mixture n k) (I : Finset (BetweenConstraint n))
    {ε : ℝ} (he : 12 * ε * I.card < 1)
    (hm : ∀ t ∈ I, 1 / 2 - ε ≤ mass μ (anchorQuery t.first t.middle) ∧
       1 / 2 - ε ≤ mass μ (anchorQuery t.middle t.first) ∧
       1 / 2 - ε ≤ mass μ (anchorQuery t.middle t.last) ∧
       1 / 2 - ε ≤ mass μ (firstQuery t) ∧ 1 / 2 - ε ≤ mass μ (lastQuery t)) :
    Satisfiable I := by
  classical
  let good := fun (i : Fin k) (t : BetweenConstraint n) =>
    (rank (μ.tree i) t.first < rank (μ.tree i) t.middle ∧
        rank (μ.tree i) t.middle < rank (μ.tree i) t.last) ∨
    (rank (μ.tree i) t.last < rank (μ.tree i) t.middle ∧
        rank (μ.tree i) t.middle < rank (μ.tree i) t.first)
  have low (t : BetweenConstraint n) (ht : t ∈ I) :
      ∑ i, μ.weight i * bit (¬ good i t) ≤ 12 * ε := by
    obtain ⟨a,b,c,e,f⟩ := hm t ht
    exact short_error μ t a b c e f
  have hi : ∃ i, ∀ t ∈ I, good i t := by
    by_contra! h
    have bound (i : Fin k) : μ.weight i ≤ ∑ t ∈ I, μ.weight i * bit (¬ good i t) := by
      obtain ⟨t,ht,hbad⟩ := h i
      have hh := Finset.single_le_sum (f := fun t => μ.weight i * bit (¬ good i t))
        (fun u _ => mul_nonneg (μ.nonnegative i)
          (show 0 ≤ bit (¬ good i u) by unfold bit; split <;> norm_num)) ht
      simpa [bit, hbad] using hh
    have hu := Finset.sum_le_sum low
    rw [Finset.sum_comm, Finset.sum_const, nsmul_eq_mul] at hu
    have hl := Finset.sum_le_sum (s := Finset.univ) (fun i _ => bound i)
    rw [μ.normalized] at hl
    linarith
  obtain ⟨i, h⟩ := hi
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
  rcases h t ht with h | h
  · exact Or.inl ⟨tieBreak_lt _ _ _ h.1, tieBreak_lt _ _ _ h.2⟩
  · exact Or.inr ⟨tieBreak_lt _ _ _ h.1, tieBreak_lt _ _ _ h.2⟩
end ExpectedSubtrees
