import BlockParsimony.Minima
import BlockParsimony.SharpDefs

namespace BlockParsimony
open scoped BigOperators

variable {V E B C : Type*} [DecidableEq E] [DecidableEq B] [DecidableEq C]

/-- Oppositely colored endpoints of a literal walk force a changed edge. -/
theorem score_positive_of_walk (N : Incidence V E) (S : Finset E) (x : V → C)
    {u v : V} (p : Walk N u v) (hp : p.edges ⊆ S) (hneq : x u ≠ x v) :
    1 ≤ score N S x := by
  classical
  apply Nat.succ_le_of_lt
  apply Finset.card_pos.mpr
  by_contra hnone
  apply hneq
  apply walk_equal_of_unchanged p x
  intro e he
  by_contra hchange
  exact hnone ⟨e, Finset.mem_filter.mpr ⟨hp he, hchange⟩⟩

theorem fan_good_spans {q : ℕ} (i₀ : Fin q) : Spans (fan q) (fanGoodEdges i₀) := by
  apply spans_of_root_walks .left (fanGoodRootPath i₀)
  intro v
  cases v <;> simp [fanGoodRootPath, Walk.edges, fanGoodEdges,
    Finset.insert_subset_iff, Finset.singleton_subset_iff, Finset.mem_filter]

theorem fan_bad_spans {q : ℕ} (i₀ : Fin q) : Spans (fan q) (fanBadEdges i₀) := by
  apply spans_of_root_walks .right (fanBadRootPath i₀)
  intro v
  cases v <;> simp [fanBadRootPath, Walk.edges, fanBadEdges,
    Finset.insert_subset_iff, Finset.singleton_subset_iff, Finset.mem_filter]

theorem fan_good_feasible (q : ℕ) : ∀ v : FanVertex q, fanGoodColor v ∈ fanAllowed v := by
  intro v
  cases v <;> simp [fanGoodColor, fanAllowed]

theorem fan_bad_feasible (q : ℕ) : ∀ v : FanVertex q, fanBadColor v ∈ fanAllowed v := by
  intro v
  cases v <;> simp [fanBadColor, fanAllowed]

/-- The good spanning graph has an explicit one-change extension. -/
theorem fan_good_score {q : ℕ} (i₀ : Fin q) :
    score (fan q) (fanGoodEdges i₀) fanGoodColor = 1 := by
  have heq : changes (fan q) (fanGoodEdges i₀) fanGoodColor = {FanEdge.right i₀} := by
    ext e
    simp only [changes, fanGoodEdges, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.mem_singleton]
    cases e <;> simp [fan, fanGoodColor]
  simp [score, heq]

/-- The bad spanning graph has an explicit q-change extension. -/
theorem fan_bad_score {q : ℕ} (i₀ : Fin q) :
    score (fan q) (fanBadEdges i₀) fanBadColor = q := by
  have heq : changes (fan q) (fanBadEdges i₀) fanBadColor =
      (Finset.univ : Finset (Fin q)).image FanEdge.one := by
    ext e
    simp only [changes, fanBadEdges, Finset.mem_filter, Finset.mem_univ, true_and]
    cases e <;> simp [fan, fanBadColor, Finset.mem_image]
  unfold score
  rw [heq, Finset.card_image_of_injective]
  · exact Fintype.card_fin q
  · intro i j h
    exact FanEdge.one.inj h

/-- Every feasible coloring pays at least one change on any spanning graph. -/
theorem fan_spanning_lower {q : ℕ} (i₀ : Fin q) (S : Finset (FanEdge q))
    (hspan : Spans (fan q) S) (x : Colorings (fanAllowed (q := q))) :
    1 ≤ score (fan q) S x.val := by
  obtain ⟨p, hp⟩ := hspan (.zero i₀) (.one i₀)
  apply score_positive_of_walk (fan q) S x.val p hp
  have hz : x.val (.zero i₀) = false := by simpa [fanAllowed] using x.property (.zero i₀)
  have ho : x.val (.one i₀) = true := by simpa [fanAllowed] using x.property (.one i₀)
  simp [hz, ho]

/-- The q opposite-state taxon paths use disjoint indexed edge pieces. -/
theorem fan_bad_lower {q : ℕ} (i₀ : Fin q) (x : Colorings (fanAllowed (q := q))) :
    q ≤ score (fan q) (fanBadEdges i₀) x.val := by
  have hl : ∀ i : Fin q,
      1 ≤ localScore (fan q) (fanBadEdges i₀) fanIndex i x.val := by
    intro i
    apply score_positive_of_walk (fan q) _ x.val (fanPairPath i)
    · simp only [fanPairPath, Walk.edges, Finset.insert_subset_iff, Finset.empty_subset,
        piece, fanBadEdges, Finset.mem_filter, Finset.mem_univ, true_and]
      simp [fanIndex]
    · have hz : x.val (.zero i) = false := by simpa [fanAllowed] using x.property (.zero i)
      have ho : x.val (.one i) = true := by simpa [fanAllowed] using x.property (.one i)
      simp [hz, ho]
  calc
    q = ∑ _i : Fin q, 1 := by simp
    _ ≤ ∑ i : Fin q, localScore (fan q) (fanBadEdges i₀) fanIndex i x.val :=
      Finset.sum_le_sum (fun i _ => hl i)
    _ = score (fan q) (fanBadEdges i₀) x.val := sum_local_scores _ _ _ _

/-- Exact scores for concrete, uniform graph witnesses. -/
theorem fan_exact_scores {q : ℕ} (i₀ : Fin q)
    [Nonempty (Colorings (fanAllowed (q := q)))] :
    parsimony (fan q) (fanGoodEdges i₀) fanAllowed = 1 ∧
      parsimony (fan q) (fanBadEdges i₀) fanAllowed = q := by
  constructor
  · apply Nat.le_antisymm
    · exact (parsimony_le _ _ _ ⟨fanGoodColor, fan_good_feasible q⟩).trans_eq (fan_good_score i₀)
    · exact le_minimum _ 1 (fan_spanning_lower i₀ _ (fan_good_spans i₀))
  · apply Nat.le_antisymm
    · exact (parsimony_le _ _ _ ⟨fanBadColor, fan_bad_feasible q⟩).trans_eq (fan_bad_score i₀)
    · exact le_minimum _ q (fan_bad_lower i₀)

/-- The good witness is optimal even among an arbitrary larger family of
spanning subgraphs; the bad witness attains ratio q. -/
theorem fan_sharp_family {q : ℕ} (i₀ : Fin q) (family : Finset (Finset (FanEdge q)))
    [Nonempty (Members family)] [Nonempty (Colorings (fanAllowed (q := q)))]
    (hspan : ∀ S ∈ family, Spans (fan q) S) (hgood : fanGoodEdges i₀ ∈ family) :
    softScore (fan q) family fanAllowed = 1 ∧
      parsimony (fan q) (fanBadEdges i₀) fanAllowed =
        q * softScore (fan q) family fanAllowed := by
  have hs : softScore (fan q) family fanAllowed = 1 := by
    apply Nat.le_antisymm
    · exact (soft_le_parsimony _ family _ hgood _).trans_eq (fan_exact_scores i₀).1
    · apply le_minimum
      intro z
      exact fan_spanning_lower i₀ z.1.val (hspan _ z.1.property) z.2
  exact ⟨hs, by rw [hs, Nat.mul_one]; exact (fan_exact_scores i₀).2⟩

end BlockParsimony
