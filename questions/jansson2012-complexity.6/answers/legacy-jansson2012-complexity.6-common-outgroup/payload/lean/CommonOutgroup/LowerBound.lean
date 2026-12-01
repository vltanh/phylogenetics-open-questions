import CommonOutgroup.Base

namespace CommonOutgroup

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The key witness argument does not need laminarity: it holds for any family
of clusters. Hence the later optimum statement covers every rooted tree. -/
theorem fallback_display {H : Hierarchy V} {x p y : V}
    (hxp : Displays H (some x) (some p) none)
    (hxy : ¬ Displays H (some x) (some y) none) :
    Displays H (some x) (some p) (some y) := by
  rcases hxp with ⟨C, hC, hx, hp, hz⟩
  exact ⟨C, hC, hx, hp, fun hy => hxy ⟨C, hC, hx, hy, hz⟩⟩

theorem encodePair_displayed (H : Hierarchy V) (p : V → V)
    (hp : ∀ x, x ≠ p x ∧ Displays H (some x) (some (p x)) none)
    (xy : DistinctPairs V) : OrientedDisplay H (encodePair H p xy) := by
  classical
  unfold encodePair
  split_ifs with h
  · exact ⟨by simpa using xy.2, h⟩
  · exact ⟨by simpa using (hp xy.1.1).1, fallback_display (hp xy.1.1).2 h⟩

theorem encodePair_injective (H : Hierarchy V) (p : V → V) :
    Function.Injective (encodePair H p) := by
  classical
  intro a b hab
  have hx : a.1.1 = b.1.1 := by
    have h := congrArg Prod.fst hab
    simpa only [encodePair, apply_ite, Prod.fst, ite_self, Option.some.injEq] using h
  by_cases ha : Displays H (some a.1.1) (some a.1.2) none
  · by_cases hb : Displays H (some b.1.1) (some b.1.2) none
    · have hy : a.1.2 = b.1.2 := by
        have h := congrArg (fun t : Triple V => t.2.1) hab
        simpa [encodePair, ha, hb] using h
      exact Subtype.ext (Prod.ext hx hy)
    · have h := congrArg (fun t : Triple V => t.2.2) hab
      simp [encodePair, ha, hb] at h
  · by_cases hb : Displays H (some b.1.1) (some b.1.2) none
    · have h := congrArg (fun t : Triple V => t.2.2) hab
      simp [encodePair, ha, hb] at h
    · have hy : a.1.2 = b.1.2 := by
        have h := congrArg (fun t : Triple V => t.2.2) hab
        simpa [encodePair, ha, hb] using h
      exact Subtype.ext (Prod.ext hx hy)

theorem common_outgroup_oriented_lower_bound (G : SimpleGraph V)
    (hG : Covered G) (H : Hierarchy V) (hH : Fits G H) :
    Fintype.card V * (Fintype.card V - 1) ≤ orientedScore H := by
  classical
  choose p hp using hG
  have hpartner : ∀ x, x ≠ p x ∧ Displays H (some x) (some (p x)) none :=
    fun x => ⟨G.ne_of_adj (hp x), hH x (p x) (hp x)⟩
  let f : DistinctPairs V → Displayed H :=
    fun xy => ⟨encodePair H p xy, encodePair_displayed H p hpartner xy⟩
  have hf : Function.Injective f := by
    intro a b hab
    exact encodePair_injective H p (congrArg Subtype.val hab)
  simpa only [distinctPairs_card, orientedScore] using Fintype.card_le_of_injective f hf

theorem common_outgroup_lower_bound (G : SimpleGraph V)
    (hG : Covered G) (H : Hierarchy V) (hH : Fits G H) :
    (Fintype.card V).choose 2 ≤ score H := by
  rw [Nat.choose_two_right, score]
  exact Nat.div_le_div_right (common_outgroup_oriented_lower_bound G hG H hH)

/-- The explicit tree is feasible and is no worse than every feasible hierarchy;
in particular it is optimal among all rooted phylogenetic trees. -/
theorem common_outgroup_optimum (G : SimpleGraph V) (hG : Covered G)
    (hV : 2 ≤ Fintype.card V) :
    IsTree (canonical (V := V)) ∧ Fits G (canonical (V := V)) ∧
    score (canonical (V := V)) = (Fintype.card V).choose 2 ∧
    ∀ H : Hierarchy V, Fits G H → score (canonical (V := V)) ≤ score H := by
  refine ⟨canonical_tree hV, canonical_fits G, canonical_score, ?_⟩
  intro H hH
  rw [canonical_score]
  exact common_outgroup_lower_bound G hG H hH

theorem common_outgroup_extra_optimum (G : SimpleGraph V) (hG : Covered G)
    (H : Hierarchy V) (hH : Fits G H) :
    extraScore G (canonical (V := V)) = (Fintype.card V).choose 2 - inputSize G ∧
    extraScore G (canonical (V := V)) ≤ extraScore G H := by
  constructor
  · simp only [extraScore, canonical_score]
  · apply Nat.sub_le_sub_right
    rw [canonical_score]
    exact common_outgroup_lower_bound G hG H hH

end CommonOutgroup
