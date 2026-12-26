module
public import AlignmentDetours.Splice

public section

namespace AlignmentDetours

theorem strict_cost_iff_hull_omits_zero {J : Type} [Fintype J]
    (rows : Set (Summary J)) (finite : rows.Finite) :
    (∃ w : J → ℝ, ∀ d ∈ rows, 0 < cost w d) ↔
      (0 : J → ℝ) ∉ convexHull ℝ (realSummary '' rows) := by
  classical
  constructor
  · rintro ⟨w, hw⟩ h
    let score (x : J → ℝ) := ∑ j, w j * x j
    have linear : IsLinearMap ℝ score := by
      constructor
      · intro x y
        simp [score, Pi.add_apply, mul_add, Finset.sum_add_distrib]
      · intro a x
        simp only [score, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
    have subset : realSummary '' rows ⊆ {x : J → ℝ | 0 < score x} := by
      rintro _ ⟨d, hd, rfl⟩
      exact hw d hd
    have t := convexHull_min subset (convex_halfSpace_gt linear 0) h
    simp [score] at t
  · intro h
    have closed := (finite.image realSummary).isCompact_convexHull ℝ |>.isClosed
    obtain ⟨f, u, hl, hu⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ _) closed h
    let w (j : J) := - f (Pi.single j 1)
    refine ⟨w, fun d hd => ?_⟩
    have hs : (∑ j : J, realSummary d j • Pi.single j (1 : ℝ)) = realSummary d := by
      ext j
      simp [Finset.sum_apply, Pi.smul_apply, Pi.single_apply]
    have hf : f (realSummary d) = ∑ j, f (realSummary d j • Pi.single j (1 : ℝ)) := by
      rw [← map_sum, hs]
    have costeq : cost w d = -f (realSummary d) := by
      rw [hf, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ => by
        simp [w, map_smul, realSummary]
        ring
    rw [costeq]
    have hu0 : u < 0 := by simpa using hu
    have fd := hl (realSummary d) (subset_convexHull ℝ _ ⟨d,hd,rfl⟩)
    linarith

theorem alignment_arc_increases_rank (n m : ℕ) (u v : Vertex) (h : alignmentArc n m u v) :
    vertexRank n m u < vertexRank n m v := by
  cases u with
  | source =>
      cases v with
      | source => simp [alignmentArc] at h
      | sink => simp [vertexRank]
      | atPrefix i j a =>
          cases a <;> simp_all [alignmentArc, vertexRank, dx, dy]
  | sink => cases v <;> simp [alignmentArc] at h
  | atPrefix i j a =>
      cases v with
      | source => simp [alignmentArc] at h
      | sink => simp_all [alignmentArc, vertexRank]
      | atPrefix u v b =>
          cases b <;> simp_all [alignmentArc, vertexRank, dx, dy]
          omega

theorem projection_preserves_conserved_summary {ell : ℕ} (a b : Summary (FullCoord ell))
    (hD : ∀ i, deletionTotal a i = deletionTotal b i)
    (hI : ∀ j, insertionTotal a j = insertionTotal b j)
    (hT : historyTotal a = historyTotal b) :
    restrictSummary a = restrictSummary b ↔ a = b := by
  constructor
  · intro h
    have hv (c : Coord ell) : a (includeCoord c) = b (includeCoord c) := congrFun h c
    have hM (p : Fin ell × Fin ell) : a (.inl p) = b (.inl p) := hv (.inl p)
    funext c
    rcases c with p | ⟨v | ⟨i | j⟩⟩
    · exact hM p
    · by_cases hd : v = (.deleteCol,.deleteCol)
      · subst v
        have eq : ∑ c : Coord ell, a (includeCoord c) = ∑ c : Coord ell, b (includeCoord c) :=
          Finset.sum_congr rfl fun c _ => hv c
        exact add_right_cancel (hT.trans (congrArg (b (.inr (.inl (.deleteCol,.deleteCol))) + ·) eq.symm))
      · exact hv (.inr ⟨v,hd⟩)
    · have eq : (∑ j : Fin ell, a (.inl (i,j))) = ∑ j : Fin ell, b (.inl (i,j)) :=
        Finset.sum_congr rfl fun j _ => hM (i,j)
      have hd := hD i
      unfold deletionTotal at hd
      rw [← eq] at hd
      exact add_right_cancel hd
    · have eq : (∑ i : Fin ell, a (.inl (i,j))) = ∑ i : Fin ell, b (.inl (i,j)) :=
        Finset.sum_congr rfl fun i _ => hM (i,j)
      have hi := hI j
      unfold insertionTotal at hi
      rw [← eq] at hi
      exact add_right_cancel hi
  · intro h; rw [h]

end AlignmentDetours
