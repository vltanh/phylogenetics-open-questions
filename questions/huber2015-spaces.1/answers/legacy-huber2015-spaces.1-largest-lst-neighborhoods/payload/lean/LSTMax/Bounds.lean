import LSTMax.Structure

namespace LSTMax

/-- Proposition 3.1(a): the score is the universal affine bound minus an
explicit nonnegative structural deficit. -/
theorem score_deficit_identity (T : Block) :
    T.score + (T.deficit : Int) = 4 * (T.taxa : Int) - 10 := by
  have h := degree_identity T
  simp only [Block.score, Block.deficit]
  omega

/-- Proposition 3.1(b): every obstruction to extremality has a positive
coefficient.  This is the central identity of the proof. -/
theorem slack_identity (T : Block) :
    7 * T.deficit + 5 = T.taxa + 3 * T.waste + T.counts.squares
      + 9 * T.counts.triangles + 13 * T.counts.excess + 11 * T.counts.links := by
  have hd := degree_identity T
  have hi := incidence_identity T
  simp only [Block.deficit]
  omega

/-- Theorem 3.2(a): the bound holds uniformly on the entire block grammar. -/
theorem score_le_bound (T : Block) : T.score ≤ bound T.taxa := by
  have h := slack_identity T
  have hd : (T.taxa + 1) / 7 ≤ T.deficit := by omega
  have hs := score_deficit_identity T
  simp only [bound]
  omega

/-- Theorem 3.2(b): a complete structural characterization of equality. -/
theorem score_eq_bound_iff (T : Block) :
    T.score = bound T.taxa ↔ T.isExtremalForm := by
  have hs := score_deficit_identity T
  have hslack := slack_identity T
  constructor
  · intro h
    have hd : T.deficit = (T.taxa + 1) / 7 := by
      simp only [bound] at h
      omega
    have hsmall : 3 * T.waste + T.counts.squares + 9 * T.counts.triangles
        + 13 * T.counts.excess + 11 * T.counts.links ≤ 6 := by omega
    have htri : T.counts.triangles = 0 := by omega
    have hexc : T.counts.excess = 0 := by omega
    have hlinks : T.counts.links = 0 := by omega
    refine ⟨(goodCycles_iff T).2 ⟨htri, hexc⟩, hlinks, ?_⟩
    simp only [Block.deficit, htri, hexc, hlinks] at hd
    omega
  · rintro ⟨hgood, hlinks, ht⟩
    obtain ⟨htri, hexc⟩ := (goodCycles_iff T).1 hgood
    simp only [Block.deficit, htri, hexc, hlinks] at hs
    simp only [bound]
    omega

/-- Corollary 3.3: a quantitative certificate for near-maximal blocks. -/
theorem near_maximal_obstructions (T : Block) (g : Nat)
    (h : bound T.taxa - T.score ≤ (g : Int)) :
    3 * T.waste + T.counts.squares + 9 * T.counts.triangles
      + 13 * T.counts.excess + 11 * T.counts.links ≤ 7 * g + 6 := by
  have hs := score_deficit_identity T
  have hslack := slack_identity T
  simp only [bound] at h
  omega

/-- Corollary 3.4: the exact residue controls all exceptional square
cycles and ordinary-vertex incidences in a maximizing block. -/
theorem extremal_residue (T : Block) (h : T.score = bound T.taxa) :
    3 * T.waste + T.counts.squares + (T.taxa + 1) % 7 = 6 := by
  have hex := (score_eq_bound_iff T).1 h
  obtain ⟨hgood, hlinks, ht⟩ := hex
  obtain ⟨htri, hexc⟩ := (goodCycles_iff T).1 hgood
  have hslack := slack_identity T
  simp only [Block.deficit, htri, hexc, hlinks] at hslack
  omega

theorem extremal_sparse (T : Block) (h : T.score = bound T.taxa) :
    T.counts.squares ≤ 6 ∧ T.waste ≤ 2 ∧
      ((T.taxa + 1) % 7 = 6 → T.counts.squares = 0 ∧ T.waste = 0) := by
  have hr := extremal_residue T h
  omega

end LSTMax
