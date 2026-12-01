import DegreeFour.Main

open scoped BigOperators

namespace DegreeFourChallenge
open DegreeFour

theorem labelled_alignment (rs : List Resolution) (i j : ℕ) (hij : i < j) :
    paint (singleCharacter true i) (labelTree rs) = vertexTree rs i ∧
      paint (edgeCharacter i j) (labelTree rs) = edgeTree rs i j := by
  exact DegreeFour.labelled_alignment rs i j hij

theorem refinement_enumeration (offset n : ℕ) (t : LabelTree) :
    SpineRefinement offset n t ↔
      ∃ rs : List Resolution, rs.length = n ∧ labelSpine offset rs = t := by
  exact DegreeFour.refinement_enumeration offset n t

theorem taxon_count (rs : List Resolution) (i j : ℕ) :
    leafCount (vertexTree rs i) = 4 * rs.length + 2 ∧
      leafCount (edgeTree rs i j) = 4 * rs.length + 2 := by
  exact DegreeFour.taxon_count rs i j

theorem vertex_score (rs : List Resolution) (i : ℕ) (hi : i < rs.length) :
    score (vertexTree rs i) + (if rs[i] = .B then 1 else 0) = 2 * rs.length := by
  exact DegreeFour.vertex_score rs i hi

theorem edge_score (rs : List Resolution) (i j : ℕ) (hij : i < j)
    (hj : j < rs.length) :
    score (edgeTree rs i j) + 2 =
      2 * rs.length + (if rs[i] ≠ .A ∧ rs[j] ≠ .A then 1 else 0) := by
  exact DegreeFour.edge_score rs i j hij hj

theorem total_score_identity {n : ℕ} (r : Assignment n) (E : Edges n)
    (hE : Ordered E) :
    (totalScore r E : ℤ) = baseline n E.card - (selected r).card +
      (penaltyEdges r E).card := by
  exact DegreeFour.total_score_identity r E hE

theorem extract_certificate {n : ℕ} (r : Assignment n) (E : Edges n)
    (hE : Ordered E) :
    Independent E (cleanup E (selected r)) ∧
      baseline n E.card ≤ (totalScore r E : ℤ) + (cleanup E (selected r)).card := by
  exact DegreeFour.extract_certificate r E hE

theorem realize_certificate {n : ℕ} (E : Edges n) (S : Finset (Fin n))
    (hE : Ordered E) (hS : Independent E S) :
    (totalScore (fromSet S) E : ℤ) = baseline n E.card - S.card := by
  exact DegreeFour.realize_certificate E S hE hS

theorem budget_equivalence {n : ℕ} (E : Edges n) (hE : Ordered E) (k : ℕ) :
    (∃ r : Assignment n, (totalScore r E : ℤ) ≤ baseline n E.card - k) ↔
      ∃ S : Finset (Fin n), Independent E S ∧ k ≤ S.card := by
  exact DegreeFour.budget_equivalence E hE k

theorem exact_optimum {n : ℕ} (E : Edges n) (hE : Ordered E)
    (S : Finset (Fin n)) (hS : Independent E S)
    (hmax : ∀ I : Finset (Fin n), Independent E I → I.card ≤ S.card) :
    (totalScore (fromSet S) E : ℤ) = baseline n E.card - S.card ∧
      ∀ r : Assignment n, totalScore (fromSet S) E ≤ totalScore r E := by
  exact DegreeFour.exact_optimum E hE S hS hmax

end DegreeFourChallenge
