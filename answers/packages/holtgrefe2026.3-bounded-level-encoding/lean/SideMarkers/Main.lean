module

public import SideMarkers.Defs
import all SideMarkers.Defs

public section

namespace SideMarkers

/-- Lemma 2. Once an undirected component is rooted at a preserved reticulation,
    an edge with different endpoint depths cannot have its ends exchanged. -/
theorem rooted_edge_cannot_be_reversed {V : Type*} (depth : V → ℕ)
    (automorphism : V ≃ V) (u v : V)
    (hpreserved : ∀ w, depth (automorphism w) = depth w)
    (hadjacent : depth u + 1 = depth v) :
    ¬ (automorphism u = v ∧ automorphism v = u) := by
  rintro ⟨swap, _⟩
  have depths := hpreserved u
  rw [swap] at depths
  omega

/-- Lemma 2. Cycle rank and indegrees leave exactly one forest component
    without a reticulation after the one-reticulation components are removed. -/
theorem one_reticulation_free_component (vertices undirectedEdges components r : ℕ)
    (hcycle : undirectedEdges + 2 * r + 1 = vertices + r)
    (hforest : undirectedEdges + components = vertices) :
    components = r + 1 := by
  omega

/-- Lemma 3. Distinct order of the two center markers obstructs reversal. -/
theorem two_markers_fix_direction {L : Type*} (a b : L) (hne : a ≠ b) :
    ([a, b] : List L).reverse ≠ [a, b] := by
  intro eq
  have head := congrArg List.head? eq
  exact hne (by simpa using head.symm)

/-- Lemma 3. A marker bound plus two comparison leaves fits arity 5r. -/
theorem marker_budget (r : ℕ) (hr : 2 ≤ r) :
    markerBound r + 2 ≤ 5 * r := by
  unfold markerBound
  omega

/-- Lemma 3. Singleton membership and pair order determine a word without
    repetitions. The fixed markers can stay present in every comparison. -/
theorem word_decoded_from_extensions {L : Type*} [DecidableEq L]
    (labels markers : Finset L) (left right : List L)
    (_hleft : left.Nodup) (_hright : right.Nodup)
    (leftIn : ∀ x ∈ left, x ∈ labels) (rightIn : ∀ x ∈ right, x ∈ labels)
    (hquery : ∀ extras : Finset L, extras ⊆ labels → extras.card ≤ 2 →
      restrictWord (markers ∪ extras) left = restrictWord (markers ∪ extras) right) :
    left = right := by
  have filter_twice (word : List L) (extras : Finset L) :
      restrictWord extras (restrictWord (markers ∪ extras) word) = restrictWord extras word := by
    simp only [restrictWord, List.filter_filter]
    congr 1
    funext x
    by_cases h : x ∈ extras <;> simp [h]
  have querySmall (extras : Finset L) (subset : extras ⊆ labels) (card : extras.card ≤ 2) :
      restrictWord extras left = restrictWord extras right := by
    have both := congrArg (restrictWord extras) (hquery extras subset card)
    simpa only [filter_twice] using both
  clear hquery filter_twice markers _hleft _hright
  induction left generalizing right with
  | nil =>
    cases right with
    | nil => rfl
    | cons b right =>
      have hb : b ∈ labels := rightIn b (by simp)
      have query := querySmall {b} (by simpa using hb) (by simp)
      simp [restrictWord] at query
  | cons a left ih =>
    have ha : a ∈ labels := leftIn a (by simp)
    cases right with
    | nil =>
      have query := querySmall {a} (by simpa using ha) (by simp)
      simp [restrictWord] at query
    | cons b right =>
      have hb : b ∈ labels := rightIn b (by simp)
      have query := querySmall {a, b} (Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb)) (by
        exact (Finset.card_insert_le _ _).trans (by simp))
      have heads : a = b := by
        simpa [restrictWord] using congrArg List.head? query
      subst b
      congr 1
      refine ih right (fun x hx => leftIn x (by simp [hx])) ?_ ?_
      · exact fun x hx => rightIn x (by simp [hx])
      · intro extras subset card
        have h := querySmall extras subset card
        by_cases ha : a ∈ extras <;> simpa [restrictWord, ha] using h

/-- Lemma 3. After compatible alignment, a single family of anchor extensions
    recovers the entire side decoration. -/
theorem decoration_decoded_from_extensions {S L : Type*} [DecidableEq L]
    (labels markers : Finset L) (left right : Decoration S L)
    (hleft : ∀ s, (left s).Nodup) (hright : ∀ s, (right s).Nodup)
    (leftIn : ∀ s x, x ∈ left s → x ∈ labels)
    (rightIn : ∀ s x, x ∈ right s → x ∈ labels)
    (hquery : ∀ s (extras : Finset L), extras ⊆ labels → extras.card ≤ 2 →
      restrictWord (markers ∪ extras) (left s) = restrictWord (markers ∪ extras) (right s)) :
    left = right := by
  funext s
  exact word_decoded_from_extensions labels markers (left s) (right s)
    (hleft s) (hright s) (leftIn s) (rightIn s) (hquery s)

end SideMarkers
