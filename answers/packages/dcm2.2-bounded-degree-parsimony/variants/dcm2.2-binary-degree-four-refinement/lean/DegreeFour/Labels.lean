import DegreeFour.Defs

namespace DegreeFour

lemma paint_gadget (f : Taxon → Bool) (r : Resolution) (a b tail : LabelTree) :
    paint f (labelGadget r a b tail) = gadget r (paint f a) (paint f b) (paint f tail) := by
  cases r <;> rfl

lemma paint_spine_congr (f g : Taxon → Bool) (offset : ℕ) (rs : List Resolution)
    (hr : f .right = g .right)
    (hp : ∀ j, offset ≤ j → ∀ p c, f (.port j p c) = g (.port j p c)) :
    paint f (labelSpine offset rs) = paint g (labelSpine offset rs) := by
  induction rs generalizing offset with
  | nil => simp [labelSpine, paint, hr]
  | cons r rs ih =>
      simp only [labelSpine, paint_gadget]
      have hpa : paint f (labelPort offset false) = paint g (labelPort offset false) := by
        simp [labelPort, paint, hp offset (le_refl offset)]
      have hpb : paint f (labelPort offset true) = paint g (labelPort offset true) := by
        simp [labelPort, paint, hp offset (le_refl offset)]
      rw [hpa, hpb, ih (offset + 1)]
      intro j hj p c
      exact hp j (by omega) p c

lemma paint_neutral_spine (f : Taxon → Bool) (offset : ℕ) (rs : List Resolution)
    (hr : f .right = true)
    (hp : ∀ j, offset ≤ j → ∀ p c, f (.port j p c) = c) :
    paint f (labelSpine offset rs) = neutralSpine rs := by
  induction rs generalizing offset with
  | nil => simp [labelSpine, paint, neutralSpine, hr]
  | cons r rs ih =>
      simp only [labelSpine, paint_gadget, neutralSpine]
      have hpa : paint f (labelPort offset false) = neutralPort := by
        simp [labelPort, paint, neutralPort, hp offset (le_refl offset)]
      have hpb : paint f (labelPort offset true) = neutralPort := by
        simp [labelPort, paint, neutralPort, hp offset (le_refl offset)]
      rw [hpa, hpb, ih (offset + 1)]
      intro j hj p c
      exact hp j (by omega) p c

lemma paint_single_spine (reverse : Bool) (offset : ℕ) (rs : List Resolution) (i : ℕ) :
    paint (singleCharacter reverse (offset + i)) (labelSpine offset rs) =
      activeSpine reverse rs i := by
  induction rs generalizing offset i with
  | nil => simp [labelSpine, paint, singleCharacter, activeSpine]
  | cons r rs ih =>
      cases i with
      | zero =>
          simp only [Nat.add_zero, labelSpine, paint_gadget]
          have ht : paint (singleCharacter reverse offset) (labelSpine (offset + 1) rs) =
              neutralSpine rs := by
            apply paint_neutral_spine
            · rfl
            · intro j hj p c
              have hne : j ≠ offset := by omega
              simp [singleCharacter, hne]
          rw [ht]
          cases reverse <;>
            simp [paint, labelPort, singleCharacter, activeSpine, zeroPort, onePort]
      | succ i =>
          have hne : offset ≠ offset + (i + 1) := by omega
          have hi : offset + (i + 1) = (offset + 1) + i := by omega
          simp only [labelSpine, paint_gadget, activeSpine]
          have ht := ih (offset + 1) i
          rw [← hi] at ht
          rw [ht]
          simp [paint, labelPort, singleCharacter, hne, neutralPort]

lemma paint_pair_spine (offset : ℕ) (rs : List Resolution) (i j : ℕ) (hij : i < j) :
    paint (edgeCharacter (offset + i) (offset + j)) (labelSpine offset rs) =
      pairSpine rs i j := by
  induction rs generalizing offset i j with
  | nil => simp [labelSpine, paint, edgeCharacter, pairSpine]
  | cons r rs ih =>
      cases j with
      | zero => omega
      | succ j =>
          cases i with
          | zero =>
              simp only [Nat.add_zero, labelSpine, paint_gadget, pairSpine]
              have hi : offset + (j + 1) = (offset + 1) + j := by omega
              have ht : paint (edgeCharacter offset (offset + (j + 1)))
                  (labelSpine (offset + 1) rs) = activeSpine false rs j := by
                calc
                  _ = paint (singleCharacter false (offset + (j + 1)))
                      (labelSpine (offset + 1) rs) := by
                        apply paint_spine_congr
                        · rfl
                        · intro k hk p c
                          have hne : k ≠ offset := by omega
                          simp [edgeCharacter, singleCharacter, hne]
                  _ = activeSpine false rs j := by
                        rw [hi]
                        exact paint_single_spine false (offset + 1) rs j
              rw [ht]
              simp [paint, labelPort, edgeCharacter, zeroPort, onePort]
          | succ i =>
              have hij' : i < j := by omega
              have hi : offset + (i + 1) = (offset + 1) + i := by omega
              have hj : offset + (j + 1) = (offset + 1) + j := by omega
              have hni : offset ≠ offset + (i + 1) := by omega
              have hnj : offset ≠ offset + (j + 1) := by omega
              simp only [labelSpine, paint_gadget, pairSpine]
              have ht := ih (offset + 1) i j hij'
              rw [← hi, ← hj] at ht
              rw [ht]
              simp [paint, labelPort, edgeCharacter, hni, hnj, neutralPort]

/-- Exact painting identities: all columns use fixed global taxon labels on
    the same labelled refinement, not just isomorphic unlabelled shapes. -/
theorem labelled_alignment (rs : List Resolution) (i j : ℕ) (hij : i < j) :
    paint (singleCharacter true i) (labelTree rs) = vertexTree rs i ∧
      paint (edgeCharacter i j) (labelTree rs) = edgeTree rs i j := by
  constructor
  · unfold labelTree vertexTree
    simp only [paint, singleCharacter]
    congr 1
    simpa using paint_single_spine true 0 rs i
  · unfold labelTree edgeTree
    simp only [paint, edgeCharacter]
    congr 1
    simpa using paint_pair_spine 0 rs i j hij

/-- Choice lists enumerate all local binary expansions of the backbone. -/
theorem refinement_enumeration (offset n : ℕ) (t : LabelTree) :
    SpineRefinement offset n t ↔
      ∃ rs : List Resolution, rs.length = n ∧ labelSpine offset rs = t := by
  constructor
  · intro h
    induction h with
    | nil offset => exact ⟨[], rfl, rfl⟩
    | step offset n r tail h ih =>
        rcases ih with ⟨rs, hn, ht⟩
        refine ⟨r :: rs, by simp [hn], ?_⟩
        simp [labelSpine, ht]
  · rintro ⟨rs, rfl, rfl⟩
    induction rs generalizing offset with
    | nil => exact SpineRefinement.nil offset
    | cons r rs ih =>
        exact SpineRefinement.step offset rs.length r (labelSpine (offset + 1) rs)
          (ih (offset + 1))

end DegreeFour
