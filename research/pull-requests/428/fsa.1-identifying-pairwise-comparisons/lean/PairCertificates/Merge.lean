import PairCertificates.Split

namespace PairCertificates

universe u v
variable {R : Type u} {S : Type v} {D : RowData R S}
variable {Q : S → S → Prop} {A : R → ℕ}

theorem belowEither_downward {a b x y : ℕ} (hxy : RowStep D A x y)
    (hy : BelowEither D A a b y) : BelowEither D A a b x := by
  rcases hy with h | h
  · exact Or.inl (columnPath_trans (.single hxy) h)
  · exact Or.inr (columnPath_trans (.single hxy) h)

theorem incomparable_not_below (hA : Valid D A) {a b : ℕ}
    (hi : Incomparable D A a b) :
    ¬ BelowEither D A a b a ∧ ¬ BelowEither D A a b b := by
  constructor
  · rintro (haa | hab)
    · have := columnPath_lt hA haa; omega
    · exact hi.2.1 hab
  · rintro (hba | hbb)
    · exact hi.2.2 hba
    · have := columnPath_lt hA hbb; omega

theorem mergeLabel_eq_iff (hA : Valid D A) {M a b x y : ℕ}
    (hi : Incomparable D A a b) (hxM : x ≤ M) (hyM : y ≤ M) :
    mergeLabel D A M a b x = mergeLabel D A M a b y ↔
      x = y ∨ ((x = a ∨ x = b) ∧ (y = a ∨ y = b)) := by
  classical
  have hnp := incomparable_not_below hA hi
  constructor
  · intro he
    by_cases hx : BelowEither D A a b x
    · by_cases hy : BelowEither D A a b y
      · exact Or.inl (by simpa only [mergeLabel, if_pos hx, if_pos hy] using he)
      · by_cases py : y = a ∨ y = b
        · simp only [mergeLabel, if_pos hx, if_neg hy, if_pos py] at he; omega
        · simp only [mergeLabel, if_pos hx, if_neg hy, if_neg py] at he; omega
    · by_cases px : x = a ∨ x = b
      · by_cases hy : BelowEither D A a b y
        · simp only [mergeLabel, if_neg hx, if_pos px, if_pos hy] at he; omega
        · by_cases py : y = a ∨ y = b
          · exact Or.inr ⟨px, py⟩
          · simp only [mergeLabel, if_neg hx, if_pos px, if_neg hy, if_neg py] at he
            omega
      · by_cases hy : BelowEither D A a b y
        · simp only [mergeLabel, if_neg hx, if_neg px, if_pos hy] at he; omega
        · by_cases py : y = a ∨ y = b
          · simp only [mergeLabel, if_neg hx, if_neg px, if_neg hy, if_pos py] at he
            omega
          · simp only [mergeLabel, if_neg hx, if_neg px, if_neg hy, if_neg py] at he
            exact Or.inl (by omega)
  · rintro (rfl | ⟨px, py⟩)
    · rfl
    · have hx : ¬ BelowEither D A a b x := by
        rcases px with rfl | rfl
        · exact hnp.1
        · exact hnp.2
      have hy : ¬ BelowEither D A a b y := by
        rcases py with rfl | rfl
        · exact hnp.1
        · exact hnp.2
      simp only [mergeLabel, if_neg hx, if_neg hy, if_pos px, if_pos py]

theorem merge_valid (hA : Valid D A) {M a b : ℕ}
    (hi : Incomparable D A a b) (hM : ∀ r, A r ≤ M) :
    Valid D (mergeMap D A M a b) := by
  classical
  intro r s hrs
  have hlt := hA r s hrs
  have hstep : RowStep D A (A r) (A s) := ⟨r, s, hrs, rfl, rfl⟩
  have hbound := hM r
  dsimp only [mergeMap]
  by_cases hy : BelowEither D A a b (A s)
  · have hx := belowEither_downward hstep hy
    simpa only [mergeLabel, if_pos hx, if_pos hy] using hlt
  · by_cases py : A s = a ∨ A s = b
    · have hx : BelowEither D A a b (A r) := by
        rcases py with h | h
        · exact Or.inl (h ▸ ColumnPath.single hstep)
        · exact Or.inr (h ▸ ColumnPath.single hstep)
      simp only [mergeLabel, if_pos hx, if_neg hy, if_pos py]
      omega
    · by_cases hx : BelowEither D A a b (A r)
      · simp only [mergeLabel, if_pos hx, if_neg hy, if_neg py]
        omega
      · by_cases px : A r = a ∨ A r = b
        · simp only [mergeLabel, if_neg hx, if_pos px, if_neg hy, if_neg py]
          omega
        · simp only [mergeLabel, if_neg hx, if_neg px, if_neg hy, if_neg py]
          omega

theorem merge_observes (hA : Valid D A) (hQ : Symmetric Q)
    {M a b : ℕ} (hi : Incomparable D A a b) (hM : ∀ r, A r ≤ M)
    (hn : ¬ NegativeBetween D Q A a b) : Observes D Q A (mergeMap D A M a b) := by
  classical
  intro r s hq
  constructor
  · intro he
    exact congrArg (mergeLabel D A M a b) he
  · intro he
    rcases (mergeLabel_eq_iff hA hi (hM r) (hM s)).mp he with
      he | ⟨(hr | hr), (hs | hs)⟩
    · exact he
    · exact hr.trans hs.symm
    · exact False.elim (hn ⟨r, s, hr, hs, hq⟩)
    · exact False.elim (hn ⟨s, r, hs, hr, hQ hq⟩)
    · exact hr.trans hs.symm

theorem merge_collapses (hA : Valid D A) {M : ℕ} {r s : R}
    (hi : Incomparable D A (A r) (A s)) (hM : ∀ t, A t ≤ M) :
    mergeMap D A M (A r) (A s) r = mergeMap D A M (A r) (A s) s := by
  apply (mergeLabel_eq_iff hA hi (hM r) (hM s)).mpr
  exact Or.inr ⟨Or.inl rfl, Or.inr rfl⟩

theorem necessary_separation [Fintype R] (hA : Valid D A) (hQ : Symmetric Q)
    (hu : Identifies D Q A) : SeparatesIncomparables D Q A := by
  classical
  intro r s hi
  by_contra hn
  let M := Finset.univ.sup A
  have hM : ∀ t, A t ≤ M := by
    intro t
    exact Finset.le_sup (f := A) (Finset.mem_univ t)
  have hsame := hu (mergeMap D A M (A r) (A s))
    (merge_valid hA hi hM) (merge_observes hA hQ hi hM hn)
  exact hi.1 ((hsame r s).mpr (merge_collapses hA hi hM))

theorem identification_iff [Fintype R] (hA : Valid D A) (hQ : Symmetric Q) :
    Identifies D Q A ↔ ConnectedColumns D Q A ∧ SeparatesIncomparables D Q A := by
  constructor
  · intro h
    exact ⟨necessary_connected hA hQ h, necessary_separation hA hQ h⟩
  · rintro ⟨hc, hn⟩ B hB ho
    exact sufficient_certificate hB hc hn ho

theorem chain_identification_iff [Fintype R] (hA : Valid D A) (hQ : Symmetric Q)
    (hchain : ∀ r s, A r ≠ A s →
      ColumnPath D A (A r) (A s) ∨ ColumnPath D A (A s) (A r)) :
    Identifies D Q A ↔ ConnectedColumns D Q A := by
  rw [identification_iff hA hQ]
  constructor
  · exact And.left
  · intro hc
    refine ⟨hc, ?_⟩
    intro r s hi
    rcases hchain r s hi.1 with h | h
    · exact False.elim (hi.2.1 h)
    · exact False.elim (hi.2.2 h)

theorem positive_quotient_identification_iff [Fintype R]
    (hA : Valid D A) (hQ : Symmetric Q) (hc : ConnectedColumns D Q A) :
    Identifies D Q A ↔ SeparatesIncomparables D Q A := by
  rw [identification_iff hA hQ]
  exact ⟨And.right, fun hn => ⟨hc, hn⟩⟩

end PairCertificates
