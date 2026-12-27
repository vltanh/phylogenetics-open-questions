import PairCertificates.Defs

namespace PairCertificates

universe u v
variable {R : Type u} {S : Type v} {D : RowData R S}
variable {Q : S → S → Prop} {A B : R → ℕ}

theorem matchPath_homology {r s : R} (h : MatchPath D Q A r s) : A r = A s := by
  induction h with
  | refl => rfl
  | tail _ he _ ih => exact ih.trans he

theorem matchPath_trans {r s t : R}
    (h : MatchPath D Q A r s) (k : MatchPath D Q A s t) : MatchPath D Q A r t := by
  induction k with
  | refl => exact h
  | tail _ he hq ih => exact .tail ih he hq

theorem matchPath_symm (hQ : Symmetric Q) {r s : R}
    (h : MatchPath D Q A r s) : MatchPath D Q A s r := by
  induction h with
  | refl => exact .refl _
  | tail _ he hq ih =>
      exact matchPath_trans (.tail (.refl _) he.symm (hQ hq)) ih

theorem observed_path {r s : R} (ho : Observes D Q A B)
    (h : MatchPath D Q A r s) : B r = B s := by
  induction h with
  | refl => rfl
  | tail _ he hq ih => exact ih.trans ((ho _ _ hq).mp he)

theorem connected_preserves_columns (hc : ConnectedColumns D Q A)
    (ho : Observes D Q A B) {r s : R} (he : A r = A s) : B r = B s :=
  observed_path ho (hc _ _ he)

theorem columnPath_trans {a b c : ℕ}
    (h : ColumnPath D A a b) (k : ColumnPath D A b c) : ColumnPath D A a c := by
  induction k with
  | single hs => exact .tail h hs
  | tail _ hs ih => exact .tail ih hs

theorem columnPath_lt (hA : Valid D A) {a b : ℕ}
    (h : ColumnPath D A a b) : a < b := by
  induction h with
  | single hs =>
      rcases hs with ⟨r, s, hrs, rfl, rfl⟩
      exact hA _ _ hrs
  | tail _ hs ih =>
      rcases hs with ⟨r, s, hrs, rfl, rfl⟩
      exact lt_trans ih (hA _ _ hrs)

theorem columnPath_preserved (hB : Valid D B)
    (hc : ∀ r s, A r = A s → B r = B s)
    {a b : ℕ} (h : ColumnPath D A a b) :
    ∀ r s, A r = a → A s = b → B r < B s := by
  induction h with
  | single hs =>
      rcases hs with ⟨x, y, hxy, hx, hy⟩
      intro r s hr hs
      rw [hc r x (hr.trans hx.symm), hc s y (hs.trans hy.symm)]
      exact hB _ _ hxy
  | tail _ hstep ih =>
      rcases hstep with ⟨x, y, hxy, hx, hy⟩
      intro r s hr hs
      have h₁ := ih r x hr hx
      have h₂ := hB x y hxy
      have h₃ := hc s y (hs.trans hy.symm)
      omega

theorem sufficient_certificate (hB : Valid D B)
    (hc : ConnectedColumns D Q A) (hn : SeparatesIncomparables D Q A)
    (ho : Observes D Q A B) : SameHomology A B := by
  intro r s
  constructor
  · exact connected_preserves_columns hc ho
  · intro hb
    by_contra hab
    have cp : ∀ x y, A x = A y → B x = B y :=
      fun x y he => connected_preserves_columns hc ho he
    by_cases h₁ : ColumnPath D A (A r) (A s)
    · have := columnPath_preserved hB cp h₁ r s rfl rfl
      omega
    by_cases h₂ : ColumnPath D A (A s) (A r)
    · have := columnPath_preserved hB cp h₂ s r rfl rfl
      omega
    rcases hn r s ⟨hab, h₁, h₂⟩ with ⟨x, y, hx, hy, hq⟩
    have hxr : B x = B r := cp x r hx
    have hys : B y = B s := cp y s hy
    have hxy : B x = B y := hxr.trans (hb.trans hys.symm)
    have axay := (ho x y hq).mpr hxy
    exact hab (hx.symm.trans (axay.trans hy))

end PairCertificates
