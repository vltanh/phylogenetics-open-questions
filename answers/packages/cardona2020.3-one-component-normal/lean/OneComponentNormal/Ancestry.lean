module

public import OneComponentNormal.Basic

@[expose] public section

namespace OneComponentNormal.Core

/-- There are a marked vertex labelled `r` and a strict descendant marked vertex
labelled `s` in the rooted core. -/
inductive Above : Core → ℕ → ℕ → Prop
  | top (r s : ℕ) (t : Core) (hs : s ∈ t.marks) : Above (mark r t) r s
  | downMark (x : ℕ) {r s : ℕ} {t : Core} : Above t r s → Above (mark x t) r s
  | left {r s : ℕ} {t u : Core} : Above t r s → Above (fork t u) r s
  | right {r s : ℕ} {t u : Core} : Above u r s → Above (fork t u) r s

/-- The local normality test is exactly the global incomparability condition on
the parents of every reticulation, for all core sizes and label multiplicities. -/
theorem normal_iff_no_comparable_equal_marks (t : Core) :
    t.Normal ↔ ∀ r, ¬ Above t r r := by
  induction t with
  | leaf a =>
    constructor
    · intro _ r h; cases h
    · intro _; trivial
  | mark x t ih =>
    constructor
    · intro hn r h
      cases h with
      | top => exact hn.1 (by assumption)
      | downMark => exact ih.mp hn.2 r (by assumption)
    · intro h
      constructor
      · intro hx
        exact h x (Above.top x x t hx)
      · apply ih.mpr
        intro r hr
        exact h r (Above.downMark x hr)
  | fork t u iht ihu =>
    constructor
    · intro hn r h
      cases h with
      | left ht => exact iht.mp hn.1 r ht
      | right hu => exact ihu.mp hn.2 r hu
    · intro h
      constructor
      · apply iht.mpr
        intro r hr
        exact h r (Above.left hr)
      · apply ihu.mpr
        intro r hr
        exact h r (Above.right hr)

end OneComponentNormal.Core
