import PairCertificates.Paths

namespace PairCertificates

universe u v
variable {R : Type u} {S : Type v} {D : RowData R S}
variable {Q : S → S → Prop} {A : R → ℕ}

theorem split_valid (hA : Valid D A) (r₀ : R) :
    Valid D (splitMap D Q A r₀) := by
  classical
  intro r s hrs
  have := hA r s hrs
  dsimp [splitMap]
  split_ifs <;> omega

theorem split_observes (hQ : Symmetric Q) (r₀ : R) :
    Observes D Q A (splitMap D Q A r₀) := by
  classical
  intro r s hq
  constructor
  · intro he
    have hi : MatchPath D Q A r₀ r ↔ MatchPath D Q A r₀ s := by
      constructor
      · intro h; exact .tail h he hq
      · intro h; exact .tail h he.symm (hQ hq)
    simp only [splitMap, he, hi]
  · intro he
    dsimp [splitMap] at he
    split_ifs at he <;> omega

theorem split_separates {r s : R} (he : A r = A s)
    (hn : ¬ MatchPath D Q A r s) :
    splitMap D Q A r r ≠ splitMap D Q A r s := by
  classical
  simp only [splitMap, if_pos (MatchPath.refl r), if_neg hn, he]
  omega

theorem necessary_connected (hA : Valid D A) (hQ : Symmetric Q)
    (hu : Identifies D Q A) : ConnectedColumns D Q A := by
  intro r s he
  by_contra hn
  have hsame := hu (splitMap D Q A r) (split_valid hA r) (split_observes hQ r)
  exact split_separates he hn ((hsame r s).mp he)

end PairCertificates
