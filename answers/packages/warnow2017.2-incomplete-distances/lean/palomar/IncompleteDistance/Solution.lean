module

public import IncompleteDistance.Main

public section

namespace IncompleteDistanceChallenge

open IncompleteDistance

theorem universalMask {n : ℕ} (taxa : 4 ≤ n) (a : Fin n)
    (E : Mask n) (gap : ℝ) (positive : 0 < gap) :
    matchingMissing E ↔
      ∀ T U : Tree n a, T.Valid gap → U.Valid gap →
        noise E T.distance U.distance 0 → T.clades = U.clades := by
  exact IncompleteDistance.universalMask taxa a E gap positive

theorem matchingQuartet {n : ℕ} {a : Fin n} (T : Tree n a) (E : Mask n)
    (D : Distance n) (_symmetricD : symmetric D) (gap ε : ℝ)
    (valid : T.Valid gap) (small : ε < gap/4) (matching : matchingMissing E)
    (accuracy : noise E D T.distance ε) (b c d : Fin n)
    (distinct : [a,b,c,d].Nodup) :
    decideQuartet E D gap a b c d = decideQuartet Finset.univ T.distance gap a b c d := by
  exact IncompleteDistance.matchingQuartet T E D _symmetricD gap ε valid small matching accuracy b c d distinct

theorem matchingSharp {n : ℕ} (taxa : 4 ≤ n) (a : Fin n)
    (E : Mask n) (_matching : matchingMissing E) (missing : ¬ complete E)
    (gap : ℝ) (positive : 0 < gap) :
    ∃ (T U : Tree n a) (D : Distance n), T.Valid gap ∧ U.Valid gap ∧
      T.clades ≠ U.clades ∧ symmetric D ∧ noise E D T.distance (gap/4) ∧
      noise E D U.distance (gap/4) := by
  exact IncompleteDistance.matchingSharp taxa a E _matching missing gap positive

theorem completeSharp {n : ℕ} (taxa : 4 ≤ n) (a : Fin n)
    (gap : ℝ) (positive : 0 < gap) :
    (∀ (T U : Tree n a) (D : Distance n) (ε : ℝ), T.Valid gap → U.Valid gap →
      ε < gap/2 → noise Finset.univ D T.distance ε →
      noise Finset.univ D U.distance ε → T.clades = U.clades) ∧
    (∃ (T U : Tree n a) (D : Distance n), T.Valid gap ∧ U.Valid gap ∧
      T.clades ≠ U.clades ∧ symmetric D ∧ noise Finset.univ D T.distance (gap/2) ∧
      noise Finset.univ D U.distance (gap/2)) := by
  exact IncompleteDistance.completeSharp taxa a gap positive

theorem anchorComponents {n : ℕ} {a : Fin n} (T : Tree n a) (E : Mask n)
    (D : Distance n) (symmetricD : symmetric D) (gap ε : ℝ)
    (valid : T.Valid gap) (small : ε < gap/3) (covered : anchorCover E T)
    (accuracy : noise E D T.distance ε) :
    ∀ C : Clade n, C ∈ T.clades ↔
      ∃ x ≠ a, ∃ θ : ℝ, C = mergeComponent a E D θ x := by
  exact IncompleteDistance.anchorComponents T E D symmetricD gap ε valid small covered accuracy

theorem anchorHeight {n : ℕ} {a : Fin n} (T : Tree n a) (D : Distance n)
    (E : Mask n) (gap ε : ℝ) (_valid : T.Valid gap)
    (covered : anchorCover E T) (accuracy : noise E D T.distance ε)
    (x y : Fin n) (distinct : [a,x,y].Nodup) (obs : observed E x y) :
    |similarity D a x y - T.height (T.lca x y)| ≤ 3*ε/2 := by
  exact IncompleteDistance.anchorHeight T D E gap ε _valid covered accuracy x y distinct obs

theorem anchorSharp (gap : ℝ) (positive : 0 < gap) :
    ∃ (E : Mask 5) (T U : Tree 5 0) (D : Distance 5),
      E.card = 7 ∧ T.Valid gap ∧ U.Valid gap ∧
      anchorCover E T ∧ anchorCover E U ∧ T.clades ≠ U.clades ∧ symmetric D ∧
      noise E D T.distance (gap/3) ∧ noise E D U.distance (gap/3) := by
  exact IncompleteDistance.anchorSharp gap positive

theorem anchorExactWeights {n : ℕ} {a : Fin n} (T : Tree n a)
    (E : Mask n) (pos : T.Valid 0) (seen : ∀ x ≠ a, observed E a x) :
    anchorCover E T ↔
    ∀ U : Tree n a, U.Valid 0 → U.clades = T.clades →
      noise E T.distance U.distance 0 →
        ∀ C ∈ T.clades, T.height C = U.height C := by
  exact IncompleteDistance.anchorExactWeights T E pos seen

theorem matchingUnique {n : ℕ} {a : Fin n} (T U : Tree n a) (E : Mask n)
    (D : Distance n) (gap ε : ℝ) (v : T.Valid gap) (w : U.Valid gap)
    (small : ε < gap/4) (matching : matchingMissing E)
    (acc : noise E D T.distance ε) (acc' : noise E D U.distance ε) :
    T.clades = U.clades := by
  exact IncompleteDistance.matchingUnique T U E D gap ε v w small matching acc acc'

theorem anchorCompetitor {n : ℕ} {a : Fin n} (T U : Tree n a) (E : Mask n)
    (D : Distance n) (gap ε : ℝ) (valid : T.Valid gap) (candidate : U.Valid 0)
    (covered : anchorCover E T) (small : ε < gap/6)
    (acc : noise E D T.distance ε) (other : noise E D U.distance ε) :
    T.clades = U.clades := by
  exact IncompleteDistance.anchorCompetitor T U E D gap ε valid candidate covered small acc other

theorem competitorSharp (gap : ℝ) (positive : 0 < gap) :
    ∃ (E : Mask 5) (T U : Tree 5 0) (D : Distance 5),
      E.card = 7 ∧ T.Valid gap ∧ U.Valid gap ∧
      anchorCover E T ∧ ¬ anchorCover E U ∧ T.clades ≠ U.clades ∧ symmetric D ∧
      noise E D T.distance (gap/6) ∧ noise E D U.distance (gap/6) := by
  exact IncompleteDistance.competitorSharp gap positive

theorem anchorCertificate {n : ℕ} {a : Fin n} (T U : Tree n a) (F E : Mask n)
    (D : Distance n) (gap ε c : ℝ) (valid : T.Valid gap) (candidate : U.Valid 0)
    (sub : F ⊆ E) (covered : anchorCover F T) (shift : 0 ≤ c) (small : 3*ε < gap)
    (fit : ∀ x y, x ≠ y → observed F x y → T.distance x y = D x y + 2*c)
    (other : noise E D U.distance ε) : T.clades = U.clades := by
  exact IncompleteDistance.anchorCertificate T U F E D gap ε c valid candidate sub covered shift small fit other

theorem certificateSharp (gap : ℝ) (positive : 0 < gap) :
    ∃ (E : Mask 5) (T U : Tree 5 0),
      E.card = 7 ∧ T.Valid gap ∧ U.Valid gap ∧
      anchorCover E T ∧ ¬ anchorCover E U ∧ T.clades ≠ U.clades ∧
      noise E T.distance U.distance (gap/3) := by
  exact IncompleteDistance.certificateSharp gap positive

end IncompleteDistanceChallenge
