module

public import IncompleteDistance.AnchorSharp
public import IncompleteDistance.Competitor
public import IncompleteDistance.Quartet
public import IncompleteDistance.Separation
public import IncompleteDistance.Weights

@[expose] public section

namespace IncompleteDistance

/-- Theorem 1, all binary topologies are identified exactly iff the omitted
pairs are a matching. The anchor represents the topology in clade coordinates. -/
theorem universalMask {n : ℕ} (taxa : 4 ≤ n) (a : Fin n)
    (E : Mask n) (gap : ℝ) (positive : 0 < gap) :
    matchingMissing E ↔
      ∀ T U : Tree n a, T.Valid gap → U.Valid gap →
        noise E T.distance U.distance 0 → T.clades = U.clades := by
  constructor
  · intro hm T U v w h
    exact matchingUnique T U E T.distance gap 0 v w (by linarith) hm
      (by intro i j _ _; simp) h
  · intro unique
    by_contra nm
    obtain ⟨T,U,v,w,ne,h⟩ := forkAmbiguity taxa a positive nm
    exact ne (unique T U v w h)

/-- Theorem 1, the two-complete-sum decision on a perturbed matching mask. -/
theorem matchingQuartet {n : ℕ} {a : Fin n} (T : Tree n a) (E : Mask n)
    (D : Distance n) (_symmetricD : symmetric D) (gap ε : ℝ)
    (valid : T.Valid gap) (small : ε < gap/4) (matching : matchingMissing E)
    (accuracy : noise E D T.distance ε) (b c d : Fin n)
    (distinct : [a,b,c,d].Nodup) :
    decideQuartet E D gap a b c d = decideQuartet Finset.univ T.distance gap a b c d := by
  exact noisyQuartet valid small matching accuracy distinct

/-- Theorem 1, sharp positive radii. A nonempty matching omits a
coordinate that can absorb the larger change in the lower-bound pair. -/
theorem matchingSharp {n : ℕ} (taxa : 4 ≤ n) (a : Fin n)
    (E : Mask n) (_matching : matchingMissing E) (missing : ¬ complete E)
    (gap : ℝ) (positive : 0 < gap) :
    ∃ (T U : Tree n a) (D : Distance n), T.Valid gap ∧ U.Valid gap ∧
      T.clades ≠ U.clades ∧ symmetric D ∧ noise E D T.distance (gap/4) ∧
      noise E D U.distance (gap/4) := by
  obtain ⟨T,U,v,w,ne,h⟩ := missingAmbiguity taxa a positive missing
  obtain ⟨D,s,dt,du⟩ := midpoint_noise h
  exact ⟨T,U,D,v,w,ne,s,dt,du⟩

/-- Theorem 1, complete data have a half-gap upper and lower threshold. -/
theorem completeSharp {n : ℕ} (taxa : 4 ≤ n) (a : Fin n)
    (gap : ℝ) (positive : 0 < gap) :
    (∀ (T U : Tree n a) (D : Distance n) (ε : ℝ), T.Valid gap → U.Valid gap →
      ε < gap/2 → noise Finset.univ D T.distance ε →
      noise Finset.univ D U.distance ε → T.clades = U.clades) ∧
    (∃ (T U : Tree n a) (D : Distance n), T.Valid gap ∧ U.Valid gap ∧
      T.clades ≠ U.clades ∧ symmetric D ∧ noise Finset.univ D T.distance (gap/2) ∧
      noise Finset.univ D U.distance (gap/2)) := by
  refine ⟨fun _ _ _ _ v w hs ht hu => completeUnique v w hs ht hu,?_⟩
  obtain ⟨T,U,v,w,ne,h⟩ := fullAmbiguity taxa a positive
  obtain ⟨D,s,dt,du⟩ := midpoint_noise h
  exact ⟨T,U,D,v,w,ne,s,dt,du⟩

/-- Theorem 2, the true clades occur as threshold components of the
anchored similarity graph, and those components give no extra clades. -/
theorem anchorComponents {n : ℕ} {a : Fin n} (T : Tree n a) (E : Mask n)
    (D : Distance n) (symmetricD : symmetric D) (gap ε : ℝ)
    (valid : T.Valid gap) (small : ε < gap/3) (covered : anchorCover E T)
    (accuracy : noise E D T.distance ε) :
    ∀ C : Clade n, C ∈ T.clades ↔
      ∃ x ≠ a, ∃ θ : ℝ, C = mergeComponent a E D θ x := by
  intro C
  refine ⟨cladeIsComponent valid symmetricD covered accuracy small,?_⟩
  rintro ⟨x,hx,t,rfl⟩
  exact componentIsClade valid symmetricD covered accuracy small hx t

/-- Theorem 2. Each merge-height measurement differs by at most 3ε/2
from the common ancestor depth of the witnessed pair. -/
theorem anchorHeight {n : ℕ} {a : Fin n} (T : Tree n a) (D : Distance n)
    (E : Mask n) (gap ε : ℝ) (_valid : T.Valid gap)
    (covered : anchorCover E T) (accuracy : noise E D T.distance ε)
    (x y : Fin n) (distinct : [a,x,y].Nodup) (obs : observed E x y) :
    |similarity D a x y - T.height (T.lca x y)| ≤ 3*ε/2 := by
  simp at distinct
  exact similarity_bound covered.1 accuracy (Ne.symm distinct.1.1)
    (Ne.symm distinct.1.2) distinct.2 obs

/-- Theorem 2, the same seven observed distances cover both binary
topologies on five taxa, and observations at one-third gap are ambiguous. -/
theorem anchorSharp (gap : ℝ) (positive : 0 < gap) :
    ∃ (E : Mask 5) (T U : Tree 5 0) (D : Distance 5),
      E.card = 7 ∧ T.Valid gap ∧ U.Valid gap ∧
      anchorCover E T ∧ anchorCover E U ∧ T.clades ≠ U.clades ∧ symmetric D ∧
      noise E D T.distance (gap/3) ∧ noise E D U.distance (gap/3) := by
  obtain ⟨E,T,U,k,v,w,c,d,ne,h⟩ := sparseAmbiguity gap positive
  obtain ⟨D,s,dt,du⟩ := midpoint_noise h
  exact ⟨E,T,U,D,k,v,w,c,d,ne,s,dt,du⟩

/-- Theorem 2. With the topology fixed, covered anchor data determine
the branch lengths. A missing internal height can otherwise be varied. -/
theorem anchorExactWeights {n : ℕ} {a : Fin n} (T : Tree n a)
    (E : Mask n) (pos : T.Valid 0) (seen : ∀ x ≠ a, observed E a x) :
    anchorCover E T ↔
    ∀ U : Tree n a, U.Valid 0 → U.clades = T.clades →
      noise E T.distance U.distance 0 →
        ∀ C ∈ T.clades, T.height C = U.height C := by
  exact weightsEquiv pos seen

/-- Theorem 3. A competitor without coverage can fit the same observations at
one sixth of the gap even when its internal edges meet the same lower bound. -/
theorem competitorSharp (gap : ℝ) (positive : 0 < gap) :
    ∃ (E : Mask 5) (T U : Tree 5 0) (D : Distance 5),
      E.card = 7 ∧ T.Valid gap ∧ U.Valid gap ∧
      anchorCover E T ∧ ¬ anchorCover E U ∧ T.clades ≠ U.clades ∧ symmetric D ∧
      noise E D T.distance (gap/6) ∧ noise E D U.distance (gap/6) := by
  obtain ⟨E,T,U,k,v,w,c,d,ne,h⟩ := uncoveredAmbiguity gap positive
  obtain ⟨D,s,dt,du⟩ := midpoint_noise h
  exact ⟨E,T,U,D,k,v,w,c,d,ne,s,dt,du⟩

/-- Corollary 4. Exact observations of a covered tree can have
    a second explanation at one third of its internal gap. -/
theorem certificateSharp (gap : ℝ) (positive : 0 < gap) :
    ∃ (E : Mask 5) (T U : Tree 5 0),
      E.card = 7 ∧ T.Valid gap ∧ U.Valid gap ∧
      anchorCover E T ∧ ¬ anchorCover E U ∧ T.clades ≠ U.clades ∧
      noise E T.distance U.distance (gap/3) := by
  obtain ⟨E,T,U,k,v,w,c,d,ne,h⟩ := uncoveredAmbiguity gap positive
  rw [show 2*(gap/6) = gap/3 by ring] at h
  exact ⟨E,T,U,k,v,w,c,d,ne,h⟩

end IncompleteDistance
