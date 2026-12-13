import LongEdgeParsimony.Main


namespace LongEdgeParsimonyChallenge

open LongEdgeParsimony
open scoped BigOperators

variable {V : Type*} [DecidableEq V] [Fintype V] {M b q : ℕ}

/-- Lemma 1: guarded signed circular inputs give the per-topology score identities. -/
theorem guarded_scores (T : LongEdgeParsimony.BinaryTree V) (D : V → Bits b) (L : Layout M b)
    (hValid : ∀ x, WordOK (CoreWord L x)) :
    let G : V → Genome M := fun v => ⟨CoreWord L (D v), hValid (D v)⟩
    Minimum (BCost T) T G = 2 * BinaryMinimum T D ∧
    Minimum (ICost T) T G = BinaryMinimum T D ∧
    ∀ A : V → Genome M, Fits T G A →
      (ICost T A = BinaryMinimum T D ∨ BCost T A = 2 * BinaryMinimum T D) →
      ∀ i a c, (Boundary T (Support A (Feature L i a c))).card =
        Minimum (BitsCost T) T (fun v => D v i) := by
  exact LongEdgeParsimonyProof.guarded_scores T D L hValid

/-- Lemma 2: the degree sum for the forest induced by a vertex set. -/
theorem boundary_identity (T : LongEdgeParsimony.BinaryTree V) (U : Finset V) :
    (Boundary T U).card + 2 * (U ∩ Leaves T).card = U.card + 2 * Components T U := by
  exact LongEdgeParsimonyProof.boundary_identity T U

/-- The endpoint-count inequality used in Theorem 3. -/
theorem private_endpoint_bound (T : LongEdgeParsimony.BinaryTree V) (E : Finset (Extremity M))
    (A : V → Genome M)
    (hPrivate : ∀ f : Adjacency M, (E ∩ f).Nonempty →
      (Support A f ∩ Leaves T).card ≤ 1) :
    Fintype.card V * E.card ≤ 2 *
      ∑ f ∈ (Finset.univ : Finset (Adjacency M)).filter (fun f => (E ∩ f).Nonempty),
        (Boundary T (Support A f)).card := by
  exact LongEdgeParsimonyProof.private_endpoint_bound T E A hPrivate

/-- Theorem 3: a modular pad adds the same exact cost to every topology. -/
theorem padded_scores (T : LongEdgeParsimony.BinaryTree V) (D : V → Bits b) (L : Layout M b)
    (P : Padding M q) (step : V → ℕ) (hPrime : q.Prime) (hOdd : Odd q)
    (hStep : ∀ v ∈ Leaves T, 1 ≤ step v ∧ step v < q)
    (hInject : Set.InjOn step (↑(Leaves T) : Set V))
    (hValid : ∀ (x : Bits b) (v : V), WordOK (CoreWord L x ++ PadWord P (step v))) :
    let G : V → Genome M := fun v => ⟨CoreWord L (D v) ++ PadWord P (step v),
      hValid (D v) v⟩
    Minimum (BCost T) T G = 2 * BinaryMinimum T D + ((Leaves T).card-1) * (q+1) ∧
    (∀ u ∈ Leaves T, ∀ v ∈ Leaves T, u ≠ v → q+1 ≤ BDistance (G u) (G v)) ∧
    ∀ A : V → Genome M, Fits T G A →
      BCost T A = Minimum (BCost T) T G →
      ∀ i a c, (Boundary T (Support A (Feature L i a c))).card =
        Minimum (BitsCost T) T (fun v => D v i) := by
  exact LongEdgeParsimonyProof.padded_scores T D L P step hPrime hOdd hStep hInject hValid

/-- Theorem 5: copies of a displayed split force edge length in every optimum. -/
theorem forced_edges (T : LongEdgeParsimony.BinaryTree V) (D : V → Bits b) (L : Layout M b)
    (hValid : ∀ x, WordOK (CoreWord L x)) (e : Sym2 V) (J : Finset (Fin b))
    (hEdge : e ∈ Edges T)
    (hSplit : ∀ i ∈ J, IsSplitEdge T (fun v => D v i) e)
    (hUnique : ∀ i ∈ J, ∀ f, IsSplitEdge T (fun v => D v i) f → f = e)
    (A : V → Genome M)
    (hFit : Fits T (fun v => ⟨CoreWord L (D v), hValid (D v)⟩) A) :
    (ICost T A = BinaryMinimum T D →
      J.card ≤ IDistance (A (@Quotient.out (V × V) (Sym2.Rel.setoid V) e).1) (A (@Quotient.out (V × V) (Sym2.Rel.setoid V) e).2)) ∧
    (BCost T A = 2 * BinaryMinimum T D →
      2 * J.card ≤ BDistance (A (@Quotient.out (V × V) (Sym2.Rel.setoid V) e).1) (A (@Quotient.out (V × V) (Sym2.Rel.setoid V) e).2)) := by
  exact LongEdgeParsimonyProof.forced_edges T D L hValid e J hEdge hSplit hUnique A hFit

/-- Theorem 6: the block sum in the weighted Buneman graph. Coordinates are
    the distinct split profiles after merging duplicates and complements. -/
theorem component_sum (T : LongEdgeParsimony.BinaryTree V) (D : V → Bits b) (w : Fin b → ℕ)
    (parts : Finset (Finset (Fin b))) (hParts : ComponentPartition D T parts)
    (hNonconstant : ∀ i a, ∃ v ∈ Leaves T, D v i = a)
    (hDistinct : ∀ i j, i ≠ j →
      (∃ v ∈ Leaves T, D v i ≠ D v j) ∧ (∃ v ∈ Leaves T, D v i = D v j))
    (hPositive : ∀ i, 0 < w i) :
    SteinerMinimum D T w Finset.univ = ∑ K ∈ parts, SteinerMinimum D T w K := by
  exact LongEdgeParsimonyProof.component_sum T D w parts hParts hNonconstant hDistinct hPositive

end LongEdgeParsimonyChallenge
