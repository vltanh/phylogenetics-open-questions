module

public import BreakpointSearch.Main

@[expose] public section

namespace BreakpointSearchChallenge

open BreakpointSearch

variable {V : Type*} [DecidableEq V] [Fintype V]

/-- Lemma 1: projection obtained by deleting a marker is nonexpansive. -/
theorem marker_deletion (M : Finset ℕ) (a : ℕ) (w z : List Signed)
    (ha : a ∈ M) (hsize : 1 < M.card) (hw : ValidWord M w) (hz : ValidWord M z) :
    BDistance (Delete a w) (Delete a z) ≤ BDistance w z := by
  exact BreakpointSearchProof.marker_deletion M a w z ha hsize hw hz

/-- Lemma 1: reinserting the common adjacency is an isometric section. -/
theorem unanimous_lift (M : Finset ℕ) (a b : Signed) (w z : List Signed)
    (ha : a.1 ∈ M) (hb : b.1 ∈ M) (hab : a.1 ≠ b.1)
    (hw : ValidWord (M.erase b.1) w) (hz : ValidWord (M.erase b.1) z) :
    ValidWord M (Lift a b w) ∧ ValidWord M (Lift a b z) ∧
    {Flip a,b} ∈ Adj (Lift a b w) ∧ {Flip a,b} ∈ Adj (Lift a b z) ∧
    Delete b.1 (Lift a b w) = w ∧ Delete b.1 (Lift a b z) = z ∧
    BDistance (Lift a b w) (Lift a b z) = BDistance w z := by
  exact BreakpointSearchProof.unanimous_lift M a b w z ha hb hab hw hz

/-- Lemma 2: strict MST improvement bounds the number and radius of unseen states. -/
theorem improving_radius (d : DiscreteMetric V) (R : Finset V) (hR : 2 ≤ R.card)
    (hbetter : Optimum d R Finset.univ < MST d R) :
    ∃ T : Network V, IsSteinerTree R Finset.univ T ∧
      Weight d T = Optimum d R Finset.univ ∧
      (T.vertices \ R).card ≤ (Excess d R - 1) / 2 ∧
      ∀ v ∈ T.vertices \ R, ∃ t ∈ R, d.distance v t ≤ (Excess d R + 3) / 3 := by
  exact BreakpointSearchProof.improving_radius d R hR hbetter

/-- Corollary 3: small observed excess certifies an observed-state MST. -/
theorem small_excess_certificate (d : DiscreteMetric V) (R : Finset V)
    (hR : 2 ≤ R.card) (hsmall : Excess d R ≤ 2) :
    Optimum d R Finset.univ = MST d R := by
  exact BreakpointSearchProof.small_excess_certificate d R hR hsmall

/-- The sharp three-genome example in Corollary 3. -/
theorem sharp_three_orders :
    let x : List Signed := [(1,true),(2,true),(3,true),(4,true),(5,true),(6,true)]
    let a : List Signed := [(1,true),(2,false),(3,true),(4,true),(5,true),(6,true)]
    let b : List Signed := [(1,true),(3,false),(2,false),(4,true),(5,true),(6,true)]
    let c : List Signed := [(1,true),(2,true),(3,true),(4,true),(5,false),(6,true)]
    BDistance x a = 2 ∧ BDistance x b = 2 ∧ BDistance x c = 2 ∧
    BDistance a b = 3 ∧ BDistance a c = 4 ∧ BDistance b c = 4 := by
  exact BreakpointSearchProof.sharp_three_orders

/-- Lemma 4: any admissible distance-two forest can be forced into an optimum.
    Its components bound the number of unseen vertices retained. -/
theorem forest_exchange (d : DiscreteMetric V) (R S : Finset V) (F : Edges V)
    (c : ℕ) (groups : TerminalComponents d R c) (hR : R.Nonempty)
    (hRS : R ⊆ S) (hF : ComponentForest d R F) :
    c ≤ Excess d R + 1 ∧
    ∃ T : Network V, IsSteinerTree R S T ∧ Weight d T = Optimum d R S ∧
      (∀ e ∈ F, HasEdge T.edges e.1 e.2) ∧ (T.vertices \ R).card ≤ c - 2 := by
  exact BreakpointSearchProof.forest_exchange d R S F c groups hR hRS hF

/-- Theorem 5: restricting to the listed radius preserves the optimum. -/
theorem restricted_search_exact (d : DiscreteMetric V) (R : Finset V) (hR : 2 ≤ R.card) :
    Optimum d R (Candidates d R ((Excess d R + 3) / 3)) = Optimum d R Finset.univ := by
  exact BreakpointSearchProof.restricted_search_exact d R hR

end BreakpointSearchChallenge
