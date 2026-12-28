module

public import ResistanceKalmanson.Main

@[expose] public section

/-! The Challenge's declarations, with exactly matching types. -/
noncomputable section
open Finset SimpleGraph
open scoped BigOperators

namespace ResistanceKalmansonChallenge
open ResistanceKalmanson
variable {V : Type*} [Fintype V] [DecidableEq V]
attribute [local instance] Classical.propDecidable

theorem extend_connected_pair {G : SimpleGraph V} (hG : G.Connected)
    {A₀ B₀ : Set V} (hA₀ : (G.induce A₀).Connected)
    (hB₀ : (G.induce B₀).Connected) (hdis₀ : Disjoint A₀ B₀) :
    ∃ A B : Set V, A₀ ⊆ A ∧ B₀ ⊆ B ∧ Disjoint A B ∧
      (G.induce A).Connected ∧ (G.induce B).Connected ∧ A ∪ B = Set.univ := by
  exact ResistanceKalmanson.extend_connected_pair hG hA₀ hB₀ hdis₀

theorem linkage_iff_crossingForest {G : SimpleGraph V} (hG : G.Connected)
    (a b c d : V) : HasLinkage G a c b d ↔
      ∃ F ∈ twoForests G, pairing F a c b d := by
  exact ResistanceKalmanson.linkage_iff_crossingForest hG a b c d

theorem resistance_slack {G : SimpleGraph V} (w : Sym2 V → ℝ)
    (a b c d : V) :
    resistance G w a c + resistance G w b d -
      resistance G w a b - resistance G w c d =
    2 * (pairingMass G w a b c d - pairingMass G w a c b d) / treeMass G w := by
  exact ResistanceKalmanson.resistance_slack w a b c d

theorem resistance_slack_second {G : SimpleGraph V} (w : Sym2 V → ℝ)
    (a b c d : V) :
    resistance G w a c + resistance G w b d -
      resistance G w a d - resistance G w b c =
    2 * (pairingMass G w a d b c - pairingMass G w a c b d) / treeMass G w := by
  exact ResistanceKalmanson.resistance_slack_second w a b c d

theorem fixed_weight_criterion {G : SimpleGraph V} (hG : G.Connected)
    {w : Sym2 V → ℝ} (hw : PositiveWeights G w) (a b c d : V) :
    quartetKalmanson (resistance G w) a b c d ↔
      pairingMass G w a c b d ≤ pairingMass G w a b c d ∧
        pairingMass G w a c b d ≤ pairingMass G w a d b c := by
  exact ResistanceKalmanson.fixed_weight_criterion hG hw a b c d

theorem twoForests_card_le (G : SimpleGraph V) :
    (twoForests G).card ≤ 2 ^ G.edgeFinset.card := by
  exact ResistanceKalmanson.twoForests_card_le G

theorem crossing_forest_witness {G : SimpleGraph V} (hG : G.Connected)
    {F : SimpleGraph V} (hF : F ∈ twoForests G) {a b c d : V}
    (hp : pairing F a c b d) :
    let w := witnessWeight F (witnessEpsilon G)
    PositiveWeights G w ∧
      resistance G w a c + resistance G w b d <
        resistance G w a b + resistance G w c d ∧
      resistance G w a c + resistance G w b d <
        resistance G w a d + resistance G w b c := by
  exact ResistanceKalmanson.crossing_forest_witness hG hF hp

theorem uniform_quartet_iff {G : SimpleGraph V} (hG : G.Connected)
    (a b c d : V) :
    (∀ w : Sym2 V → ℝ, PositiveWeights G w →
      quartetKalmanson (resistance G w) a b c d) ↔
        ¬HasLinkage G a c b d := by
  exact ResistanceKalmanson.uniform_quartet_iff hG a b c d

theorem uniform_order_iff {G : SimpleGraph V} (hG : G.Connected)
    {n : ℕ} (t : Fin n → V) :
    (∀ w : Sym2 V → ℝ, PositiveWeights G w →
      KalmansonOrder (resistance G w) t) ↔ NoCrossingLinkage G t := by
  exact ResistanceKalmanson.uniform_order_iff hG t

theorem finite_test_family {G : SimpleGraph V} (hG : G.Connected)
    {n : ℕ} (t : Fin n → V) :
    (∀ w : Sym2 V → ℝ, PositiveWeights G w →
      KalmansonOrder (resistance G w) t) ↔
    ∀ F ∈ twoForests G,
      KalmansonOrder (resistance G (witnessWeight F (witnessEpsilon G))) t := by
  exact ResistanceKalmanson.finite_test_family hG t

theorem pendant_invariance (D : V → V → ℝ) (r : V → ℝ) (a b c d : V) :
    quartetKalmanson (fun x y => r x + D x y + r y) a b c d ↔
      quartetKalmanson D a b c d := by
  exact ResistanceKalmanson.pendant_invariance D r a b c d

end ResistanceKalmansonChallenge
