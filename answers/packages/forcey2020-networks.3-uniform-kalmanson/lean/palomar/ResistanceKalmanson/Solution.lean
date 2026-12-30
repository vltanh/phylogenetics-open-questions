module

public import ResistanceKalmanson.Main
public import ResistanceKalmanson.Voltage
public import ResistanceKalmanson.Box

@[expose] public section

noncomputable section
open Finset SimpleGraph Function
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

omit [Fintype V] [DecidableEq V] in
theorem pendant_invariance (D : V → V → ℝ) (r : V → ℝ) (a b c d : V) :
    quartetKalmanson (fun x y => r x + D x y + r y) a b c d ↔
      quartetKalmanson D a b c d := by
  exact ResistanceKalmanson.pendant_invariance D r a b c d

end ResistanceKalmansonChallenge

namespace ResistanceKalmansonChallenge
open ResistanceKalmanson
variable {V : Type*} {n : ℕ}

theorem block_circular (j : Fin n) (S : Set (Fin n)) (hj : j ∉ S) :
    BlockAt j S ↔ Circular S := by
  exact ResistanceKalmanson.block_circular j S hj

theorem voltage_rows_iff (D : V → V → ℝ) (sym : ∀ x y, D x y = D y x)
    (t : Fin n → V) : KalmansonOrder D t ↔ VoltageRows D t := by
  exact ResistanceKalmanson.voltage_rows_iff D sym t

theorem fits_iff (D : V → V → ℝ) (sym : ∀ x y, D x y = D y x) (t : Fin n → V)
    (σ : Equiv.Perm (Fin n)) :
    KalmansonOrder D (t ∘ σ) ↔ FitsRows D t σ := by
  exact ResistanceKalmanson.fits_iff D sym t σ

theorem away_iff [NeZero n] (S : Set (Fin n)) :
    Circular S ↔ Consecutive (away 0 S) := by
  exact ResistanceKalmanson.away_iff S

variable [Fintype V] [DecidableEq V]
attribute [local instance] Classical.propDecidable

theorem resistance_symm (G : SimpleGraph V) (w : Sym2 V → ℝ) (a b : V) :
    resistance G w a b = resistance G w b a := by
  exact ResistanceKalmanson.resistance_symm G w a b

theorem fixed_rows (G : SimpleGraph V) (w : Sym2 V → ℝ) (t : Fin n → V)
    (σ : Equiv.Perm (Fin n)) :
    KalmansonOrder (resistance G w) (t ∘ σ) ↔ FitsRows (resistance G w) t σ := by
  exact ResistanceKalmanson.fixed_rows G w t σ

theorem common_order [NeZero n] (G : SimpleGraph V) (W : Set (Sym2 V → ℝ))
    (t : Fin n → V) (r : Fin n) (σ : Equiv.Perm (Fin n)) (hr : σ 0 = r) :
    (∀ w ∈ W, KalmansonOrder (resistance G w) (t ∘ σ)) ↔
      ∀ w ∈ W, ∀ i j, i ≠ j → ∀ z,
        Consecutive (σ ⁻¹' away r (shore (resistance G w) t i j z)) := by
  exact ResistanceKalmanson.common_order G W t r σ hr

theorem mass_interpolate (G : SimpleGraph V) (w : Sym2 V → ℝ) (e : Sym2 V)
    (a b : ℝ) (i j k l : V) :
    (b-a) * pairingMass G w i j k l =
      (b-w e) * pairingMass G (update w e a) i j k l +
      (w e-a) * pairingMass G (update w e b) i j k l := by
  exact ResistanceKalmanson.mass_interpolate G w e a b i j k l

theorem box_iff {G : SimpleGraph V} (hG : G.Connected)
    (l u : Sym2 V → ℝ) (hl : PositiveWeights G l)
    (hu : ∀ e ∈ G.edgeFinset, l e ≤ u e) {n : ℕ} (t : Fin n → V) :
    (∀ w, Box G l u w → KalmansonOrder (resistance G w) t) ↔
      ∀ w, Extreme G l u w → KalmansonOrder (resistance G w) t := by
  exact ResistanceKalmanson.box_iff hG l u hl hu t

end ResistanceKalmansonChallenge
