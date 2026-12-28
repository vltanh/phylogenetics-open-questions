module

public import ResistanceKalmanson.Forest

@[expose] public section


/-! Complete fixed-order, all-positive-conductance classification. -/
noncomputable section
open Finset SimpleGraph
namespace ResistanceKalmanson
variable {V : Type*} [Fintype V] [DecidableEq V]
attribute [local instance] Classical.propDecidable

theorem crossing_forest_witness {G : SimpleGraph V} (hG : G.Connected)
    {F : SimpleGraph V} (hF : F ∈ twoForests G) {a b c d : V}
    (hp : pairing F a c b d) :
    let w := witnessWeight F (witnessEpsilon G)
    PositiveWeights G w ∧
      resistance G w a c + resistance G w b d <
        resistance G w a b + resistance G w c d ∧
      resistance G w a c + resistance G w b d <
        resistance G w a d + resistance G w b c := by
  classical
  dsimp only
  let w := witnessWeight F (witnessEpsilon G)
  have hw : PositiveWeights G w := witness_positive G F
  have ht := treeMass_pos hG hw
  have hcross := pairingMass_witness_large hF a c b d hp
  have hfirst := pairingMass_witness_small hF a b c d
    (fun h => hp.2.2 h.1)
  have hsecond := pairingMass_witness_small hF a d b c
    (fun h => hp.2.2 (h.1.trans hp.2.1.symm))
  have hs₁ : resistance G w a c + resistance G w b d -
      resistance G w a b - resistance G w c d < 0 := by
    rw [resistance_slack]
    exact div_neg_of_neg_of_pos (by dsimp [w] at *; linarith) ht
  have hs₂ : resistance G w a c + resistance G w b d -
      resistance G w a d - resistance G w b c < 0 := by
    rw [resistance_slack_second]
    exact div_neg_of_neg_of_pos (by dsimp [w] at *; linarith) ht
  exact ⟨hw, by linarith, by linarith⟩

theorem uniform_quartet_iff {G : SimpleGraph V} (hG : G.Connected)
    (a b c d : V) :
    (∀ w : Sym2 V → ℝ, PositiveWeights G w →
      quartetKalmanson (resistance G w) a b c d) ↔
        ¬HasLinkage G a c b d := by
  classical
  constructor
  · intro hall hlink
    obtain ⟨F, hF, hp⟩ := (linkage_iff_crossingForest hG a b c d).mp hlink
    obtain ⟨hw, hbad, _⟩ := crossing_forest_witness hG hF hp
    have hk := (hall _ hw).1
    linarith
  · intro hn w hw
    have hnf : ¬∃ F ∈ twoForests G, pairing F a c b d := by
      exact fun h => hn ((linkage_iff_crossingForest hG a b c d).mpr h)
    have hz : pairingMass G w a c b d = 0 := by
      unfold pairingMass
      apply Finset.sum_eq_zero
      intro F hF
      have hnp : ¬pairing F a c b d := fun hp => hnf ⟨F, hF, hp⟩
      simp [hnp]
    apply (fixed_weight_criterion hG hw a b c d).mpr
    rw [hz]
    exact ⟨pairingMass_nonneg hw a b c d, pairingMass_nonneg hw a d b c⟩

/-- A prescribed order works uniformly exactly when no quartet admits a crossing linkage. -/
theorem uniform_order_iff {G : SimpleGraph V} (hG : G.Connected)
    {n : ℕ} (t : Fin n → V) :
    (∀ w : Sym2 V → ℝ, PositiveWeights G w →
      KalmansonOrder (resistance G w) t) ↔ NoCrossingLinkage G t := by
  constructor
  · intro hall i j k l hij hjk hkl
    apply (uniform_quartet_iff hG (t i) (t j) (t k) (t l)).mp
    intro w hw
    exact hall w hw i j k l hij hjk hkl
  · intro hn w hw i j k l hij hjk hkl
    exact (uniform_quartet_iff hG (t i) (t j) (t k) (t l)).mpr
      (hn i j k l hij hjk hkl) w hw

/-- The continuum of conductance assignments has an explicit finite test family. -/
theorem finite_test_family {G : SimpleGraph V} (hG : G.Connected)
    {n : ℕ} (t : Fin n → V) :
    (∀ w : Sym2 V → ℝ, PositiveWeights G w →
      KalmansonOrder (resistance G w) t) ↔
    ∀ F ∈ twoForests G,
      KalmansonOrder (resistance G (witnessWeight F (witnessEpsilon G))) t := by
  classical
  constructor
  · intro hall F _
    exact hall _ (witness_positive G F)
  · intro htests
    apply (uniform_order_iff hG t).mpr
    intro i j k l hij hjk hkl hlink
    obtain ⟨F, hF, hp⟩ :=
      (linkage_iff_crossingForest hG (t i) (t j) (t k) (t l)).mp hlink
    obtain ⟨_, hbad, _⟩ := crossing_forest_witness hG hF hp
    have hk := (htests F hF i j k l hij hjk hkl).1
    linarith

omit [Fintype V] [DecidableEq V] in
/-- Pendant lengths contribute the same amount to all three pairing sums. -/
theorem pendant_invariance (D : V → V → ℝ) (r : V → ℝ) (a b c d : V) :
    quartetKalmanson (fun x y => r x + D x y + r y) a b c d ↔
      quartetKalmanson D a b c d := by
  unfold quartetKalmanson
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith

end ResistanceKalmanson
