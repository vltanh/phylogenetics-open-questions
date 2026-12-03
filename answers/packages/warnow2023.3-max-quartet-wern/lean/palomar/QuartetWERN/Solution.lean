module

public import QuartetWERN.Model

@[expose] public section

namespace QuartetWERNChallenge

open QuartetWERN
open scoped BigOperators

/-- Lemma 1. A quartet can depend on at most one cycle switch. -/
theorem switchLocal {n v g : ℕ} (N : Network n v g) (valid : N.Valid) (q : Quartet n) :
    ∃ cycle : Option (Fin g), ∀ s t : Switch g,
      cycle.map s = cycle.map t →
        (splitDisplays N.leaf (N.switched s) q ↔ splitDisplays N.leaf (N.switched t) q) := by
  exact QuartetWERN.switchLocal N valid q

/-- Lemma 1. The three constant switch functions cover every displayed quartet. -/
theorem threeSwitches {n v g : ℕ} (N : Network n v g) (valid : N.Valid) (q : Quartet n) :
    N.displayed q ↔ ∃ k : Fin 3, splitDisplays N.leaf (N.switched (fun _ => k)) q := by
  exact QuartetWERN.threeSwitches N valid q

/-- Theorem 2, forward direction. The anchored quartets of a WERN network
are simultaneously nonalternating in a circular order starting at the anchor. -/
theorem anchoredOrder {n v g : ℕ} (N : Network n v g) (valid : N.Valid) (o : Fin n) :
    ∃ rank : Fin n ≃ Fin n, rank o = 0 ∧
      ∀ (x y z : Fin n) (h : [o, x, y, z].Nodup),
        N.displayed (Quartet.anchored o x y z h) → ¬ between rank x y z := by
  exact QuartetWERN.anchoredOrder N valid o

/-- Theorem 2, reverse direction. Mark the anchor as a bottom vertex in the cycle. -/
theorem anchoredSaturation {n : ℕ} (taxa : 6 ≤ n)
    (o : Fin n) (rank : Fin n ≃ Fin n) (first : rank o = 0) :
    ∃ (v : ℕ) (N : Network n v 1), N.Valid ∧
      ∀ (x y z : Fin n) (h : [o, x, y, z].Nodup),
        N.displayed (Quartet.anchored o x y z h) ↔ ¬ between rank x y z := by
  exact QuartetWERN.anchoredSaturation taxa o rank first

/-- Theorem 2, per-constraint score in the reduction from Betweenness. -/
theorem betweenPairScore {n : ℕ} (rank : Fin n ≃ Fin n)
    (x y z : Fin n) (distinct : [x, y, z].Nodup) :
    (1 - middleFlag rank y x z) + (1 - middleFlag rank z x y) =
      1 + middleFlag rank x y z := by
  exact QuartetWERN.betweenPairScore rank x y z distinct

/-- Theorem 3, finite arithmetic inequality on the number of double supports. -/
theorem templateCount (n : ℕ) (taxa : 6 ≤ n) :
    44 * n.choose 4 ≤ 81 * doubleCount n (n/6) := by
  exact QuartetWERN.templateCount n taxa

/-- Theorem 3. The single-gall approximation and its uniform constant. -/
theorem templateBound {n : ℕ} (taxa : 6 ≤ n) (I : Input n)
    (weights : ∀ x ∈ I, 0 ≤ x.2) :
    ∃ (v : ℕ) (N : Network n v 1), N.Valid ∧
      (125/243 : ℚ) * totalWeight I ≤ templateFactor n (n/6) * totalWeight I ∧
      templateFactor n (n/6) * totalWeight I ≤ score N.displayed I := by
  exact QuartetWERN.templateBound taxa I weights

/-- Theorem 4, additivity on vertex-disjoint candidate paths.
Disabled cycles keep the genetic edge choices in the common subdivision. -/
theorem additiveGains {n v g : ℕ} (N : Network n v g) (valid : N.Valid)
    (ids : Finset (Fin g)) (I : Input n) :
    score (N.displayedWith ids) I =
      score (N.displayedWith ∅) I +
      ∑ i ∈ ids, (score (N.displayedWith {i}) I - score (N.displayedWith ∅) I) := by
  exact QuartetWERN.additiveGains N valid ids I

end QuartetWERNChallenge
