import BinaryPhase.Main
import BinaryPhase.Threshold

/-! Exact Challenge signatures; source-reviewed, uncompiled proof draft. -/

namespace BinaryPhaseChallenge

open BinaryPhase
open scoped BigOperators

/-- Equation (2): conditional Fitch identity. -/
theorem parsimony_summary (t : Tree) (s : Bool) :
    parsimony t s = (summary t).1 + penalty (summary t).2 s := by
  exact BinaryPhase.parsimony_summary t s

/-- Theorem 1(a). -/
theorem zero_zero {u p x y X Y : ℝ} (hu : GoodCap u)
    (hp0 : 0 ≤ p) (hpu : p ≤ u)
    (hxy : ZeroRegion u x y) (hXY : ZeroRegion u X Y) :
    ZeroRegion u (mix0 p (x*X) (y*Y)) (mix1 p (x*X) (y*Y)) := by
  exact BinaryPhase.zero_zero hu hp0 hpu hxy hXY

/-- Theorem 1(b). -/
theorem zero_tie {u p x y X Y : ℝ} (hu : GoodCap u)
    (hp0 : 0 ≤ p) (hpu : p ≤ u)
    (hxy : ZeroRegion u x y) (hXY : TieRegion u X Y) :
    ZeroRegion u (mix0 p (x*X) (y*Y)) (mix1 p (x*X) (y*Y)) := by
  exact BinaryPhase.zero_tie hu hp0 hpu hxy hXY

/-- Theorem 1(c). -/
theorem zero_one {u p x y X Y : ℝ} (hu : GoodCap u)
    (hp0 : 0 ≤ p) (hpu : p ≤ u)
    (hxy : ZeroRegion u x y) (hXY : OneRegion u X Y) :
    TieRegion u (mix0 p (x*X) (y*Y) / u) (mix1 p (x*X) (y*Y) / u) := by
  exact BinaryPhase.zero_one hu hp0 hpu hxy hXY

/-- Theorem 1(d). -/
theorem tie_tie {u p x y X Y : ℝ} (hu : GoodCap u)
    (hp0 : 0 ≤ p) (hpu : p ≤ u)
    (hxy : TieRegion u x y) (hXY : TieRegion u X Y) :
    TieRegion u (mix0 p (x*X) (y*Y)) (mix1 p (x*X) (y*Y)) := by
  exact BinaryPhase.tie_tie hu hp0 hpu hxy hXY

/-- Theorem 2. -/
theorem normalized_message {u : ℝ} (hu : GoodCap u) (t : Tree)
    (params : Parameters t) (hp : Admissible u t params) :
    ∃ x y : ℝ, Region (summary t).2 u x y ∧
      (message t params).1 = u ^ (summary t).1 * x ∧
      (message t params).2 = u ^ (summary t).1 * y := by
  exact BinaryPhase.normalized_message hu t params hp

/-- Theorem 3. -/
theorem message_upper {u : ℝ} (hu : GoodCap u) (t : Tree)
    (params : Parameters t) (hp : Admissible u t params) (s : Bool) :
    atState (message t params) s ≤ u ^ parsimony t s := by
  exact BinaryPhase.message_upper hu t params hp s

/-- Theorem 4. -/
theorem exists_message_ge {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (t : Tree) (s : Bool) :
    ∃ params : Parameters t, Admissible u t params ∧
      u ^ parsimony t s ≤ atState (message t params) s := by
  exact BinaryPhase.exists_message_ge hu0 hu1 t s

/-- Theorem 5(a). -/
theorem site_maximum {u : ℝ} (hu : GoodCap u) (t : Tree) (s : Bool) :
    IsGreatest {z : ℝ | ∃ params : Parameters t,
      Admissible u t params ∧ z = probability t params s}
      ((1/2 : ℝ) * u ^ parsimony t s) := by
  exact BinaryPhase.site_maximum hu t s

/-- Theorem 5(b). -/
theorem alignment_maximum {ι : Type*} [Fintype ι] {u : ℝ} (hu : GoodCap u)
    (trees : ι → Tree) (roots : ι → Bool) :
    IsGreatest {z : ℝ | ∃ params : (i : ι) → Parameters (trees i),
      (∀ i, Admissible u (trees i) (params i)) ∧
        z = jointLikelihood trees roots params}
      (peakFormula u trees roots) := by
  exact BinaryPhase.alignment_maximum hu trees roots

/-- Threshold identity. -/
theorem goodCap_iff {u : ℝ} :
    GoodCap u ↔ 1 - Real.sqrt (1/2 : ℝ) ≤ u ∧ u ≤ 1/2 := by
  exact BinaryPhase.goodCap_iff

/-- Theorem 6: pairwise order. -/
theorem likelihood_order {ι : Type*} [Fintype ι] {u : ℝ} (hu : GoodCap u)
    (trees₁ trees₂ : ι → Tree) (roots : ι → Bool) :
    peakFormula u trees₁ roots ≤ peakFormula u trees₂ roots ↔
      totalParsimony trees₂ roots ≤ totalParsimony trees₁ roots := by
  exact BinaryPhase.likelihood_order hu trees₁ trees₂ roots

/-- Theorem 6: optimizer sets. -/
theorem optimizer_iff {C ι : Type*} [Fintype ι] {u : ℝ} (hu : GoodCap u)
    (trees : C → ι → Tree) (roots : ι → Bool) (c : C) :
    (∀ d, peakFormula u (trees d) roots ≤ peakFormula u (trees c) roots) ↔
      ∀ d, totalParsimony (trees c) roots ≤ totalParsimony (trees d) roots := by
  exact BinaryPhase.optimizer_iff hu trees roots c

end BinaryPhaseChallenge
