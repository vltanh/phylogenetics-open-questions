import BinaryViterbi.Main

namespace BinaryViterbiChallenge
open BinaryViterbi

theorem faceBest_correct (t : Tree) (p : Bool) (q : ℝ) :
    (∀ x, Realizes t p x → x.b11 = 0 → x.faceScore q ≤ faceBest t p q) ∧
    ∃ x, Realizes t p x ∧ x.b11 = 0 ∧ x.faceScore q = faceBest t p q := by
  exact BinaryViterbi.faceBest_correct t p q

theorem complete_faceBest (t : Tree) (q : ℝ) :
    faceBest t.complete false q = (t.complete.leaves : ℝ) + (attached t q).1 ∧
    faceBest t.complete true q = (t.complete.leaves : ℝ) + (attached t q).2 - 1 := by
  exact BinaryViterbi.complete_faceBest t q

theorem even_values (j : ℕ) {q : ℝ} (hq : 0 ≤ q) (hqu : q ≤ 1) :
    (attached (evenGadget j) q).1 = (2 * j : ℝ) * (3 - q) ∧
    best (evenGadget j) q = (2 * j : ℝ) * (3 - q) + hinge (2 * j + 1) q := by
  exact BinaryViterbi.even_values j hq hqu

theorem gadget_values (J j : ℕ) {q : ℝ} (hq : 0 ≤ q) (hqu : q ≤ 1)
    (hJ : 1 ≤ (2 * J + 1 : ℝ) * q) :
    (attached (gadget J j) q).1 =
      (2 * (j : ℝ) + 4 * J + 1) * (3 - q) + hinge (2 * j + 1) q ∧
    (attached (gadget J j) q).2 = (2 * (j : ℝ) + 4 * J + 1) * (3 - q) ∧
    best (gadget J j) q =
      (2 * (j : ℝ) + 4 * J + 1) * (3 - q) + hinge (2 * j + 1) q := by
  exact BinaryViterbi.gadget_values J j hq hqu hJ

theorem construction_size (k : ℕ) (hk : 1 ≤ k) :
    (construction k).nodes + 1 = 30 * k * k + 42 * k ∧
    (construction k).leaves = 15 * k * k + 21 * k := by
  exact BinaryViterbi.construction_size k hk

theorem comb_rootedBest (J k : ℕ) (hk : 1 ≤ k) {q : ℝ}
    (hq : 0 ≤ q) (hqu : q ≤ 1) (hJ : 1 ≤ (2 * J + 1 : ℝ) * q) :
    rootedBest (comb J k) q =
      prefixScore J k q + ((k / 2 : ℕ) : ℝ) * (3 - q) - parityLoss k := by
  exact BinaryViterbi.comb_rootedBest J k hk hq hqu hJ

theorem support_formula (k : ℕ) (hk : 1 ≤ k) {q : ℝ}
    (hq : 0 ≤ q) (hqu : q ≤ 1) (hJ : 1 ≤ (2 * k + 3 : ℝ) * q) :
    rootedBest (skeleton k) q =
      (coeff k : ℝ) * (3 - q) - parityLoss k + hingeSum k q := by
  exact BinaryViterbi.support_formula k hk hq hqu hJ

theorem regime_correct (k r : ℕ) (hk : 1 ≤ k) (hr : r ≤ k) {q : ℝ}
    (hl : lowerEnd r ≤ q) (hu : q ≤ upperEnd r) :
    (∀ x, Supports (construction k) x → x.b11 = 0 →
      x.faceScore q ≤ intercept k r - q * slopeSize k r) ∧
    ∃ x, Supports (construction k) x ∧ x.b11 = 0 ∧
      x.faceScore q = intercept k r - q * slopeSize k r := by
  exact BinaryViterbi.regime_correct k r hk hr hl hu

theorem optimal_profile (k r : ℕ) (hk : 1 ≤ k) (hr : r ≤ k) {x : Counts}
    (hx : Supports (construction k) x) (hz : x.b11 = 0)
    (hs : x.faceScore (midpoint r) =
      intercept k r - midpoint r * slopeSize k r) :
    (x.b10 : ℝ) = 2 * slopeSize k r ∧
    (x.b01 : ℝ) = intercept k r - 2 * slopeSize k r := by
  exact BinaryViterbi.optimal_profile k r hk hr hx hz hs

theorem full_unique (k r : ℕ) (hk : 1 ≤ k) (hr : r ≤ k) {x : Counts}
    (hx : Supports (construction k) x) (hz : x.b11 = 0)
    (hs : x.faceScore (midpoint r) = intercept k r - midpoint r * slopeSize k r) :
    ∀ y, Supports (construction k) y → y ≠ x →
      y.fullScore (construction k).nodes (midpoint r) <
      x.fullScore (construction k).nodes (midpoint r) := by
  exact BinaryViterbi.full_unique k r hk hr hx hz hs

theorem many_vertices (k : ℕ) (hk : 1 ≤ k) :
    ∃ f : Fin (k + 1) → Counts,
      Function.Injective (fun i => (f i).point) ∧
      ∀ i, Supports (construction k) (f i) ∧ (f i).b11 = 0 ∧
        ((f i).b10 : ℝ) = 2 * slopeSize k i.val ∧
        ((f i).b01 : ℝ) = intercept k i.val - 2 * slopeSize k i.val ∧
        (f i).point ∈ (polytope (construction k)).extremePoints ℝ := by
  exact BinaryViterbi.many_vertices k hk

theorem binary_vertices_unbounded (B : ℕ) :
    ∃ t : Tree, ∃ f : Fin (B + 2) → (Fin 4 → ℝ),
      t.nodes + 1 = 30 * (B + 1) * (B + 1) + 42 * (B + 1) ∧
      Function.Injective f ∧ ∀ i, f i ∈ (polytope t).extremePoints ℝ := by
  exact BinaryViterbi.binary_vertices_unbounded B

end BinaryViterbiChallenge
