import PairRates.Main

namespace PairRatesChallenge

open PairRates

theorem generator_jets (a b c y z : ℝ) :
    jet a b c y z 1 = -a ∧
    jet a b c y z 2 = a ^ 2 + defect2 a b c y z ∧
    jet a b c y z 3 = -a ^ 3 + defect3 a b c y z := by
  exact PairRates.generator_jets a b c y z

theorem defect_identity (a b c y z : ℝ) :
    defect3 a b c y z + (3 * a + b + c) * defect2 a b c y z =
      b * (y - a) ^ 2 + c * (z - a) ^ 2 := by
  exact PairRates.defect_identity a b c y z

theorem pair_compatible_iff (a b c y z : ℝ) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    PairCompatible a b c y z ↔
      (b = 0 ∨ y = a) ∧ (c = 0 ∨ z = a) := by
  exact PairRates.pair_compatible_iff a b c y z hb hc

theorem all_orders_iff (a b c y z : ℝ) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    (∀ k : ℕ, jet a b c y z k = (-a) ^ k) ↔ PairCompatible a b c y z := by
  exact PairRates.all_orders_iff a b c y z hb hc

theorem third_defect_nonnegative (a b c y z : ℝ) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h2 : defect2 a b c y z = 0) : 0 ≤ defect3 a b c y z := by
  exact PairRates.third_defect_nonnegative a b c y z hb hc h2

theorem triple_compatible_iff (a b c x y z : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    TripleCompatible a b c x y z ↔ LocalRule a b c x y z := by
  exact PairRates.triple_compatible_iff a b c x y z ha hb hc

theorem positive_rigidity (a b c x y z : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    TripleCompatible a b c x y z ↔
      a = b ∧ b = c ∧ x = a ∧ y = a ∧ z = a := by
  exact PairRates.positive_rigidity a b c x y z ha hb hc

theorem extension_iff (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    HasExtension a b c ↔ InitialRule a b c := by
  exact PairRates.extension_iff a b c ha hb hc

theorem second_order_unique (a b c x y z : ℝ)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (h1 : defect2 a b c y z = 0)
    (h2 : defect2 b a c x z = 0)
    (h3 : defect2 c a b x y = 0) :
    x = b * c / a ∧ y = a * c / b ∧ z = a * b / c := by
  exact PairRates.second_order_unique a b c x y z ha hb hc h1 h2 h3

theorem second_order_calibration (a b c : ℝ)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    defect2 a b c (a * c / b) (a * b / c) = 0 ∧
    defect2 b a c (b * c / a) (a * b / c) = 0 ∧
    defect2 c a b (b * c / a) (a * c / b) = 0 := by
  exact PairRates.second_order_calibration a b c ha hb hc

theorem sharp_order_witness :
    defect2 1 1 2 2 (1 / 2) = 0 ∧
    defect2 1 1 2 2 (1 / 2) = 0 ∧
    defect2 2 1 1 2 2 = 0 ∧
    defect3 1 1 2 2 (1 / 2) = (3 / 2 : ℝ) := by
  exact PairRates.sharp_order_witness

theorem kernel_characterization {α : Type*} (q : α → α → ℝ)
    (hsym : ∀ i j, q i j = q j i) (hnonneg : ∀ i j, 0 ≤ q i j) :
    KernelCompatible q ↔ CliqueKernel q := by
  exact PairRates.kernel_characterization q hsym hnonneg

theorem component_equivalence {α : Type*} (q : α → α → ℝ)
    (hsym : ∀ i j, q i j = q j i) (h : CliqueKernel q) :
    Equivalence (SameComponent q) := by
  exact PairRates.component_equivalence q hsym h

theorem component_edge_uniform {α : Type*} (q : α → α → ℝ)
    (hsym : ∀ i j, q i j = q j i) (h : CliqueKernel q)
    (i j k l : α) (hij : i ≠ j) (hkl : k ≠ l)
    (hcj : SameComponent q i j) (hck : SameComponent q i k)
    (hcl : SameComponent q i l) : q i j = q k l := by
  exact PairRates.component_edge_uniform q hsym h i j k l hij hkl hcj hck hcl

end PairRatesChallenge
