module

public import FourState.Main

public section

namespace FourStateChallenge

open FourState
open scoped BigOperators

variable {I E : Type*} [Fintype I] [Fintype E] [DecidableEq I]

/-- Theorem 1(a). Translation by the splits equals direct summation along the paths. -/
theorem path_bridge [DecidableEq E] (paths : I → Finset E) (z : E → State) (i : I) :
    pattern (sidesOfPaths paths) z i = ∑ e ∈ paths i, z e := by
  exact FourState.path_bridge paths z i

/-- Theorem 1(b). Each cut contributes its aggregate frequency, for every edge assignment. -/
theorem cut_identity (side : E → Finset I) (z : E → State) (u : I → State) :
    kernel u (pattern side z) = ∏ e, sign (cut side u e) (z e) := by
  exact FourState.cut_identity side z u

/-- Theorem 2(a). The joint edge law can include arbitrary dependence. -/
theorem joint_transform [DecidableEq E] (side : E → Finset I) (w : (E → State) → ℝ) (u : I → State) :
    spectrum (siteTable side w) u = ∑ z, w z * ∏ e, sign (cut side u e) (z e) := by
  exact FourState.joint_transform side w u

/-- Theorem 2(b). Independent edge increments give one four-point factor per cut. -/
theorem edge_product [DecidableEq E] (side : E → Finset I) (p : E → State → ℝ) (u : I → State) :
    spectrum (siteTable side (fun z => ∏ e, p e (z e))) u =
      ∏ e, ∑ g, p e g * sign (cut side u e) g := by
  exact FourState.edge_product side p u

/-- Theorem 3. Applying the joint transform twice recovers the full site table up to its size. -/
theorem inversion (p : (I → State) → ℝ) (x : I → State) :
    spectrum (spectrum p) x = 4 ^ Fintype.card I * p x := by
  exact FourState.inversion p x

/-- Theorem 4. The equality partition and the orbit under renaming a finite alphabet
carry exactly the same information. The observed taxa may be arbitrary. -/
theorem partition_iff_permutation {J A : Type*} [Finite A] (x y : J → A) :
    SamePartition x y ↔ ∃ σ : Equiv.Perm A, ∀ i, σ (x i) = y i := by
  exact FourState.partition_iff_permutation x y

omit [DecidableEq I] in
/-- Theorem 5. Only the constant joint character can be read from every unlabelled site partition. -/
theorem observable_iff_zero (u : I → State) : PartitionObservable u ↔ u = 0 := by
  exact FourState.observable_iff_zero u

omit [Fintype I] [DecidableEq I] in
/-- Theorem 6(a). A function is constant on equality partitions iff it is a function
of the observed Boolean relation. -/
theorem factors_iff (f : (I → State) → ℝ) :
    (∃ h : Code I → ℝ, ∀ x, f x = h (code x)) ↔
      ∀ x y, SamePartition (anchored x) (anchored y) → f x = f y := by
  exact FourState.factors_iff f

/-- Theorem 6(b). A bin score can be evaluated by a weighted sum over the histogram. -/
theorem bin_evaluation (p : (I → State) → ℝ) (h : Code I → ℝ) :
    ∑ x, p x * h (code x) = ∑ k, bins p k * h k := by
  exact FourState.bin_evaluation p h

/-- Theorem 6(c). A linear statistic is identifiable on all positive site laws
if and only if its single-site values are constant on partition bins. -/
theorem all_linear_statistics (f : (I → State) → ℝ) :
    Identifiable f ↔ ∀ x y, SamePartition (anchored x) (anchored y) → f x = f y := by
  exact FourState.all_linear_statistics f

/-- Theorem 6(d). Uniform bin averaging yields an identifiable score and fixes
precisely the identifiable scores. -/
theorem bin_average_projection (f : (I → State) → ℝ) :
    Identifiable (binAverage f) ∧ (binAverage f = f ↔ Identifiable f) := by
  exact FourState.bin_average_projection f

/-- Theorem 7. Even among strictly positive probability tables, the partition histogram
determines a single spectral coordinate for every law exactly at frequency zero. -/
theorem histogram_determines_iff (u : I → State) :
    (∀ p q : (I → State) → ℝ, (∀ x, 0 < p x) → (∀ x, 0 < q x) →
      (∑ x, p x) = 1 → (∑ x, q x) = 1 → partitionMass p = partitionMass q →
      spectrum p u = spectrum q u) ↔ u = 0 := by
  exact FourState.histogram_determines_iff u

end FourStateChallenge
