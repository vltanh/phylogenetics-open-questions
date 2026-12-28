module

public import SequenceQuartets.AlignmentDefs

@[expose] public section

open Filter Finset
open scoped BigOperators Classical Topology
noncomputable section

namespace SequenceQuartets

open Phylogenetics Phylogenetics.RootedNetwork Phylogenetics.NMSC
open PhyloNetwork PhyloNetwork.Level1 Nanuq

variable {V E X : Type*} [Fintype V] [Fintype E] [Fintype X] [DecidableEq X]
variable {N : RootedNetwork V E X}

variable {A : Type*} [Fintype A] [DecidableEq A] {M : X → X → Matrix A A ℝ}

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

variable {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
variable [MeasurableSpace A] [MeasurableSingletonClass A]
variable {P : Measure Ω} [IsProbabilityMeasure P]
variable {n : I → ℕ} {w : I → ℝ} {v : ∀ i, Fin (n i) → ℝ}
variable {Z : ∀ i, Ω → Fin (n i) → X → A}

omit [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem tally_trace (x y : A) : (tally x y).trace = if x = y then 1 else 0 := by
  rw [Matrix.trace]
  rw [sum_eq_single_of_mem x (mem_univ _)]
  · simp [tally, eq_comm]
  · intro y' _ hy
    simp [tally, hy.symm]

omit [Fintype X] [DecidableEq X] [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem agreement {k : ℕ} (u : Fin k → ℝ) (B : Fin k → X → A) (a b : X) :
    (table u B a b).trace = ∑ j, u j * (if B j a = B j b then 1 else 0) := by
  simp only [table, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul, tally_trace]

private theorem bounds {k : ℕ} {u : Fin k → ℝ} (hu : ∀ i, 0 ≤ u i) (ht : ∑ i, u i = 1)
    (f : Fin k → Prop) [DecidablePred f] :
    (∑ i, u i * (if f i then 1 else 0)) ∈ Set.Icc 0 1 := by
  refine ⟨sum_nonneg (fun i _ => ?_), le_trans ?_ ht.le⟩
  · split_ifs <;> simp [hu i]
  · exact sum_le_sum fun i _ => by split_ifs <;> simp [hu i]

omit [Fintype X] [DecidableEq X] [MeasurableSpace A] [MeasurableSingletonClass A] in
private theorem table_bound {k : ℕ} {u : Fin k → ℝ} (hu : ∀ i, 0 ≤ u i) (ht : ∑ i, u i = 1)
    (B : Fin k → X → A) (a b : X) (j : Option (A × A)) :
    feature (table u B a b) j ∈ Set.Icc 0 1 := by
  rcases j with _ | ⟨x,y⟩
  · rw [feature, agreement]
    exact bounds hu ht _
  · simp only [feature, table, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, tally, Matrix.of_apply]
    exact bounds hu ht _

omit [DecidableEq X] in
theorem block_sampling (h : Alignment P w v Z M) :
    Sampling P w (observations v Z) (channels M) := by
  have hm (i : I) (a b : X) (j : Option (A × A)) :
      Measurable (fun z => observations v Z i z a b j) :=
    (measurable_of_finite (fun B => feature (table (v i) B a b) j)).comp (h.measured i)
  have hb (i : I) (z : Ω) (a b : X) (j : Option (A × A)) :
      observations v Z i z a b j ∈ Set.Icc 0 1 :=
    table_bound (h.nonnegSite i) (h.siteMass i) (Z i z) a b j
  refine ⟨h.nonneg, h.mass, hm, fun a b j => ?_, fun i a b j => ae_of_all _ fun z => hb i z a b j,
    fun a b j => ?_⟩
  · exact h.independent.comp (fun i B => feature (table (v i) B a b) j)
      (fun _ => measurable_of_finite _)
  rcases j with _ | ⟨x,y⟩
  · have hi (i : I) (x : A) :
        Integrable (fun z => table (v i) (Z i z) a b x x) P := by
      refine Integrable.of_bound (hm i a b (some (x,x))).aestronglyMeasurable 1 ?_
      refine ae_of_all _ fun z => ?_
      have hq := hb i z a b (some (x,x))
      change table (v i) (Z i z) a b x x ∈ Set.Icc 0 1 at hq
      rw [Real.norm_eq_abs, abs_of_nonneg hq.1]
      exact hq.2
    simp only [observations, channels, feature, Matrix.trace, Matrix.diag_apply]
    simp_rw [integral_finsetSum _ (fun x _ => hi _ x), mul_sum]
    rw [sum_comm]
    exact sum_congr rfl (fun x _ => h.cells a b x x)
  · exact h.cells a b x y

end SequenceQuartets
