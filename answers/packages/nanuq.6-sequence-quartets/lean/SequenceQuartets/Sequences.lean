module

public import SequenceQuartets.Alignment
public import SequenceQuartets.Matrices
public import SequenceQuartets.Consistency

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

/-- Coverage for actual aligned blocks, including profiles with exact ties. -/
theorem sequence_region (hN : N.IsPhylogenetic) (hBin : N.IsBinary) (hLevel : N.IsLevelOne)
    (hX : 4 ≤ Fintype.card X) {α : ℝ} (hα : 0 < α) (h1 : α ≤ 1)
    (h : MatrixLaw N M False) (ha : Alignment P w v Z M) :
    P.real {z | ∃ q : Finset X, q.card = 4 ∧
      ¬ region none (cutoff X (Option (A × A)) w α)
        (estimate w (observations v Z) z) q (networkClass N q)} ≤ α := by
  have : Nonempty X := Fintype.card_pos_iff.mp (by omega)
  have hs := block_sampling ha
  exact (confidence hN hBin hLevel (matrix_weak h) hs _ (Real.sqrt_nonneg _)).trans_eq
    (calibrate (scale_positive hs) hα h1)

/-- Consistency of the aligned-block estimator and its complete graph output. -/
theorem sequence_consistency (hN : N.IsPhylogenetic) (hBin : N.IsBinary) (hLevel : N.IsLevelOne)
    (hX : 4 ≤ Fintype.card X) (h : MatrixLaw N M True)
    {B K : ℕ → Type*} [∀ m, MeasurableSpace (B m)] [∀ m, Fintype (K m)]
    (μ : ∀ m, Measure (B m)) [∀ m, IsProbabilityMeasure (μ m)]
    (length : ∀ m, K m → ℕ) (u : ∀ m, K m → ℝ) (t : ∀ m i, Fin (length m i) → ℝ)
    (data : ∀ m i, B m → Fin (length m i) → X → A)
    (sample : ∀ m, Alignment (μ m) (u m) (t m) (data m) M)
    (hu : Tendsto (fun m => scale (u m)) atTop (𝓝 0)) :
    Tendsto (fun m => (μ m).real {z | ¬ Recovered hN hX
      (inference none (shrinking (u m)) (estimate (u m) (observations (t m) (data m)) z))})
      atTop (𝓝 0) := by
  exact consistent hN hBin hLevel hX (matrix_separated h) μ _
    (fun m => block_sampling (sample m)) hu

end SequenceQuartets
