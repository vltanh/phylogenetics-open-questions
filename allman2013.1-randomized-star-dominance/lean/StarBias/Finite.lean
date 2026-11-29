module
public import StarBias.Defs

@[expose] public section
noncomputable section
namespace StarBias
open scoped BigOperators
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Canonical tree indices are genuine distinct topologies. -/
theorem quartet_distinct : Function.Injective (fun g => properClades (quartet g)) := by
  decide

/-- Each possible two-step UPGMA history produces exactly one enumerated topology. -/
theorem output_complete : ∀ p : Fin 6, ∀ q : Fin 3,
    ∃! t : Fin 15, matches p q t = true := by
  decide

/-- The rational and real implementations agree exactly. -/
theorem kernel_cast (a : ℚ) (g h t : Fin 15) :
    kernel (a : ℝ) g h t = (kernelQ a g h t : ℝ) := by
  have hmin {n : ℕ} (f : Fin n → Affine) :
      minR (fun i => evalR (f i) (a : ℝ)) = minQ (fun i => evalQ (f i) a) := by
    classical
    ext i
    simp only [minR, minQ, Finset.mem_filter, Finset.mem_univ, true_and]
    apply forall_congr'
    intro j
    change ((f i).1 : ℝ) + ((f i).2 : ℝ) * (a : ℝ) ≤
        ((f j).1 : ℝ) + ((f j).2 : ℝ) * (a : ℝ) ↔ _
    norm_cast
  have ht {n : ℕ} (M : Finset (Fin n)) (i : Fin n) :
      tieR M i = (tieQ M i : ℝ) := by
    by_cases hi : i ∈ M
    · simp only [tieR,tieQ,if_pos hi]
      push_cast <;> rfl
    · simp [tieR,tieQ,hi]
  simp only [kernel, kernelQ, hmin,ht]
  push_cast <;> rfl

/-- No pair of cluster-score forms crosses inside any of the five refined intervals.
The universal statement is a finite exact rational computation, including every possible first
merge, not an assumption about the merge selected by a numerical run. -/
theorem refined_certificates : ∀ r : Fin 5, ∀ g h : Fin 15,
    (∀ p q : Fin 6, NoCross (lower r) (upper r) (firstForm g h p) (firstForm g h q)) ∧
    (∀ p : Fin 6, ∀ i j : Fin 3,
      NoCross (lower r) (upper r) (secondForm g h p i) (secondForm g h p j)) := by
  decide

/-- Extraneous comparison breakpoints do not change the UPGMA output distribution. -/
theorem refined_representatives : ∀ r : Fin 5, ∀ g h t : Fin 15,
    kernelQ ((lower r + upper r)/2) g h t =
      kernelQ (representative (refinedClass r)) g h t := by
  decide

theorem third_point : ∀ g h t : Fin 15,
    kernelQ (1/3) g h t = kernelQ (representative 1) g h t := by
  decide

/-- Each representative gives a probability distribution on rooted output topologies. -/
theorem representative_kernel_probability : ∀ c : Fin 7, ∀ g h : Fin 15,
    (∀ t : Fin 15, 0 ≤ kernelQ (representative c) g h t) ∧
      (∑ t : Fin 15, kernelQ (representative c) g h t) = 1 := by
  decide

/-- All seven classes differ as input-to-output kernels. -/
theorem representative_kernels_distinct :
    Function.Injective (fun c : Fin 7 => kernelQ (representative c)) := by
  decide

end StarBias
