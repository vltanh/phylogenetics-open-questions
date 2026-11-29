module

public import ExactStar.Defs

/-! Finite Kingman event construction and equivariance of the literal distance algorithm.
The exponential waiting-time formulas for the branch-event masses are the standard
MSC interpretation; the finite event and ancestral-merger calculation is explicit.
-/

@[expose] public section
noncomputable section
namespace ExactStar
open scoped BigOperators

theorem mem_taxa_relabel (e : Equiv.Perm (Fin 4)) (t : RawTree) (a : Fin 4) :
    e a ∈ taxa (relabel e t) ↔ a ∈ taxa t := by
  induction t with
  | leaf b => simp [taxa, relabel]
  | fork l r hl hr => simp [taxa, relabel, hl, hr]

theorem depth_relabel (e : Equiv.Perm (Fin 4)) (t : RawTree) (a b : Fin 4) :
    mrcaDepth (relabel e t) (e a) (e b) = mrcaDepth t a b := by
  induction t with
  | leaf c => simp [relabel, mrcaDepth]
  | fork l r hl hr => simp [relabel, mrcaDepth, mem_taxa_relabel, hl, hr]

/-- Any bijective taxon renaming preserves the complete stage-wise tie experiment. -/
theorem accuracy_relabel (e : Equiv.Perm (Fin 4)) (p : Fin 15 → ℝ) (a : ℝ) :
    accuracyCRelabel e p a = accuracyC p a ∧ accuracyBRelabel e p a = accuracyB p a := by
  have hd : ∀ t q, rankDistanceRelabel e a t q = rankDistance a t q := by
    intro t q
    simp only [rankDistanceRelabel, rankDistance, depth_relabel]
  simp only [accuracyCRelabel, accuracyBRelabel, accuracyC, accuracyB, profileTwo, hd]
  exact ⟨rfl, rfl⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caterpillar_law_events (x y : ℝ) (t : Fin 15) :
    caterpillarLaw x y t = ∑ e, caterpillarEvent x y e *
      (rootKernel 3 (caterpillarForest e) t : ℝ) := by
  fin_cases t <;>
    norm_num [caterpillarLaw, caterpillarEvent, caterpillarForest, rootKernel, mergerPairs,
      mergeForest, allClades, taxa, quartet, Fin.sum_univ_succ] <;> ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem balanced_law_events (x y : ℝ) (t : Fin 15) :
    balancedLaw x y t = ∑ e, balancedEvent x y e *
      (rootKernel 3 (balancedForest e) t : ℝ) := by
  fin_cases t <;>
    norm_num [balancedLaw, balancedEvent, balancedForest, rootKernel, mergerPairs,
      mergeForest, allClades, taxa, quartet, Fin.sum_univ_succ] <;> ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem root_kernel_nonneg :
    (∀ (e : Fin 9) (t : Fin 15), 0 ≤ rootKernel 3 (caterpillarForest e) t) ∧
    (∀ (e : Fin 4) (t : Fin 15), 0 ≤ rootKernel 3 (balancedForest e) t) := by
  constructor
  · intro e t
    fin_cases e <;> fin_cases t <;>
      norm_num [caterpillarForest, rootKernel, mergerPairs, mergeForest, allClades, taxa, quartet]
  · intro e t
    fin_cases e <;> fin_cases t <;>
      norm_num [balancedForest, rootKernel, mergerPairs, mergeForest, allClades, taxa, quartet]

theorem laws_nonnegative (x y : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    (∀ t, 0 ≤ caterpillarLaw x y t) ∧ (∀ t, 0 ≤ balancedLaw x y t) := by
  have hx : 0 ≤ 1-x := by linarith
  have hy : 0 ≤ 1-y := by linarith
  have hOne : 0 ≤ y-y^3 := by
    have : 0 ≤ y*(1-y)*(1+y) := by positivity
    nlinarith
  have hTwo : 0 ≤ 2-3*y+y^3 := by
    have : 0 ≤ (1-y)^2*(y+2) := by positivity
    nlinarith
  have hC : ∀ e, 0 ≤ caterpillarEvent x y e := by
    intro e; fin_cases e <;> dsimp [caterpillarEvent] <;> positivity
  have hB : ∀ e, 0 ≤ balancedEvent x y e := by
    intro e; fin_cases e <;> dsimp [balancedEvent] <;> positivity
  constructor
  · intro t
    rw [caterpillar_law_events]
    apply Finset.sum_nonneg
    intro e _
    apply mul_nonneg (hC e)
    exact_mod_cast root_kernel_nonneg.1 e t
  · intro t
    rw [balanced_law_events]
    apply Finset.sum_nonneg
    intro e _
    apply mul_nonneg (hB e)
    exact_mod_cast root_kernel_nonneg.2 e t

theorem laws_normalized (x y : ℝ) :
    (∑ t, caterpillarLaw x y t) = 1 ∧ (∑ t, balancedLaw x y t) = 1 := by
  constructor <;> norm_num [caterpillarLaw, balancedLaw, Fin.sum_univ_succ] <;> ring

/-- The three-locus boundary example uses precisely the same balanced finite law. -/
theorem half_balanced_cast (t : Fin 15) :
    (halfBalancedLawQ t : ℝ) = balancedLaw (1/2) (1/2) t := by
  fin_cases t <;> norm_num [halfBalancedLawQ, balancedLaw]

end ExactStar
