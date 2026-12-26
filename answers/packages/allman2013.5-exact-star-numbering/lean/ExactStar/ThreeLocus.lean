module

public import ExactStar.Defs

/-! The original three-locus sum, checked one first-tree slice at a time. -/
set_option Elab.async false
@[expose] public section
namespace ExactStar
open scoped BigOperators
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def threeLocusRepresentative : Fin 3 → ℚ := ![1/4, 3/4, 1/2]

def threeLocusSlice (a : ℚ) (i : Fin 15) : ℚ :=
  ∑ j, ∑ k, halfBalancedLawQ i * halfBalancedLawQ j * halfBalancedLawQ k *
    balancedMassQ (fun p => rankDistanceQ a i p + rankDistanceQ a j p + rankDistanceQ a k p)

theorem three_locus_slices : ∀ (r : Fin 3) (i : Fin 15),
    threeLocusSlice (threeLocusRepresentative r) i =
      ((![![371/8748, 371/8748, 163/34992, 163/34992, 163/34992, 163/34992, 163/34992, 163/34992, 163/34992, 163/34992, 371/8748, 371/8748, 9485/26244, 73/13122, 73/13122],
         ![30779/559872, 30779/559872, 791/746496, 791/746496, 791/746496, 791/746496, 791/746496, 791/746496, 791/746496, 791/746496, 30779/559872, 30779/559872, 8069/26244, 1609/209952, 1609/209952],
         ![405839/8398080, 405839/8398080, 150467/33592320, 150467/33592320, 150467/33592320, 150467/33592320, 150467/33592320, 150467/33592320, 150467/33592320, 150467/33592320, 405839/8398080, 405839/8398080, 11767/32805, 12121/2099520, 12121/2099520]] : Fin 3 → Fin 15 → ℚ) r i) := by
  intro r i
  fin_cases r <;> fin_cases i <;> decide +kernel

theorem three_locus_values (r : Fin 3) :
    balancedThreeQ (threeLocusRepresentative r) =
      (![5069/8748, 154291/279936, 18643/31104] : Fin 3 → ℚ) r := by
  change (∑ i, threeLocusSlice (threeLocusRepresentative r) i) = _
  simp_rw [three_locus_slices]
  fin_cases r <;> norm_num [Fin.sum_univ_succ]

end ExactStar
