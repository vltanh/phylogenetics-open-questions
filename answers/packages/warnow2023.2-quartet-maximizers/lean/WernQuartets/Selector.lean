module
public import WernQuartets.Marks
public import WernQuartets.SelectorLocal
import Mathlib.Tactic
@[expose] public noncomputable section
namespace WernQuartets
open Finset Filter
open scoped Classical

theorem direct_recovery {n s : ℕ} (S : Scaffold n s) :
    selectProfile (networkSupport S) = geneticProfile S := by
  apply Selector.select_splice S _ _ (fun i => local_selector (S.large i))
  rw [spliced_eq]
  apply coherent_of_iff (fun h => (resolve_profile _ h).symm)
  apply coherent_fill
  intro i
  rw [← extreme_profile (S.large i)]
  exact (placement_good (S.large i) _).1

theorem direct_maximum {n s : ℕ} (hn : 4 ≤ n) (S : Scaffold n s) :
    selectProfile (networkSupport S) ∈ maximizers n (networkSupport S) := by
  obtain ⟨p,⟨_,eq⟩,_⟩ := select_genetic hn S
  rw [direct_recovery,← (global_maximizers hn S).2.1]
  exact ⟨p,eq⟩

theorem selection_consistency {n s : ℕ} (S : Scaffold n s)
    (μ : ℕ → Set (Profile n) → ℝ) (mono : ∀ m, Monotone (μ m))
    (one : ∀ m, μ m Set.univ = 1)
    (exactInput : Tendsto (fun m => μ m {networkSupport S}) atTop (nhds 1)) :
    Tendsto (fun m => μ m {Q | selectProfile Q = geneticProfile S}) atTop (nhds 1) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le exactInput
    (tendsto_const_nhds (x := (1 : ℝ))) ?_ ?_
  · intro m
    apply mono m
    exact Set.singleton_subset_iff.mpr (direct_recovery S)
  · intro m
    exact (mono m (Set.subset_univ _)).trans (one m).le

end WernQuartets
