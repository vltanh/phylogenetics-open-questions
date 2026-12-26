module
public import WernQuartets.Qfm
public import WernQuartets.SeedDefs
import Mathlib.Tactic
@[expose] public noncomputable section
namespace WernQuartets
open Finset

private lemma prefix_subset {X A L : Finset FmTaxon} {Q : List FmQuartet} {xs : List FmTaxon}
    (sub : A ⊆ X) (pass : validPass X Q A L xs) (k : ℕ) : prefixSide A xs k ⊆ X := by
  induction xs generalizing A L k with
  | nil => simpa [prefixSide] using sub
  | cons x xs ih =>
    cases k with
    | zero => simpa [prefixSide] using sub
    | succ k =>
      rw [validPass] at pass
      have next : flip A x ⊆ X := by
        unfold flip
        split
        · exact (erase_subset _ _).trans sub
        · exact insert_subset pass.1.1 sub
      exact ih next pass.2.2 k

lemma stationary_of_max {X A : Finset FmTaxon} {Q : List FmQuartet} {xs : List FmTaxon}
    (sub : A ⊆ X) (pass : validPass X Q A ∅ xs)
    (bound : ∀ B ⊆ X, (scores Q B).1 ≤ (scores Q A).1) : stationaryPass Q A xs := by
  intro k _
  exact bound _ (prefix_subset sub pass k)

open Pass in
private lemma test_cuts {P : List FmQuartet} {X : Finset FmTaxon} {m : ℤ}
    (bound : ∀ A ∈ X.powerset, (value P A).1 ≤ m) :
    ∀ A ⊆ X, (value P A).1 ≤ m :=
  fun A h => bound A (mem_powerset.mpr h)

open Pass in
theorem qfm_stationary :
    let Q := qfmInputSix
    let R := qfmChild Q {0,1,2,3} 6
    let U := qfmChild R {0,1,6} 7
    scores Q {0,1,2,3} = (1,6) ∧
    scores R {0,1,6} = (0,5) ∧
    scores U {0,1} = (0,4) ∧
    scores Q {4,5} = (1,6) ∧
    scores R {2,3} = (0,5) ∧
    scores U {6,7} = (0,4) ∧
    (∀ A ⊆ ({0,1,2,3,4,5} : Finset FmTaxon), (scores Q A).1 ≤ 1) ∧
    (∀ A ⊆ ({0,1,2,3,6} : Finset FmTaxon), (scores R A).1 ≤ 0) ∧
    (∀ A ⊆ ({0,1,6,7} : Finset FmTaxon), (scores U A).1 ≤ 0) := by
  dsimp only
  have child := child_perm input_perm {0,1,2,3} 6
  have last := child_perm child {0,1,6} 7
  simp only [score_eq input_perm, score_eq child, score_eq last]
  refine ⟨?_,?_,?_,?_,?_,?_,test_cuts ?_,test_cuts ?_,test_cuts ?_⟩ <;> decide +kernel

private lemma frequency_perm {Q P : List FmQuartet} (h : Q.Perm P) (k : Seed) :
    seedFrequency Q k = seedFrequency P k :=
  (h.map seedKey).count_eq k

private lemma seeds_perm {Q P : List FmQuartet} (h : Q.Perm P) (m : ℕ) :
    seedsAt Q m = seedsAt P m := by
  ext k
  simp only [seedsAt, mem_filter, List.mem_toFinset, (h.map seedKey).mem_iff, frequency_perm h]

private lemma test_seeds {P : List FmQuartet} {m : ℕ}
    (bound : (P.map seedKey).all (fun k => decide (seedFrequency P k ≤ m)) = true) :
    ∀ k, seedFrequency P k ≤ m := by
  simp only [List.all_eq_true, decide_eq_true_eq] at bound
  intro k
  by_cases hk : k ∈ P.map seedKey
  · exact bound k hk
  · rw [seedFrequency, List.count_eq_zero_of_not_mem hk]
    exact Nat.zero_le m

private lemma seed_mem {P : List FmQuartet} {m : ℕ} (hp : 0 < m) {k : Seed}
    (e : seedFrequency P k = m) : k ∈ seedsAt P m := by
  refine mem_filter.mpr ⟨List.mem_toFinset.mpr (List.count_pos_iff.mp ?_),e⟩
  exact (show 0 < seedFrequency P k from hp.trans_eq e.symm)

open Pass in
theorem qfm_seeds :
    let Q := qfmInputSix
    let R := qfmChild Q {0,1,2,3} 6
    let U := qfmChild R {0,1,6} 7
    (∀ k, seedFrequency Q k ≤ 1) ∧ (seedsAt Q 1).card = 29 ∧
    seedKey ![2,3,4,5] ∈ seedsAt Q 1 ∧ seedKey ![0,1,4,5] ∈ seedsAt Q 1 ∧
    (∀ k, seedFrequency R k ≤ 2) ∧ (seedsAt R 2).card = 8 ∧
    seedKey ![2,3,0,6] ∈ seedsAt R 2 ∧ seedKey ![2,3,1,6] ∈ seedsAt R 2 ∧
    (∀ k, seedFrequency U k ≤ 4) ∧ (seedsAt U 4).card = 2 ∧
    seedKey ![0,1,6,7] ∈ seedsAt U 4 := by
  dsimp only
  have child := child_perm input_perm {0,1,2,3} 6
  have last := child_perm child {0,1,6} 7
  simp only [frequency_perm input_perm, frequency_perm child, frequency_perm last,
    seeds_perm input_perm, seeds_perm child, seeds_perm last]
  refine ⟨test_seeds ?_,?_,seed_mem (by decide) ?_,seed_mem (by decide) ?_,
    test_seeds ?_,?_,seed_mem (by decide) ?_,seed_mem (by decide) ?_,
    test_seeds ?_,?_,seed_mem (by decide) ?_⟩ <;> decide +kernel

end WernQuartets
