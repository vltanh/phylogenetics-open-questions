module
public import SidedSplits.Sorted
public import SidedSplits.Quartet
import Mathlib.Tactic
@[expose] public noncomputable section
namespace SidedSplits
open Finset
open scoped Classical

theorem sample_metric :
    IsDissimilarity sample ∧ (∀ i j, i ≠ j → 0 < sample i j) ∧
    ∀ i j k, i ≠ j → i ≠ k → j ≠ k → sample i j < sample i k + sample k j := by
  refine ⟨⟨?_,?_,?_⟩,?_,?_⟩
  · intro i j; fin_cases i <;> fin_cases j <;> norm_num [sample]
  · intro i; fin_cases i <;> norm_num [sample]
  · intro i j; fin_cases i <;> fin_cases j <;> norm_num [sample]
  · intro i j; fin_cases i <;> fin_cases j <;> norm_num [sample]
  · intro i j k; fin_cases i <;> fin_cases j <;> fin_cases k <;> norm_num [sample]

theorem swing (t : ℝ) (lo : 0 ≤ t) (hi : t ≤ 1) :
    score univ sample t {0,1} = min (4*t-1) (1-3*t) ∧
    score univ sample t {2,3} ≤ -1-4*t := by
  have p : ProperSide univ ({0,1} : Finset (Fin 4)) := ⟨subset_univ _,⟨0,by decide⟩,
    ⟨2,by decide⟩⟩
  have rev : score univ sample t {2,3} ≤ contrast sample t 2 3 0 1 :=
    score_le (by decide) (by decide) (by decide) (by decide)
  have u : score univ sample t {0,1} ≤ contrast sample t 0 1 2 3 :=
    score_le (by decide) (by decide) (by decide) (by decide)
  have v : score univ sample t {0,1} ≤ contrast sample t 0 1 3 2 :=
    score_le (by decide) (by decide) (by decide) (by decide)
  norm_num [contrast,sample] at rev u v
  unfold sample at *
  refine ⟨le_antisymm (le_min (by linarith) (by linarith)) ?_,by linarith⟩
  apply le_score p
  intro a ha b hb c hc d hd
  have eq : (univ \ ({0,1} : Finset (Fin 4))) = {2,3} := by decide
  rw [eq] at hc hd
  simp only [mem_insert,mem_singleton] at ha hb hc hd
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;>
    rcases hc with rfl|rfl <;> rcases hd with rfl|rfl <;>
    norm_num [contrast,sample] <;>
    first | left; linarith only [lo,hi] | right; linarith only [lo,hi] |
      linarith only [lo,hi,min_le_left (4*t-1) (1-3*t)]

theorem ends_differ :
    score univ sample 0 {0,2} = 1 ∧ score univ sample 1 {0,3} = 2 := by
  constructor
  · have u : score univ sample 0 {0,2} ≤ contrast sample 0 0 2 1 3 :=
      score_le (by decide) (by decide) (by decide) (by decide)
    norm_num [contrast,sample] at u
    refine le_antisymm u (le_score ⟨subset_univ _,⟨0,by decide⟩,⟨1,by decide⟩⟩ ?_)
    intro a ha b hb c hc d hd
    have eq : (univ \ ({0,2} : Finset (Fin 4))) = {1,3} := by decide
    rw [eq] at hc hd
    simp only [mem_insert,mem_singleton] at ha hb hc hd
    rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;>
      rcases hc with rfl|rfl <;> rcases hd with rfl|rfl <;> norm_num [contrast,sample]
  · have u : score univ sample 1 {0,3} ≤ contrast sample 1 0 3 1 1 :=
      score_le (by decide) (by decide) (by decide) (by decide)
    norm_num [contrast,sample] at u
    refine le_antisymm u (le_score ⟨subset_univ _,⟨0,by decide⟩,⟨1,by decide⟩⟩ ?_)
    intro a ha b hb c hc d _
    have eq : (univ \ ({0,3} : Finset (Fin 4))) = {1,2} := by decide
    rw [eq] at hc
    simp only [mem_insert,mem_singleton] at ha hb hc
    rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;>
      rcases hc with rfl|rfl <;> norm_num [contrast,sample]

theorem interior_support (t : ℝ) (lo : 0 ≤ t) (hi : t ≤ 1) :
    (0 < sideWeight univ sample t {0,1} ↔ 1/4 < t ∧ t < 1/3) ∧
    sideWeight univ sample t {2,3} = 0 ∧
    sideWeight univ sample t {0,1} ≤ 1/7 ∧
    (sideWeight univ sample t {0,1} = 1/7 ↔ t = 2/7) := by
  have p : ProperSide univ ({0,1} : Finset (Fin 4)) := ⟨subset_univ _,⟨0,by decide⟩,
    ⟨2,by decide⟩⟩
  have q : ProperSide univ ({2,3} : Finset (Fin 4)) := ⟨subset_univ _,⟨2,by decide⟩,
    ⟨0,by decide⟩⟩
  obtain ⟨e,b⟩ := swing t lo hi
  simp only [sideWeight,ite_eq_left p,ite_eq_left q,e,
    max_eq_left (show score univ sample t {2,3} ≤ 0 by linarith)]
  rcases le_total (4*t-1) (1-3*t) with le|le
  · rw [min_eq_left le]
    rw [max_def]
    split <;> simp <;> constructor <;> grind
  · rw [min_eq_right le]
    rw [max_def]
    split <;> simp <;> constructor <;> grind

end SidedSplits
