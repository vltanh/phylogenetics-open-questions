module

public import TaxonSplits.Index

@[expose] public noncomputable section

open Finset TaxonSplits
open scoped Classical

namespace TaxonSplitsProof

variable {n : ℕ} {i j k l : Fin n} {s t : Split n}

variable {z : ℕ}

lemma summed_paths (tree : Fin z → Display n) (w : Fin z → ℝ) (i j : Fin n) :
    paths (weight tree w) i j = ∑ k, w k *
      ∑ s ∈ (tree k).splits, (tree k).deficit s * (κ n * crossing s i j) := by
  simp only [paths,weight,mul_sum,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  have h := sum_ite_mem univ (tree k).splits
    (fun s => w k * ((tree k).deficit s * (κ n * crossing s i j)))
  rw [univ_inter] at h
  rw [← h]
  refine sum_congr rfl fun s _ => ?_
  split <;> ring

lemma signed_coeff (tree : Display n) (h : i ≠ j) :
    -(∑ s ∈ tree.splits, tree.deficit s * coefficient s i j) =
    (∑ s ∈ tree.splits, tree.deficit s * leafOffset s i) +
    (∑ s ∈ tree.splits, tree.deficit s * leafOffset s j) +
    (∑ s ∈ tree.splits, tree.deficit s * (κ n * crossing s i j)) := by
  rw [← sum_neg_distrib,← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun s _ => ?_
  rw [← mul_neg,edge_distance_identity s i j h]
  unfold crossing
  ring

/-- `thm:approx` The linear distance is a weighted sum of split semimetrics. -/
theorem represents_linear {n z : ℕ} (tree : Fin z → Display n) (w : Fin z → ℝ)
    (hw : ∑ k, w k = 1) :
    Represents (D (MixtureLinear tree w)) (weight tree w) (pendant tree w) := by
  refine ⟨fun i => by simp [D],?_⟩
  intro i j hij
  rw [D,ite_eq_right hij,summed_paths]
  simp only [MixtureLinear,FirstOrder,base,hij,↓reduceIte,mul_add,sum_add_distrib,← sum_mul,hw,
    one_mul,pendant]
  rw [sub_add_eq_sub_sub,sub_eq_add_neg,sub_eq_add_neg,← sum_neg_distrib]
  simp only [← mul_neg,signed_coeff _ hij,mul_add,sum_add_distrib]
  ring

lemma weight_nonneg (tree : Fin z → Display n) (w : Fin z → ℝ) (hw : ∀ k, 0 ≤ w k)
    (ht : ∀ k, ValidDisplay (tree k)) (s : Split n) : 0 ≤ weight tree w s := by
  apply mul_nonneg (by unfold κ; positivity)
  refine sum_nonneg fun k _ => ?_
  split
  next h => exact mul_nonneg (hw k) ((ht k).1 s h).1.le
  exact le_rfl

/-- `thm:circular` With positive mixing probabilities every displayed split has positive weight. -/
theorem weight_iff {n z : ℕ} (tree : Fin z → Display n) (w : Fin z → ℝ)
    (hw : ∀ k, 0 < w k) (ht : ∀ k, ValidDisplay (tree k)) (s : Split n) :
    0 < weight tree w s ↔ ∃ k, s ∈ (tree k).splits := by
  obtain ⟨h₁,h₂,h₃⟩ := counts s
  constructor
  · intro h
    by_contra! h'
    simp [weight,h'] at h
  rintro ⟨j,hj⟩
  have hk : 0 < κ n := by
    have hn : 0 < n - 2 := by omega
    have hn' : 0 < n - 1 := by omega
    unfold κ
    positivity
  apply mul_pos hk
  refine sum_pos' (fun k _ => ?_) ⟨j,mem_univ j,?_⟩
  · split
    next h => exact mul_nonneg (hw k).le ((ht k).1 s h).1.le
    exact le_rfl
  rw [ite_eq_left hj]
  exact mul_pos (hw j) ((ht j).1 s hj).1

end TaxonSplitsProof
