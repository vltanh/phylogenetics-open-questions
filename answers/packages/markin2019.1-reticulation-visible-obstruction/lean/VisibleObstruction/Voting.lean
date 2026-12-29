module
public import VisibleObstruction.VoteDefs

@[expose] public noncomputable section
namespace VisibleObstruction
open scoped symmDiff

lemma split_sum {m k : ℕ} (s : Fin m → Switch k) (f : Fin m → ℕ) :
    ∑ i, f i = ∑ u, ∑ i, if s i = u then f i else 0 := by
  rw [Finset.sum_comm]
  simp

lemma rf_sum {l : ℕ} (A B : Clades l) :
    rf A B = ∑ C : Finset (Fin l), if C ∈ A ∆ B then 1 else 0 := by
  simp [rf]

theorem vote_sum {m l k : ℕ} (Q : Fin m → Clades l) (s : Fin m → Switch k)
    (F : Switch k → Clades l) :
    (∑ i, rf (Q i) (F (s i))) =
      ∑ u, ∑ C, if C ∈ F u then votes Q s u C false else votes Q s u C true := by
  rw [split_sum s]
  apply Finset.sum_congr rfl
  intro u _
  simp_rw [rf_sum]
  rw [show (∑ i, if s i = u then ∑ C : Finset (Fin l),
        if C ∈ Q i ∆ F (s i) then 1 else 0 else 0) =
      ∑ i, ∑ C : Finset (Fin l), if s i = u ∧ C ∈ Q i ∆ F u then 1 else 0 from by
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : s i = u <;> simp [h]]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro C _
  by_cases h : C ∈ F u <;> simp [h,Finset.mem_symmDiff,votes]

theorem majority_exact {m l k : ℕ} (Q : Fin m → Clades l) (s : Fin m → Switch k) :
    (∑ i, rf (Q i) (majority Q s (s i))) = relaxedError Q s := by
  rw [vote_sum]
  unfold relaxedError
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro C _
  simp only [majority,Finset.mem_filter,Finset.mem_univ,true_and]
  split <;> omega

lemma misses_sum {m l k : ℕ} (Q : Fin m → Clades l) (s : Fin m → Switch k)
    (F : Switch k → Clades l) :
    misses Q s F =
      ∑ u, ∑ C, if (∀ j, C ∈ Q j) ∧ C ∉ F u then votes Q s u C true else 0 := by
  unfold misses
  rw [split_sum s]
  apply Finset.sum_congr rfl
  intro u _
  rw [show (∑ i, if s i = u then ∑ C : Finset (Fin l),
        if (∀ j, C ∈ Q j) ∧ C ∉ F (s i) then 1 else 0 else 0) =
      ∑ i, ∑ C : Finset (Fin l), if s i = u ∧ (∀ j, C ∈ Q j) ∧ C ∉ F u then 1 else 0 from by
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : s i = u <;> simp [h]]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro C _
  by_cases a : ∀ j, C ∈ Q j
  · by_cases b : C ∈ F u <;> simp [a,b,votes]
  · simp [a]

theorem omissions_paid {m l k : ℕ} (Q : Fin m → Clades l) (s : Fin m → Switch k)
    (F : Switch k → Clades l) :
    relaxedError Q s + misses Q s F ≤ ∑ i, rf (Q i) (F (s i)) := by
  rw [vote_sum,misses_sum,relaxedError,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro u _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro C _
  by_cases a : (∀ j, C ∈ Q j) ∧ C ∉ F u
  · have e : votes Q s u C false = 0 := by simp [votes,a.1]
    simp only [ite_eq_left a,ite_eq_right a.2,e]
    omega
  · rw [ite_eq_right a]
    split <;> omega

end VisibleObstruction
