module

public import MedianBarrier.Alignment
public import MedianBarrier.Metric

@[expose] public section
namespace MedianBarrier

open Finset
open scoped BigOperators

lemma word_singleton {n p : ℕ} (M : ℕ) (x : Letter n p) (i : Fin n) :
    wordDistance M [x] i = distance M x (.leaf i) := by
  apply edit_singleton
  have h := distance_upper M x (.leaf i)
  unfold gap
  omega

lemma subset_hub_cost {n p : ℕ} (M : ℕ) (A : Finset (Fin n)) :
    subsetCost M A ([.hub] : List (Letter n p)) = A.card * M := by
  simp [subsetCost, word_singleton, distance_to_leaf_hub]

lemma subset_decoy_supported {n p : ℕ} (M : ℕ) (A : Finset (Fin n))
    (S : Block n p) (hAS : A ⊆ S.val) :
    subsetCost M A [.decoy S] = A.card * (M - 1) := by
  unfold subsetCost
  have hpoint (i : Fin n) (hi : i ∈ A) : wordDistance M [.decoy S] i = M - 1 := by
    rw [word_singleton, distance_to_leaf_decoy, ite_eq_left (hAS hi)]
  rw [sum_congr rfl hpoint]
  simp

lemma sum_zero_at {n : ℕ} (A : Finset (Fin n)) (j : Fin n) (c : ℕ) :
    (∑ i ∈ A, if j = i then 0 else c) = c * (A.erase j).card := by
  calc
    (∑ i ∈ A, if j = i then 0 else c) =
        ∑ i ∈ A.erase j, if j = i then 0 else c := by
      symm
      apply sum_subset (erase_subset j A)
      intro i hi hnot
      have hij : i = j := by
        by_contra hij
        exact hnot (mem_erase.mpr ⟨hij, hi⟩)
      simp [hij]
    _ = ∑ _i ∈ A.erase j, c := by
      apply sum_congr rfl
      intro i hi
      exact ite_eq_right (Ne.symm (mem_erase.mp hi).1)
    _ = c * (A.erase j).card := by simp [Nat.mul_comm]

lemma subset_leaf_cost {n p : ℕ} (M : ℕ) (A : Finset (Fin n)) (j : Fin n) :
    subsetCost M A ([.leaf j] : List (Letter n p)) = 2 * (M - 1) * (A.erase j).card := by
  simp only [subsetCost, word_singleton, distance_to_leaf_leaf]
  exact sum_zero_at A j (2 * (M - 1))

lemma subset_nonsingleton_lower {n p : ℕ} (M : ℕ) (A : Finset (Fin n))
    (w : List (Letter n p)) (hw : w.length ≠ 1) :
    A.card * gap M ≤ subsetCost M A w := by
  have h := sum_le_sum (s := A) (fun i _ =>
    nonsingleton_edit_lower (distance M) (gap M) w (.leaf i) hw)
  simpa [subsetCost, wordDistance] using h

theorem every_subset_median_is_singleton {n p : ℕ} (M : ℕ) (hM : 3 ≤ M)
    (A : Finset (Fin n)) (hA : A.Nonempty) (w : List (Letter n p))
    (hw : IsMedian M A w) : w.length = 1 := by
  by_contra hlen
  have hlo := subset_nonsingleton_lower M A w hlen
  have hhi := hw [.hub]
  rw [subset_hub_cost] at hhi
  have hc : 0 < A.card := card_pos.mpr hA
  have hp : 0 < A.card * M := Nat.mul_pos hc (by omega)
  unfold gap at hlo
  nlinarith

lemma extend_to_block {n p : ℕ} (A : Finset (Fin n)) (hA : A.card ≤ p)
    (hn : p ≤ n) : ∃ S : Block n p, A ⊆ S.val := by
  obtain ⟨S, hAS, _, hS⟩ := exists_subsuperset_card_eq
    (subset_univ A) hA (by simpa using hn)
  exact ⟨⟨S, hS⟩, hAS⟩

theorem hub_is_no_small_subset_median {n p : ℕ} (M : ℕ) (hM : 3 ≤ M)
    (hn : p ≤ n) (A : Finset (Fin n)) (hA : A.Nonempty) (hp : A.card ≤ p) :
    ¬ IsMedian M A ([.hub] : List (Letter n p)) := by
  obtain ⟨S, hAS⟩ := extend_to_block A hp hn
  intro hmed
  have h := hmed [.decoy S]
  rw [subset_hub_cost, subset_decoy_supported M A S hAS] at h
  have hc := card_pos.mpr hA
  have ht := Nat.mul_lt_mul_of_pos_left (show M - 1 < M by omega) hc
  omega

lemma leaf_is_candidate {n p : ℕ} (M : ℕ) (hp : 1 ≤ p) (j : Fin n) :
    IsCandidate M ([.leaf j] : List (Letter n p)) := by
  refine ⟨{j}, by simp, by simpa, ?_⟩
  intro w
  simp [subsetCost, word_singleton]

lemma decoy_is_median {n p : ℕ} (M : ℕ) (hp : 2 ≤ p)
    (S : Block n p) : IsMedian M S.val [.decoy S] := by
  intro w
  rw [subset_decoy_supported M S.val S (subset_refl _), S.property]
  by_cases hw : w.length = 1
  · obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp hw
    cases x with
    | hub =>
      rw [subset_hub_cost, S.property]
      exact Nat.mul_le_mul_left p (Nat.sub_le _ _)
    | leaf j =>
      rw [subset_leaf_cost]
      have he := pred_card_le_card_erase (s := S.val) (a := j)
      rw [S.property] at he
      have hc : p ≤ 2 * (S.val.erase j).card := by omega
      have hm := Nat.mul_le_mul_left (M - 1) hc
      nlinarith
    | decoy T =>
      have h := sum_le_sum (s := S.val) (fun i _ => decoy_leaf_lower M T i)
      simpa [subsetCost, word_singleton, S.property] using h
  · have h := subset_nonsingleton_lower M S.val w hw
    rw [S.property] at h
    have hg : M - 1 ≤ gap M := by unfold gap; omega
    exact le_trans (Nat.mul_le_mul_left p hg) h

lemma decoy_is_candidate {n p : ℕ} (M : ℕ) (hp : 2 ≤ p) (S : Block n p) :
    IsCandidate M [.decoy S] := by
  refine ⟨S.val, ?_, by rw [S.property], decoy_is_median M hp S⟩
  apply card_pos.mp
  rw [S.property]
  omega

theorem candidate_characterization {n p : ℕ} (M : ℕ) (hM : 3 ≤ M)
    (hp : 2 ≤ p) (hn : p ≤ n) (w : List (Letter n p)) :
    IsCandidate M w ↔ ∃ x : Letter n p, x ≠ .hub ∧ w = [x] := by
  constructor
  · rintro ⟨A, hA, hAp, hmed⟩
    have hw := every_subset_median_is_singleton M hM A hA w hmed
    obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp hw
    refine ⟨x, ?_, rfl⟩
    intro hx
    subst x
    exact hub_is_no_small_subset_median M hM hn A hA hAp hmed
  · rintro ⟨x, hx, rfl⟩
    cases x with
    | hub => exact False.elim (hx rfl)
    | leaf j => exact leaf_is_candidate M (by omega) j
    | decoy S => exact decoy_is_candidate M hp S

end MedianBarrier
