module
public import HitSpectrum.Spectrum
@[expose] public noncomputable section
namespace HitSpectrum
open Finset Real Filter Topology
open scoped Classical Matrix

theorem disjointCounts {I A : Type} [DecidableEq A] [Fintype A]
    (s : Finset I) (blocks : I → Finset A) (d : (s : Set I).PairwiseDisjoint blocks)
    (tip : A) (free : ∀ i ∈ s, tip ∉ blocks i) (hit : s.Nonempty)
    (pos : ∀ i ∈ s, (blocks i).Nonempty) :
    (s.biUnion blocks).card = ∑ i ∈ s, (blocks i).card ∧
      0 < (s.biUnion blocks).card ∧ (s.biUnion blocks).card < Fintype.card A := by
  refine ⟨card_biUnion d, ?_, ?_⟩
  · obtain ⟨i,hi⟩ := hit
    obtain ⟨a,ha⟩ := pos i hi
    exact card_pos.mpr ⟨a,mem_biUnion.mpr ⟨i,hi,ha⟩⟩
  have ht : tip ∉ s.biUnion blocks := by
    intro z
    obtain ⟨i,hi,b⟩ := mem_biUnion.mp z
    exact free i hi b
  rw [← card_univ]
  apply card_lt_card
  exact ⟨subset_univ _,fun h => ht (h (mem_univ _))⟩

theorem difference {J : Type} [Fintype J] (k : J → ℕ) :
    (∑ j, k j) = (∑ j, if k j = 0 then 0 else 1) + ∑ j, hidden (k j) := by
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  unfold hidden
  split <;> omega

theorem equality {J I : Type} [Fintype J] [Fintype I] (k : J → ℕ)
    (e o : J → I → ℕ) (events : ∀ j, (∑ i, e j i) = k j)
    (sites : ∀ j, (∑ i, o j i) ≤ 1)
    (single : ∀ j, k j ≤ 1 → e j = o j) :
    (∀ i, (∑ j, e j i) = ∑ j, o j i) ↔ ∀ j, k j ≤ 1 := by
  constructor
  · intro h
    have total : ∑ j, ∑ i, e j i = ∑ j, ∑ i, o j i := by
      rw [sum_comm,sum_comm (f := o)]
      exact sum_congr rfl fun i _ => h i
    intro j
    by_contra! bad
    have t : ∑ a, ∑ i, o a i < ∑ a, ∑ i, e a i := by
      apply sum_lt_sum
      · intro a _
        by_cases u : k a ≤ 1
        · rw [single a u]
        rw [events a]
        exact (sites a).trans (by omega)
      exact ⟨j,mem_univ _,by rw [events j]; exact lt_of_le_of_lt (sites j) bad⟩
    exact t.ne total.symm
  intro h i
  exact sum_congr rfl fun j _ => by rw [single j (h j)]

theorem poissonLoss (k l : ℕ) (h : k ≤ l) :
    hidden k ≤ hidden l ∧
      2*(hidden l-hidden k) ≤ l*(l-1)-k*(k-1) := by
  unfold hidden
  refine ⟨by omega, ?_⟩
  rcases Nat.eq_zero_or_pos k with hk|hk
  · subst k
    rcases l with _|_|l
    · decide
    · decide
    simp
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show l ≠ 0 by omega)
  simp only [Nat.succ_sub_one]
  simp only [Nat.succ_eq_add_one]
  rw [Nat.mul_sub]
  suffices 2*l + (k+1)*k ≤ (l+1)*l + 2*k by omega
  rcases eq_or_lt_of_le (show k ≤ l by omega) with rfl|lt
  · omega
  nlinarith [Nat.mul_le_mul_right l (show k+1 ≤ l from lt),
    Nat.mul_le_mul_left k (show k+1 ≤ l from lt)]

end HitSpectrum
