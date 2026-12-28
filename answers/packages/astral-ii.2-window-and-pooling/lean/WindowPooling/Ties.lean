module
public import WindowPooling.Weights

@[expose] public section
namespace WindowPoolingProof
open WindowPooling Finset

lemma vote_set (i j k : Vote) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    (univ : Finset Vote) = {i,j,k} := by
  symm
  apply eq_of_subset_of_card_le (subset_univ _)
  simp [hij,hik,hjk,Vote]

lemma vote_units (c : Vote → ℕ) (i j k : Vote) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    6 * voteMass c k =
      if c i ≤ c k ∧ c j ≤ c k then (tieUnits (c k - c i) (c k - c j) : ℚ) else 0 := by
  have hu := vote_set i j k hij hik hjk
  have hw : k ∈ winners c ↔ c i ≤ c k ∧ c j ≤ c k := by
    rw [winners,mem_filter]
    refine ⟨fun h => ⟨h.2 i,h.2 j⟩,fun h => ⟨mem_univ _,?_⟩⟩
    intro a
    have ha := mem_univ a
    rw [hu] at ha
    simp only [mem_insert,mem_singleton] at ha
    rcases ha with rfl|rfl|rfl
    · exact h.1
    · exact h.2
    exact le_rfl
  simp only [voteMass,hw]
  split
  · rename_i h
    have hh : winners c = univ.filter (fun t => c t = c k) := by
      ext t
      have hh := (mem_filter.mp (hw.mpr h)).2
      rw [winners,mem_filter,mem_filter]
      exact ⟨fun ht => ⟨ht.1,le_antisymm (hh t) (ht.2 k)⟩,
        fun ht => ⟨ht.1,by rw [ht.2]; exact hh⟩⟩
    rw [hh,card_filter,hu,sum_insert (by simp [hij,hik]),sum_insert (by simp [hjk]),sum_singleton]
    have hi : c k - c i = 0 ↔ c i = c k := by omega
    have hj : c k - c j = 0 ↔ c j = c k := by omega
    unfold tieUnits
    simp only [hi,hj]
    split_ifs <;> norm_num
  simp

lemma cross_index {L A u v s t r : ℕ}
    (he : A + (stride L+1)*r = (stride L+1)*L + s + stride L*t)
    (hs : s ≤ L) (hr : r ≤ L) (hu : u ≤ L) :
    A + (u + stride L*v) = (stride L+1)*L ↔ s + u = r ∧ t + v = r := by
  have h (a b : ℕ) (hab : a < b) : stride L*a + 2*L < stride L*b := by
    have hle := Nat.mul_le_mul_left (stride L) (show a+1 ≤ b from hab)
    rw [Nat.mul_succ] at hle
    unfold stride at *
    omega
  have heq : A + (u + stride L*v) = (stride L+1)*L ↔
      s+u+stride L*(t+v) = r+stride L*r := by
    rw [Nat.mul_add]
    rw [Nat.succ_mul (stride L) r] at he
    omega
  rw [heq]
  constructor
  · intro h'
    rcases lt_trichotomy (t+v) r with h1|h1|h1
    · have := h _ _ h1
      omega
    · rw [h1] at h'
      exact ⟨by omega,h1⟩
    · have := h _ _ h1
      omega
  rintro ⟨h₁,h₂⟩
  rw [h₁,h₂]

lemma count_sum (L A : ℕ) (c : Vote → ℕ) (i j k : Vote)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (he : A + (stride L+1)*c k = (stride L+1)*L + c i + stride L*c j)
    (hc : ∀ a, c a ≤ L) :
    ((∑ u ∈ range (L+1), ∑ v ∈ range (L+1),
      if A + (u + stride L*v) = (stride L+1)*L then tieUnits u v else 0 : ℕ):ℚ) =
      6*voteMass c k := by
  rw [vote_units c i j k hij hik hjk]
  have ha (u : ℕ) (hu : u ∈ range (L+1)) (v : ℕ) :
      A + (u + stride L*v) = (stride L+1)*L ↔ c i + u = c k ∧ c j + v = c k :=
    cross_index he (hc i) (hc k) (Nat.le_of_lt_succ (mem_range.mp hu))
  split
  · rename_i h
    have hr := hc k
    rw [sum_eq_single (c k-c i)]
    · rw [sum_eq_single (c k-c j)]
      · rw [ite_eq_left ((ha _ (mem_range.mpr (by omega)) _).mpr (by omega))]
      · intro v _ hv
        rw [ite_eq_right (fun h => hv (by have := (ha _ (mem_range.mpr (by omega)) _).mp h; omega))]
      · intro hv
        exact False.elim (hv (mem_range.mpr (by omega)))
    · intro u hu hne
      exact sum_eq_zero fun v _ => ite_eq_right fun h' => hne (by have := (ha u hu v).mp h'; omega)
    · intro hu
      exact False.elim (hu (mem_range.mpr (by omega)))
  · rename_i h
    rw [sum_eq_zero fun u hu => sum_eq_zero fun v _ =>
      ite_eq_right fun h' => h (by have := (ha u hu v).mp h'; omega),Nat.cast_zero]

end WindowPoolingProof
