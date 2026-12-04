module

public import MomentSweep.Defs
import all MomentSweep.Defs

public section
namespace MomentSweep

private def slice (U V : ℕ → ℤ) (p a b c d k : ℕ) : ℤ :=
  ∑ i ∈ Finset.Ico a b,
    if i ≤ k ∧ c ≤ k-i ∧ k-i < d then (Nat.dist i (k-i) : ℤ)^p * U i * V (k-i) else 0

private theorem slice_rows (U V : ℕ → ℤ) (p a b B c d k : ℕ)
    (h₁ : a ≤ b) (h₂ : b ≤ B) :
    slice U V p a b c d k + slice U V p b B c d k = slice U V p a B c d k :=
  Finset.sum_Ico_consecutive _ h₁ h₂

private theorem slice_cols (U V : ℕ → ℤ) (p a b c d D k : ℕ)
    (h₁ : c ≤ d) (h₂ : d ≤ D) :
    slice U V p a b c d k + slice U V p a b d D k = slice U V p a b c D k := by
  unfold slice
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i ≤ k
  · by_cases hc : c ≤ k-i
    · by_cases hd : d ≤ k-i
      · simp [hi, hc, hd, Nat.not_lt.mpr hd]
      · have hlt : k-i < d := Nat.lt_of_not_ge hd
        simp [hi, hc, hd, hlt, lt_of_lt_of_le hlt h₂]
    · have hd : ¬ d ≤ k-i := fun h => hc (h₁.trans h)
      simp [hi, hc, hd]
  · simp [hi]

private theorem slice_swap (U V : ℕ → ℤ) (p a b c d k : ℕ) :
    slice U V p a b c d k = slice V U p c d a b k := by
  unfold slice
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  refine Finset.sum_bij' (fun i _ => k-i) (fun j _ => k-j) ?_ ?_ ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_Ico] at hi ⊢
    omega
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_Ico] at hj ⊢
    omega
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_Ico] at hi
    omega
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_Ico] at hj
    omega
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_Ico] at hi
    have h : k-(k-i) = i := by omega
    rw [h, Nat.dist_comm i (k-i)]
    ring

private theorem difference_pow (i j p : ℕ) :
    ((j:ℤ) - (i:ℤ))^p = ∑ e ∈ Finset.range (p+1),
      (-1 : ℤ)^e * (p.choose e : ℤ) * ((i:ℤ)^e * (j:ℤ)^(p-e)) := by
  rw [show (j:ℤ) - (i:ℤ) = -(i:ℤ) + (j:ℤ) by ring, add_pow]
  apply Finset.sum_congr rfl
  intro e _
  rw [neg_pow]
  ring

private theorem weighted_rect (U V : ℕ → ℤ) (p a b d k : ℕ) :
    (∑ e ∈ Finset.range (p+1), (-1 : ℤ)^e * (p.choose e : ℤ) *
      rect (fun i => (i : ℤ)^e * U i) (fun j => (j : ℤ)^(p-e) * V j) a b d k) =
      slice U V p a b b d k := by
  simp only [rect, slice, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases ok : i ≤ k ∧ b ≤ k-i ∧ k-i < d
  · simp only [if_pos ok]
    have hij : i ≤ k-i := by
      have hi' := (Finset.mem_Ico.mp hi).2
      omega
    calc
      _ = ∑ e ∈ Finset.range (p+1), ((-1 : ℤ)^e * (p.choose e : ℤ) *
          ((i : ℤ)^e * ((k-i : ℕ):ℤ)^(p-e))) * (U i * V (k-i)) := by
        apply Finset.sum_congr rfl
        intro e _
        ring
      _ = _ := by
        rw [← Finset.sum_mul, ← difference_pow, Nat.dist_eq_sub_of_le hij, Nat.cast_sub hij]
        ring
  · simp [ok]

private theorem cross_eq (U V : ℕ → ℤ) (p a b d k : ℕ) :
    cross U V p a b d k = slice U V p a b b d k + slice U V p b d a b k := by
  simp only [cross, mul_add, Finset.sum_add_distrib, weighted_rect]
  rw [slice_swap V U p a b b d k]

private theorem slice_single (U V : ℕ → ℤ) (p a k : ℕ) :
    slice U V p a (a+1) a (a+1) k = if p=0 ∧ k=2*a then U a * V a else 0 := by
  have interval : Finset.Ico a (a+1) = {a} := by
    ext j
    simp only [Finset.mem_Ico, Finset.mem_singleton]
    omega
  rw [slice, interval, Finset.sum_singleton]
  by_cases hk : k = 2*a
  · have hh : k-a = a := by omega
    have hguard : a ≤ k ∧ a ≤ k-a ∧ k-a < a+1 := by omega
    rw [if_pos hguard, hh, Nat.dist_self, Nat.cast_zero]
    by_cases hp : p=0
    · simp [hp,hk]
    · simp [hp,hk,zero_pow hp]
  · have hguard : ¬(a ≤ k ∧ a ≤ k-a ∧ k-a < a+1) := by omega
    rw [if_neg hguard]
    simp [hk]

private theorem blocks_slice (U V : ℕ → ℤ) (p h a k : ℕ) :
    blocks U V p h a k = slice U V p a (a+2^h) a (a+2^h) k := by
  induction h generalizing a with
  | zero => simpa [blocks] using (slice_single U V p a k).symm
  | succ h ih =>
    let b := a+2^h
    let d := b+2^h
    have hab : a ≤ b := Nat.le_add_right a _
    have hbd : b ≤ d := Nat.le_add_right b _
    have hh : d = a+2^(h+1) := by
      dsimp [d,b]
      rw [pow_succ, Nat.mul_two, Nat.add_assoc]
    rw [← hh]
    change cross U V p a b d k + blocks U V p h a k + blocks U V p h b k = _
    rw [cross_eq, ih, ih]
    change (slice U V p a b b d k + slice U V p b d a b k) +
        slice U V p a b a b k + slice U V p b d b d k = _
    calc
      _ = (slice U V p a b a b k + slice U V p a b b d k) +
          (slice U V p b d a b k + slice U V p b d b d k) := by abel
      _ = _ := by
        rw [slice_cols U V p a b a b d k hab hbd,
          slice_cols U V p b d a b d k hab hbd,
          slice_rows U V p a b d a d k hab hbd]

theorem weighted_blocks (p h k : ℕ) (U V : ℕ → ℕ) (hk : k < 2^h) :
    blocks (fun i => (U i : ℤ)) (fun i => (V i : ℤ)) p h 0 k = (weighted p U V k : ℤ) := by
  rw [blocks_slice]
  simp only [slice, zero_add, zero_le, true_and, weighted, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow]
  symm
  calc
    _ = ∑ i ∈ Finset.range (k+1),
        if i ≤ k ∧ k-i < 2^h then (Nat.dist i (k-i) : ℤ)^p * (U i : ℤ) * (V (k-i) : ℤ) else 0 := by
      apply Finset.sum_congr rfl
      intro i hi
      have hle := Finset.mem_range.mp hi
      rw [if_pos (by omega : i ≤ k ∧ k-i < 2^h)]
    _ = _ := by
      apply Finset.sum_subset
      · intro i hi
        have hle := Finset.mem_range.mp hi
        exact Finset.mem_Ico.mpr ⟨Nat.zero_le _,by omega⟩
      · intro i _ hi
        have hlt : ¬ i ≤ k := by
          intro hle
          exact hi (Finset.mem_range.mpr (by omega))
        simp [hlt]

end MomentSweep
