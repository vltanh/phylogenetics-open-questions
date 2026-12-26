module
public import WindowPooling.Digits
public import WindowPooling.Ties

@[expose] public section
namespace WindowPoolingProof
open WindowPooling Finset

lemma useful_digit {I J : Type*} [Fintype I] [Fintype J] (N M : ℕ)
    (wi di : I → ℕ) (wj dj : J → ℕ) (hwi : ∑ x, wi x = 128^N) (hwj : ∑ y, wj y = 128^M) :
    let L := N+M
    let B := digitBase L
    let K := stride L
    (∑ x, wi x * B^di x) * (∑ y, wj y * B^dj y) *
        tiePoly B K L / B^((K+1)*L) % B =
      ∑ x, ∑ y, wi x * wj y * ∑ u ∈ range (L+1), ∑ v ∈ range (L+1),
        if di x + dj y + (u + K*v) = (K+1)*L then tieUnits u v else 0 := by
  intro L B K
  let s := (univ : Finset I) ×ˢ ((univ : Finset J) ×ˢ (range (L+1) ×ˢ range (L+1)))
  let w (z : I × J × ℕ × ℕ) := wi z.1 * wj z.2.1 * tieUnits z.2.2.1 z.2.2.2
  let d (z : I × J × ℕ × ℕ) := di z.1 + dj z.2.1 + (z.2.2.1 + K*z.2.2.2)
  have hb : 2 ≤ B := by
    unfold B digitBase
    have h : 0 < 6*(L+1)^2*128^L := by positivity
    omega
  have hsum : (∑ z ∈ s, w z) < B := by
    apply lt_of_le_of_lt (b := (∑ z ∈ s, wi z.1 * wj z.2.1 * 6))
    · apply sum_le_sum
      intro z _
      apply Nat.mul_le_mul_left
      unfold tieUnits
      split_ifs <;> decide
    simp only [s,sum_product,sum_const,smul_eq_mul,card_product,card_range,← mul_sum,← sum_mul,hwi,hwj]
    unfold B digitBase L
    rw [pow_add]
    exact lt_of_eq_of_lt (by ring) (Nat.lt_succ_self _)
  have hex : (∑ x, wi x * B^di x) * (∑ y, wj y * B^dj y) * tiePoly B K L =
      ∑ z ∈ s, w z * B^d z := by
    rw [tiePoly_expansion _ _ _ hb (by unfold K stride; omega),sum_mul_sum]
    simp only [s,w,d,sum_product,sum_mul]
    simp only [mul_sum]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => sum_congr rfl fun u _ =>
      sum_congr rfl fun v _ => ?_
    rw [pow_add B (di x + dj y),pow_add B (di x)]
    ring
  rw [hex,extract_digit _ _ _ _ _ hsum]
  simp only [s,sum_product,mul_sum,mul_ite,mul_zero,w,d]

lemma packed_fraction (N M : ℕ) (g h i j k : Vote)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    mixedWin N M g h k = (packedWins N M g h i j k : ℚ) / (6*128^(N+M)) := by
  let K := stride (N+M)
  have hw (x : Fin N → Category) (y : Fin M → Category) :
      ((∑ u ∈ range (N+M+1), ∑ v ∈ range (N+M+1),
        if wordIndex K i j k x + wordIndex K i j k y + (u+K*v) = (K+1)*(N+M)
          then tieUnits u v else 0 : ℕ) : ℚ) =
        6 * voteMass (fun a => tally x a + tally y a) k := by
    apply count_sum (N+M) _ _ i j k hij hik hjk
    · have h₁ := index_formula x K i j k
      have h₂ := index_formula y K i j k
      unfold K at *
      rw [Nat.mul_add,Nat.mul_add,Nat.mul_add]
      omega
    exact fun a => Nat.add_le_add (tally_le x a) (tally_le y a)
  unfold packedWins
  dsimp only
  rw [word_expansion _ _ _ _ _ _ _ hij hik hjk,word_expansion _ _ _ _ _ _ _ hij hik hjk]
  rw [useful_digit N M (wordWeight g) (wordIndex K i j k) (wordWeight h) (wordIndex K i j k)
    (wordWeight_sum N g) (wordWeight_sum M h)]
  simp only [mixedWin,Nat.cast_sum,sum_div]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rw [sequence_fraction,sequence_fraction]
  rw [Nat.cast_mul,Nat.cast_mul,hw,pow_add]
  ring

end WindowPoolingProof
