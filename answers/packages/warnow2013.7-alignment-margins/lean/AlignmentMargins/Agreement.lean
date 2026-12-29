module
public import AlignmentMargins.Focal

@[expose] public section

open AlignmentMargins Finset Filter
namespace AlignmentMarginsProof

namespace Block

lemma recall_lower {n m : ℕ} (hn : 4 ≤ n) (hm : 0 < m)
    (z : Fin n) (u : Finset (Fin m)) :
    ((2*m - 2*u.card : ℕ):ℝ) / (2*m:ℕ) ≤
      (∑ i : Fin n, ∑ j : Fin n, if i = j then (0 : ℝ) else
        (matching (shifted z u) i j ∩ matching (gapless (2*m)) i j).card) /
      ((n * (n - 1) * (2*m) : ℕ) : ℝ) := by
  let r : ℝ := ((2*m - 2*u.card : ℕ):ℝ)
  have h : (∑ i : Fin n, ∑ j : Fin n, if i = j then (0:ℝ) else r) =
      ((n * (n-1) : ℕ):ℝ) * r := by
    have eq (i : Fin n) : (∑ j : Fin n, if i = j then (0:ℝ) else r) = (↑(n-1:ℕ):ℝ)*r := by
      rw [← sum_erase_add _ _ (mem_univ i)]
      have h₀ : ∀ j ∈ univ.erase i, (if i = j then (0:ℝ) else r) = r := fun j hj =>
        ite_eq_right (mem_erase.mp hj).1.symm
      rw [sum_congr rfl h₀]
      simp [card_erase_of_mem]
    rw [Nat.cast_mul,mul_assoc]
    simp [eq]
  have hpos : (0:ℝ) < ↑(n*(n-1):ℕ) := by
    exact_mod_cast Nat.mul_pos (by omega) (by omega)
  rw [Nat.cast_mul (n*(n-1)) (2*m),← mul_div_mul_left _ _ hpos.ne',← h]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro j _
  split
  · exact le_rfl
  next hij =>
    rw [(shifted_size z i j hij u).2]
    unfold r
    apply Nat.cast_le.mpr
    split <;> omega

lemma agreement {n m : ℕ} (hn : 4 ≤ n) (hm : 0 < m)
    {ν α : ℝ} (hν : 0 < ν) (ha : ν < α)
    {u v : Finset (Fin m)} (hu : u.card = ⌊(m:ℝ)*ν⌋₊) (hv : v.card = ⌊(m:ℝ)*ν⌋₊)
    (z i : Fin n) (hi : i ≠ z) :
    let A := shifted z u
    let B := shifted z v
    validTable A ∧ validTable B ∧ scoresEqual A B ∧
    1 - α < (tcCount A : ℝ) / (2*m : ℕ) ∧
    1 - α <
      (∑ i : Fin n, ∑ j : Fin n, if i = j then (0 : ℝ) else
        (matching A i j ∩ matching (gapless (2*m)) i j).card) /
      ((n * (n - 1) * (2*m) : ℕ) : ℝ) := by
  have h₁ := shifted_pair_counts m z i hi u
  have h₂ := shifted_pair_counts m z i hi v
  have hs : 1-α < ((2*m-2*u.card:ℕ):ℝ)/(2*m:ℕ) := by
    have hle : u.card ≤ m := by simpa using u.card_le_univ
    rw [Nat.cast_sub (by omega),lt_div_iff₀ (by positivity)]
    push_cast
    rw [hu]
    linarith [Nat.floor_le (show (0:ℝ) ≤ m*ν by positivity),
      mul_lt_mul_of_pos_left ha (by positivity : (0:ℝ) < m)]
  refine ⟨h₁.1,h₂.1,⟨?_,?_⟩,?_,hs.trans_le (recall_lower hn hm z u)⟩
  · rw [h₁.2.2.2.1,h₂.2.2.2.1,hu,hv]
  · intro a b h
    obtain ⟨x,y⟩ := shifted_size z a b h u
    obtain ⟨x',y'⟩ := shifted_size z a b h v
    rw [x,y,x',y',hu,hv]
    exact ⟨rfl,rfl⟩
  · rw [h₁.2.2.2.1]
    exact hs

end Block
end AlignmentMarginsProof
