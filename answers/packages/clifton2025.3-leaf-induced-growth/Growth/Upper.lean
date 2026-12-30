module
public import Growth.Scaling
public import Growth.Small
import Mathlib.Tactic
@[expose] public section
namespace LeafGrowth
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
open Finset

def firstRow : Row := ⟨[2080,2080,2080,2080,2080,2080,2080,2080,2080,2080],0⟩
theorem first_mem : firstRow ∈ rows := List.Mem.head _
theorem first_val (s : ℕ) : (coeff firstRow).val s = 2080 := by
  by_cases h : s ∈ tracked
  · exact (show ∀ k ∈ tracked, (coeff firstRow).val k = 2080 by decide +kernel) s h
  · rw [coeff_other firstRow h]; rfl
theorem first_score (D : Finset ℕ) : score (coeff firstRow) D = 2080*(D.card+1) := by
  have h (k) : weight (coeff firstRow) k = 2080 := by
    cases k with
    | zero => rfl
    | succ k => simp [weight, first_val]
  simp [score,h]; change 2080 + _ = _; ring

theorem count_of_valid {n D} (h : Valid firstRow n D) :
    49*((D.card:ℝ)+1) ≤ 32*p^n := by
  unfold Valid at h
  rw [first_score] at h
  change 49 * (↑(2080*(D.card+1)) : ℝ) ≤ 32*2080*p^(0+n) at h
  push_cast at h
  simp only [zero_add] at h
  linarith

theorem valid_attach (J B : Tree) (hj : profile J ∈ small)
    (ih : ∀ b ∈ rows, Valid b (leaves B) (deck B)) (r : Row) (hr : r ∈ rows) :
    Valid r (leaves J+leaves B) (merge (deck J) (deck B)) := by
  let a := extend tracked.toFinset (deck J) (coeff r)
  have h₁ : score (coeff r) (merge (deck J) (deck B)) ≤ score a (deck B) :=
    attachment _ _ _ _ (side_checks r hr (profile J) hj)
  obtain ⟨b,hb,hdom⟩ := transitions r hr (profile J) hj
  have h₂ := lift_dom (j := profile J) hdom (deck B)
  change (score a (deck B):ℝ)*p^b.exp ≤ (score (coeff b) (deck B):ℝ)*p^(r.exp+leaves J) at h₂
  have h₃ := ih b hb
  unfold Valid at h₃ ⊢
  have hp := p_pos
  apply (mul_le_mul_iff_left₀ (pow_pos hp b.exp)).mp
  calc
    _ ≤ 49*((score a (deck B):ℝ)*p^b.exp) := by rw [mul_assoc]; gcongr
    _ ≤ 49*((score (coeff b) (deck B):ℝ)*p^(r.exp+leaves J)) := by gcongr
    _ = (49*(score (coeff b) (deck B):ℝ))*p^(r.exp+leaves J) := by ring
    _ ≤ (32*2080*p^(b.exp+leaves B))*p^(r.exp+leaves J) := by gcongr
    _ = _ := by simp [pow_add]; ring

theorem all_valid
    (base : ∀ x y : Tree, profile x ∈ small → profile y ∈ small →
      10 ≤ leaves x + leaves y → ∀ r ∈ rows, Valid r (leaves x+leaves y) (merge (deck x) (deck y)))
    (t : Tree) (ht : 10 ≤ leaves t) : ∀ r ∈ rows, Valid r (leaves t) (deck t) := by
  induction t with
  | leaf => simp [leaves] at ht
  | node x y ihx ihy =>
    change 10 ≤ leaves x + leaves y at ht
    intro r hr
    change Valid r (leaves x+leaves y) (merge (deck x) (deck y))
    by_cases xs : leaves x ≤ 9 <;> by_cases ys : leaves y ≤ 9
    · exact base x y (small_complete x xs) (small_complete y ys) ht r hr
    · exact valid_attach x y (small_complete x xs) (ihy (by omega)) r hr
    · rw [merge_comm, Nat.add_comm]
      exact valid_attach y x (small_complete y ys) (ihx (by omega)) r hr
    · have hx := count_of_valid (ihx (by omega) firstRow first_mem)
      have hy := count_of_valid (ihy (by omega) firstRow first_mem)
      apply valid_of_count hr (by simpa [Nat.mul_assoc] using split_bound (coeff r) (caps hr) (deck x) (deck y))
      push_cast
      rw [pow_add]
      have hp := p_pos
      have both := mul_le_mul hx hy (by positivity) (by positivity)
      nlinarith

end LeafGrowth
