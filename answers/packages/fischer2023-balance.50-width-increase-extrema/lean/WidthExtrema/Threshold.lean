module

public import WidthExtrema.Binary
import all WidthExtrema.Defs

public noncomputable section
namespace WidthExtrema
open scoped BigOperators

private theorem popcount_div (n : ℕ) :
    popcount n = n % 2 + popcount (n/2) := by
  cases n with
  | zero => simp [popcount, Nat.digits_zero]
  | succ n =>
      unfold popcount
      rw [Nat.digits_def' (by decide : 1 < 2) (Nat.zero_lt_succ n)]
      have h : n.succ % 2 = 0 ∨ n.succ % 2 = 1 := by omega
      rcases h with h | h <;> simp [h, Nat.add_comm]

private theorem sum_binary_floors (n d : ℕ) (hn : n < 2^d) :
    (∑ j ∈ Finset.range d, n / 2^(j+1)) + popcount n = n := by
  induction d generalizing n with
  | zero =>
      have hz : n = 0 := by simpa using hn
      simp [hz, popcount, Nat.digits_zero]
  | succ d ih =>
      have hhalf : n/2 < 2^d := by
        apply (Nat.div_lt_iff_lt_mul (by decide)).2
        simpa only [Nat.pow_succ] using hn
      have hshift : (∑ j ∈ Finset.range d, n / 2^(j+1+1)) =
          ∑ j ∈ Finset.range d, (n/2) / 2^(j+1) := by
        apply Finset.sum_congr rfl
        intro j _
        rw [Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm 2]
      rw [Finset.sum_range_succ', hshift, popcount_div]
      simp only [zero_add, pow_one]
      have hs := ih _ hhalf
      have hd := Nat.mod_add_div n 2
      omega

private theorem depth_needed_bound (a : ℕ) (ha : 1 ≤ a) :
    a-1 < 2^(depthNeeded a) := by
  unfold depthNeeded
  split
  · simp only [pow_zero]
    omega
  · exact Nat.lt_pow_succ_log_self (by decide) _

theorem ceiling_sum (a : ℕ) (ha : 1 ≤ a) :
    ancestors a (depthNeeded a) = depthNeeded a+a-1-popcount (a-1) := by
  have hp := sum_binary_floors (a-1) (depthNeeded a) (depth_needed_bound a ha)
  unfold ancestors
  calc
    _ = ∑ j ∈ Finset.range (depthNeeded a), ((a-1)/2^(j+1) + 1) := by
      apply Finset.sum_congr rfl
      intro j _
      have he : a + 2^(j+1) - 1 = (a-1) + 2^(j+1) := by
        rw [Nat.add_comm a, Nat.add_sub_assoc ha, Nat.add_comm]
      rw [he, Nat.add_div_right _ (by positivity)]
    _ = _ := by
      rw [Finset.sum_add_distrib]
      simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
      omega

theorem threshold_eq_ancestors (s : ℕ) (hs : 1 ≤ s) :
    threshold s = 1 + 3*s + ancestors s (depthNeeded s) := by
  have hp := sum_binary_floors (s-1) (depthNeeded s) (depth_needed_bound s hs)
  have hc := ceiling_sum s hs
  unfold threshold
  omega

theorem ancestors_mono (a b d e : ℕ) (hab : a ≤ b) (hde : d ≤ e) :
    ancestors a d ≤ ancestors b e := by
  unfold ancestors
  calc
    _ ≤ ∑ j ∈ Finset.range d, (b+2^(j+1)-1)/2^(j+1) := by
      apply Finset.sum_le_sum
      intro j _
      exact Nat.div_le_div_right (by omega)
    _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.range_mono hde)

theorem binary_ancestors_le_forks (t : Tree) (ht : t.Binary) (d : ℕ) :
    ancestors (t.forks d) d ≤ ∑ i ∈ Finset.range d, t.forks i := by
  unfold ancestors
  rw [← Finset.sum_range_reflect t.forks d]
  apply Finset.sum_le_sum
  intro j hj
  have hjd := Finset.mem_range.mp hj
  have hstep := binary_forks_le_ancestors t ht (d-1-j) (j+1)
  have he : d-1-j+(j+1) = d := by omega
  rw [he] at hstep
  apply Nat.le_of_lt_succ
  apply (Nat.div_lt_iff_lt_mul (by positivity)).2
  rw [Nat.succ_eq_add_one, Nat.add_mul, Nat.one_mul, Nat.mul_comm (t.forks (d-1-j))]
  let p := 2^(j+1)
  change t.forks d + p - 1 < p * t.forks (d - 1 - j) + p
  have hp : 0 < p := by positivity
  change t.forks d ≤ p * t.forks (d-1-j) at hstep
  omega

private theorem depth_needed_le {s d : ℕ} (hs : 1 ≤ s) (h : s ≤ 2^d) :
    depthNeeded s ≤ d := by
  unfold depthNeeded
  split
  · omega
  · rename_i hb
    have hs' : s-1 ≠ 0 := by omega
    have hl := (Nat.log_lt_iff_lt_pow (by decide : 1 < 2) hs').2 (show s-1 < 2^d by omega)
    omega

theorem threshold_le_of_gain (t : Tree) (ht : t.Binary) (s : ℕ) (hs : 1 ≤ s)
    (hg : 2*s ≤ t.gain) : threshold s ≤ t.leaves := by
  let D := sizeOf t+1
  have hD : (Finset.range D).Nonempty := ⟨0, Finset.mem_range.mpr (by dsimp [D]; omega)⟩
  obtain ⟨j, hj, he⟩ := Finset.exists_mem_eq_sup _ hD (fun d => t.width (d+1) - t.width d)
  change t.gain = _ at he
  have hb0 : t.forks 0 ≤ 1 := forks_le_width _ _
  have hne : j ≠ 0 := by
    intro hj0
    rw [hj0,binary_width_succ t ht] at he
    have hw : t.width 0 = 1 := rfl
    omega
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hne
  have hbetween : 2*s ≤ 2*t.forks (d+1) - 2*t.forks d := by
    rw [he] at hg
    simpa only [Nat.succ_eq_add_one, binary_width_succ t ht] using hg
  have hnext := binary_forks_succ_le t ht d
  have has : s ≤ t.forks d := by omega
  have hd : s ≤ 2^d := by
    have hv : t.forks d ≤ 2^d * t.forks 0 := by
      simpa only [Nat.zero_add] using binary_forks_le_ancestors t ht 0 d
    exact has.trans (hv.trans (by simpa using Nat.mul_le_mul_left (2^d) hb0))
  have hanc := (ancestors_mono _ _ _ _ has (depth_needed_le hs hd)).trans
    (binary_ancestors_le_forks t ht d)
  have hsub : Finset.range (d+2) ⊆ Finset.range D :=
    Finset.range_mono (by have := Finset.mem_range.mp hj; omega)
  have htotal : (∑ i ∈ Finset.range (d+2), t.forks i) ≤ ∑ i ∈ Finset.range D, t.forks i :=
    Finset.sum_le_sum_of_subset hsub
  rw [Finset.sum_range_succ, Finset.sum_range_succ] at htotal
  rw [threshold_eq_ancestors s hs, binary_leaves_eq_forks t ht]
  change 1+3*s+ancestors s (depthNeeded s) ≤ 1+∑ i ∈ Finset.range D, t.forks i
  omega

end WidthExtrema
