module

public import I2Min.Shapes

public noncomputable section

namespace I2Min
open scoped BigOperators

theorem unit_pos (N : ℕ) : 0 < unit N := by
  apply Nat.pos_of_ne_zero
  apply Finset.lcm_ne_zero_iff.mpr
  intro i hi
  have h := (Finset.mem_Icc.mp hi).1
  simpa using (show i ≠ 0 by omega)

theorem cost_cast (N i j : ℕ) (hi : 1 ≤ i) (hij : i ≤ j) (hN : i+j ≤ N) :
    (cost N i j : ℚ) = (unit N : ℚ) * toll i j := by
  have hdvd : i+j-2 ∣ unit N * (j-i) := by
    by_cases h : i+j-2 = 0
    · have he : i=j := by omega
      simp [he]
    · have hm : i+j-2 ∈ Finset.Icc 1 (N-2) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hdiv : i+j-2 ∣ unit N := Finset.dvd_lcm (f := id) hm
      exact hdiv.mul_right _
  rw [cost, Nat.cast_div_charZero hdvd, Nat.cast_mul, toll, max_eq_right hij, min_eq_left hij]
  ring

theorem fork_data (N : ℕ) (b g : ℕ → ℕ) (ht : tables N b g)
    (l r : Tree) (hn : l.size + r.size ≤ N) :
    (b (l.size+r.size) : ℚ) ≤ (b l.size : ℚ) + b r.size +
      (unit N : ℚ) * toll l.size r.size := by
  have hl := l.size_pos
  have hr := r.size_pos
  have hprice := (ht.2.2 (l.size+r.size) (by omega) hn).1
  rcases le_total l.size r.size with he | he
  · have hidx : l.size ∈ Finset.Icc 1 ((l.size+r.size)/2) :=
      Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hb := hprice _ hidx
    simp only [price, Nat.add_sub_cancel_left] at hb
    have hc : (b (l.size+r.size) : ℚ) ≤ (b l.size : ℚ) + b r.size + cost N l.size r.size := by
      exact_mod_cast hb
    rwa [cost_cast N l.size r.size (by omega) he hn] at hc
  · have hidx : r.size ∈ Finset.Icc 1 ((l.size+r.size)/2) :=
      Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hb := hprice _ hidx
    rw [price, show l.size+r.size-r.size=l.size by omega] at hb
    have hc : (b (l.size+r.size) : ℚ) ≤ (b r.size : ℚ) + b l.size + cost N r.size l.size := by
      exact_mod_cast hb
    rw [cost_cast N r.size l.size (by omega) he (by omega), toll_comm r.size l.size,
      add_comm (b r.size : ℚ)] at hc
    exact hc

theorem scaled_lower (N : ℕ) (b g : ℕ → ℕ) (ht : tables N b g)
    (t : Tree) (hn : t.size ≤ N) : (b t.size : ℚ) ≤ (unit N : ℚ) * t.raw := by
  induction t with
  | leaf => simp [Tree.size, Tree.raw, ht.1]
  | fork l r hl hr =>
    have hn' : l.size+r.size ≤ N := hn
    have hf := fork_data N b g ht l r hn'
    have hlo := hl (by omega)
    have hro := hr (by omega)
    simp only [Tree.size, Tree.raw, mul_add]
    linarith

private theorem fork_eq_iff (N : ℕ) (b : ℕ → ℕ) (l r : Tree) (hn : l.size+r.size ≤ N) :
    (b (l.size+r.size) : ℚ) = (b l.size : ℚ) + b r.size +
      (unit N : ℚ) * toll l.size r.size ↔
        min l.size r.size ∈ splits N b (l.size+r.size) := by
  have hl := l.size_pos
  have hr := r.size_pos
  rcases le_total l.size r.size with he | he
  · have hidx : l.size ∈ Finset.Icc 1 ((l.size+r.size)/2) :=
      Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    rw [min_eq_left he, ← cost_cast N l.size r.size (by omega) he hn]
    rw [splits, Finset.mem_filter, and_iff_right hidx, price, Nat.add_sub_cancel_left]
    norm_cast
    exact eq_comm
  · have hidx : r.size ∈ Finset.Icc 1 ((l.size+r.size)/2) :=
      Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    rw [min_eq_right he, toll_comm l.size r.size, ← cost_cast N r.size l.size (by omega) he (by omega),
      add_comm (b l.size : ℚ)]
    rw [splits, Finset.mem_filter, and_iff_right hidx, price, Nat.add_sub_cancel_right]
    norm_cast
    exact eq_comm

theorem scaled_eq_iff (N : ℕ) (b g : ℕ → ℕ) (ht : tables N b g)
    (t : Tree) (hn : t.size ≤ N) : (b t.size : ℚ) = (unit N : ℚ) * t.raw ↔ grammar N b t := by
  induction t with
  | leaf => simp [Tree.size, Tree.raw, grammar, ht.1]
  | fork l r hl hr =>
    have hn' : l.size+r.size ≤ N := hn
    have hln : l.size ≤ N := by omega
    have hrn : r.size ≤ N := by omega
    have left := scaled_lower N b g ht l hln
    have right := scaled_lower N b g ht r hrn
    have fork := fork_data N b g ht l r hn'
    have root := fork_eq_iff N b l r hn'
    simp only [Tree.size, Tree.raw, mul_add, grammar, ← hl hln, ← hr hrn, ← root]
    constructor
    · intro h
      exact ⟨by linarith, by linarith, by linarith⟩
    · rintro ⟨hf, hL, hR⟩
      linarith

theorem grammar_attained (N : ℕ) (b g : ℕ → ℕ) (ht : tables N b g)
    (n : ℕ) (hn : 1 ≤ n) (hnN : n ≤ N) : ∃ t, t.size = n ∧ grammar N b t := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases he : n=1
    · subst n
      exact ⟨.leaf, rfl, trivial⟩
    · have hn2 : 2 ≤ n := by omega
      obtain ⟨i, hi⟩ := (ht.2.2 n hn2 hnN).2.1
      have hb := (Finset.mem_Icc.mp (Finset.mem_filter.mp hi).1)
      obtain ⟨l, hl, hgl⟩ := ih i (by omega) (by omega) (by omega)
      obtain ⟨r, hr, hgr⟩ := ih (n-i) (by omega) (by omega) (by omega)
      have hs : i+(n-i)=n := by omega
      exact ⟨.fork l r, by simp [Tree.size, hl, hr, hs],
        by simp [grammar, hl, hr, hs, min_eq_left (show i ≤ n-i by omega), hi, hgl, hgr]⟩

end I2Min
