module

public import Bicomb.YuleSmall

@[expose] public noncomputable section

namespace Bicomb.YuleRule
open GroupElimination

private theorem singleton_clade {n : ℕ} (hn : 0 < n) : clade yule 1 n = 1 := by
  rw [yule_clade (by decide) hn, yuleClade, Nat.add_comm, fac_succ n]
  norm_num [show fac 1 = 1 by norm_num [fac, Nat.factorial]]
  field_simp [fac_ne]
  ring

theorem reference : ChildRule yule (split yule) where
  base := by norm_num [yule_split, fac, Nat.factorial]
  nonneg i j _ _ := split_nonneg _ _ _
  symm i j _ _ := split_flip _ _ _
  down i j hi hj := by
    have e := (elimination_iff_root yule).mp yule_elimination 1 i j (by decide) hi hj
    rw [RootTest, singleton_clade hi, singleton_clade hj, singleton_clade (by omega : 0 < i+j),
      Nat.add_comm 1 i, Nat.add_comm 1 j] at e
    linarith
  pair s _ := by
    refine ⟨clade yule 2 s, fun i j hi hj he => ?_⟩
    have e := (elimination_iff_root yule).mp yule_elimination 2 i j (by decide) hi hj
    rw [RootTest, Nat.add_comm 2 i, Nat.add_comm 2 j, he] at e
    rw [he]
    linarith

theorem split_pos {i j : ℕ} (hi : 0 < i) (hj : 0 < j) : 0 < split yule i j := by
  have h : (1 : ℝ) < i+j := by exact_mod_cast (by omega : 1 < i+j)
  rw [yule_split hi hj]
  exact div_pos (mul_pos (mul_pos (by norm_num) (fac_pos _)) (fac_pos _))
    (mul_pos (sub_pos.mpr h) (fac_pos _))

private theorem edge {m : ℕ} (hm : 0 < m) :
    split yule 1 m = 2/((m:ℝ)*(m+1)) := by
  rw [yule_split (by decide) hm, Nat.add_comm 1 m, fac_succ m,
    show fac 1 = 1 by norm_num [fac, Nat.factorial]]
  push_cast
  rw [show (1:ℝ)+m-1=m by ring]
  field_simp [fac_ne]

theorem edge_bound {m : ℕ} (hm : 3 ≤ m) : split yule 1 m ≤ 1/6 := by
  have h : (3 : ℝ) ≤ m := by exact_mod_cast hm
  rw [edge (by omega : 0 < m)]
  field_simp
  nlinarith

theorem next_bound (k : ℕ) : split yule 2 (k+3) ≤ split yule 1 (k+4) := by
  rw [edge (by omega : 0 < k+4), yule_split (by decide) (by omega),
    show 2+(k+3) = k+3+1+1 by omega, fac_succ (k+3+1), fac_succ (k+3),
    show fac 2 = 2 by norm_num [fac, Nat.factorial]]
  push_cast
  rw [show (2:ℝ)+(k+3)-1=k+4 by ring, show (k:ℝ)+3+1=k+4 by ring]
  field_simp [fac_pos, fac_ne]
  linarith [Nat.cast_nonneg (α := ℝ) k]

/-- The joint probability of a prescribed cherry and a prescribed survivor split. -/
def pairMass (v : ℕ → ℕ → ℝ) (i j : ℕ) : ℝ :=
  v (i+2) j * clade yule 2 i + v i (j+2) * clade yule 2 j + v 2 (i+j) * split yule i j

variable {v w : ℕ → ℕ → ℝ}

/-- If a putative rule has excess mass at a singleton split, the joint probabilities at
the first two survivor splits differ from the reference rule in opposite directions. -/
theorem opposite (hv : ChildRule yule v) (hw : ChildRule yule w) (k : ℕ)
    (he : ∀ i j, 0 < i → 0 < j → i+j = k+5 → v i j = w i j)
    (hd : w 1 (k+5) < v 1 (k+5)) :
    pairMass w 1 (k+3) < pairMass v 1 (k+3) ∧
    pairMass v 2 (k+2) < pairMass w 2 (k+2) := by
  have diff (i j : ℕ) (hi : 0 < i) (hj : 0 < j) (hij : i+j = k+5) :
      (v (i+1) j - w (i+1) j) + (v i (j+1) - w i (j+1)) +
        (v 1 (k+5) - w 1 (k+5)) * split yule i j = 0 := by
    have a := hv.down i j hi hj
    have b := hw.down i j hi hj
    rw [hij, he i j hi hj hij] at a
    rw [hij] at b
    linear_combination b - a
  have a := diff 1 (k+4) (by decide) (by omega) (by omega)
  have b := diff 2 (k+3) (by decide) (by omega) (by omega)
  have c := diff 3 (k+2) (by decide) (by omega) (by omega)
  norm_num at a b c
  have hpos := sub_pos.mpr hd
  have e : v 2 (k+4) < w 2 (k+4) := by
    linarith [mul_nonneg hpos.le (split_nonneg yule 1 (k+4))]
  have e' : -2 * (v 1 (k+5) - w 1 (k+5)) ≤ v 2 (k+4) - w 2 (k+4) := by
    linarith [mul_le_mul_of_nonneg_left (edge_bound (by omega : 3 ≤ k+4)) hpos.le]
  have f : v 1 (k+5) - w 1 (k+5) ≤ v 3 (k+3) - w 3 (k+3) := by
    linarith [mul_le_mul_of_nonneg_left (next_bound k) hpos.le]
  have g : v 4 (k+2) < w 4 (k+2) := by
    linarith [mul_nonneg hpos.le (split_nonneg yule 3 (k+2))]
  constructor
  · have hr : clade yule 2 1 = 1/3 := by norm_num [yule_clade, yuleClade, fac, Nat.factorial]
    have hb := mul_le_mul_of_nonneg_left (edge_bound (by omega : 3 ≤ k+3)) (sub_nonneg.mpr e.le)
    have hp := mul_lt_mul_of_pos_right hd (clade_pos yule 2 (k+3))
    rw [pairMass, pairMass, hr, show 1+(k+3) = k+4 by omega]
    linarith
  · have hb := mul_le_mul_of_nonneg_right e.le (split_nonneg yule 2 (k+2))
    have hp := mul_lt_mul_of_pos_right e (clade_pos yule 2 (k+2))
    have hq := mul_lt_mul_of_pos_right g (clade_pos yule 2 2)
    rw [pairMass, pairMass, show 2+(k+2) = k+4 by omega]
    linarith

end Bicomb.YuleRule
