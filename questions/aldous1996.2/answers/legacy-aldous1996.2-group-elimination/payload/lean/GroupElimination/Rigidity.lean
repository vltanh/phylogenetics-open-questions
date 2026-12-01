module
public import GroupElimination.Chart
import Mathlib.Tactic

public section
namespace GroupElimination

theorem weight_symm (W : Weights) (i j : ℕ) : weight W i j = weight W j i :=
  W.symm _ _

/-- Removing a clade from a quartet with prescribed daughter pairs. The term in which the
deleted clade is itself a child of the root cancels on the two sides. -/
theorem quartet_equation (W : Weights) (he : Elimination W) (c : ℕ) (hc : 0<c) :
    (2 - 6 * split W 2 2) * weight W (c+2) 2 * clade W c 2 =
    4 * split W 2 2 * (weight W (c+1) 3 * clade W c 1 + weight W (c+3) 1 * clade W c 3) := by
  have h := (elimination_iff_root W).mp he c 2 2 hc (by decide) (by decide)
  unfold RootTest at h
  have h4 : clade W c 4 = split W c 4 +
      4 * split W (c+1) 3 * clade W c 1 +
      6 * split W (c+2) 2 * clade W c 2 +
      4 * split W (c+3) 1 * clade W c 3 := by
    rw [clade]
    norm_num [Fin.sum_univ_succ, show Nat.choose 4 2 = 6 by decide, show clade W c 0 = 1 by rw [clade]]

    ring
  change _ = clade W c 4 * _ at h
  rw [h4] at h
  have hs (i j : ℕ) (hn : i+j=c+4) : split W i j = weight W i j / scale W (c+2) := by
    unfold split
    rw [show i+j-2=c+2 by omega]
  rw [hs c (2+2) (by omega), hs (c+2) 2 (by omega), hs 2 (c+2) (by omega),
    hs (c+1) 3 (by omega), hs (c+3) 1 (by omega), weight_symm W 2 (c+2)] at h
  field_simp [(scale_pos W (c+2)).ne'] at h
  linarith only [h]

private theorem scale_agree {U V : Weights} {m : ℕ}
    (agree : ∀ i j, i+j<m → U.q i j = V.q i j) (n : ℕ) (hn : n<m) :
    scale U n = scale V n := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [scale, ih (by omega), agree 0 (k+1) (by omega)]

private theorem split_agree {U V : Weights} {m : ℕ}
    (agree : ∀ i j, i+j<m → U.q i j = V.q i j) {a b : ℕ} (ha : 0<a) (hb : 0<b)
    (hn : a+b≤m+1) : split U a b = split V a b := by
  simp only [split, weight, scale_agree agree _ (by omega : a+b-2<m),
    agree (a-1) (b-1) (by omega)]

private theorem clade_agree {U V : Weights} {m : ℕ}
    (agree : ∀ i j, i+j<m → U.q i j = V.q i j) {c : ℕ} (hc : 0<c) (n : ℕ)
    (hn : c+n≤m+1) : clade U c n = clade V c n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp [clade]
    | succ n =>
      rw [clade, clade]
      apply Finset.sum_congr rfl
      intro j _
      have hj := j.isLt
      rw [split_agree agree (a:=c+j) (b:=n+1-j) (by omega) (by omega) (by omega),
        ih _ hj (by omega)]

private theorem propagate {U V : Weights} (n : ℕ)
    (agree : ∀ i j, i+j<n → U.q i j = V.q i j) (edge : U.q 0 n = V.q 0 n) :
    ∀ i j, i+j=n → U.q i j = V.q i j := by
  intro i
  induction i with
  | zero =>
    intro j hj
    simp only [Nat.zero_add] at hj
    simpa [hj] using edge
  | succ i ih =>
    intro j hj
    linarith only [U.pascal i j, V.pascal i j, agree i j (by omega), ih (j+1) (by omega)]

theorem quartet_probability (W : Weights) : split W 2 2 = W.q 1 1 / (2 - W.q 1 1) := by
  simp [split, weight, scale_4]

private theorem row_edge {U V : Weights} (hu : Elimination U) (hv : Elimination V) (k : ℕ)
    (agree : ∀ i j, i+j<k+4 → U.q i j = V.q i j) : U.q 0 (k+4) = V.q 0 (k+4) := by
  let c := k+2
  have hc : 0<c := by dsimp [c]; omega
  have ct (j : ℕ) (hj : j≤3) : clade U c j = clade V c j :=
    clade_agree agree hc j (by dsimp [c]; omega)
  have sb : split U 2 2 = split V 2 2 := split_agree agree (by decide) (by decide) (by omega)
  have eqn (W : Weights) (h : Elimination W) :
      (2-6*split W 2 2)*W.q 1 (k+3)*clade W c 2 =
      4*split W 2 2*(W.q 2 (k+2)*clade W c 1 + W.q 0 (k+4)*clade W c 3) := by
    simpa only [c, weight, Nat.reduceSub, Nat.add_sub_cancel, Nat.succ_sub_one,
      W.symm 1 (k+3), W.symm 2 (k+2), W.symm 0 (k+4)] using quartet_equation W h c hc
  have eu := eqn U hu
  rw [sb, ct 1 (by decide), ct 2 (by decide), ct 3 (by decide)] at eu
  have ev := eqn V hv
  have d1 : U.q 1 (k+3) - V.q 1 (k+3) = -(U.q 0 (k+4) - V.q 0 (k+4)) := by
    linarith only [U.pascal 0 (k+3), V.pascal 0 (k+3), agree 0 (k+3) (by omega)]
  have d2 : U.q 2 (k+2) - V.q 2 (k+2) = U.q 0 (k+4) - V.q 0 (k+4) := by
    linarith only [U.pascal 1 (k+2), V.pascal 1 (k+2), agree 1 (k+2) (by omega), d1]
  have prod : (U.q 0 (k+4) - V.q 0 (k+4)) *
      ((2-6*split V 2 2) * clade V c 2 + 4*split V 2 2*(clade V c 1 + clade V c 3)) = 0 := by
    linear_combination ev - eu + ((2-6*split V 2 2)*clade V c 2)*d1 -
      (4*split V 2 2*clade V c 1)*d2
  have less : split V 2 2 < 1/3 := by
    rw [quartet_probability, div_lt_iff₀ (by linarith [(moment_bounds V).2])]
    linarith [(moment_bounds V).2]
  have positive : 0 < (2-6*split V 2 2) * clade V c 2 +
      4*split V 2 2*(clade V c 1 + clade V c 3) :=
    add_pos_of_pos_of_nonneg (mul_pos (by linarith) (clade_pos V c 2))
      (mul_nonneg (mul_nonneg (by norm_num) (split_nonneg _ _ _))
        (add_nonneg (clade_pos V c 1).le (clade_pos V c 3).le))
  exact sub_eq_zero.mp ((mul_eq_zero.mp prod).resolve_right positive.ne')

theorem determined_by_four (U V : Weights) (hu : Elimination U) (hv : Elimination V)
    (same : split U 2 2 = split V 2 2) : U = V := by
  have um := (moment_bounds U).2
  have vm := (moment_bounds V).2
  rw [quartet_probability, quartet_probability, div_eq_div_iff (by linarith) (by linarith)] at same
  have moment : U.q 1 1 = V.q 1 1 := by linarith only [same]
  have rows : ∀ n i j, i+j=n → U.q i j = V.q i j := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      have prev (i j : ℕ) (lt : i+j<n) := ih (i+j) lt i j rfl
      apply propagate n prev
      match n with
      | 0 => rw [U.unit, V.unit]
      | 1 => rw [entry_0_1, entry_0_1]
      | 2 => rw [entry_0_2, entry_0_2, moment]
      | 3 => rw [entry_0_3, entry_0_3, moment]
      | k+4 => exact row_edge hu hv k prev
  cases U; cases V
  congr 1
  exact funext fun i => funext fun j => rows (i+j) i j rfl

end GroupElimination
