module
public import BOne.Defs
public noncomputable section
open scoped BigOperators Classical
open Filter
namespace BOne

theorem root_omission (a b : Tree) : proper (.fork a b) = full a + full b := by
  simp [proper, full]

theorem shift_singleton (v w x : ℚ) :
    move v (singleton w x) = singleton w (x+v) := by
  ext <;> simp [move, singleton] <;> ring

theorem independent_pair (v w x y : ℚ) :
    join (singleton v x) (singleton w y) = singleton (v*w) (x+y) := by
  ext <;> simp [join, singleton] <;> ring

private theorem tally_nil : tally [] = ⟨0,0,0⟩ := rfl
private theorem tally_cons (x : ℚ × ℚ) (xs : List (ℚ × ℚ)) :
    tally (x::xs) = plus (singleton x.1 x.2) (tally xs) := rfl

private theorem tally_append (xs ys : List (ℚ × ℚ)) :
    tally (xs++ys) = plus (tally xs) (tally ys) := by
  induction xs with
  | nil => simp [tally_nil, plus]
  | cons x xs ih =>
    rw [List.cons_append,tally_cons,tally_cons,ih]
    ext <;> simp [plus, add_assoc]

theorem translate_list (t : ℚ) (xs : List (ℚ × ℚ)) :
    tally (xs.map fun x => (x.1,x.2+t)) = move t (tally xs) := by
  induction xs with
  | nil => simp [tally_nil,move]
  | cons x xs ih =>
    simp only [List.map_cons,tally_cons,ih,← shift_singleton]
    ext <;> simp [plus,move] <;> ring

private theorem pair_fixed (x : ℚ × ℚ) (ys : List (ℚ × ℚ)) :
    tally (ys.map fun y => (x.1*y.1,x.2+y.2)) = join (singleton x.1 x.2) (tally ys) := by
  induction ys with
  | nil => simp [tally_nil,join]
  | cons y ys ih =>
    simp only [List.map_cons,tally_cons,ih,← independent_pair]
    ext <;> simp [join,plus] <;> ring

theorem product_lists (xs ys : List (ℚ × ℚ)) :
    tally (paired xs ys) = join (tally xs) (tally ys) := by
  induction xs with
  | nil => simp [paired,tally_nil,join]
  | cons x xs ih =>
    change tally ((ys.map (fun y => (x.1*y.1,x.2+y.2))) ++ paired xs ys) = _
    rw [tally_append,pair_fixed,ih,tally_cons]
    ext <;> simp [join,plus] <;> ring

theorem height_condition (a b : Tree) (h : ℕ) :
    height (.fork a b) ≤ h+1 ↔ height a ≤ h ∧ height b ≤ h := by
  simp [height, max_le_iff]

theorem recurrence_correct (M : Model) (L : ℚ) (n h : ℕ) (hn : 1 ≤ n) :
    row M L h n = (actual M L full n h, actual M L proper n h) := by
  induction h generalizing n with
  | zero =>
    -- Only a leaf contributes at cutoff zero. Relate the size-indexed enumeration
    -- to the leaf count at n=1 and rule out forks for larger n.
    sorry
  | succ h ih =>
    -- Use height_condition, independent_pair, the list decomposition by child
    -- size, and the interleaving weight. Subtract the preceding proper cutoff
    -- and apply shift_singleton to the exact-height slice.
    sorry

theorem raw_readout (M : Model) (L : ℚ) (n : ℕ) (hn : 0 < n) (hL : 0 < L) :
    let r := (row M L (n-1) n).2
    mean M n = r.first/(L*r.count) ∧
    variance M n = r.second/(L^2*r.count) - (r.first/(L*r.count))^2 := by
  rw [recurrence_correct M L n (n-1) hn]
  -- The maximum height is n−1, so the filter contains every size-n tree.
  sorry

theorem cubic_visits (N : ℕ) : numberOfSplits N ≤ N^3 := by
  unfold numberOfSplits
  calc
    _ ≤ ∑ _n ∈ Finset.Icc 2 N, N^2 := by
      apply Finset.sum_le_sum
      intro n hn
      exact Nat.pow_le_pow_left (by have := (Finset.mem_Icc.mp hn).2; omega) 2
    _ ≤ N^3 := by simp [Finset.card_Icc, pow_succ]; nlinarith

theorem six_moments :
    (mean .yule 6, variance .yule 6) = (257/90,2257/16200) ∧
    (mean .pda 6, variance .pda 6) = (109/42,80/441) := by
  decide +kernel

theorem fringe_mean (M : Model) (n : ℕ) (hn : 0 < n) :
    mean M n = ∑ k ∈ Finset.Ico 2 n, fringeCount M n k * tau M k := by
  -- Yule: induct on the uniform root split. PDA: contract a marked k-leaf fringe.
  sorry

theorem limiting_mean (M : Model) :
    Tendsto (fun n : ℕ => (mean M n : ℝ)/n) atTop (nhds (slope M)) := by
  -- Normalize fringe_mean and use pointwise mass limits and tightness.
  sorry

theorem certified_tail (M : Model) (K : ℕ) (hK : 2 ≤ K) :
    0 ≤ slope M - (slopePartial M K : ℝ) ∧
      slope M - (slopePartial M K : ℝ) ≤ (slopeError M K : ℝ) := by
  -- Height bounds all omitted tolls by 1/clog₂(K+1).
  sorry

theorem separated_means :
    5318/10000 < slope .yule ∧ slope .yule < 5385/10000 ∧
    4040/10000 < slope .pda ∧ slope .pda < 4307/10000 := by
  have hy := certified_tail .yule 50 (by decide)
  have hp := certified_tail .pda 50 (by decide)
  -- Evaluate the height-count recurrence at K=50 in place of shape enumeration.
  sorry

theorem yule_mean_error (n : ℕ) (hn : 2 ≤ n) :
    0 ≤ (n : ℝ)*slope .yule - mean .yule n ∧
    (n : ℝ)*slope .yule - mean .yule n ≤ 2/(Nat.clog 2 n : ℝ) := by
  -- The missing Yule tail starts at k=n, and its total mass is 2/n.
  sorry

theorem equal_height_witness :
    height sixA = 3 ∧ height sixB = 3 ∧ full sixA = 23/6 ∧
    full sixB = 10/3 ∧ weight .yule sixA = 8 ∧ weight .yule sixB = 6 ∧
    weight .pda sixA = 1 ∧ weight .pda sixB = 1 := by
  decide +kernel

theorem position_constants :
    ((8/120 : ℚ)*(6/120))/(4*(8/120+6/120)) = markedVariance .yule ∧
    ((1/42 : ℚ)*(1/42))/(4*(1/42+1/42)) = markedVariance .pda ∧
    limitMass .yule 6 * markedVariance .yule = varFloor .yule ∧
    limitMass .pda 6 * markedVariance .pda = varFloor .pda := by
  decide +kernel

theorem conditional_variance_bound (M : Model) (n : ℕ) (hn : 6 < n) :
    fringeCount M n 6 * markedVariance M ≤ variance M n := by
  -- Reveal all six-fringe interiors except the two equally high alternatives.
  -- Their conditional variances add since an ancestor cannot see the choice.
  sorry

theorem width_toll_bound (m h w : ℝ) (hm : 0 < m) (hh : 1 ≤ h)
    (hw : 0 ≤ w) (levels : m ≤ (h+1)*w) : h⁻¹ ^ 2 ≤ 4*w^2/m^2 := by
  have hpos : 0 < h := by linarith
  have hsize : m ≤ 2*h*w := by nlinarith [mul_nonneg (sub_nonneg.mpr hh) hw]
  have hb : h⁻¹ ≤ 2*w/m := by
    rw [inv_eq_one_div, div_le_div_iff₀ hpos hm]; nlinarith
  calc
    _ ≤ (2*w/m)^2 := by exact pow_le_pow_left₀ (by positivity) hb 2
    _ = _ := by ring

theorem variance_and_gaussian (M : Model) :
    ∃ v : ℝ, (varFloor M : ℝ) ≤ v ∧
      Tendsto (fun n : ℕ => (variance M n : ℝ)/n) atTop (nhds v) ∧
      ∀ x : ℝ, Tendsto (fun n => centeredCDF M n x) atTop (nhds (normalCDF v x)) := by
  -- Import the published fringe theorems on n−1 keys or 2n−1 vertices,
  -- transfer the bounded root correction, then use conditional_variance_bound.
  sorry

theorem classifier_error (M : Model) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, errorProb M n ≤ C/n := by
  obtain ⟨v,hv,hvar,hcdf⟩ := variance_and_gaussian M
  have hm := limiting_mean M
  have sep := separated_means
  -- Chebyshev after the exact mean separates from 12/25 by a fixed gap.
  sorry

end BOne
