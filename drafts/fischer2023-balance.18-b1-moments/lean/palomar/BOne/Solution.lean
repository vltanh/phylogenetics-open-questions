module
public import BOne.Main
public noncomputable section

namespace BOneChallenge
open BOne Filter
open scoped BigOperators Classical

theorem root_omission (a b : Tree) : proper (.fork a b) = full a + full b := by
  exact BOne.root_omission a b

theorem shift_singleton (v w x : ℚ) :
    move v (singleton w x) = singleton w (x+v) := by
  exact BOne.shift_singleton v w x

theorem independent_pair (v w x y : ℚ) :
    join (singleton v x) (singleton w y) = singleton (v*w) (x+y) := by
  exact BOne.independent_pair v w x y

theorem translate_list (t : ℚ) (xs : List (ℚ × ℚ)) :
    tally (xs.map fun x => (x.1,x.2+t)) = move t (tally xs) := by
  exact BOne.translate_list t xs

theorem product_lists (xs ys : List (ℚ × ℚ)) :
    tally (paired xs ys) = join (tally xs) (tally ys) := by
  exact BOne.product_lists xs ys

theorem height_condition (a b : Tree) (h : ℕ) :
    height (.fork a b) ≤ h+1 ↔ height a ≤ h ∧ height b ≤ h := by
  exact BOne.height_condition a b h

theorem recurrence_correct (M : Model) (L : ℚ) (n h : ℕ) (hn : 1 ≤ n) :
    row M L h n = (actual M L full n h, actual M L proper n h) := by
  exact BOne.recurrence_correct M L n h hn

theorem raw_readout (M : Model) (L : ℚ) (n : ℕ) (hn : 0 < n) (hL : 0 < L) :
    let r := (row M L (n-1) n).2
    mean M n = r.first/(L*r.count) ∧
    variance M n = r.second/(L^2*r.count) - (r.first/(L*r.count))^2 := by
  exact BOne.raw_readout M L n hn hL

theorem cubic_visits (N : ℕ) : numberOfSplits N ≤ N^3 := by
  exact BOne.cubic_visits N

theorem six_moments :
    (mean .yule 6, variance .yule 6) = (257/90,2257/16200) ∧
    (mean .pda 6, variance .pda 6) = (109/42,80/441) := by
  exact BOne.six_moments

theorem fringe_mean (M : Model) (n : ℕ) (hn : 0 < n) :
    mean M n = ∑ k ∈ Finset.Ico 2 n, fringeCount M n k * tau M k := by
  exact BOne.fringe_mean M n hn

theorem limiting_mean (M : Model) :
    Tendsto (fun n : ℕ => (mean M n : ℝ)/n) atTop (nhds (slope M)) := by
  exact BOne.limiting_mean M

theorem certified_tail (M : Model) (K : ℕ) (hK : 2 ≤ K) :
    0 ≤ slope M - (slopePartial M K : ℝ) ∧
      slope M - (slopePartial M K : ℝ) ≤ (slopeError M K : ℝ) := by
  exact BOne.certified_tail M K hK

theorem separated_means :
    5318/10000 < slope .yule ∧ slope .yule < 5385/10000 ∧
    4040/10000 < slope .pda ∧ slope .pda < 4307/10000 := by
  exact BOne.separated_means

theorem yule_mean_error (n : ℕ) (hn : 2 ≤ n) :
    0 ≤ (n : ℝ)*slope .yule - mean .yule n ∧
    (n : ℝ)*slope .yule - mean .yule n ≤ 2/(Nat.clog 2 n : ℝ) := by
  exact BOne.yule_mean_error n hn

theorem equal_height_witness :
    height sixA = 3 ∧ height sixB = 3 ∧ full sixA = 23/6 ∧
    full sixB = 10/3 ∧ weight .yule sixA = 8 ∧ weight .yule sixB = 6 ∧
    weight .pda sixA = 1 ∧ weight .pda sixB = 1 := by
  exact BOne.equal_height_witness

theorem position_constants :
    ((8/120 : ℚ)*(6/120))/(4*(8/120+6/120)) = markedVariance .yule ∧
    ((1/42 : ℚ)*(1/42))/(4*(1/42+1/42)) = markedVariance .pda ∧
    limitMass .yule 6 * markedVariance .yule = varFloor .yule ∧
    limitMass .pda 6 * markedVariance .pda = varFloor .pda := by
  exact BOne.position_constants

theorem conditional_variance_bound (M : Model) (n : ℕ) (hn : 6 < n) :
    fringeCount M n 6 * markedVariance M ≤ variance M n := by
  exact BOne.conditional_variance_bound M n hn

theorem width_toll_bound (m h w : ℝ) (hm : 0 < m) (hh : 1 ≤ h)
    (hw : 0 ≤ w) (levels : m ≤ (h+1)*w) : h⁻¹ ^ 2 ≤ 4*w^2/m^2 := by
  exact BOne.width_toll_bound m h w hm hh hw levels

theorem variance_and_gaussian (M : Model) :
    ∃ v : ℝ, (varFloor M : ℝ) ≤ v ∧
      Tendsto (fun n : ℕ => (variance M n : ℝ)/n) atTop (nhds v) ∧
      ∀ x : ℝ, Tendsto (fun n => centeredCDF M n x) atTop (nhds (normalCDF v x)) := by
  exact BOne.variance_and_gaussian M

theorem classifier_error (M : Model) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, errorProb M n ≤ C/n := by
  exact BOne.classifier_error M
end BOneChallenge
