module

public import LocalIndel.Defs

set_option autoImplicit false

public section

namespace LocalIndel

open scoped BigOperators
open Classical

theorem fill_stabilizes
    (start inner d : Grid) (hrow : ∀ j, inner 0 j = 0) (steps i j : ℕ) (hi : i < steps) :
    fill start inner d steps i j = fill start inner d (steps+1) i j := by
  sorry

theorem forward_fixed_on_rectangle
    (m : ℕ) (K : Tables) (hK : Causal K) (s d : Grid) (i j : ℕ) (hi : i ≤ m) :
    forward m K s d i j =
      d i j * (convolution s K.leading i j + convolution (forward m K s d) K.internal i j) := by
  sorry

theorem backward_fixed_on_rectangle
    (m n : ℕ) (K : Tables) (hK : Causal K) (t d : Grid) (i j : ℕ) (hi : i ≤ m) :
    backward m n K t d i j =
      reflect m n d i j *
        (convolution t K.trailing i j + convolution (backward m n K t d) K.internal i j) := by
  sorry

theorem convolution_monotone (a a' b b' : Grid)
    (ha : ∀ i j, 0 ≤ a i j ∧ a i j ≤ a' i j)
    (hb : ∀ i j, 0 ≤ b i j ∧ b i j ≤ b' i j) (i j : ℕ) :
    0 ≤ convolution a b i j ∧ convolution a b i j ≤ convolution a' b' i j := by
  sorry

theorem fill_monotone (start start' inner inner' d : Grid)
    (hstart : ∀ i j, 0 ≤ start i j ∧ start i j ≤ start' i j)
    (hinner : ∀ i j, 0 ≤ inner i j ∧ inner i j ≤ inner' i j)
    (hd : ∀ i j, 0 ≤ d i j) (steps : ℕ) :
    ∀ i j, 0 ≤ fill start inner d steps i j ∧
      fill start inner d steps i j ≤ fill start' inner' d steps i j := by
  sorry

theorem cut_masses_sum_to_total
    (m n : ℕ) (K : Tables) (s t d : Grid) :
    (∑ p, beginMass m n K s t d p) = allMass m n K s t d ∧
      (∑ p, endMass m n K s t d p) = allMass m n K s t d := by
  sorry

theorem matchSuffix_split_at_mark
    {m n : ℕ} (K : Tables) (d : Grid) (ending curr mark : Cell m n)
    (earlier later : List (Cell m n)) :
    matchSuffix K d ending curr (earlier ++ mark :: later) =
      segmentThroughMatch K d mark curr earlier * matchSuffix K d ending mark later := by
  sorry

theorem no_match_end_mass (m n : ℕ) (K : Tables) (s t d : Grid) (p : Cell m n) :
    (∑ a : Cell m n, alignmentWeight K s t d a p []) =
      atCell (convolution s K.unmatched) p * atCell (reflect m n t) p := by
  sorry

theorem dividedTotal_monotone (m n : ℕ) (K K' : Tables) (s t d : Grid)
    (hleading : ∀ i j, 0 ≤ K.leading i j ∧ K.leading i j ≤ K'.leading i j)
    (hinternal : ∀ i j, 0 ≤ K.internal i j ∧ K.internal i j ≤ K'.internal i j)
    (htrailing : ∀ i j, 0 ≤ K.trailing i j ∧ K.trailing i j ≤ K'.trailing i j)
    (hunmatched : ∀ i j, 0 ≤ K.unmatched i j ∧ K.unmatched i j ≤ K'.unmatched i j)
    (hs : ∀ i j, 0 ≤ s i j) (ht : ∀ i j, 0 ≤ t i j) (hd : ∀ i j, 0 ≤ d i j) :
    dividedTotal m n K s t d ≤ dividedTotal m n K' s t d := by
  sorry

theorem bracket_variational_bound
    {ι : Type*} [Fintype ι] (lower actual upper : ι → ℝ)
    (h : ∀ i, 0 ≤ lower i ∧ lower i ≤ actual i ∧ actual i ≤ upper i)
    (hpos : 0 < ∑ i, lower i) :
    variationalBound lower actual ≤ 1 - (∑ i, lower i) / (∑ i, upper i) := by
  sorry

end LocalIndel
