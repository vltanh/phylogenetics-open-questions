module

public import SequenceQuartets.MarkerDefs

@[expose] public section

open Filter Finset
open scoped BigOperators Classical Topology
noncomputable section

namespace SequenceQuartets

open Phylogenetics Phylogenetics.RootedNetwork Phylogenetics.NMSC
open PhyloNetwork PhyloNetwork.Level1 Nanuq

variable {V E X : Type*} [Fintype V] [Fintype E] [Fintype X] [DecidableEq X]
variable {N : RootedNetwork V E X}

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

variable {Ω I : Type*} [MeasurableSpace Ω] [Fintype I] {P : Measure Ω} [IsProbabilityMeasure P]
variable {u v : X → ℝ} {θ : N.ParentChoice × V → ℝ} {w : I → ℝ} {Y : I → Ω → X → Bool}

omit [Fintype X] [DecidableEq X] in
private theorem single_sum (x : X) (b : Bool) :
    (∑ y, emission u v x b y) = 1 := by
  cases b <;> simp [emission]

omit [Fintype X] [DecidableEq X] in
private theorem positive_sum (x : X) (b : Bool) :
    (∑ y, emission u v x b y * ((if y then 1 else 0) - u x)) =
      if b then 1-u x-v x else 0 := by
  cases b <;> simp [emission] <;> ring

omit [Fintype X] [DecidableEq X] in
private theorem negative_sum (x : X) (b : Bool) :
    (∑ y, emission u v x b y * ((if y then 0 else 1) - v x)) =
      if b then 0 else 1-u x-v x := by
  cases b <;> simp [emission] <;> ring

theorem marker_normalized (h : Rates u v) (hp : ∀ d, 0 < θ d) (ht : ∑ d, θ d = 1) :
    (∀ y, 0 ≤ markerLaw N θ u v y) ∧ (∑ y, markerLaw N θ u v y) = 1 := by
  constructor
  · intro y
    refine sum_nonneg (fun d _ => mul_nonneg (hp d).le (prod_nonneg (fun x _ => ?_)))
    obtain ⟨ha,hb,hc⟩ := h x
    unfold emission
    split_ifs <;> linarith
  · unfold markerLaw
    rw [sum_comm]
    refine Eq.trans (sum_congr rfl (fun d _ => ?_)) ht
    rw [← mul_sum, ← Fintype.prod_sum (fun x y => emission u v x (marked N d x) y)]
    simp only [single_sum, prod_const_one, mul_one]

omit [Fintype X] [DecidableEq X] in
theorem score_range (h : Rates u v) (y : X → Bool) (a b c : X) :
    markerScore u v y a b c ∈ Set.Icc 0 1 := by
  have hpos (x : X) : |(if y x then 1 else 0) - u x| ≤ 1 := by
    obtain ⟨ha,hb,hc⟩ := h x
    rw [abs_le]
    split_ifs <;> constructor <;> linarith
  have hneg (x : X) : |(if y x then 0 else 1) - v x| ≤ 1 := by
    obtain ⟨ha,hb,hc⟩ := h x
    rw [abs_le]
    split_ifs <;> constructor <;> linarith
  have hraw : |raw u v y a b c| ≤ 1 := by
    rw [raw, abs_mul, abs_mul]
    have aux {x y : ℝ} (hx : x ≤ 1) (hz : 0 ≤ y) (hy : y ≤ 1) : x*y ≤ 1 :=
      (mul_le_of_le_one_left hz hx).trans hy
    exact aux (aux (hpos a) (abs_nonneg _) (hpos b)) (abs_nonneg _) (hneg c)
  unfold markerScore
  have := abs_le.mp hraw
  constructor <;> linarith

private theorem product_test (T : X → Bool) (a b c : X) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (U V W : Bool → ℝ) :
    (∑ y : X → Bool, (∏ x, emission u v x (T x) (y x)) * (U (y a) * V (y b) * W (y c))) =
      (∑ y, emission u v a (T a) y * U y) * (∑ y, emission u v b (T b) y * V y) *
        (∑ y, emission u v c (T c) y * W y) := by
  let f (x : X) (y : Bool) := emission u v x (T x) y *
    (((if a = x then U y else 1) * (if b = x then V y else 1)) *
      (if c = x then W y else 1))
  have hprod (y : X → Bool) :
      (∏ x, f x (y x)) = (∏ x, emission u v x (T x) (y x)) * (U (y a) * V (y b) * W (y c)) := by
    unfold f
    simp only [prod_mul_distrib]
    rw [Fintype.prod_ite_eq a (fun x => U (y x)), Fintype.prod_ite_eq b (fun x => V (y x)),
      Fintype.prod_ite_eq c (fun x => W (y x))]
  have hsum (x : X) : (∑ y, f x y) =
      ((if a = x then ∑ y, emission u v a (T a) y * U y else 1) *
       (if b = x then ∑ y, emission u v b (T b) y * V y else 1)) *
      (if c = x then ∑ y, emission u v c (T c) y * W y else 1) := by
    by_cases ha : a = x
    · subst x
      simp [f, hab.symm, hac.symm]
    by_cases hb : b = x
    · subst x
      simp [f, hab, hbc.symm]
    by_cases hc : c = x
    · subst x
      simp [f, hac, hbc]
    simp only [f, ite_eq_right ha, ite_eq_right hb, ite_eq_right hc, mul_one, single_sum]
  simp_rw [← hprod]
  rw [← Fintype.prod_sum f]
  simp_rw [hsum]
  simp only [prod_mul_distrib, Fintype.prod_ite_eq]

omit [Fintype V] [Fintype E] in
theorem emission_identity (u v : X → ℝ) (d : N.ParentChoice × V) (a b c : X)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (∑ y : X → Bool, (∏ x, emission u v x (marked N d x) (y x)) * raw u v y a b c) =
      if {a,b} ⊆ N.displayedCluster d.1 d.2 ∧ c ∉ N.displayedCluster d.1 d.2 then
        attenuation u v a b c else 0 := by
  unfold raw
  rw [product_test (marked N d) a b c hab hac hbc (fun y => (if y then 1 else 0) - u a)
    (fun y => (if y then 1 else 0) - u b) (fun y => (if y then 0 else 1) - v c),
    positive_sum, positive_sum, negative_sum]
  simp only [marked, decide_eq_true_eq, insert_subset_iff, singleton_subset_iff]
  unfold attenuation
  split_ifs <;> simp_all

end SequenceQuartets
