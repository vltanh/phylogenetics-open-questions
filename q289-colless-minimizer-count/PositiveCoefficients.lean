import NewtonCounts

namespace CollessCounts
open Finset

private abbrev D := fwdDiff (G := ℚ) (1:ℕ)
private def PositiveDiffs (f : Seq) := ∀ j n, 0 ≤ (D^[j] f) n
private def StrictAt (i : ℕ) (f : Seq) := ∀ n, 0 < (D^[i] f) n

private theorem shift_iterate (j : ℕ) (f : Seq) :
    D^[j] (fun n => f (n+1)) = fun n => D^[j] f (n+1) := by
  induction j generalizing f with
  | zero => rfl
  | succ j ih => simpa only [Function.iterate_succ_apply] using ih (D f)

private theorem pos_shift {f : Seq} (p : PositiveDiffs f) : PositiveDiffs (fun n => f (n+1)) := by
  intro j n; rw [shift_iterate]; exact p _ _

private theorem pos_diff {f : Seq} (p : PositiveDiffs f) : PositiveDiffs (D f) := by
  intro j n; exact p (j+1) n

private theorem product_rule (f g : Seq) : D (f*g) = D f*(fun n => g (n+1)) + f*D g := by
  ext n
  simp only [D,fwdDiff,Pi.mul_apply,Pi.add_apply]
  ring

private theorem pos_add {f g : Seq} (p : PositiveDiffs f) (q : PositiveDiffs g) :
    PositiveDiffs (f+g) := by
  intro j n; simp only [D,fwdDiff_iter_add,Pi.add_apply]; exact add_nonneg (p _ _) (q _ _)

private theorem pos_smul {f : Seq} (p : PositiveDiffs f) {c : ℚ} (hc : 0≤c) :
    PositiveDiffs (c • f) := by
  intro j n; simp only [D,fwdDiff_iter_const_smul,Pi.smul_apply,smul_eq_mul]
  exact mul_nonneg hc (p _ _)

private theorem const_iter (c : ℚ) (j : ℕ) : D^[j+1] (fun _ => c) = 0 := by
  induction j with
  | zero => funext n; simp [D,fwdDiff]
  | succ j ih => rw [Function.iterate_succ_apply',ih]; funext n; simp [D,fwdDiff]

private theorem pos_const {c : ℚ} (hc : 0≤c) : PositiveDiffs (fun _ => c) := by
  intro j n; cases j with
  | zero => exact hc
  | succ j => rw [const_iter]; rfl

private theorem pos_mul (f g : Seq) (p : PositiveDiffs f) (q : PositiveDiffs g) :
    PositiveDiffs (f*g) := by
  intro j
  induction j generalizing f g with
  | zero => exact fun n => mul_nonneg (p 0 n) (q 0 n)
  | succ j ih =>
    intro n
    rw [Function.iterate_succ_apply,product_rule,fwdDiff_iter_add]
    exact add_nonneg (ih _ _ (pos_diff p) (pos_shift q) n) (ih _ _ p (pos_diff q) n)

private theorem strict_mul (i j : ℕ) (f g : Seq) (p : PositiveDiffs f) (q : PositiveDiffs g)
    (a : StrictAt i f) (b : StrictAt j g) : StrictAt (i+j) (f*g) := by
  cases i with
  | zero =>
    cases j with
    | zero => exact fun n => mul_pos (a n) (b n)
    | succ j =>
      intro n
      rw [zero_add,Function.iterate_succ_apply,product_rule,fwdDiff_iter_add]
      exact add_pos_of_nonneg_of_pos (pos_mul _ _ (pos_diff p) (pos_shift q) j n)
        (by simpa only [zero_add] using strict_mul 0 j f (D g) p (pos_diff q) a b n)
  | succ i =>
    intro n
    rw [show i+1+j=(i+j)+1 by omega,Function.iterate_succ_apply,product_rule,fwdDiff_iter_add]
    have bs : StrictAt j (fun n => g (n+1)) := by
      intro k; rw [shift_iterate]; exact b _
    exact add_pos_of_pos_of_nonneg (strict_mul i j (D f) _ (pos_diff p) (pos_shift q) a bs n)
      (pos_mul _ _ p (pos_diff q) (i+j) n)
termination_by i+j
decreasing_by all_goals omega

private theorem pos_split {A : ℕ → Seq} {a b : ℕ} (p : PositiveDiffs (A a)) (q : PositiveDiffs (A b)) :
    PositiveDiffs (splitTerm A a b) := by
  unfold splitTerm; split_ifs
  · exact pos_smul (pos_add (pos_mul _ _ p q) p) (by norm_num)
  · exact pos_mul _ _ p q
  · exact pos_const (c:=0) le_rfl

private theorem count_posDiffs {A : ℕ → Seq} (law : CountLaw A) (nonneg : ∀ s h, 0 ≤ A s h)
    (s : ℕ) (hs : 1≤s) : PositiveDiffs (A s) := by
  induction s using Nat.strong_induction_on with
  | h s ih =>
    by_cases one : s=1
    · rw [one,law.1]; exact pos_const (by norm_num)
    intro j n
    cases j with
    | zero => exact nonneg s n
    | succ j =>
      simp only [D, Function.iterate_succ_apply]
      rw [law.2 s (by omega),fwdDiff_iter_finset_sum,Finset.sum_apply]
      apply Finset.sum_nonneg
      intro i hi
      have bound := mem_range.mp hi
      exact pos_split (ih (i+1) (by omega) (by omega)) (ih (s-(i+1)) (by omega) (by omega)) j n

theorem coefficient_nonneg {A : ℕ → Seq} (law : CountLaw A) (nonneg : ∀ s h, 0 ≤ A s h)
    {s : ℕ} (hs : 1≤s) (j : ℕ) : 0 ≤ coefficient (A s) j := by
  rw [coefficient_eq]; exact count_posDiffs law nonneg _ hs _ _

private theorem strict_split {A : ℕ → Seq} (a b : ℕ) (p : PositiveDiffs (A a)) (q : PositiveDiffs (A b))
    (sa : StrictAt (a-1) (A a)) (sb : StrictAt (b-1) (A b))
    (good : digitTotal a + digitTotal b + min a b = digitTotal (a+b)) :
    StrictAt (a-1+(b-1)) (splitTerm A a b) := by
  have strict := strict_mul (a-1) (b-1) _ _ p q sa sb
  unfold splitTerm
  rw [if_pos good]
  split_ifs
  · intro n
    simp only [D,fwdDiff_iter_const_smul,fwdDiff_iter_add,Pi.smul_apply,smul_eq_mul,Pi.add_apply]
    exact mul_pos (by norm_num) (add_pos_of_pos_of_nonneg (strict n) (p _ _))
  · exact strict

/-- The Newton polynomial at a positive offset s has degree exactly s−1. -/
theorem leading_coefficient_pos {A : ℕ → Seq} (law : CountLaw A) (nonneg : ∀ s h, 0 ≤ A s h)
    (s : ℕ) (hs : 1≤s) : 0 < coefficient (A s) (s-1) := by
  have all (u : ℕ) (hu : 1≤u) : StrictAt (u-1) (A u) := by
    induction u using Nat.strong_induction_on with
    | h u ih =>
      by_cases one : u=1
      · rw [one,law.1]; exact fun _ => by norm_num [D]
      have two : 2≤u := by omega
      intro n
      rw [show u-1=(u-2)+1 by omega,Function.iterate_succ_apply]
      simp only [D]
      rw [law.2 u two,
        fwdDiff_iter_finset_sum,Finset.sum_apply]
      apply Finset.sum_pos'
      · intro i hi
        have bound := mem_range.mp hi
        exact pos_split (count_posDiffs law nonneg _ (show 1 ≤ i+1 by omega))
          (count_posDiffs law nonneg _ (show 1 ≤ u-(i+1) by omega)) _ _
      · refine ⟨u/2-1,mem_range.mpr (by omega),?_⟩
        rw [show u/2-1+1=u/2 by omega,show u-u/2=(u+1)/2 by omega]
        have eq := half_exact u
        have good : digitTotal (u/2)+digitTotal ((u+1)/2)+min (u/2) ((u+1)/2)
            =digitTotal (u/2+(u+1)/2) := by
          rw [min_eq_left (by omega),show u/2+(u+1)/2=u by omega]
          exact eq
        have a := ih (u/2) (by omega) (by omega)
        have b := ih ((u+1)/2) (by omega) (by omega)
        have strict := strict_split _ _ (count_posDiffs law nonneg _ (by omega)) (count_posDiffs law nonneg _ (by omega)) a b good n
        rwa [show u/2-1+((u+1)/2-1)=u-2 by omega] at strict
  rw [coefficient_eq]
  exact all s hs 0

end CollessCounts
