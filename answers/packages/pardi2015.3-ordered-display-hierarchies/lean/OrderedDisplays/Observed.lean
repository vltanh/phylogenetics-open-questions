module

public import OrderedDisplays.Contrasts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

@[expose] public section

noncomputable section

namespace OrderedDisplays

namespace Quartet.Tripod

section Linear

variable {H : Type} [Fintype H] (P : Chain H) (e : H → Pattern → ℝ)

lemma one_pattern (h : P.Stationary) (x : Pattern) :
    P.law e [x] = P.mean (fun i => e i x) := by
  exact Chain.test_one h e (fun v => v x)

lemma two_pattern (h : P.Stationary) (x y : Pattern) :
    P.law e [x,y] = P.pair 1 (fun i => e i x) (fun i => e i y) :=
  Chain.test_pair h e 0 (fun v => v x) (fun v => v y)

lemma three_pattern (h : P.Stationary) (he : ∀ i, ∑ a, e i a = 1) (x y : Pattern) :
    (∑ a, P.law e [x,a,y]) = P.pair 2 (fun i => e i x) (fun i => e i y) := by
  have eq := Chain.test_pair h e 1 (fun v => v x) (fun v => v y)
  have hr : P.law (fun i => fun (g : (Pattern → ℝ) → ℝ) => g (e i))
      [fun v => v x, 1, fun v => v y] = P.pair 2 (fun i => e i x) (fun i => e i y) := eq
  rw [← hr]
  simp only [Chain.law,Chain.likelihood,Chain.mean,Chain.advance_one h,Pi.one_apply,mul_one,one_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Chain.advance,← Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum,← Finset.sum_mul,he,one_mul]

def readScore (f : Pattern → ℝ) (i : H) : ℝ := ∑ x, e i x * f x

lemma mean_read (h : P.Stationary) (f : Pattern → ℝ) :
    (∑ x, P.law e [x] * f x) = P.mean (readScore e f) := by
  simp only [one_pattern P e h,Chain.mean,readScore,Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [mul_assoc,Finset.mul_sum]

lemma pair_read (k : ℕ) (f g : Pattern → ℝ) :
    (∑ x, (∑ y, P.pair k (fun i => e i x) (fun i => e i y) * g y) * f x) =
    P.pair k (readScore e f) (readScore e g) := by
  have t (x : Pattern) :
      (∑ y, P.pair k (fun i => e i x) (fun i => e i y) * g y) =
      P.pair k (fun i => e i x) (readScore e g) := by
    simp only [Chain.pair, Chain.mean, Chain.advance, readScore,Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Finset.mul_sum,Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => by ac_rfl
  simp only [t]
  simp only [Chain.pair,Chain.mean,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [readScore,Finset.sum_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ac_rfl

end Linear

variable (A : Tripod) (t : Hierarchy Arm)

def emission := fun i => A.column ((experiment t).output i)

def observedLaw := (experiment t).chain.law (A.emission t)

lemma first_law (p q r s : ℝ) : siteLaw (A.first p q r s) =
    A.observedLaw (figS10First p q r s) := by
  change Chain.law (experiment (figS10First p q r s)).chain _ = _
  unfold observedLaw
  congr 1
  funext i
  simp only [emission,first,figS10First,experiment,join]
  split_ifs <;> rfl

lemma second_law (p q r s : ℝ) : siteLaw (A.second p q r s) =
    A.observedLaw (figS10Second p q r s) := by
  change Chain.law (experiment (figS10Second p q r s)).chain _ = _
  unfold observedLaw
  congr 1
  funext i
  simp only [emission,second,figS10Second,experiment,join]
  split_ifs <;> rfl

variable {A t}

def singleLaw (A : Tripod) (t : Hierarchy Arm) (x : Pattern) := A.observedLaw t [x]

lemma first_moment (A : Tripod) (ht : Valid t) (l i j : Arm) (hne : i ≠ j) :
    aMoment i j (A.singleLaw t) = aMoment i j (A.column l) := by
  have st := (experiment_properties ht).1
  unfold aMoment singleLaw observedLaw
  rw [mean_read _ _ st]
  have eq : readScore (A.emission t) (fun x => sign (x.2 i) * sign (x.2 j)) =
      fun _ => aMoment i j (A.column l) := by
    funext h
    change aMoment i j (A.column _) = aMoment i j (A.column _)
    rw [A.a_moment _ _ _ hne,A.a_moment _ _ _ hne]
  rw [eq,Chain.mean,← Finset.sum_mul,st.total,one_mul]
  rfl

lemma single_entry (A : Tripod) (ht : Valid t) (x : Pattern) :
    A.singleLaw t x = ∑ i, A.column i x * marginal i t := by
  unfold singleLaw observedLaw
  rw [one_pattern _ _ (experiment_properties ht).1]
  simp only [← marginal_experiment ht,Chain.mean,Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h _ => ?_
  simp [Experiment.hit,emission,atom,mul_ite,mul_comm]

lemma pair_entry (A : Tripod) (ht : Valid t) (x y : Pattern) :
    A.observedLaw t [x,y] = A.siteJ t 1 x y := by
  rw [observedLaw,two_pattern _ _ (experiment_properties ht).1,A.pair_formula _ ht]
  rfl

lemma pair_entry_two (A : Tripod) (ht : Valid t) (x y : Pattern) :
    (∑ b, A.observedLaw t [x,b,y]) = A.siteJ t 2 x y := by
  unfold observedLaw
  rw [three_pattern _ (A.emission t) (experiment_properties ht).1 (fun _ => (A.distribution _).2),
    A.pair_formula _ ht]
  rfl

end Quartet.Tripod

end OrderedDisplays
