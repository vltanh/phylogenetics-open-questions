import DigitSum
import Mathlib.Algebra.Group.ForwardDiff

namespace CollessCounts
open Finset

abbrev Seq := ℕ → ℚ
def degreeLE (d : ℕ) (f : Seq) : Prop := (fwdDiff (1:ℕ))^[d+1] f = 0

private theorem value_const (c : ℚ) : degreeLE 0 (fun _ => c) := by
  simp only [degreeLE,zero_add,Function.iterate_one,fwdDiff_const]; rfl

private theorem raised {d : ℕ} {f : Seq} (hf : degreeLE d f) : degreeLE (d+1) f := by
  unfold degreeLE at *
  rw [Function.iterate_succ_apply',hf]
  funext n; simp [fwdDiff]

private theorem promote {d e : ℕ} {f : Seq} (le : d≤e) (hf : degreeLE d f) :
    degreeLE e f := by
  induction e,le using Nat.le_induction with
  | base => exact hf
  | succ _ _ ih => exact raised ih

private theorem add_degree {d : ℕ} {f g : Seq} (hf : degreeLE d f) (hg : degreeLE d g) :
    degreeLE d (f+g) := by
  unfold degreeLE at *
  rw [fwdDiff_iter_add,hf,hg,zero_add]

private theorem sum_degree {ι : Type*} (s : Finset ι) (f : ι → Seq) (d : ℕ)
    (valid : ∀ i ∈ s, degreeLE d (f i)) : degreeLE d (∑ i ∈ s,f i) := by
  unfold degreeLE
  rw [fwdDiff_iter_finset_sum]
  exact Finset.sum_eq_zero valid

private theorem smul_degree {d : ℕ} {f : Seq} (c : ℚ) (hf : degreeLE d f) :
    degreeLE d (c • f) := by
  unfold degreeLE
  rw [fwdDiff_iter_const_smul, hf, smul_zero]

private theorem difference_iff (d : ℕ) (f : Seq) :
    degreeLE (d+1) f ↔ degreeLE d (fwdDiff 1 f) := by
  simp only [degreeLE,Function.iterate_succ_apply (fwdDiff 1) (d+1)]

private theorem shift_degree {d : ℕ} {f : Seq} (hf : degreeLE d f) :
    degreeLE d (fun n => f (n+1)) := by
  induction d generalizing f with
  | zero =>
    change fwdDiff 1 f = (0:Seq) at hf
    change fwdDiff 1 (fun n => f (n+1)) = (0:Seq)
    exact funext fun n => congrFun hf (n+1)
  | succ d ih =>
    rw [difference_iff] at hf ⊢
    exact ih hf

/-- The product of two sequences of bounded difference degree has the sum of the degree bounds. -/
theorem mul_degree (i j : ℕ) (f g : Seq) (hf : degreeLE i f) (hg : degreeLE j g) :
    degreeLE (i+j) (f*g) := by
  cases i with
  | zero =>
    rw [zero_add]
    have constant : ∀ n, f n = f 0 := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih =>
        have h := congrFun hf n
        change f (n+1)-f n=0 at h
        linarith
    have same : f*g=f 0 • g := funext fun n => by
      change f n*g n=f 0*g n
      rw [constant n]
    rw [same]; exact smul_degree _ hg
  | succ i =>
    cases j with
    | zero =>
      rw [mul_comm, Nat.add_comm]
      exact mul_degree 0 (i+1) g f hg hf
    | succ j =>
      rw [show i+1+(j+1)=(i+j+1)+1 by omega,difference_iff]
      have product : fwdDiff 1 (f*g) =
          fwdDiff 1 f * (fun n => g (n+1)) + f * fwdDiff 1 g := by
        funext n
        simp only [fwdDiff,Pi.mul_apply,Pi.add_apply]
        ring
      rw [product]
      apply add_degree
      · have step := mul_degree i (j+1) _ _ ((difference_iff _ _).mp hf) (shift_degree hg)
        exact (show i+(j+1)=i+j+1 by omega) ▸ step
      · have step := mul_degree (i+1) j _ _ hf ((difference_iff _ _).mp hg)
        exact (show i+1+j=i+j+1 by omega) ▸ step
termination_by (i+j,i)
decreasing_by all_goals simp_wf; all_goals omega

/-- The unordered root choices for a pair of positive child counts. -/
def splitTerm (A : ℕ → Seq) (a b : ℕ) : Seq :=
  if digitTotal a + digitTotal b + min a b = digitTotal (a+b) then
    if a=b then (1/2 : ℚ) • (A a*A b + A a) else A a*A b
  else 0

/-- Advancing the skeleton height retains one-sided placements. The remaining
terms select an unordered pair of nonempty, optimal child placements. -/
def CountLaw (A : ℕ → Seq) : Prop :=
  A 1 = (fun _ => 1) ∧ ∀ s, 2≤s → fwdDiff 1 (A s) =
      ∑ i ∈ range (s/2), splitTerm A (i+1) (s-(i+1))

theorem count_degree {A : ℕ → Seq} (law : CountLaw A) (s : ℕ) (hs : 1≤s) :
    degreeLE (s-1) (A s) := by
  induction s using Nat.strong_induction_on with
  | h s ih =>
    by_cases one : s=1
    · subst s; rw [law.1]; exact value_const 1
    have two : 2≤s := by omega
    rw [show s-1=(s-2)+1 by omega,difference_iff,law.2 s two]
    apply sum_degree
    intro i h
    have bound := Finset.mem_range.mp h
    have a := ih (i+1) (by omega) (by omega)
    have b := ih (s-(i+1)) (by omega) (by omega)
    have prod := mul_degree _ _ _ _ a b
    have total : (i+1)-1+(s-(i+1)-1)=s-2 := by omega
    rw [total] at prod
    unfold splitTerm
    split_ifs
    · exact smul_degree _ (add_degree prod (promote (by omega) a))
    · exact prod
    · exact promote (Nat.zero_le _) (value_const 0)

/-- The j-th coefficient uses only skeletons at heights 0 through j. -/
def coefficient (f : Seq) (j : ℕ) : ℚ :=
  ∑ i ∈ range (j+1), ((-1:ℤ)^(j-i) * j.choose i) • f i

theorem coefficient_eq (f : Seq) (j : ℕ) :
    coefficient f j = ((fwdDiff (1:ℕ))^[j] f) 0 := by
  rw [fwdDiff_iter_eq_sum_shift]
  simp [coefficient]

theorem coefficient_zero_of_order {A : ℕ → Seq} (law : CountLaw A) {s j : ℕ}
    (hs : 1≤s) (hj : s≤j) : coefficient (A s) j = 0 := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [coefficient_eq,Nat.add_comm,Function.iterate_add_apply]
  have deg := count_degree law s hs
  unfold degreeLE at deg
  rw [show s-1+1=s by omega] at deg
  rw [deg]
  have z : (fwdDiff (1:ℕ))^[r] (0:Seq)=0 := by
    clear hj
    induction r with
    | zero => rfl
    | succ i ih => rw [Function.iterate_succ_apply',ih]; funext n; simp [fwdDiff]
  rw [z]; rfl

/-- Exact binomial interpolation at every height, even below the degree. -/
theorem count_closed {A : ℕ → Seq} (law : CountLaw A) (s h : ℕ) (hs : 1≤s) :
    A s h = ∑ j ∈ range s, h.choose j • coefficient (A s) j := by
  have newton := shift_eq_sum_fwdDiff_iter (1:ℕ) (A s) h 0
  simp only [smul_eq_mul,mul_one,zero_add] at newton
  rw [newton]
  simp_rw [←coefficient_eq]
  by_cases le : h+1≤s
  · apply Finset.sum_subset_zero_on_sdiff (Finset.range_mono le)
    · intro j hj
      simp only [Finset.mem_sdiff,Finset.mem_range] at hj
      simp [Nat.choose_eq_zero_of_lt (by omega : h<j)]
    · simp
  · symm
    apply Finset.sum_subset_zero_on_sdiff (Finset.range_mono (by omega : s≤h+1))
    · intro j hj
      simp only [Finset.mem_sdiff,Finset.mem_range] at hj
      simp [coefficient_zero_of_order law hs (show s≤j by omega)]
    · simp

end CollessCounts
