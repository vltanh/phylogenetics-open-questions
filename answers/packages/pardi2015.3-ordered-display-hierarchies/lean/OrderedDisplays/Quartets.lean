module

public import OrderedDisplays.Signs
public import OrderedDisplays.Sites
public import OrderedDisplays.S10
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

variable (A B : Tripod)

lemma split_score {i j k : Arm} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    bMoment j (A.column i) * aMoment i k (A.column i) <
      bMoment i (A.column i) * aMoment j k (A.column i) := by
  rw [A.b_moment,A.b_moment,A.a_moment _ _ _ hik,A.a_moment _ _ _ hjk]
  simp only [hij.symm,ite_false,ite_true,mul_one]
  have hi := (A.innerOpen i).1
  have hj := (A.innerOpen j).1
  have hk := (A.innerOpen k).1
  have hu := (A.outerOpen i).1
  have hv := (A.outerOpen j).1
  have hw := (A.outerOpen k).1
  have ht := (A.tipOpen i).1
  have h : 0 < A.outer i * A.tip i * (A.outer j * A.outer k * (A.inner j * A.inner k)) :=
    by positivity
  have lt := mul_lt_of_lt_one_left h (pow_lt_one₀ hi.le (A.innerOpen i).2 (n := 2) (by decide))
  convert lt using 1
  ring

theorem distinct {i j : Arm} (hij : i ≠ j) : A.column i ≠ B.column j := by
  obtain ⟨k,hik,hjk⟩ : ∃ k : Arm, i ≠ k ∧ j ≠ k := by
    fin_cases i <;> fin_cases j <;> first | exact (hij rfl).elim | decide
  intro h
  have a := A.split_score hij hik hjk
  have b := B.split_score hij.symm hjk hik
  rw [h] at a
  exact a.not_ge b.le

def d (i : Arm) := 1 - (A.inner i)^2

def scale := 1 + ∑ i, (A.inner i)^2 / A.d i

lemma d_pos (i : Arm) : 0 < A.d i :=
  sub_pos.mpr (pow_lt_one₀ (A.innerOpen i).1.le (A.innerOpen i).2 (by decide))

lemma scale_pos : 0 < A.scale := by
  exact add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg
    fun i _ => div_nonneg (sq_nonneg _) (A.d_pos i).le)

def score (i : Arm) (x : Pattern) : ℝ := sign x.1 * sign (x.2 i) / A.outer i

def aggregate (x : Pattern) : ℝ := ∑ i, (A.inner i / A.d i) * A.score i x

def inverse : Matrix Arm Pattern ℝ := fun i x =>
  (A.score i x - (A.inner i / A.scale) * A.aggregate x) / (A.d i * A.tip i)

lemma sum_over (f : Pattern → ℝ) (a : ℝ) : (∑ x, f x) / a = ∑ x, f x / a := by
  simp only [div_eq_mul_inv,Finset.sum_mul]

lemma score_column (i j : Arm) :
    (∑ x, A.score i x * A.column j x) =
      A.tip j * ((if i = j then A.d i else 0) + A.inner i * A.inner j) := by
  have eq : (∑ x, A.score i x * A.column j x) =
      bMoment i (A.column j) / A.outer i := by
    simp only [bMoment,sum_over,score]
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [eq,A.b_moment]
  have hu := (A.outerOpen i).1
  by_cases h : i = j
  · subst j
    simp only [ite_true,d]
    field_simp
    ring
  · simp only [h,ite_false,zero_add]
    field_simp

lemma aggregate_column (j : Arm) :
    (∑ x, A.aggregate x * A.column j x) = A.tip j * A.inner j * A.scale := by
  unfold aggregate
  simp only [Finset.sum_mul,mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum,A.score_column]
  have aux i : A.inner i / A.d i * (A.tip j *
      ((if i = j then A.d i else 0) + A.inner i * A.inner j)) =
      (if i = j then A.tip j * A.inner i else 0) +
        A.tip j * A.inner j * (A.inner i^2 / A.d i) := by
    have hd := A.d_pos i
    split <;> field_simp
    ring
  simp only [aux,Finset.sum_add_distrib,Fintype.sum_ite_eq',← Finset.mul_sum]
  unfold scale
  ring

theorem full_rank : A.inverse * A.emissions = 1 := by
  ext i j
  rw [Matrix.mul_apply,Matrix.one_apply]
  have eq : ∀ x, A.inverse i x * A.emissions x j =
      (A.score i x * A.column j x - A.inner i / A.scale *
       (A.aggregate x * A.column j x))/(A.d i*A.tip i) := by
    intro x
    unfold inverse emissions
    ring
  simp only [eq,← sum_over,Finset.sum_sub_distrib,← Finset.mul_sum,
    A.score_column,A.aggregate_column]
  have h := A.scale_pos
  have hd := A.d_pos i
  have ht := (A.tipOpen i).1
  by_cases he : i = j
  · subst j
    simp only [ite_true]
    field_simp
    ring
  · simp only [he,ite_false,zero_add]
    field_simp
    ring

/-- The rooted attachment order is distinguished even if the edge lengths differ. -/
theorem figure_sites (p q r s u v w z : ℝ) (ha : Switch p r) (hb : Switch q s)
    (hc : Switch u w) (hd : Switch v z) :
    ∃ word : List Pattern, word.length < 8 ∧
      siteLaw (A.first p q r s) word ≠ siteLaw (B.second u v w z) word := by
  classical
  have valid₁ : Valid (A.first p q r s) := by
    unfold first
    constructor
    · simp [labels,A.distinct A (i := 0) (j := 2) (by decide),
        A.distinct A (i := 0) (j := 1) (by decide),A.distinct A (i := 2) (j := 1) (by decide)]
    · simp only [Parameters]
      exact ⟨ha.1,ha.2.1,ha.2.2.1,ha.2.2.2.1,ha.2.2.2.2.1,ha.2.2.2.2.2,trivial,
        hb.1,hb.2.1,hb.2.2.1,hb.2.2.2.1,hb.2.2.2.2.1,hb.2.2.2.2.2,trivial,trivial⟩
  have valid₂ : Valid (B.second u v w z) := by
    unfold second
    constructor
    · simp [labels,B.distinct B (i := 0) (j := 2) (by decide),
        B.distinct B (i := 0) (j := 1) (by decide),B.distinct B (i := 2) (j := 1) (by decide)]
    · simp only [Parameters]
      exact ⟨hc.1,hc.2.1,hc.2.2.1,hc.2.2.2.1,hc.2.2.2.2.1,hc.2.2.2.2.2,
        ⟨hd.1,hd.2.1,hd.2.2.1,hd.2.2.2.1,hd.2.2.2.2.1,hd.2.2.2.2.2,trivial,trivial⟩,trivial⟩
  by_contra h
  have h' : Same (A.first p q r s) (B.second u v w z) := by
    apply bounded_site_reconstruction _ _ valid₁ valid₂ _ _ 3
      (by simp [first,labels]) (by simp [second,labels])
    · exact fun x hx => Classical.byContradiction fun hn => h ⟨x,hx,hn⟩
    · simp only [first,labels,List.mem_append,List.mem_singleton]
      rintro _ (rfl|rfl|rfl) <;> apply distribution
    · simp only [second,labels,List.mem_append,List.mem_singleton]
      rintro _ ((rfl|rfl)|rfl) <;> apply distribution
  have hne : A.column 0 ≠ B.column 1 := A.distinct B (by decide)
  unfold first second at h'
  cases h' with
  | keep _ _ h₁ _ => cases h₁
  | swap _ _ h₁ _ =>
    generalize A.column 0 = x at h₁ hne
    generalize B.column 1 = y at h₁ hne
    cases h₁
    exact hne rfl

end Quartet.Tripod

namespace Quartet.Tripod

theorem pair_separation (A : Tripod) (p q r s r' s' : ℝ)
    (h₁ : Valid (figS10First p q r s))
    (h₂ : Valid (figS10Second (1-(1-p)*(1-q)) (p/(1-(1-p)*(1-q))) r' s')) :
    let t := figS10First p q r s
    let u := figS10Second (1-(1-p)*(1-q)) (p/(1-(1-p)*(1-q))) r' s'
    A.siteJ t 1 ≠ A.siteJ u 1 ∨ A.siteJ t 2 ≠ A.siteJ u 2 := by
  let t := figS10First p q r s
  let u := figS10Second (1-(1-p)*(1-q)) (p/(1-(1-p)*(1-q))) r' s'
  have h := figure_S10_lag_separation p q r s r' s' h₁ h₂
  have mass : marginal 0 t = marginal 0 u := h.1 0
  have same (k : ℕ) (eq : A.siteJ t k = A.siteJ u k) : covariance t 0 k = covariance u 0 k := by
    have hj : displayedJ t k = displayedJ u k := by
      unfold siteJ at eq
      rw [← deconvolve_pair_law _ _ A.full_rank (displayedJ t k),eq,
          deconvolve_pair_law _ _ A.full_rank]
    unfold covariance
    rw [mass]
    exact congrArg (fun j : ℝ => j - marginal 0 u ^ 2)
      (congrArg (fun M : Matrix Arm Arm ℝ => M 0 0) hj)
  have cz : covariance t 0 0 = covariance u 0 0 := by
    have a : joint 0 0 0 t = marginal 0 t := by
      simp [t,figS10First,joint,switchJoint,marginal,leftMass]
    have b : joint 0 0 0 u = marginal 0 u := by
      simp [u,figS10Second,joint,switchJoint,marginal,leftMass]
    rw [covariance,covariance,a,b,mass]
  change A.siteJ t 1 ≠ A.siteJ u 1 ∨ A.siteJ t 2 ≠ A.siteJ u 2
  by_contra hn
  have h₁' := same 1 (Classical.byContradiction fun he => hn (.inl he))
  have h₂' := same 2 (Classical.byContradiction fun he => hn (.inr he))
  have eq : lagDet t 0 = lagDet u 0 := by rw [lagDet,lagDet,cz,h₁',h₂']
  exact h.2.2.ne (h.2.1.symm.trans eq)

end Quartet.Tripod

namespace Quartet.Tripod

theorem left_inverse (A : Tripod) : ∃ left : Matrix Arm Pattern ℝ, left * A.emissions = 1 :=
  ⟨A.inverse,A.full_rank⟩

lemma emission_pair {H : Type} [Fintype H] (P : Chain H) (k : ℕ)
    (f g : Arm → H → ℝ) (x y : Arm → ℝ) :
    P.pair k (fun s => ∑ i, x i * f i s) (fun t => ∑ j, y j * g j t) =
      ∑ j, (∑ i, x i * P.pair k (f i) (g j)) * y j := by
  have left (h : H → ℝ) : P.pair k (fun s => ∑ i, x i * f i s) h =
      ∑ i, x i * P.pair k (f i) h := by
    simp only [Chain.pair,Chain.mean,Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have right (h : H → ℝ) : P.pair k h (fun t => ∑ j, y j * g j t) =
      ∑ j, P.pair k h (g j) * y j := by
    simp only [Chain.pair,Chain.mean,Chain.advance,Finset.sum_mul,Finset.mul_sum]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun t _ => by ring
  rw [right]
  simp only [left]

theorem pair_formula (A : Tripod) (t : Hierarchy Arm) (ht : Valid t)
    (k : ℕ) (x y : Pattern) :
    A.siteJ t k x y =
      (experiment t).chain.pair k (fun h => A.column ((experiment t).output h) x)
        (fun h => A.column ((experiment t).output h) y) := by
  have eq (x : Pattern) : (fun h => A.column ((experiment t).output h) x) =
      (fun h => ∑ i, A.emissions x i * (experiment t).hit i h) := by
    funext h
    simp [Experiment.hit,atom,mul_ite,emissions]
  rw [eq x,eq y,emission_pair]
  simp only [siteJ,Matrix.mul_apply,Matrix.transpose_apply,displayedJ,joint_experiment ht]

end Quartet.Tripod

end OrderedDisplays
