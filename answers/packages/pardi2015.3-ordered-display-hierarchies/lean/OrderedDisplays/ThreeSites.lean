module

public import OrderedDisplays.RecoverPairs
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

lemma switch_fork {L : Type} {a b : Hierarchy L} {p r : ℝ} (hp : Switch p r)
    (ha : Parameters a) (hb : Parameters b) : Parameters (.fork p r a b) :=
  ⟨hp.1,hp.2.1,hp.2.2.1,hp.2.2.2.1,hp.2.2.2.2.1,hp.2.2.2.2.2,ha,hb⟩

theorem sharp_separation (A B : Tripod) (p q r s u v w z : ℝ)
    (ha : Switch p r) (hb : Switch q s) (hc : Switch u w) (hd : Switch v z) :
    ∃ word : List Pattern, word.length ≤ 3 ∧
      siteLaw (A.first p q r s) word ≠ siteLaw (B.second u v w z) word := by
  have ht : Valid (figS10First p q r s) :=
    ⟨by simp [figS10First, labels], switch_fork ha trivial (switch_fork hb trivial trivial)⟩
  have hu : Valid (figS10Second u v w z) :=
    ⟨by simp [figS10Second, labels], switch_fork hc (switch_fork hd trivial trivial) trivial⟩
  by_contra hn
  have h : ∀ t : List Pattern, t.length ≤ 3 →
      A.observedLaw (figS10First p q r s) t = B.observedLaw (figS10Second u v w z) t := by
    intro t h
    rw [← A.first_law, ← B.second_law]
    exact Classical.byContradiction fun ne => hn ⟨t,h,ne⟩
  have observed := visible_pairs ht hu h
  simp only [figS10First,figS10Second] at ht hu observed
  have he := observed 1 (.inl rfl) 0 1
  rw [norm_split ht (by simp [labels]) (by simp [labels]),
      norm_split hu (by simp [labels]) (by simp [labels]),pow_one,pow_one] at he
  have eq : r = w := sub_right_inj.mp he
  have compare (k) (hk : k = 1 ∨ k = 2) :
      (1+(1-u)/u*w^k)*(1-z^k)=1-w^k := by
    have e := (observed k hk 0 2).symm
    rw [norm_split ht (by simp [labels]) (by simp [labels]),
      norm_L hu (by simp [labels]) (by simp [labels]),
      norm_split hu.left (by simp [labels]) (by simp [labels]),eq] at e
    exact e
  have h₁ := compare 1 (.inl rfl)
  simp only [pow_one] at h₁
  exact adjacent_colors (div_pos (sub_pos.mpr hc.2.1) hc.1)
    (abs_pos.mp hc.2.2.1) ((le_abs_self _).trans_lt hc.2.2.2.1) h₁ (compare 2 (.inr rfl))

theorem sharp_collision (A : Tripod) (word : List Pattern) (hw : word.length ≤ 2) :
    siteLaw (A.first (1/3) (1/2) (1/2) (3/5)) word =
    siteLaw (A.second (2/3) (1/2) (1/2) (3/5)) word := by
  obtain ⟨ht,hu,_,_,hm,hj,_⟩ := lag_one_collision
  rw [A.first_law,A.second_law]
  cases word with
  | nil =>
    simp only [observedLaw,Chain.law,Chain.likelihood,
      Chain.mean_one (experiment_properties ht).1,Chain.mean_one (experiment_properties hu).1]
  | cons x xs =>
    cases xs with
    | nil =>
      exact (A.single_entry ht x).trans ((Finset.sum_congr rfl fun i _ =>
        congrArg (A.column i x * ·) (hm i)).trans (A.single_entry hu x).symm)
    | cons y ys =>
      cases ys with
      | nil =>
        rw [A.pair_entry ht,A.pair_entry hu]
        have h : displayedJ (figS10First (1/3) (1/2) (1/2) (3/5)) 1 =
            displayedJ (figS10Second (2/3) (1/2) (1/2) (3/5)) 1 := by
          ext i j
          exact hj i j
        rw [siteJ,siteJ,h]
      | cons z zs => simp at hw

lemma perturb_product {x y u v e : ℝ}
    (hx : |x| ≤ 1) (hv : |v| ≤ 1) (hu : |u-x| ≤ e) (hy : |v-y| ≤ e) :
    |u*v - x*y| ≤ e+e := by
  rw [show u*v-x*y = (u-x)*v+x*(v-y) by ring]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) hv).trans hu
  · rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hx).trans hy

theorem determinant_error (x y z u v w e : ℝ)
    (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hv : |v| ≤ 1) (hw : |w| ≤ 1)
    (hx' : |u-x| ≤ e) (hy' : |v-y| ≤ e) (hz' : |w-z| ≤ e) :
    |(u*w-v^2)-(x*z-y^2)| ≤ 4*e := by
  rw [show u*w-v^2-(x*z-y^2) = (u*w-x*z)-(v*v-y*y) by ring]
  exact (abs_sub _ _).trans ((add_le_add (perturb_product hx hw hx' hz')
    (perturb_product hy hv hy' hy')).trans (by linarith))

end Quartet.Tripod

end OrderedDisplays
