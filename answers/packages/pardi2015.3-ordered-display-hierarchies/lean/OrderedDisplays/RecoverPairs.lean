module

public import OrderedDisplays.Observed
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

variable {A B : Tripod} {t u : Hierarchy Arm}

def isolates (A : Tripod) (i : Arm) (f : Pattern → ℝ) (a : ℝ) : Prop :=
  ∀ l, (∑ x, A.column l x * f x) = a * atom i l

lemma isolates_mean (ht : Valid t) {i : Arm} {f : Pattern → ℝ} {a : ℝ}
    (hi : A.isolates i f a) :
    (∑ x, A.singleLaw t x * f x) = a * marginal i t := by
  have e : readScore (A.emission t) f = fun s => a * (experiment t).hit i s := by
    funext s
    exact hi _
  unfold singleLaw observedLaw
  rw [mean_read _ _ (experiment_properties ht).1,e,← marginal_experiment ht]
  simp only [Chain.mean,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ac_rfl

lemma isolates_pair (ht : Valid t) (k : ℕ) {i j : Arm} {f g : Pattern → ℝ} {a b : ℝ}
    (hi : A.isolates i f a) (hj : A.isolates j g b) :
    (∑ x, (∑ y, A.siteJ t k x y * g y) * f x) = a*b*joint k i j t := by
  have e : readScore (A.emission t) f = fun s => a * (experiment t).hit i s := by
    funext s
    exact hi _
  have d : readScore (A.emission t) g = fun s => b * (experiment t).hit j s := by
    funext s
    exact hj _
  simp only [A.pair_formula t ht]
  refine (pair_read (experiment t).chain (A.emission t) k f g).trans ?_
  rw [e,d,← joint_experiment ht]
  simp only [Chain.pair,Chain.mean,Chain.advance,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ac_rfl

lemma common_isolator (ht : Valid t) (hu : Valid u) (h : A.singleLaw t = B.singleLaw u)
    (i : Arm) :
    ∃ (f : Pattern → ℝ) (a b : ℝ), 0 < a ∧ 0 < b ∧ A.isolates i f a ∧ B.isolates i f b := by
  obtain ⟨j,k,hij,hik,hjk⟩ : ∃ j k : Arm, i ≠ j ∧ i ≠ k ∧ j ≠ k := by
    revert i
    decide
  refine ⟨contrast (A.singleLaw t) i j k,A.amp i j k,B.amp i j k,
    A.amp_pos hij hik hjk,B.amp_pos hij hik hjk,A.contrast_mean _ (A.first_moment ht) hij hik hjk,?_⟩
  rw [h]
  exact B.contrast_mean _ (B.first_moment hu) hij hik hjk

lemma read_cross (ht : Valid t) (hu : Valid u) (h : A.singleLaw t = B.singleLaw u)
    {k : ℕ} (hk : A.siteJ t k = B.siteJ u k) (i j : Arm) :
    normalizedCross t i j k = normalizedCross u i j k := by
  obtain ⟨f,a,b,ha,hb,fa,fb⟩ := common_isolator ht hu h i
  obtain ⟨g,c,d,hc,hd,gc,gd⟩ := common_isolator ht hu h j
  have eq₁ := isolates_mean ht fa
  have eq₂ := isolates_mean ht gc
  have eq₃ := isolates_pair ht k fa gc
  rw [h,isolates_mean hu fb] at eq₁
  rw [h,isolates_mean hu gd] at eq₂
  rw [hk,isolates_pair hu k fb gd] at eq₃
  have scale_eq (s : Hierarchy Arm) (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
      normalizedCross s i j k = (x*y*joint k i j s) /
        ((x*marginal i s)*(y*marginal j s)) := by
    rw [show x*marginal i s * (y*marginal j s) = x*y*(marginal i s*marginal j s) by ring]
    exact (mul_div_mul_left _ _ (mul_pos hx hy).ne').symm
  rw [scale_eq t a c ha hc,scale_eq u b d hb hd,eq₁,eq₂,eq₃]

lemma visible_pairs (ht : Valid t) (hu : Valid u)
    (h : ∀ w : List Pattern, w.length ≤ 3 → A.observedLaw t w = B.observedLaw u w) :
    ∀ k, k = 1 ∨ k = 2 → ∀ i j, normalizedCross t i j k = normalizedCross u i j k := by
  intro k hk
  apply read_cross ht hu (show A.singleLaw t = B.singleLaw u from funext fun x => h [x] (by simp))
  ext x y
  rcases hk with rfl|rfl
  · rw [← A.pair_entry ht,← B.pair_entry hu]
    exact h [x,y] (by simp)
  · rw [← A.pair_entry_two ht,← B.pair_entry_two hu]
    exact Finset.sum_congr rfl fun b _ => h [x,b,y] (by simp)

end Quartet.Tripod

end OrderedDisplays
