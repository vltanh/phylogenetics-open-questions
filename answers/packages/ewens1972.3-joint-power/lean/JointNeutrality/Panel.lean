module
public import JointNeutrality.Comparisons
import Mathlib.Tactic
@[expose] public noncomputable section
namespace JointNeutrality
open Finset
open scoped Classical

variable {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I]

theorem monotone_score (p s f : X → ℝ) (hp : law p) (c : ℝ)
    (hf : threshold s f c) (w : ℝ → ℝ) (pos : 0 ≤ w c) (inc : Monotone w)
    (g : X → ℝ) (hg : rule g) (size : mean p g ≤ mean p f) :
    mean (fun x => w (s x) * p x) g ≤ mean (fun x => w (s x) * p x) f := by
  apply best_score p _ s f c (w c) pos hf _ g hg size
  intro x
  exact ⟨or_iff_not_imp_left.mpr fun h =>
    mul_le_mul_of_nonneg_right (inc (le_of_not_gt h)) (hp.1 x),
    or_iff_not_imp_left.mpr fun h =>
    mul_le_mul_of_nonneg_right (inc (le_of_not_gt h)) (hp.1 x)⟩

theorem matched (p s : I → X → ℝ) (hp : ∀ i, law (p i))
    (α : ℝ) (ha : 0 < α) (hb : α < 1) :
    ∃ c r : I → ℝ, (∀ i, threshold (s i) (test (s i) (c i) (r i)) (c i)) ∧
      (∀ i, mean (p i) (test (s i) (c i) (r i)) = α) ∧
      ∀ a : I → ℝ, law a → mean a (fun i => mean (p i) (test (s i) (c i) (r i))) = α := by
  choose c r _ score size using fun i => calibrate (p i) (s i) (hp i) α ha hb
  refine ⟨c,r,score,size,fun a h => ?_⟩
  change (∑ i, a i * mean (p i) (test (s i) (c i) (r i))) = α
  simp only [size, ← sum_mul, h.2, one_mul]

theorem conditional_gain (q : I → X → ℝ) (a : I → ℝ) (ha : law a)
    (f g : I → X → ℝ) (ge : ∀ i, mean (q i) (g i) ≤ mean (q i) (f i))
    (i : I) (hi : 0 < a i) (localGain : mean (q i) (g i) < mean (q i) (f i)) :
    mean a (fun j => mean (q j) (g j)) < mean a (fun j => mean (q j) (f j)) := by
  exact sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_left (ge j) (ha.1 j))
    ⟨i,mem_univ _,mul_lt_mul_of_pos_left localGain hi⟩

omit [Fintype Y] in
theorem separation (p q s : X → ℝ) (hp : law p) (ratio : ∀ x, q x = s x * p x)
    (stat : X → Y) (x y : X) (same : stat x = stat y)
    (px : 0 < p x) (py : 0 < p y) (lo : 0 ≤ s y) (gap : s y < s x) :
    ∃ f, rule f ∧ 0 < mean p f ∧ mean p f < 1 ∧
      ∀ b : Y → ℝ, rule (b ∘ stat) → mean p (b ∘ stat) ≤ mean p f →
        mean q (b ∘ stat) < mean q f := by
  let c := (s y + s x)/2
  let f := fun i => if c < s i then (1:ℝ) else 0
  have cx : c < s x := by unfold c; linarith
  have yc : s y < c := by unfold c; linarith
  have ok : rule f := by
    intro i
    unfold f
    split <;> constructor <;> norm_num
  refine ⟨f,ok,sum_pos' (fun i _ => mul_nonneg (hp.1 i) (ok i).1)
    ⟨x,mem_univ _, by simpa [f,cx] using px⟩, ?_, ?_⟩
  · rw [← hp.2]
    exact sum_lt_sum (fun i _ => mul_le_of_le_one_right (hp.1 i) (ok i).2)
      ⟨y, mem_univ _, by simpa [f,yc.not_gt] using py⟩
  · intro b hg size
    apply crossing p q f c (lo.trans yc.le) ok stat b hg size _ _ x y same
    · rw [ratio]
      exact mul_lt_mul_of_pos_right cx px
    · rw [ratio]
      exact mul_lt_mul_of_pos_right yc py
    · intro i h
      rw [ratio] at h
      exact ite_eq_left (lt_of_mul_lt_mul_right h (hp.1 i))
    · intro i h
      rw [ratio] at h
      exact ite_eq_right (not_lt.mpr (lt_of_mul_lt_mul_right h (hp.1 i)).le)

end JointNeutrality
