module

public import OrderedDisplays.Shape
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace OrderedDisplays

variable {L : Type} {x y : L} {a b c d t : Hierarchy L} {p q r s : ℝ}

open Hierarchy

lemma adjacent_colors {a x y : ℝ} (ha : 0 < a) (hx : x ≠ 0) (hu : x < 1)
    (h₁ : (1 + a*x) * (1-y) = 1-x)
    (h₂ : (1 + a*x^2) * (1-y^2) = 1-x^2) : False := by
  have key : a*(1+a)*x^2*(1-x)^2 = 0 := by
    linear_combination
      (1+a*x^2)*((1+a*x)*y+(1+a)*x) * h₁ - (1+a*x)^2 * h₂
  have h : 0 < 1-x := sub_pos.mpr hu
  exact (show 0 < a*(1+a)*x^2*(1-x)^2 by positivity).ne' key

variable {m : ℕ}

/-- Positivity is needed only when undoing a common branch. -/
lemma Switch.factor_pos (h : Switch p r) (hm : Odd m)
    (hv : 1 < m ∨ 0 < p + (1-p)*r) (k : ℕ) (hk : k = m ∨ k = m*2) :
    0 < 1 + (1-p)/p * r^k := by
  rcases hk with rfl|rfl
  · have h₁ : 0 < p + (1-p)*r^k := by
      rcases lt_or_ge r 0 with hn|hn
      · have hu : r ≤ r^k := by
          have hk : 1 ≤ k := hm.pos
          rcases hk.eq_or_lt with h'|h'
          · simp [← h']
          · have ht := pow_lt_self_of_lt_one₀ h.2.2.1 h.2.2.2.1 h'
            rw [abs_of_neg hn] at ht
            linarith [hm.neg_pow r]
        rcases hv with hv|hv
        · have ht := pow_lt_self_of_lt_one₀ h.2.2.1 h.2.2.2.1 hv
          rw [abs_of_neg hn] at ht
          have hl : r < r^k := by linarith [hm.neg_pow r]
          exact lt_of_le_of_lt h.2.2.2.2.1 (add_lt_add_right
            (mul_lt_mul_of_pos_left hl h.flip.1) _)
        · exact lt_of_lt_of_le hv (add_le_add_right
            (mul_le_mul_of_nonneg_left hu h.flip.1.le) _)
      · exact add_pos_of_pos_of_nonneg h.1 (mul_nonneg h.flip.1.le (pow_nonneg hn _))
    have hp := h.1
    field_simp
    linarith
  · rw [pow_mul]
    exact add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg h.odds.le (sq_nonneg _))

lemma constant_from_cross {G : L → Prop} (a b : Hierarchy L)
    (h : ∀ i ∈ labels a, ∀ j ∈ labels b, G i ↔ G j) :
    ∀ i ∈ labels (fork p r a b), ∀ j ∈ labels (fork p r a b), G i ↔ G j := by
  obtain ⟨u,hu⟩ := labels_nonempty a
  obtain ⟨v,hv⟩ := labels_nonempty b
  intro i hi j hj
  rw [labels,List.mem_append] at hi hj
  rcases hi with hi|hi <;> rcases hj with hj|hj
  · exact (h i hi v hv).trans (h j hj v hv).symm
  · exact h i hi j hj
  · exact (h j hj i hi).symm
  · exact (h u hu i hi).symm.trans (h u hu j hj)

variable [DecidableEq L]

/-- Equality of the two lag colors on the first hierarchy's support. -/
structure Agreement (m : ℕ) (s t : Hierarchy L) : Prop where
  mass : ∀ i, marginal i s = marginal i t
  pair : ∀ i ∈ labels s, ∀ j ∈ labels s, i ≠ j →
    ∀ k : ℕ, k = m ∨ k = m*2 → normalizedCross s i j k = normalizedCross t i j k

lemma Agreement.mem {s t : Hierarchy L} (h : Agreement m s t) (hs : Valid s)
    (ht : Valid t) (i : L) : i ∈ labels s ↔ i ∈ labels t := by
  rw [support hs,support ht,h.mass]

lemma Agreement.flip_right {s : Hierarchy L} (h : Agreement m s (fork p r a b)) :
    Agreement m s (fork (1-p) r b a) := by
  constructor
  · intro i
    rw [marginal_flip,h.mass]
  · intro i hi j hj hn k hk
    rw [norm_flip,h.pair i hi j hj hn k hk]

lemma Agreement.flip_both (h : Agreement m (fork p r a b) (fork q s c d)) :
    Agreement m (fork (1-p) r b a) (fork (1-q) s d c) := by
  constructor
  · intro i
    rw [marginal_flip,marginal_flip,h.mass]
  · intro i hi j hj hn k hk
    have mem : ∀ x ∈ labels (fork (1-p) r b a), x ∈ labels (fork p r a b) := by
      simp [labels,or_comm]
    rw [norm_flip,norm_flip,h.pair i (mem i hi) j (mem j hj) hn k hk]

lemma diff_tag {x y : L} (ht : Valid (fork q s c d)) (hx : x ∈ labels (fork q s c d))
    (hy : y ∈ labels (fork q s c d)) (h : ¬ (x ∈ labels c ↔ y ∈ labels c)) (k : ℕ) :
    normalizedCross (fork q s c d) x y k = 1 - s^k := by
  rw [labels,List.mem_append] at hx hy
  rcases hx with hx|hx <;> rcases hy with hy|hy
  · exact False.elim (h (iff_of_true hx hy))
  · exact norm_split ht hx hy k
  · rw [← norm_flip]
    exact norm_split ht.flip hx hy k
  · exact False.elim (h (iff_of_false (ht.noL hx) (ht.noL hy)))

lemma root_eq (hm : Odd m) (hs : Valid (fork p r a b)) (ht : Valid (fork q s c d))
    (h : Agreement m (fork p r a b) (fork q s c d)) : r = s := by
  by_contra hn
  have mem := h.mem hs ht
  have cross : ∀ i ∈ labels a, ∀ j ∈ labels b, i ∈ labels c ↔ j ∈ labels c := by
    intro i hi j hj
    by_contra h'
    have eq := h.pair i (memL hi) j (memR hj) (hs.separate hi hj) m (.inl rfl)
    rw [norm_split hs hi hj, diff_tag ht ((mem i).mp (memL hi)) ((mem j).mp (memR hj)) h'] at eq
    exact hn (hm.strictMono_pow.injective (sub_right_inj.mp eq))
  obtain ⟨u,hu⟩ := labels_nonempty c
  obtain ⟨v,hv⟩ := labels_nonempty d
  have h' := constant_from_cross (G := fun i => i ∈ labels c) a b cross u
    ((mem _).mpr (memL hu)) v ((mem _).mpr (memR hv))
  exact ht.noL hv (h'.mp hu)

lemma child_constant (hm : Odd m) (hs : Valid (fork p r a b)) (ht : Valid (fork q r c d))
    (h : Agreement m (fork p r a b) (fork q r c d)) :
    ∀ i ∈ labels a, ∀ j ∈ labels a, i ∈ labels c ↔ j ∈ labels c := by
  cases a with
  | leaf i => simp [labels]
  | fork u v a₁ a₂ =>
    apply constant_from_cross
    intro i hi j hj
    by_contra h'
    have hx : i ∈ labels (fork u v a₁ a₂) := memL hi
    have hy : j ∈ labels (fork u v a₁ a₂) := memR hj
    have eq : ∀ k, k = m ∨ k = m*2 → (1 + (1-p)/p * r^k) * (1-v^k) = 1-r^k := by
      intro k hk
      have eq := h.pair i (memL hx) j (memL hy) (hs.left.separate hi hj) k hk
      rw [norm_L hs hx hy, norm_split hs.left hi hj,
        diff_tag ht ((h.mem hs ht _).mp (memL hx)) ((h.mem hs ht _).mp (memL hy)) h'] at eq
      exact eq
    have eq₂ := eq (m*2) (.inr rfl)
    rw [pow_mul,pow_mul] at eq₂
    have hr := pow_lt_one₀ hs.switch.2.2.1.le hs.switch.2.2.2.1 hm.pos.ne'
    rw [← abs_pow] at hr
    exact adjacent_colors hs.switch.odds (pow_ne_zero _ hs.switch.ne)
      (lt_of_le_of_lt (le_abs_self _) hr) (eq _ (.inl rfl)) eq₂

end OrderedDisplays
