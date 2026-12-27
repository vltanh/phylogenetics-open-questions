module

public import OrderedDisplays.Signals
public import OrderedDisplays.Signs
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

@[expose] public section

noncomputable section

namespace OrderedDisplays

namespace Network

variable {X V W : Type} {N : Net X V} {M : Net X W}
  {u w : Node X} {a b : Arc X} {p q r : Route X} {i j : Key X} {x : X} {d : ℝ}

open Quartet

lemma attenuation_pos (d : ℝ) : 0 < attenuation d := Real.exp_pos _

lemma attenuation_lt {d : ℝ} (hd : 0 < d) : attenuation d < 1 := by
  rw [attenuation,Real.exp_lt_one_iff]
  linarith

lemma switch_mean (z : ℝ) (b : Bool) :
    (∑ f, spinMass z f * switched b f) = switchFactor b z := by
  cases b
  · simpa only [switched,Bool.false_eq_true,ite_false,mul_one,switchFactor] using spin_total z
  · exact spin_first z

lemma switch_mul (b c f : Bool) :
    switched b f * switched c f = switched (Bool.xor b c) f := by
  cases b <;> cases c <;> simp [switched,sign_mul_self]

lemma sign_symbol {z : ℝ} (h : z * z = 1) : sign (symbol z) = z := by
  have hz : z = 1 ∨ z = -1 := by
    rw [← sq] at h
    exact sq_eq_one_iff.mp h
  rcases hz with rfl|rfl <;> simp [sign,symbol]
  intro h'
  exact h'.symm

def corrRoot [Fintype X] [DecidableEq X] (e : Column X → ℝ) (x : X) :=
  ∑ a, e a * (sign a.1 * sign (a.2 x))

def corr [Fintype X] [DecidableEq X] (e : Column X → ℝ) (x y : X) :=
  ∑ a, e a * (sign (a.2 x) * sign (a.2 y))

namespace Net
variable [Fintype V]

lemma spin_sign (N : Net X V) (p : Route X) (f : V → Bool) :
    sign (symbol (N.spin p f)) = N.spin p f := by
  apply sign_symbol
  unfold spin
  rw [← Finset.prod_mul_distrib]
  simp only [switch_mul,Bool.xor_self]
  simp [switched]

lemma spin_pair (N : Net X V) (p q : Route X) (f : V → Bool) :
    N.spin p f * N.spin q f =
      ∏ v, switched (Bool.xor (active p (N.tag v)) (active q (N.tag v))) (f v) := by
  simp only [spin,← Finset.prod_mul_distrib,switch_mul]

variable [DecidableEq V]

lemma flip_moment (N : Net X V) (k : ℝ) (s : N.Space) (b : Bool) (f : V → Bool) :
    (∑ z : Flips V, N.weight k s z * (switched b z.2.1 * ∏ v, switched (f v) (z.2.2 v))) =
      switchFactor b k * ∏ v, switchFactor (f v) (N.edgeSignal s v) := by
  have h : (∑ t : V → Bool, (∏ v, spinMass (N.edgeSignal s v) (t v)) *
      ∏ v, switched (f v) (t v)) = ∏ v, switchFactor (f v) (N.edgeSignal s v) := by
    have hh := Fintype.prod_sum (fun v (b : Bool) => spinMass (N.edgeSignal s v) b * switched (f v) b)
    simp only [Finset.prod_mul_distrib,switch_mean] at hh
    exact hh.symm
  have aux (z : Flips V) :
      N.weight k s z * (switched b z.2.1 * ∏ v, switched (f v) (z.2.2 v)) =
        spinMass 0 z.1 * (spinMass k z.2.1 * switched b z.2.1) *
          ((∏ v, spinMass (N.edgeSignal s v) (z.2.2 v)) * ∏ v, switched (f v) (z.2.2 v)) := by
    unfold weight
    ring
  simp only [aux,Fintype.sum_prod_type,← Finset.mul_sum,← Finset.sum_mul,h,spin_total,
    switch_mean,one_mul]

variable [Fintype X] [DecidableEq X] {R : N.Space → X → Route X}

lemma pattern_expectation (N : Net X V) (R : N.Space → X → Route X) (k : ℝ) (s : N.Space)
    (f : Column X → ℝ) :
    (∑ a, N.emission k R s a * f a) = ∑ z, N.weight k s z * f (N.sample R s z) := by
  simp only [emission,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  simp [atom,mul_ite,ite_mul]

theorem emission_probability (h : N.Sound) (R : N.Space → X → Route X)
    {k : ℝ} (hk : 0 ≤ k) (hu : k < 1) (s : N.Space) : Distribution (N.emission k R s) := by
  obtain ⟨S⟩ := h.2.2.1
  constructor
  · intro a
    refine Finset.sum_nonneg fun z _ => mul_nonneg ?_ ?_
    · apply mul_nonneg (mul_nonneg (spin_nonneg le_rfl zero_lt_one _) (spin_nonneg hk hu _))
      apply Finset.prod_nonneg
      intro v _
      have ht := S.positive ((graph_at h v).mpr (experiment_mem (N.tree v) (s v)))
      exact spin_nonneg (attenuation_pos _).le (attenuation_lt ht) _
    · unfold atom
      split <;> simp
  · have eq := N.pattern_expectation R k s (fun _ => 1)
    have hm := N.flip_moment k s false (fun _ => false)
    simp only [switched,switchFactor,Bool.false_eq_true,ite_false,Finset.prod_const_one,mul_one] at hm
    simpa only [mul_one] using eq.trans (by simpa only [mul_one] using hm)

theorem reference_moment (h : N.Sound) (hr : N.Tracks R) (k : ℝ) (s : N.Space) (x : X) :
    corrRoot (N.emission k R s) x = k * attenuation (length (R s x)) := by
  unfold corrRoot
  rw [pattern_expectation,← path_product h (hr s x)]
  have ht := N.flip_moment k s true (fun v => active (R s x) (N.tag v))
  simp only [switchFactor,ite_true] at ht ⊢
  rw [← ht]
  refine Finset.sum_congr rfl fun z _ => ?_
  simp only [sample,sign_xor,spin_sign]
  change _ * (sign z.1 * sign z.2.1 * (sign z.1 * N.spin (R s x) z.2.2)) =
    _ * (sign z.2.1 * N.spin (R s x) z.2.2)
  rw [mul_mul_mul_comm (sign z.1) (sign z.2.1),sign_mul_self,one_mul]

theorem taxa_moment (h : N.Sound) (hr : N.Tracks R) (k : ℝ) (s : N.Space) (x y : X)
    (hs : r <:+ R s x) (he : ∀ u, passes r u ↔ passes (R s x) u ∧ passes (R s y) u) :
    corr (N.emission k R s) x y * attenuation (length r)^2 =
      attenuation (length (R s x)) * attenuation (length (R s y)) := by
  have hh := N.flip_moment k s false
    (fun v => Bool.xor (active (R s x) (N.tag v)) (active (R s y) (N.tag v)))
  simp only [Bool.false_eq_true,switched,switchFactor,ite_false,one_mul] at hh
  unfold corr
  rw [pattern_expectation,← overlap_product h (hr s x) (hr s y) hs he]
  congr 1
  simp only [switchFactor]
  rw [← hh]
  refine Finset.sum_congr rfl fun z _ => ?_
  simp only [sample,sign_xor,spin_sign]
  rw [mul_mul_mul_comm (sign z.1) (N.spin (R s x) z.2.2),sign_mul_self,one_mul,N.spin_pair]
  rfl

end Net

end Network

end OrderedDisplays
