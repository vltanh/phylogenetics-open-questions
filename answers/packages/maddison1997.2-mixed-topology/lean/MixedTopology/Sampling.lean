module

public import MixedTopology.Defs

@[expose] public noncomputable section

namespace MixedTopology.Proof
open Finset

theorem race (q : ℝ) (p : ℕ) (hq : 0 < q) (hm : q ≤ 1) :
    0 ≤ stop q p ∧ 0 ≤ perPair q p ∧ stop q p + p * perPair q p = 1 := by
  have hn : 0 ≤ 1-q := by linarith
  have hx : 0 < q + (p:ℝ)*(1-q) := by positivity
  unfold stop perPair
  refine ⟨by positivity, by positivity, ?_⟩
  rw [← mul_div_assoc, ← add_div, div_self hx.ne']

theorem restricted_pair (q : ℝ) (p : ℕ) (hq : 0 < q) (hm : q ≤ 1) :
    stop q p + ((p:ℝ)-1)*perPair q p*q = q := by
  have hn : 0 ≤ 1-q := by linarith
  have hx : 0 < q + (p:ℝ)*(1-q) := by positivity
  unfold stop perPair
  field_simp
  ring

theorem pass_law {I J : Type*} [Fintype I] [Fintype J] (p : I → ℝ) (K : I → J → ℝ)
    (a : Law p) (b : ∀ i, Law (K i)) : Law (pass p K) := by
  unfold Law pass
  refine ⟨fun j => sum_nonneg fun i _ => mul_nonneg (a.1 i) ((b i).1 j), ?_⟩
  rw [sum_comm]
  simpa only [← mul_sum, fun i => (b i).2, mul_one] using a.2

theorem push_law {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J] (p : I → ℝ)
    (f : I → J) (a : Law p) : Law (push p f) := by
  unfold Law push
  refine ⟨?_,?_⟩
  · intro j
    apply sum_nonneg
    intro i _
    split
    · exact a.1 i
    · exact le_rfl
  · rw [sum_comm]
    simpa using a.2

theorem mix_law {I : Type*} [Fintype I] (p q : I → ℝ) (h : ℝ) (hp : Law p)
    (hq : Law q) (a : 0 ≤ h) (b : h ≤ 1) : Law (mix h p q) := by
  unfold Law mix
  refine ⟨fun i => add_nonneg (mul_nonneg (sub_nonneg.mpr b) (hp.1 i))
    (mul_nonneg a (hq.1 i)), ?_⟩
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, hp.2, hq.2]
  ring

theorem pair_normalization {I J : Type*} [Fintype I] [Fintype J]
    (p : I → ℝ) (q : J → ℝ) (hp : Law p) (hq : Law q) :
    Law (fun x : I × J => p x.1 * q x.2) := by
  refine ⟨fun i => mul_nonneg (hp.1 _) (hq.1 _),?_⟩
  rw [Fintype.sum_prod_type]
  simp only [← mul_sum, hq.2, mul_one, hp.2]

theorem duplicate_signal (d q : ℝ) (m : ℕ) (b : Bool) :
    (1-d)*concord q m b + d*(concord q m b/4 + 1/4) =
      1/3 + signal d q m b := by
  cases b <;> simp [concord, signal, amplitude] <;> ring

theorem three_way (d q : ℝ) (m : ℕ) :
    (1/3 + signal d q m true) + 2*(1/3 + signal d q m false) = 1 := by
  simp [signal, amplitude]
  ring

theorem amplitude_positive (d q : ℝ) (m : ℕ) (hd : d ≤ 1)
    (hq : 0 ≤ q) (hm : q < 1) (hp : 0 < m) : 0 < amplitude d q m := by
  exact mul_pos (by linarith) (sub_pos.mpr (pow_lt_one₀ hq hm hp.ne'))

theorem orientation (d q : ℝ) (m : ℕ) (b : Bool) (hd : d ≤ 1)
    (hq : 0 ≤ q) (hm : q < 1) (hp : 0 < m) :
    0 < signal d q m b ↔ b = true := by
  have ha := amplitude_positive d q m hd hq hm hp
  cases b <;> simp [signal] <;> linarith

end MixedTopology.Proof
