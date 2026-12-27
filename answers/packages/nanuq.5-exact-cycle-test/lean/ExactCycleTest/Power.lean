module

public import ExactCycleTest.Tilt
public import ExactCycleTest.Calibration
public import ExactCycleTest.Search
public import ExactCycleTest.Distance
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

@[expose] public section

open scoped BigOperators
namespace ExactCycleTest

theorem mass_tilt_total (n : ℕ) (p : CF) (S : Finset Axis) (d : ℝ)
    (hp : simplex p) (hd : 0 ≤ d) : (∑ c ∈ grid n, mass n (tilt p S (2*d)) c) ≤ 1 := by
  rw [mass_expand]
  have h₀ := Finset.sum_nonneg (s := Finset.univ) (fun i _ => tilt_nonneg p S (2*d) hp i)
  exact pow_le_one₀ h₀ (tilt_total _ _ _ hp (by linarith))

theorem concentration (n : ℕ) (p : CF) (d : ℝ) (hn : 0 < n) (hp : simplex p) (hd : 0 < d) :
    lossTail n p d ≤ 6 * falloff n d := by
  let sets := ((Finset.univ : Finset Axis).powerset.erase ∅).erase Finset.univ
  let f (c : Cell) (S : Finset Axis) := mass n (tilt p S (2*d)) c * falloff n d
  have hf (c : Cell) (S : Finset Axis) : 0 ≤ f c S :=
    mul_nonneg (mass_nonneg _ _ _ (tilt_nonneg _ _ _ hp)) (Real.exp_pos _).le
  refine le_trans (b := ∑ c ∈ grid n, ∑ S ∈ sets, f c S) ?_ ?_
  · apply Finset.sum_le_sum
    intro c hc
    have he := empirical_simplex n (obs n c) hn (obs_total hc)
    split
    · rename_i h
      obtain ⟨S,hs⟩ := loss_subset _ p he hp
      have hm : S ∈ sets := by
        simp only [sets, Finset.mem_erase, Finset.mem_powerset, Finset.subset_univ, and_true]
        constructor
        · intro hu
          rw [hu, freq, freq, he.2, hp.2] at hs
          linarith
        · intro hz
          rw [hz, freq, freq, Finset.sum_empty, Finset.sum_empty] at hs
          linarith
      apply le_trans _ (Finset.single_le_sum (fun S _ => hf c S) hm)
      unfold f mass
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (tail_change _ _ hn (obs_total hc) _ S _ hp hd.le
        (h.trans_eq hs)) (Nat.cast_nonneg _)
    · exact Finset.sum_nonneg fun S _ => hf c S
  · rw [Finset.sum_comm]
    have hsum (S : Finset Axis) : (∑ c ∈ grid n, f c S) ≤ falloff n d := by
      unfold f
      rw [← Finset.sum_mul]
      exact mul_le_of_le_one_left (Real.exp_pos _).le (mass_tilt_total n p S d hp hd.le)
    have hc : sets.card = 6 := by decide
    refine le_trans (sets.sum_le_card_nsmul _ _ fun S _ => hsum S) ?_
    rw [hc]
    norm_num

theorem grid_card (n : ℕ) : (grid n).card = (n+2).choose 2 := by
  simp only [grid, Finset.card_sigma, Finset.card_range]
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Finset.sum_range_succ']
    simp only [Nat.add_sub_add_right, Nat.sub_zero, ih]
    rw [show n+1+2 = (n+2)+1 by omega, Nat.choose_succ_succ (n+2) 1, Nat.choose_one_right]
    exact Nat.add_comm _ _

theorem mass_bound (n : ℕ) (p : CF) (c : Cell) (hn : 0 < n) (hc : c ∈ grid n)
    (hp : simplex p) :
    mass n p c ≤ likelihood p (obs n c) / likelihood (empirical n (obs n c)) (obs n c) := by
  have he := empirical_simplex n (obs n c) hn (obs_total hc)
  have h : mass n (empirical n (obs n c)) c ≤ 1 :=
    (Finset.single_le_sum (s := grid n)
      (f := mass n (empirical n (obs n c)))
      (fun d _ => mass_nonneg _ _ _ he.1) hc).trans_eq (mass_total _ _ he)
  apply (le_div_iff₀ (empirical_pos n _ hn)).mpr
  unfold mass
  rw [mul_right_comm]
  exact mul_le_of_le_one_left (lik_nonneg _ _ hp.1) h

theorem pValue_ratio (a : ℝ) (n : ℕ) (y : Counts)
    (ha : 0 ≤ a) (ha' : a < 1) (hn : 0 < n) (hy : (∑ j, y j) = n) :
    pValue a n y ≤ ((n+2).choose 2 : ℝ) * ratio a n y := by
  obtain ⟨x, hx, he, _⟩ := pValue_attained a n y ha'.le
  rw [← he, ← tail_polynomial a _ x n 0 hn ha ha' hx.1 hx.2, trinomial_grid, ← grid_card,
    ← nsmul_eq_mul]
  apply Finset.sum_le_card_nsmul
  intro c hc
  split
  · rename_i h
    have hz := branch_simplex 0 (ha.trans hx.1) hx.2
    exact (mass_bound n _ c hn hc hz).trans
      (((ratio_lrt a n _ ha ha' hn (obs_total hc)).2 _ ⟨0, x, hx.1,hx.2,rfl⟩).trans h)
  · exact (ratio_positive a n y ha ha' hn hy).le

theorem pValue_distance (a : ℝ) (n : ℕ) (y : Counts) (d : ℝ)
    (ha : 0 ≤ a) (ha' : a < 1) (hn : 0 < n) (hy : (∑ j, y j) = n)
    (hd : 0 ≤ d) (ht : d ≤ distance a (empirical n y)) :
    pValue a n y ≤ ((n+2).choose 2 : ℝ) * falloff n d := by
  apply le_trans (pValue_ratio a n y ha ha' hn hy)
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  obtain ⟨p,hp,he⟩ := (ratio_lrt a n y ha ha' hn hy).1
  rw [he]
  have hs := (distance_minimizer a _ (empirical_simplex n y hn hy) ha ha'.le).2 p hp
  obtain ⟨i,x,hx,hx',rfl⟩ := hp
  exact pointwise_decay n y hn hy _ d (branch_simplex i (ha.trans hx) hx') hd (ht.trans hs)

theorem finite_power (a : ℝ) (n : ℕ) (p : CF) (α : ℝ)
    (ha : 0 ≤ a) (ha' : a < 1) (hn : 0 < n) (hp : simplex p)
    (hd : 0 < distance a p)
    (hα : ((n+2).choose 2 : ℝ) * falloff n (distance a p / 2) ≤ α) :
    1 - 6 * falloff n (distance a p / 2) ≤ rejectProb n p (pValue a n) α := by
  let d := distance a p / 2
  have hd' : 0 < d := half_pos hd
  have h : 1 ≤ rejectProb n p (pValue a n) α + lossTail n p d := by
    rw [← mass_total n p hp]
    unfold rejectProb lossTail
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro c hc
    have hm := mass_nonneg n p c hp.1
    by_cases hq : d ≤ lossL1 (empirical n (obs n c)) p
    · rw [ite_eq_left hq]
      split <;> linarith
    · have hd0 := distance_lower a p _ hp
        (empirical_simplex n (obs n c) hn (obs_total hc)) ha ha'.le
      have hs : lossL1 p (empirical n (obs n c)) = lossL1 (empirical n (obs n c)) p :=
        Finset.sum_congr rfl fun i _ => abs_sub_comm _ _
      have hd1 : d ≤ distance a (empirical n (obs n c)) := by
        rw [hs] at hd0
        unfold d at *
        linarith
      have ht := (pValue_distance a n _ d ha ha' hn (obs_total hc) hd'.le hd1).trans hα
      rw [ite_eq_left ht, ite_eq_right hq, add_zero]
  exact sub_le_iff_le_add.mpr (h.trans (add_le_add_right (concentration _ _ _ hn hp hd') _))

theorem robust_power {X : Type*} [Fintype X]
    (P : Law X) (n : ℕ) (p : CF) (Y Z : X → Counts)
    (a α t u ε η : ℝ) (bad : X → Bool)
    (ha : 0 ≤ a) (ha' : a < 1) (hn : 0 < n) (hp : simplex p)
    (hm : ∀ f : Counts → ℝ, (∑ x, f (Y x)*P.mass x) = randomized n p f)
    (he : (∑ x, if bad x then P.mass x else 0) ≤ η)
    (hz : ∀ x, bad x = false →
      (∑ i, Z x i) = n ∧ lossL1 (empirical n (Y x)) (empirical n (Z x)) ≤ ε)
    (ht : 0 < t) (hu : 0 ≤ u) (sep : t + u + ε ≤ distance a p)
    (hα : ((n+2).choose 2 : ℝ) * falloff n u ≤ α) :
    1 - η - 6 * falloff n t ≤
      ∑ x, if pValue a n (Z x) ≤ α then P.mass x else 0 := by
  let event (y : Counts) := if t ≤ lossL1 (empirical n y) p then (1:ℝ) else 0
  have rare : (∑ x, event (Y x)*P.mass x) ≤ 6 * falloff n t := by
    rw [hm]
    simpa [randomized,event,ite_mul,lossTail] using concentration n p t hn hp ht
  refine sub_le_iff_le_add.mpr (sub_le_iff_le_add.mpr ?_)
  refine le_trans ?_ (add_le_add (add_le_add le_rfl rare) he)
  rw [←Finset.sum_add_distrib,←Finset.sum_add_distrib,←P.total]
  refine Finset.sum_le_sum fun x _ => ?_
  have m := P.nonneg x
  by_cases hb : bad x = true
  · rw [ite_eq_left hb]
    apply le_add_of_nonneg_left
    apply add_nonneg
    · split <;> simp [m]
    · unfold event
      split <;> simp [m]
  · rw [ite_eq_right hb,add_zero]
    unfold event
    by_cases small : t ≤ lossL1 (empirical n (Y x)) p
    · rw [ite_eq_left small,one_mul]
      apply le_add_of_nonneg_left
      split <;> simp [m]
    · rw [ite_eq_right small]
      obtain ⟨h1,h2⟩ := hz x (by simpa using hb)
      have dist := distance_lower a p _ hp (empirical_simplex n _ hn h1) ha ha'.le
      have symm : lossL1 p (empirical n (Y x)) = lossL1 (empirical n (Y x)) p :=
        Finset.sum_congr rfl fun i _ => abs_sub_comm _ _
      have far : u ≤ distance a (empirical n (Z x)) := by
        linarith [loss_triangle p (empirical n (Y x)) (empirical n (Z x))]
      have h := (pValue_distance a n _ u ha ha' hn h1 hu far).trans hα
      rw [ite_eq_left h,zero_mul,add_zero]

end ExactCycleTest
