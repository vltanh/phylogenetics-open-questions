module
public import PathAdequacy.Models
public import PathAdequacy.Validity
public import PathAdequacy.Prefix
import Mathlib.Tactic
@[expose] public noncomputable section
namespace PathAdequacy
open Finset
open scoped Classical

variable {n m : ℕ}

theorem union_bound (X I : Type) [Fintype X] [Fintype I] (p : X → ℝ) (hp : ∀ x, 0 ≤ p x)
    (bad : I → X → Prop) (target : X → Prop)
    (cover : ∀ x, target x → ∃ i, bad i x) (r : I → ℝ)
    (test : ∀ i, (∑ x, if bad i x then p x else 0) ≤ r i) :
    (∑ x, if target x then p x else 0) ≤ ∑ i, r i := by
  apply le_trans _ (sum_le_sum fun i _ => test i)
  rw [sum_comm]
  apply sum_le_sum
  intro x _
  have nn (i : I) (_ : i ∈ univ) : (0 : ℝ) ≤ if bad i x then p x else 0 :=
    ite_nonneg (hp x) le_rfl
  split
  next h =>
    obtain ⟨i,hi⟩ := cover x h
    simpa only [hi,ite_true] using single_le_sum nn (mem_univ i)
  exact sum_nonneg nn

theorem strata (X I : Type) [Fintype X] [Fintype I] (p : X → ℝ) (α : ℝ) (bad : X → Prop)
    (w : I → X → ℝ) (split : ∀ x, (∑ i, w i x) = 1)
    (each : ∀ i, (∑ x, if bad x then p x * w i x else 0) ≤ α * ∑ x, p x * w i x) :
    (∑ x, if bad x then p x else 0) ≤ α * ∑ x, p x := by
  have h := sum_le_sum (s := univ) fun i _ => each i
  rw [sum_comm,← mul_sum,sum_comm (f := fun i x => p x * w i x)] at h
  simpa only [← ite_sum_zero,← mul_sum,split,mul_one] using h

theorem ordered_test (P : Mat n) (path : PathLimit P) (v : Fin n → ℝ) (hv : ∀ i, 0 ≤ v i)
    (L R N l : Fin n → ℕ) (c : Fin n → ℝ)
    (count : ∀ j, (N j : ℝ) = L j + (R j:ℝ) + 2*c j)
    (lo : ∀ j, 0 ≤ c j + l j) (least : ∀ j, 0 < l j → (l j:ℝ) < 1-c j)
    (range : ∀ j, l j ≤ min (L j) (R j)) (b : Fin n → ℕ → ℝ)
    (pos : ∀ j, ∀ k ∈ Icc (l j) (min (L j) (R j)), 0 < b j k)
    (recurrence : ∀ j k, l j ≤ k → k < min (L j) (R j) →
       b j (k+1) * (2 * (k+1:ℝ) * (c j+k+1)) = b j k * ((L j-k:ℝ)*(R j-k:ℝ)))
    (s α : ℝ) (hs : 1 ≤ s) (ha : 0 ≤ α) (lt : α < 1) (test : Sample n m → ℝ) :
    let H (x : Sample n m) : ℝ :=
      if ∀ j, before j x = L j ∧ after j x = R j ∧ occupies j x = N j then 1 else 0
    let g := fun j => normTilt (Icc (l j) (min (L j) (R j))) (b j) s
    let E (x : Sample n m) := ∏ j, g j (tally (span j) x)
    let p (x : Sample n m) := productLaw (edge (joint P v)) x * H x
    (∀ x, H x ≠ 0 → min 1 (1 / E x) ≤ test x) →
      (∑ x, if test x ≤ α then p x else 0) ≤ α * ∑ x, p x := by
  intro H g E p worst
  obtain ⟨_,_,nn,localB⟩ := pair_bound P path v hv
  have hn (x) : 0 ≤ H x := ite_nonneg zero_le_one le_rfl
  have pn (x) : 0 ≤ p x := mul_nonneg (prod_nonneg fun i _ => nn _) (hn x)
  have inv (j) : preserves j H := by
    intro i r x a d
    unfold H
    simp only [(same_margins j i r x a d _).1,(same_margins j i r x a d _).2.1,
      (same_margins j i r x a d _).2.2]
  have marg (j x) (ne : H x ≠ 0) : before j x = L j ∧ after j x = R j ∧
      (occupies j x : ℝ) = L j + (R j:ℝ) + 2*c j := by
    unfold H at ne
    split at ne
    next h => exact ⟨(h j).1,(h j).2.1,by rw [(h j).2.2,count]⟩
    contradiction
  have low (j x) (ne : H x ≠ 0) : l j ≤ tally (span j) x := by
    obtain ⟨u,t,h⟩ := marg j x ne
    rw [← u,← t,before,after,occupies] at h
    push_cast at h
    by_contra! bad
    have le : (tally (span j) x : ℝ) + 1 ≤ l j := by exact_mod_cast bad
    linarith [least j (by omega),Nat.cast_nonneg (α := ℝ) (tally (loopAt j) x)]
  have nonempty (j) := nonempty_Icc.mpr (range j)
  have ok (j) := tilt_valid _ _ _ (nonempty j) (pos j) hs
  have ge (x) : 0 < E x := by
    have ps := zero_lt_one.trans_le hs
    apply prod_pos
    intro j _
    exact mul_pos (pow_pos ps _) (div_pos (sum_pos (pos j) (nonempty j))
      (sum_pos (fun i hi => mul_pos (pos j i hi) (pow_pos ps i)) (nonempty j)))
  have valid : (∑ x, p x * E x) ≤ ∑ x, p x :=
    within_stratum _ nn localB H hn inv L R l c marg lo low b g pos recurrence
      (fun j => (ok j).1) (fun j => (ok j).2.1) (fun j => (ok j).2.2.le)
  let T := fun x => if H x = 0 then 1 else test x
  apply le_trans _ (markov _ p E pn (fun x => (ge x).le) valid α ha lt T
    (fun x => by unfold T; split; exact min_le_left _ _; exact worst _ ‹_›) ge)
  apply sum_le_sum
  intro x _
  by_cases e : H x = 0
  · simp [p,e]
  simp [T,e]

end PathAdequacy
