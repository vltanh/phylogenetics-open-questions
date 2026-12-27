module
public import SiteFilter.Cross
@[expose] public noncomputable section
namespace SiteFilter
open Finset
open scoped Classical

variable {X : Type} [Fintype X]

theorem safe (b : ℝ) (b0 : 0 ≤ b) (b1 : b ≤ 1) (p : List X → X → ℝ)
    (law : ∀ s, Law (p s)) (bad : X → Bool)
    (limit : ∀ s, expect (p s) (fun x => if bad x then 1 else 0) ≤ b)
    (alert : List X → ℕ → Bool)
    (necessary : ∀ s h, alert s h = true → h ≤ hits bad s)
    (hs : List ℕ) (past : List X) :
    risk p alert hs past ≤ cross b hs (hits bad past) := by
  induction hs generalizing past with
  | nil => simp [risk,cross]
  | cons h hs ih =>
    rw [risk,cross]
    calc
      _ ≤ expect (p past) (fun x => nextValue (cross b hs) h (hits bad (x::past))) := by
        apply smaller (law past)
        intro x
        unfold nextValue
        split_ifs with y z
        · exact le_rfl
        · exact (z (necessary _ _ y)).elim
        · exact (ih _).trans (rangeCross b b0 b1 hs _).2
        exact ih _
      _ ≤ _ := by
        rw [stepMean _ (law past)]
        have m := nextMono (rangeCross b b0 b1 hs) (monotoneCross b b0 b1 hs) h
        nlinarith [mul_nonneg (sub_nonneg.mpr (limit past))
          (sub_nonneg.mpr (m (Nat.le_succ (hits bad past))))]

theorem sharp (b : ℝ) (p : List X → X → ℝ) (law : ∀ s, Law (p s))
    (bad : X → Bool) (full : ∀ s, expect (p s) (fun x => if bad x then 1 else 0) = b)
    (alert : List X → ℕ → Bool) (exactTest : ∀ s h, alert s h = true ↔ h ≤ hits bad s)
    (hs : List ℕ) (past : List X) :
    risk p alert hs past = cross b hs (hits bad past) := by
  induction hs generalizing past with
  | nil => simp [risk,cross]
  | cons h hs ih =>
    rw [risk,cross]
    conv_lhs =>
      arg 2
      ext x
      rw [ih,if_congr (exactTest _ _) rfl rfl]
    exact (stepMean _ (law past) bad past h (cross b hs)).trans (by rw [full])

theorem binaryWitness (b : ℝ) (b0 : 0 ≤ b) (b1 : b ≤ 1) (hs : List ℕ) :
    let p := fun (_ : List Bool) (z : Bool) => if z then b else 1-b
    (∀ s, Law (p s)) ∧
      risk p (fun s h => reject 0 (hits id s) 0 h) hs [] = cross b hs 0 ∧
      risk p (fun s h => win 0 (hits id s) 0 h) hs [] = cross b hs 0 := by
  intro p
  have law (s : List Bool) : Law (p s) := by
    constructor
    · intro x;unfold p;split <;> linarith
    simp [p]
  have full (s : List Bool) : expect (p s) (fun x => if id x then 1 else 0) = b := by
    simp [expect,p]
  exact ⟨law,sharp b p law id full _ (fun s h => (onlyFirst _ h).1) hs [],
    sharp b p law id full _ (fun s h => (onlyFirst _ h).2) hs []⟩

theorem simultaneous {I : Type} [Fintype I] (p : X → ℝ) (law : Law p)
    (fail : I → X → Bool) (excluded : X → Bool) (budget : I → ℝ) (α : ℝ)
    (cover : ∀ x, excluded x = true → ∃ i, fail i x = true)
    (per : ∀ i, expect p (fun x => if fail i x then 1 else 0) ≤ budget i)
    (total : ∑ i, budget i ≤ α) :
    expect p (fun x => if excluded x then 1 else 0) ≤ α := by
  apply le_trans _ ((sum_le_sum (fun i _ => per i)).trans total)
  unfold expect
  rw [sum_comm (s := (univ : Finset I))]
  apply sum_le_sum
  intro x _
  have n (i : I) : 0 ≤ p x * (if fail i x then 1 else 0) := by
    split <;> simp [law.pos]
  by_cases e : excluded x = true
  · obtain ⟨i,h⟩ := cover x e
    have z := single_le_sum (s := univ) (fun j _ => n j) (mem_univ i)
    simpa [e,h] using z
  simpa [e] using sum_nonneg (s := univ) (fun i _ => n i)

end SiteFilter
