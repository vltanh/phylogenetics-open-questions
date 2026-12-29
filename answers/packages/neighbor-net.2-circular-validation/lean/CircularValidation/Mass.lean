module

public import CircularValidation.Pattern

set_option autoImplicit false

@[expose] public section

namespace CircularValidation
noncomputable section
open Finset
open scoped Classical

variable {n : ℕ} {d o f : Distance n} {p q u v : Chord n} {x y a b c e : Fin n}
  {ε η : ℝ} {t : Quartet n} {w z : Chord n → ℝ}


def mark (f : Chord n → Prop) (p : Chord n) : ℝ := if f p then 1 else 0

def total (w : Chord n → ℝ) (f : Chord n → Prop) :=
  ∑ p ∈ chords n, w p * mark f p

lemma delta (t : Quartet n) (p : Chord n) :
    diagonal (splitDistance p) t - firstSum (splitDistance p) t =
        2 * (mark (ll t) p - mark (mm t) p) ∧
    diagonal (splitDistance p) t - thirdSum (splitDistance p) t =
        2 * (mark (rr t) p - mark (mm t) p) := by
  by_cases i : inside p t.a <;> by_cases j : inside p t.b <;>
    by_cases k : inside p t.c <;> by_cases l : inside p t.e <;>
    norm_num [firstSum,diagonal,thirdSum,mark,mm,ll,rr,side,splitDistance,← inside.eq_def,i,j,k,l]

lemma total_diff (w : Chord n → ℝ) (t : Quartet n) :
    diagonal (reconstruct w) t - firstSum (reconstruct w) t =
        2 * (total w (ll t) - total w (mm t)) ∧
    diagonal (reconstruct w) t - thirdSum (reconstruct w) t =
        2 * (total w (rr t) - total w (mm t)) := by
  simp only [firstSum,diagonal,thirdSum,reconstruct,total,← sum_add_distrib,← sum_sub_distrib,
    mul_sum]
  constructor
  · apply sum_congr rfl
    intro p _
    have g := (delta t p).1
    unfold firstSum diagonal at g
    linear_combination w p * g
  · apply sum_congr rfl
    intro p _
    have g := (delta t p).2
    unfold thirdSum diagonal at g
    linear_combination w p * g

variable {B : Chord n → Prop}

lemma total_nn (h : ∀ p ∈ chords n, 0 ≤ w p) (B : Chord n → Prop) : 0 ≤ total w B := by
  exact sum_nonneg fun p t => mul_nonneg (h p t) (by unfold mark;split <;> simp)

lemma le_total_of (h : ∀ p ∈ chords n, 0 ≤ w p) (g : p ∈ chords n)
    (e : B p) : w p ≤ total w B := by
  have r := single_le_sum (s := chords n) (f := fun q => w q * mark B q)
    (fun q d => mul_nonneg (h q d) (by unfold mark;split <;> simp)) g
  rwa [show mark B p = 1 by simp [mark,e],mul_one] at r

lemma total_zero (w : Chord n → ℝ) (h : ∀ p, ¬ B p) : total w B = 0 := by
  simp [total,mark,h]

lemma total_pos (w : Chord n → ℝ) (h : 0 < total w B) :
    ∃ p ∈ chords n, 0 < w p ∧ B p := by
  by_contra b
  refine h.not_ge (sum_nonpos (fun p d => ?_))
  by_cases u : B p
  · have l : w p ≤ 0 := le_of_not_gt fun g => b ⟨p,d,g,u⟩
    simpa [mark,u] using l
  · simp [mark,u]

end
end CircularValidation
