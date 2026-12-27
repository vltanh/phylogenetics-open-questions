module
public import LocationMetric.Block
public import LocationMetric.Closure
import Mathlib.Tactic
@[expose] public noncomputable section
namespace LocationMetric
open Finset
open scoped ENNReal NNReal

variable {α : Type} [DecidableEq α]

theorem block_charge (c : ℝ≥0) (s g : Spacing) (k : ℕ)
    (A B : List (Column α)) (live : A ≠ []) (edits : ∀ p ∈ A, p.1 ≠ p.2) :
    staged (letterPrice c) (continued s) g k (A ++ B) =
    g k + ((A.filterMap Prod.fst).length + (A.filterMap Prod.snd).length : ℕ) * c +
      staged (letterPrice c) (continued s) (continued s) 0 B := by
  induction A generalizing k g with
  | nil => contradiction
  | cons p A ih =>
    obtain ⟨a,b⟩ := p
    obtain ⟨ne,ok⟩ := List.forall_mem_cons.mp edits
    change a ≠ b at ne
    have count :
        token c a + token c b +
          ((A.filterMap Prod.fst).length + (A.filterMap Prod.snd).length : ℕ) * c =
        ((((a,b) :: A).filterMap Prod.fst).length + (((a,b) :: A).filterMap Prod.snd).length : ℕ) * c := by
      cases a <;> cases b <;> simp [token] <;> ring
    rw [List.cons_append,staged,letterPrice]
    simp only [ne,ite_false]
    rw [← count]
    by_cases h : A = []
    · subst A; simp [add_comm]
    · rw [ih _ _ h ok]
      have free : continued s 0 = 0 := by simp [continued]
      rw [free,zero_add]
      ac_rfl

theorem block_preserved (s : Spacing) (c : ℝ≥0) (positive : 0 < c)
    (mono : Monotone s) :
    waterman (blockDistance (α := α) c s) = blockDistance c s := by
  exact preserves _ (block_metric c positive s mono)

theorem copy_bound (c : ℝ≥0) (s g : Spacing) (k h r : ℕ) (A : List (Column α))
    (next : 0 < r) (first : g = s ∨ g = continued s ∧ 0 < k)
    (bound : ∀ u v, 0 < v → s (u+h+v) ≤ s u + (h+h : ℕ) * c + s v) :
    staged (letterPrice c) (continued s) g (k+h+r) A ≤
      g k + (h+h : ℕ) * c + staged (letterPrice c) (continued s) (continued s) r A := by
  apply Join.change_run
  intro j
  have pos : r+j ≠ 0 := by omega
  have hit : k+h+r+j ≠ 0 := by omega
  have le := bound k (r+j) (by omega)
  rw [← add_assoc] at le
  rcases first with rfl|⟨rfl,hk⟩
  · simpa only [continued,pos,ite_false] using le
  · simpa only [continued,pos,hit,Nat.ne_of_gt hk,ite_false] using le

theorem affine_copy (a b c : ℝ≥0) (cheap : b ≤ c+c) (u h v : ℕ) :
    (a + b * (u+h+v : ℕ)) ≤ a + b * u + (h+h : ℕ) * c + (a + b * v) := by
  push_cast
  have hh := mul_le_mul_left cheap (h : ℝ≥0)
  nlinarith

end LocationMetric
