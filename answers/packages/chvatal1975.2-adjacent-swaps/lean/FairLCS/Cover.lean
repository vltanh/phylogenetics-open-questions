module
public import FairLCS.Adjacent
import Mathlib.Tactic
@[expose] public noncomputable section
namespace FairLCS
open Finset
open scoped Classical

variable {n : ℕ}

def Near (p q : Pos n) := p.1 = q.1 ∧ p.2.val ≤ q.2.val + 2 ∧ q.2.val ≤ p.2.val + 2

def Next (p q : Pos n) :=
  p.1 = q.1 ∧ (p.2.val + 1 = q.2.val ∨ q.2.val + 1 = p.2.val)

def budget (f : Cube (Pos n) → ℝ) (p : Pos n) :=
  ∑ q : Pos n, if Near p q then flat f q else 0

theorem smallBall (q : Pos n) : (univ.filter (fun p => Near p q)).card ≤ 5 := by
  rw [← card_range 5]
  apply card_le_card_of_injOn (fun p : Pos n => p.2.val + 2 - q.2.val)
  · intro p hp
    have a := (mem_filter.mp hp).2
    unfold Near at a
    apply mem_range.mpr
    dsimp
    omega
  · intro p hp r hr e
    have a := (mem_filter.mp hp).2
    have b := (mem_filter.mp hr).2
    exact Prod.ext (a.1.trans b.1.symm) (Fin.ext (by
      unfold Near at a b
      dsimp at e
      omega))

theorem total {f : Cube (Pos n) → ℝ} (reg : Regular f) :
    (∑ p, budget f p) ≤ 5 * ∑ q, flat f q := by
  unfold budget
  rw [sum_comm, mul_sum]
  apply sum_le_sum
  intro q _
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast smallBall q) (flat_pos reg q)

theorem within {f : Cube (Pos n) → ℝ} (reg : Regular f) (p : Pos n)
    {a b : Pos n} (an : Near p a) (bn : Near p b) (ne : a ≠ b) :
    flat f a + flat f b ≤ budget f p := by
  unfold budget
  rw [← sum_filter, ← sum_pair (f := flat f) ne]
  apply sum_le_sum_of_subset_of_nonneg
  · intro i hi
    rcases mem_insert.mp hi with e | e
    · exact mem_filter.mpr ⟨mem_univ _, e.symm ▸ an⟩
    · exact mem_filter.mpr ⟨mem_univ _, (mem_singleton.mp e).symm ▸ bn⟩
  · exact fun i _ _ => flat_pos reg i

theorem chooseEdge (big : 3 ≤ n) {p k : Pos n} (ne : k ≠ p) :
    ∃ a b : Pos n, Next a b ∧ Near p a ∧ Near p b ∧
    ((a = p ∧ b ≠ k) ∨ (a = k ∧ b ≠ p)) := by
  obtain ⟨c,i⟩ := p
  by_cases h : i.val + 1 < n
  · let j : Fin n := ⟨i.val + 1,h⟩
    by_cases e : (c,j) = k
    · subst k
      by_cases left : 0 < i.val
      · exact ⟨(c,i), (c,⟨i.val - 1,by omega⟩), by simp [Near, Next, j, Fin.ext_iff]; omega⟩
      · exact ⟨(c,j), (c,⟨i.val + 2,by omega⟩), by simp [Near, Next, j, Fin.ext_iff]; omega⟩
    · exact ⟨(c,i), (c,j), by simp [Near, Next, e, j] at *; omega⟩
  · let j : Fin n := ⟨i.val - 1,by omega⟩
    by_cases e : (c,j) = k
    · subst k
      exact ⟨(c,j), (c,⟨i.val - 2,by omega⟩), by simp [Near, Next, j, Fin.ext_iff]; omega⟩
    · exact ⟨(c,i), (c,j), by simp [Near, Next, e, j] at *; omega⟩

theorem cost {f : Cube (Pos n) → ℝ} (reg : Regular f) (big : 3 ≤ n)
    (adj : ∀ a b, Next a b → Local f a b) (p : Pos n) :
    3 ≤ 20 * gap f p + 4 * budget f p := by
  have pos : 0 ≤ budget f p := by
    unfold budget
    apply sum_nonneg
    intro i _
    split
    · exact flat_pos reg i
    · exact le_rfl
  apply localCost reg p _ pos
  intro k
  by_cases ne : k = p
  · rw [ne, diag, abs_zero]
    linarith
  obtain ⟨a,b,ab,an,bn,sub⟩ := chooseEdge big ne
  have localAB := adj a b ab
  have cov := within reg p an bn localAB.1
  rcases sub with ⟨rfl,neq⟩ | ⟨rfl,neq⟩
  · linarith [neighbor reg localAB ne neq.symm]
  · rw [symmRow]
    linarith [neighbor reg localAB (Ne.symm ne) neq.symm]

theorem full {f : Cube (Pos n) → ℝ} (reg : Regular f) (big : 3 ≤ n)
    (adj : ∀ a b, Next a b → Local f a b) (even : ∀ x, f (neg x) = f x) :
    variance f ≤ 37 * n / 160 := by
  have h := sum_le_sum (s := univ) fun p _ => cost reg big adj p
  have s := spectral f even
  simp only [sum_const, card_univ, nsmul_eq_mul, sum_add_distrib, ← mul_sum, Pos,
    Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat] at h s
  linarith [total reg]

end FairLCS
