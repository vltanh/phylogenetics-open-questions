module

public import EditRadius.Distance

@[expose] public noncomputable section

namespace EditRadius

open Finset

/-- **Equation 1** (`eq:diam`). The radius of every median is at most twice any upper bound on the input diameter. -/
theorem diameter_bound {I : Type} [Fintype I] [Nonempty I] (T : I → Word) (d : ℕ)
    (diam : ∀ i j, lev (T i) (T j) ≤ d) (x : Word)
    (opt : ∀ y, ∑ i, lev x (T i) ≤ ∑ i, lev y (T i)) :
    ∀ i, lev x (T i) ≤ 2*d := by
  obtain ⟨i0⟩ := (inferInstance : Nonempty I)
  have small : ∃ i, lev x (T i) ≤ d := by
    by_contra! no
    exact (opt (T i0)).not_gt (sum_lt_sum_of_nonempty univ_nonempty
      fun i _ => lt_of_le_of_lt (diam i0 i) (no i))
  obtain ⟨j,hj⟩ := small
  intro i
  simpa [two_mul] using (lev_triangle x (T j) (T i)).trans (Nat.add_le_add hj (diam j i))

/-- **Lemma 23** (`lem:eligible`). An edit saving its cost away from some rows must be supported by at least half the rows at a median. -/
theorem group_support {I : Type} [Fintype I] (T : I → Word) (x y : Word)
    (opt : ∀ z, ∑ i, lev x (T i) ≤ ∑ i, lev z (T i))
    (A : Finset I) (g : ℕ) (pos : 0 < g) (cost : lev x y ≤ g)
    (far : ∀ i ∉ A, lev y (T i) + g ≤ lev x (T i)) :
    Fintype.card I ≤ 2*A.card := by
  classical
  have step (i : I) :
      lev y (T i) + g ≤ lev x (T i) + (if i ∈ A then 2*g else 0) := by
    split
    · have := lev_triangle y x (T i)
      rw [lev_symm y x] at this
      omega
    · simpa using far i ‹_›
  have all := sum_le_sum (s:=univ) fun i _ => step i
  have fa : univ.filter (fun a => a ∈ A) = A := by ext; simp
  rw [sum_add_distrib,sum_add_distrib,←sum_filter,fa,sum_const,sum_const,
    smul_eq_mul,smul_eq_mul,card_univ] at all
  have bound := opt y
  have h : Fintype.card I * g ≤ 2 * A.card * g := by
    rw [mul_comm 2 A.card,mul_assoc]
    omega
  exact Nat.le_of_mul_le_mul_right h pos

/-- **Lemma 23** (`lem:eligible`). Incidence bound for objects mentioned by a specified fraction of a list. -/
theorem heavy_bound {I K : Type} [Fintype I] [DecidableEq K] (S : Finset I)
    (hn : S.Nonempty) (near : I → Finset K) (N : ℕ)
    (freq : ∀ i ∈ S, (near i).card ≤ N) (b : ℕ) (A : Finset K)
    (heavy : ∀ a ∈ A, S.card ≤ b * (S.filter fun i => a ∈ near i).card) :
    A.card ≤ b*N := by
  have total := sum_le_sum (s:=A) heavy
  simp only [sum_const,smul_eq_mul,←mul_sum,card_filter] at total
  rw [sum_comm] at total
  have le (i : I) (hi : i ∈ S) :
      (∑ a ∈ A, if a ∈ near i then 1 else 0) ≤ N := by
    rw [←card_filter]
    exact (card_le_card (show A.filter (fun a => a ∈ near i) ⊆ near i
      from fun _ g => (mem_filter.mp g).2)).trans (freq i hi)
  have h := total.trans (Nat.mul_le_mul_left b (sum_le_sum le))
  rw [sum_const,smul_eq_mul,mul_comm S.card N,←mul_assoc] at h
  exact Nat.le_of_mul_le_mul_right h (card_pos.mpr hn)

end EditRadius
