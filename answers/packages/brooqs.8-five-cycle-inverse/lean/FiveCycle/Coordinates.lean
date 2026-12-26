import FiveCycle.Defs

namespace FiveCycle

/-- All five quartet distributions are normalized. -/
theorem quartet_normalization (g x y z : ℝ) (k : Fin 5) :
    quartetTable g x y z k 0+quartetTable g x y z k 1+
      quartetTable g x y z k 2 = 1 := by
  fin_cases k <;> simp [quartetTable,ray,law] <;> ring

/-- The bridge uses the literal three CF terms for each matrix entry. -/
theorem population_chart (g x y z : ℝ) :
    population g x y z = chart (ca g x y z) (cb g x y z)
      (cc g x y z) (cd g x y z) 0 := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [population,aggregate,quartetTable,ray,law,chart,fromUpper,ca,cb,cc,cd] <;> ring

theorem chart_row (A B C D E : ℝ) (i : Fin 5) :
    rowSum (chart A B C D E) i = 4 := by
  fin_cases i <;> norm_num [rowSum,chart,fromUpper] <;> ring

theorem chart_contrasts (A B C D E : ℝ) :
    contrasts (chart A B C D E) = ![A,B,E,C,D] := by
  funext i
  fin_cases i <;> norm_num [contrasts,delta,chart,fromUpper] <;> ring

/-- Five row sums and five cyclic contrasts determine every matrix entry. -/
theorem linear_inverse (u : Fin 10 → ℝ)
    (hrow : ∀ i, rowSum (fromUpper u) i = 4) :
    fromUpper u = chart (delta (fromUpper u) 0 2) (delta (fromUpper u) 0 3)
      (delta (fromUpper u) 1 4) (delta (fromUpper u) 2 4)
      (delta (fromUpper u) 1 3) := by
  have h0 := hrow 0
  have h1 := hrow 1
  have h2 := hrow 2
  have h3 := hrow 3
  have h4 := hrow 4
  norm_num [rowSum,fromUpper] at h0 h1 h2 h3 h4
  funext i j
  fin_cases i <;> fin_cases j <;> norm_num [chart,delta,fromUpper] <;> linarith

theorem positive_contrasts (g x y z : ℝ) (h : Stochastic g x y z) :
    0 < ca g x y z ∧ 0 < cb g x y z ∧
    0 < cc g x y z ∧ 0 < cd g x y z := by
  rcases h with ⟨hg0,hg1,hx0,hx1,hy0,hy1,hz0,hz1⟩
  unfold ca cb cc cd
  exact ⟨by positivity, by positivity, by positivity, by positivity⟩

/-- A unique zero contrast identifies the hybrid position once the order is fixed. -/
theorem unique_zero (g x y z : ℝ) (h : Stochastic g x y z) (k : Fin 5) :
    contrasts (population g x y z) k = 0 ↔ k = 2 := by
  rw [population_chart,chart_contrasts]
  rcases positive_contrasts g x y z h with ⟨hA,hB,hC,hD⟩
  fin_cases k <;> norm_num [ne_of_gt hA,ne_of_gt hB,ne_of_gt hC,ne_of_gt hD]

/-- The twelve dihedral representatives exhaust orders with 0 first. -/
theorem orders_complete (a b c d : Fin 5) (h : [0,a,b,c,d].Nodup) (hd : a < d) :
    ![0,a,b,c,d] ∈ orders := by
  have finite_check : ∀ a b c d : Fin 5,
      [0,a,b,c,d].Nodup → a < d → ![0,a,b,c,d] ∈ orders := by decide
  exact finite_check a b c d h hd

/-- Every wrong circular order has a strictly negative contrast. -/
theorem unique_order (A B C D : ℝ) (hA : 0 < A) (hB : 0 < B)
    (hC : 0 < C) (hD : 0 < D) (o : Order) (ho : o ∈ orders) :
    NonnegativeOrder (chart A B C D 0) o ↔ o = ![0,1,2,3,4] := by
  constructor
  · intro h
    simp only [orders,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at ho
    rcases ho with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11
    · exact h0
    · subst o
      have v := h 1
      norm_num [contrasts,reorder,delta,chart,fromUpper] at v
      linarith
    · subst o
      have v := h 0
      norm_num [contrasts,reorder,delta,chart,fromUpper] at v
      linarith
    · subst o
      have v := h 1
      norm_num [contrasts,reorder,delta,chart,fromUpper] at v
      linarith
    · subst o
      have v := h 0
      norm_num [contrasts,reorder,delta,chart,fromUpper] at v
      linarith
    · subst o
      have v := h 0
      norm_num [contrasts,reorder,delta,chart,fromUpper] at v
      linarith
    · subst o
      have v := h 3
      norm_num [contrasts,reorder,delta,chart,fromUpper] at v
      linarith
    · subst o
      have v := h 1
      norm_num [contrasts,reorder,delta,chart,fromUpper] at v
      linarith
    · subst o
      have v := h 2
      norm_num [contrasts,reorder,delta,chart,fromUpper] at v
      linarith
    · subst o
      have v := h 2
      norm_num [contrasts,reorder,delta,chart,fromUpper] at v
      linarith
    · subst o
      have v := h 0
      norm_num [contrasts,reorder,delta,chart,fromUpper] at v
      linarith
    · subst o
      have v := h 3
      norm_num [contrasts,reorder,delta,chart,fromUpper] at v
      linarith
  · rintro rfl k
    have heq : reorder (chart A B C D 0) ![0,1,2,3,4] = chart A B C D 0 := by
      funext i j
      fin_cases i <;> fin_cases j <;> rfl
    rw [heq,chart_contrasts]
    fin_cases k <;> dsimp <;> linarith

/-- The zero contrast omits the original hybrid component after any rotation. -/
theorem rotated_zero (g x y z : ℝ) (hs : Stochastic g x y z) (h k : Fin 5) :
    contrasts (reorder (population g x y z) (fun i => i+h)) k = 0 ↔
      h+(![4,2,0,3,1] k) = 0 := by
  rw [population_chart]
  rcases positive_contrasts g x y z hs with ⟨hA,hB,hC,hD⟩
  fin_cases h <;> fin_cases k <;>
    norm_num [contrasts,reorder,delta,chart,fromUpper] <;>
    ring_nf <;> norm_num [ne_of_gt hA,ne_of_gt hB,ne_of_gt hC,ne_of_gt hD]

/-- Reversing the cycle exchanges parents and the two outer path edges. -/
theorem parental_reversal (g x y z : ℝ) :
    reorder (population g x y z) ![0,4,3,2,1] = population (1-g) z y x := by
  rw [population_chart,population_chart]
  funext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [reorder,chart,fromUpper,ca,cb,cc,cd] <;> ring

end FiveCycle
