module
public import RankedDistance.Grid
@[expose] public noncomputable section
namespace RankedDistance
open scoped Classical
open Finset
variable {n r i j k : ℕ} {M : Grid}

theorem stairs.same (s : stairs n M) (l : r+2 < n) (e : ¬gap n M r (r+1))
    (h : i < n) (j : ℕ) : tighten M r i j = M i j := by
  have t := s.next l h
  have v : ¬(M i r < M i (r+1) ∧ ¬M i (r+1) < M i (r+2)) :=
    fun w => e ⟨i,h,w⟩
  unfold tighten
  split
  next a => subst j;omega
  rfl

theorem stairs.exchange (s : stairs n M) (l : r+2 < n) (g : gap n M r (r+1))
    (h : i < n) (j : ℕ) :
    rise M i j ↔ rise (tighten M r) i (Equiv.swap r (r+1) j) := by
  have u := s.exclusive (by omega) l g
  have v : ¬(M i (r+1) < M i (r+2) ∧ ¬M i r < M i (r+1)) :=
    fun w => u ⟨i,h,w⟩
  have t := s.next l h
  by_cases p : j = r
  · subst j
    rw [Equiv.swap_apply_left]
    simp [rise,tighten,Nat.add_assoc]
    omega
  by_cases q : j = r+1
  · subst j
    rw [Equiv.swap_apply_right]
    simp [rise,tighten,Nat.add_assoc]
    omega
  rw [Equiv.swap_apply_of_ne_of_ne p q]
  simp only [rise,tighten,ite_eq_right q,ite_eq_right (show j+1 ≠ r+1 by omega)]

theorem swap_range (l : r+2 < n) (j : ℕ) :
    j ∈ range (n-1) ↔ Equiv.swap r (r+1) j ∈ range (n-1) := by
  by_cases a : j = r
  · subst j
    rw [Equiv.swap_apply_left,mem_range,mem_range]
    omega
  by_cases b : j = r+1
  · subst j
    rw [Equiv.swap_apply_right,mem_range,mem_range]
    omega
  rw [Equiv.swap_apply_of_ne_of_ne a b]

theorem stairs.inversion_drop (s : stairs n M) (l : r+2 < n) (g : gap n M r (r+1)) :
    flaws n M = flaws n (tighten M r) + 1 := by
  let p := Equiv.swap r (r+1)
  let b := fun j k : ℕ => if j < k ∧ gap n (tighten M r) j k then 1 else 0
  have eq (j k : ℕ) : (if j < k ∧ gap n M j k then 1 else 0) =
      b (p j) (p k) + if j = r ∧ k = r+1 then 1 else 0 := by
    have e : gap n M j k ↔ gap n (tighten M r) (p j) (p k) := by
      unfold gap
      exact exists_congr fun i => and_congr_right fun h =>
        and_congr (s.exchange l g h j) (not_congr (s.exchange l g h k))
    simp only [b,← e]
    by_cases a : j = r ∧ k = r+1
    · obtain ⟨rfl,rfl⟩ := a
      simp [p,g]
    by_cases c : j = r+1 ∧ k = r
    · obtain ⟨e1,e2⟩ := c
      subst j k
      simp [p,s.exclusive (by omega) l g]
    have e' : p j < p k ↔ j < k := by
      have m (x : ℕ) : p x = (if x = r then r+1 else if x = r+1 then r else x) := by
        unfold p
        split
        next h => subst x;exact Equiv.swap_apply_left _ _
        next h =>
          split
          next u => subst x;exact Equiv.swap_apply_right _ _
          next u => exact Equiv.swap_apply_of_ne_of_ne h u
      rw [m,m]
      split_ifs <;> omega
    simp [e',a]
  have y : (∑ j ∈ range (n-1), ∑ k ∈ range (n-1), b (p j) (p k)) =
      flaws n (tighten M r) :=
    sum_equiv p (swap_range l) fun _ _ => sum_equiv p (swap_range l) fun _ _ => rfl
  unfold flaws at *
  simp only [eq,sum_add_distrib,y]
  have a : r < n-1 := by omega
  have d : r+1 < n-1 := by omega
  simp [ite_and,a,d]

end RankedDistance
