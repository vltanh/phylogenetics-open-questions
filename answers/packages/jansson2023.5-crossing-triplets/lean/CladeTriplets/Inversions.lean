module
public import CladeTriplets.Paths
@[expose] public noncomputable section
namespace CladeTriplets
open scoped Classical
open Finset
variable {n : ℕ} {T S : Tree n} {U V A B H : Clade n} {a b c : Fin n}

theorem inversion_stable (n : ℕ) (rank : ℕ → ℕ) (hbound : ∀ a < n, rank a ≤ n) :
    catDist (n+1) (fun a => if a = n then n else rank a) =
      catDist n rank + inversions n rank := by
  unfold catDist inversions
  rw [sum_range_succ]
  have last : ∀ b ∈ range (n+1), ¬n < b := fun b h => by
    have := mem_range.mp h
    omega
  rw [sum_eq_zero (s := range (n+1)) (f := fun b =>
    ∑ c ∈ range (n+1), if n < b ∧ b < c ∧
      ((if b = n then n else rank b) < (if n = n then n else rank n) ∨
       (if c = n then n else rank c) < (if n = n then n else rank n)) then 1 else 0)
      (fun b j => by simp [last b j]),add_zero,← sum_add_distrib]
  apply sum_congr rfl
  intro a i
  have p := mem_range.mp i
  rw [sum_range_succ]
  have no : (∑ c ∈ range (n+1), if a < n ∧ n < c ∧
      ((if n = n then n else rank n) < (if a = n then n else rank a) ∨
       (if c = n then n else rank c) < (if a = n then n else rank a)) then 1 else 0) = 0 :=
    sum_eq_zero fun c j => by simp [last c j]
  rw [no,add_zero,← sum_add_distrib]
  apply sum_congr rfl
  intro b j
  have q := mem_range.mp j
  rw [sum_range_succ]
  congr 1
  · apply sum_congr rfl
    intro c k
    simp [p.ne,q.ne,(mem_range.mp k).ne]
  simp [p.ne,q,q.ne,not_lt.mpr (hbound a p)]

theorem inversion_reduction (n : ℕ) (rank : ℕ → ℕ)
    (hbound : ∀ a < n, rank a < n)
    (_hinj : Set.InjOn rank {a | a < n}) :
    catDist (n+1) (fun a => if a = n then n else rank a) =
      catDist n rank + inversions n rank :=
  inversion_stable n rank (fun a h => (hbound a h).le)

end CladeTriplets
