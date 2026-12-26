module
public import SiteFilter.Counts
public import SiteFilter.Sequential
@[expose] public noncomputable section
namespace SiteFilter
open Finset

theorem singleLook (b : ℝ) (n N h k : ℕ) (off : k+n < N) :
    cross b (List.replicate n N ++ [h]) k = tail b (n+1) (h-k) := by
  induction n generalizing k with
  | zero =>
    simp [cross,tail,nextValue,Nat.sub_eq_zero_iff_le,Nat.sub_sub,add_comm k]
  | succ n ih =>
    rw [List.replicate_succ,List.cons_append,cross,tail]
    have a : ¬N ≤ k+1 := by omega
    have c : ¬N ≤ k := by omega
    simp only [nextValue,a,c,ite_false]
    rw [ih (k+1) (by omega),ih k (by omega),Nat.sub_sub]

theorem fiveSites :
    1/20 < tail (3/16) 5 2 ∧ tail (3/16) 5 3 ≤ 1/20 ∧
    1/20 < tail (1/5) 5 3 ∧ tail (1/5) 5 4 ≤ 1/20 := by
  norm_num [tail]

end SiteFilter
