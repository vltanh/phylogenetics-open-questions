module
public import EwensEntropy.Defs
import Mathlib.Tactic
public section
namespace EwensEntropy

theorem mem_counts {k n : ℕ} {xs : List ℕ} :
    xs ∈ counts k n ↔ xs.length=k ∧ xs.sum=n ∧ ∀ j∈xs, 0<j := by
  induction k generalizing xs n with
  | zero =>
    cases xs <;> by_cases eq : n=0 <;> simp [counts,eq]; omega
  | succ k ih =>
    cases xs with
    | nil => simp [counts]
    | cons j xs =>
      simp only [counts, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image,
        List.cons.injEq, List.length_cons, Nat.add_left_inj, List.sum_cons,
        List.mem_cons, forall_eq_or_imp]
      constructor
      · rintro ⟨i,hi,ys,hys,e,rfl⟩
        subst j
        have ⟨len, sum, pos⟩ := ih.mp hys
        exact ⟨len,by omega,by omega,pos⟩
      · rintro ⟨len,sum,hj,pos⟩
        refine ⟨j-1,by omega,xs,ih.mpr ⟨len,by omega,pos⟩,by omega,rfl⟩

theorem weight_pos {xs : List ℕ} (h : ∀ j∈xs, 0<j) : 0 < weight xs := by
  induction xs with
  | nil => simp [weight]
  | cons j xs ih =>
    have hj : 0 < (j:ℚ) := by exact_mod_cast h j (by simp)
    exact mul_pos (inv_pos.mpr hj) (ih fun a ha => h a (by simp [ha]))

theorem total_pos {k n : ℕ} (hk : 0<k) (hle : k≤n) : 0 < total k n := by
  let xs := (n-k+1) :: List.replicate (k-1) 1
  have hx : xs ∈ counts k n := by
    apply mem_counts.mpr
    simp [xs]
    constructor <;> omega
  apply Finset.sum_pos'
  · intro ys hy
    exact (weight_pos (mem_counts.mp hy).2.2).le
  · exact ⟨xs,hx,weight_pos (mem_counts.mp hx).2.2⟩

theorem key_pos (xs : List ℕ) : 0 < key xs := by
  induction xs with
  | nil => decide
  | cons j xs ih =>
    change 0 < j^j*key xs
    cases j with
    | zero => simpa using ih
    | succ j => exact Nat.mul_pos (pow_pos (by omega) _) ih

private theorem log_key (xs : List ℕ) :
    Real.log (key xs : ℝ) = (xs.map fun (j : ℕ) => (j:ℝ)*Real.log j).sum := by
  induction xs with
  | nil => simp [key]
  | cons j xs ih =>
    cases j with
    | zero => simpa [key] using ih
    | succ j =>
      change Real.log (((j+1)^(j+1)*key xs : ℕ):ℝ) = _ + _
      rw [Nat.cast_mul, Real.log_mul (by positivity) (by exact_mod_cast (key_pos xs).ne'),
        Nat.cast_pow,Real.log_pow,ih]
      rfl

theorem entropy_key {k n : ℕ} {xs : List ℕ} (hn : 0<n) (hx : xs ∈ counts k n) :
    entropy n xs = Real.log n - Real.log (key xs)/n := by
  have hpos := (mem_counts.mp hx).2.2
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have aux (ys : List ℕ) (hy : ∀ j∈ys, 0<j) :
      - (ys.map fun (j : ℕ) => ((j:ℝ)/n)*Real.log ((j:ℝ)/n)).sum =
      ((ys.sum:ℝ)*Real.log n - (ys.map fun (j : ℕ) => (j:ℝ)*Real.log j).sum)/n := by
    induction ys with
    | nil => simp
    | cons j ys ih =>
      have hj : (j:ℝ) ≠ 0 := by exact_mod_cast (hy j (by simp)).ne'
      have z := ih fun a ha => hy a (by simp [ha])
      simp only [List.map_cons,List.sum_cons,Nat.cast_add,Real.log_div hj hn',neg_add_rev]
      rw [z]
      ring
  rw [entropy,aux xs hpos,(mem_counts.mp hx).2.1,log_key]
  field_simp

theorem key_tail {k n : ℕ} {xs ys : List ℕ} (hn : 0<n)
    (hx : xs ∈ counts k n) (hy : ys ∈ counts k n) :
    entropy n ys ≤ entropy n xs ↔ key xs ≤ key ys := by
  rw [entropy_key hn hy,entropy_key hn hx,sub_le_sub_iff_left,div_le_div_iff_of_pos_right (by exact_mod_cast hn),
      Real.log_le_log_iff (by exact_mod_cast key_pos xs) (by exact_mod_cast key_pos ys)]
  exact_mod_cast Iff.rfl

end EwensEntropy
