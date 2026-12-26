module
public import GridSampling.Bits

/-! The transfer matrix and moments under the independent selection law. -/
@[expose] public noncomputable section
namespace GridSampling
open scoped BigOperators
variable {n : ℕ}
def wt (p : ℝ) (z : Vec n) := p^(k z)*(1-p)^(n-k z)
def avg (p : ℝ) (f : Vec n → ℝ) := ∑ z, wt p z * f z

theorem k_bound (z : Vec n) : k z ≤ n := by
  unfold k
  calc
    _ ≤ ∑ _ : Fin n, 1 := by
      apply Finset.sum_le_sum
      intros; unfold ind; split <;> simp
    _ = _ := by simp

theorem wt_cons (p : ℝ) (b : Bool) (z : Vec n) :
    wt p (prepend b z) = (if b then p else 1-p) * wt p z := by
  have h := k_bound z
  cases b <;> simp [wt,ind,show n+1-k z = n-k z+1 by omega,
    show n+1-(1+k z) = n-k z by omega,pow_add] <;> ring

theorem avg_zero (p : ℝ) (f : Vec 0 → ℝ) : avg p f = f default := by
  rw [avg,Fintype.sum_unique]; simp [wt]; exact congrArg f (Subsingleton.elim _ _)

theorem avg_step (p : ℝ) (f : Vec (n+1) → ℝ) :
    avg p f = p * avg p (fun z => f (prepend true z)) +
      (1-p) * avg p (fun z => f (prepend false z)) := by
  let e := Fin.consEquiv (n:=n) (fun _ => Bool)
  unfold avg
  rw [←e.sum_comp,Fintype.sum_prod_type,Fintype.sum_bool,Finset.mul_sum,Finset.mul_sum]
  change (∑ z : Vec n, wt p (prepend true z) * f (prepend true z)) +
    (∑ z : Vec n, wt p (prepend false z) * f (prepend false z)) = _
  simp [wt_cons,mul_assoc]

theorem avg_const (p c : ℝ) : avg p (fun _ : Vec n => c) = c := by
  induction n with
  | zero => exact avg_zero p _
  | succ n ih => rw [avg_step,ih]; ring

theorem avg_add (p : ℝ) (f g : Vec n → ℝ) :
    avg p (fun z => f z + g z) = avg p f + avg p g := by simp [avg,mul_add,Finset.sum_add_distrib]
theorem avg_shift (p c : ℝ) (f : Vec n → ℝ) :
    avg p (fun z => c + f z) = c + avg p f := by
  rw [avg_add _ (fun _ => c) f,avg_const]
theorem avg_scale (p c : ℝ) (f : Vec n → ℝ) :
    avg p (fun z => c * f z) = c * avg p f := by
  simp only [avg,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intros; ring

theorem gen_function (n : ℕ) (p u v : ℝ) (s : ℝ × ℝ) :
    avg p (fun z : Vec n => u^(k z)*(s.1*v^(adj false z)+s.2*v^(adj true z))) =
      let r := (transfer p u v)^[n] s
      r.1+v*r.2 := by
  induction n generalizing s with
  | zero => rw [avg_zero]; simp [ind,mul_comm]
  | succ n ih =>
    rw [avg_step]
    dsimp only [Function.iterate_succ_apply]
    rw [←ih,←avg_scale,←avg_scale,←avg_add]
    congr 1
    funext z
    simp [ind,pow_add,transfer]
    ring

theorem wt_eq (p : ℝ) (z : Vec n) : chance (M:=n+1) z p = wt p z := by
  rw [chance,ones_k]; rfl

theorem exact_pg_function (M : ℕ) (hM : 2 ≤ M) (p u v : ℝ) :
    (∑ z : Bits M, chance z p * u^(strips z) * v^(misses z)) =
      let s := (transfer p u v)^[M-1] (0,u)
      s.1+v*s.2 := by
  cases M with
  | zero => omega
  | succ n =>
    refine Eq.trans ?_ (gen_function n p u v (0,u))
    unfold avg
    apply Finset.sum_congr rfl
    intro z _
    rw [strips,ones_k,misses_adj,wt_eq,pow_add]
    simp; ring

theorem moment_k (n : ℕ) (p : ℝ) : avg p (fun z : Vec n => (k z:ℝ)) = n*p := by
  induction n with
  | zero => rw [avg_zero]; simp
  | succ n ih =>
    rw [avg_step]
    simp only [k_cons,Nat.cast_add,ind,Bool.false_eq_true,ite_true,ite_false,
      Nat.cast_zero,zero_add,avg_shift,ih,Nat.cast_succ]
    ring

theorem moment_adj (n : ℕ) (p : ℝ) (a : Bool) :
    avg p (fun z : Vec (n+1) => (adj a z:ℝ)) = ind a*p + p + n*p^2 := by
  induction n generalizing a with
  | zero =>
    rw [avg_step,avg_zero,avg_zero]
    cases a <;> simp [ind]; ring
  | succ n ih =>
    rw [avg_step]
    simp only [adj_cons,Nat.cast_add,avg_shift,ih,Nat.cast_succ]
    cases a <;> simp [ind] <;> ring

theorem first_moments (M : ℕ) (hM : 2 ≤ M) (p : ℝ) (_hp : 0 ≤ p) (_hp1 : p ≤ 1) :
    (∑ z : Bits M, chance z p * strips z) = 1+(M-1:ℝ)*p ∧
    (∑ z : Bits M, chance z p * misses z) = 2*p+(M-2:ℝ)*p^2 := by
  obtain ⟨n,rfl⟩ : ∃ n, M=n+1+1 := ⟨M-2,by omega⟩
  simp only [wt_eq,strips,ones_k,misses_adj,Nat.cast_add,Nat.cast_one]
  change avg p (fun z : Vec (n+1) => 1+(k z:ℝ)) = _ ∧
    avg p (fun z : Vec (n+1) => (adj true z:ℝ)) = _
  rw [avg_shift,moment_k,moment_adj]
  simp [ind]; ring
end GridSampling
