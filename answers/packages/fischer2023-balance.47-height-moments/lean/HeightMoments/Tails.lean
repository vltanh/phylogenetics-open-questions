module

public import HeightMoments.Cutoffs
public import HeightMoments.Determinant
import all HeightMoments.Defs
import all HeightMoments.Branching

public noncomputable section
namespace HeightMoments
open scoped BigOperators Matrix

theorem Tree.height_lt_size (t : Tree) : t.height < t.size := by
  induction t with
  | leaf => decide
  | fork l r hl hr =>
    have hp := l.size_pos
    have hq := r.size_pos
    simp only [Tree.height, Tree.size]
    omega

private theorem average_sum {ι : Type*} (M : Model) (n : ℕ) (S : Finset ι) (f : ι → Tree → ℚ) :
    average M n (fun t => ∑ i ∈ S, f i t) = ∑ i ∈ S, average M n (f i) := by
  simp_rw [average_as_mass, Finset.mul_sum]
  exact Finset.sum_comm

theorem tail_average (M : Model) (n h : ℕ) (hn : 1 ≤ n) :
    1-cdf M n h = average M n (fun t => if h<t.height then 1 else 0) := by
  unfold cdf
  conv_lhs => lhs; rw [← average_const M n (by omega) (1 : ℚ)]
  rw [← average_sub]
  apply average_congr
  intro t _
  by_cases ht : t.height≤h
  · simp [ht, show ¬ h<t.height by omega]
  · simp [ht, show h<t.height by omega]

theorem average_tail_sum (M : Model) (n : ℕ) (hn : 1 ≤ n) (a : ℕ → ℚ) :
    (∑ h ∈ Finset.range (n-1), a h * (1-cdf M n h)) =
      average M n (fun t => ∑ h ∈ Finset.range t.height, a h) := by
  simp_rw [tail_average M n _ hn, ← average_mul, ← average_sum]
  apply average_congr
  intro t ht
  have hs := size_of_mem_allTrees ht
  have hb := t.height_lt_size
  calc
    _ = ∑ h ∈ Finset.range t.height, a h * (if h<t.height then 1 else 0) := by
      symm
      apply Finset.sum_subset
      · intro h hh
        have hp := Finset.mem_range.mp hh
        exact Finset.mem_range.mpr (by omega)
      · intro h _ hnone
        have hge : ¬ h<t.height := fun he => hnone (Finset.mem_range.mpr he)
        simp [hge]
    _ = _ := Finset.sum_congr rfl (fun h hh => by simp [Finset.mem_range.mp hh])

theorem mean_as_tail_sum (M : Model) (n : ℕ) (hn : 1 ≤ n) :
    mean M n = ∑ h ∈ Finset.range (n-1), (1-cdf M n h) := by
  have ht := average_tail_sum M n hn (fun _ => 1)
  simpa [mean] using ht.symm

private theorem triangular_weights (k : ℕ) :
    (∑ h ∈ Finset.range k, (2*(h : ℚ)+1)) = (k : ℚ)^2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ,ih,Nat.cast_succ]
    ring

theorem variance_as_tail_sum (M : Model) (n : ℕ) (hn : 1 ≤ n) :
    variance M n = (∑ h ∈ Finset.range (n-1), (2*(h : ℚ)+1)*(1-cdf M n h)) - (mean M n)^2 := by
  rw [average_tail_sum M n hn]
  simp only [triangular_weights]
  let m := mean M n
  have ht : (fun t : Tree => ((t.height : ℚ)-m)^2) =
      (fun t => (t.height : ℚ)^2 - 2*m*(t.height : ℚ) + m^2) := by
    funext t
    ring
  change average M n (fun t => ((t.height : ℚ)-m)^2) = _ - m^2
  rw [ht, average_add, average_sub, average_mul, average_const M n (by omega)]
  change _ - 2*m*m+m^2 = _
  ring

theorem pgf_as_tail_sum (M : Model) (n : ℕ) (hn : 1 ≤ n) (z : ℚ) :
    pgf M n z = 1+(z-1)*∑ h ∈ Finset.range (n-1), z^h*(1-cdf M n h) := by
  rw [average_tail_sum M n hn]
  unfold pgf
  conv_rhs => lhs; rw [← average_const M n (by omega) (1 : ℚ)]
  rw [← average_mul, ← average_add]
  apply average_congr
  intro t _
  have hg := geom_sum_mul z t.height
  linarith [show (∑ h ∈ Finset.range t.height, z^h)*(z-1) = z^t.height-1 from hg]

@[expose] def rowSumLinear (n : ℕ) : Matrix (State n) (State n) ℚ →ₗ[ℚ] ℚ where
  toFun := rowSum
  map_add' A B := by simp only [rowSum,Matrix.add_apply,Finset.sum_add_distrib,mul_add]
  map_smul' c A := by
    simp only [rowSum,Matrix.smul_apply,smul_eq_mul,RingHom.id_apply,← Finset.mul_sum]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring

theorem rowSumLinear_apply (n : ℕ) (A : Matrix (State n) (State n) ℚ) :
    rowSumLinear n A = rowSum A := rfl

private theorem weighted_geometric {S : Type*} [Ring S] (A : S) (k : ℕ) :
    (∑ j ∈ Finset.range k, (j+1) • A^j) * (1-A) =
      (∑ j ∈ Finset.range k, A^j) - k • A^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ,add_mul,ih,Finset.sum_range_succ]
    rw [smul_mul_assoc, mul_sub, mul_one, ← pow_succ]
    simp only [nsmul_sub,add_nsmul,one_nsmul]
    abel

theorem squared_adjugate_geometric (M : Model) (n : ℕ) (hn : 2 ≤ n) :
    (R M n)^2 = ∑ j ∈ Finset.range (n-1), (j+1) • (Q M n)^j := by
  let A := Q M n
  have ha : (1-A) * R M n = 1 := by
    have hdet : (1-A).det=1 := by simpa [A] using determinant_minor M n 1
    rw [R]
    change (1-A) * (1-A).adjugate=1
    rw [Matrix.mul_adjugate,hdet,one_smul]
  have hr : R M n = ∑ j ∈ Finset.range (n-1), A^j := by
    simpa [R,A] using adjugate_geometric M n hn 1
  have hs : (∑ j ∈ Finset.range (n-1), (j+1) • A^j)*(1-A) = R M n := by
    rw [weighted_geometric, nilpotence M n hn, nsmul_zero, sub_zero, hr]
  calc
    _ = (R M n) * R M n := pow_two _
    _ = ((∑ j ∈ Finset.range (n-1), (j+1) • A^j)*(1-A))*R M n :=
      congrArg (fun x => x * R M n) hs.symm
    _ = _ := by rw [Matrix.mul_assoc, ha, Matrix.mul_one]

end HeightMoments
