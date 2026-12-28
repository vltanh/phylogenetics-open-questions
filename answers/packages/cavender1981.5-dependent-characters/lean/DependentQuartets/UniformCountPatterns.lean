module
public import DependentQuartets.CountPatterns
public import DependentQuartets.UniformPatterns
@[expose] public noncomputable section
namespace DependentQuartets
open scoped BigOperators

def uniformCountPatterns (mode : Sampling) (B : Block) (capB : B.q ≤ cap mode)
    (P : Law (Fin (B.b+1))) : Law (Outcome B) :=
  P.bind (fun d => uniformPatterns mode B capB d (by have := d.isLt; omega))

theorem uniform_count_patterns_counts (mode : Sampling) (B : Block) (capB : B.q ≤ cap mode)
    (P : Law (Fin (B.b+1))) (F : ℕ → ℕ → ℕ → ℝ) :
    (∑ x : Outcome B, (uniformCountPatterns mode B capB P).mass x*
      F (count B .truth x) (count B .wrongA x) (count B .wrongB x)) =
        ∑ d : Fin (B.b+1), P.mass d*F 0 d 0 := by
  rw [uniformCountPatterns,Law.sum_bind]
  apply Finset.sum_congr rfl
  intro d hd
  rw [uniform_patterns_counts mode B capB d (by have := d.isLt; omega)]

theorem uniform_count_patterns_marginal (mode : Sampling) (B : Block) (capB : B.q ≤ cap mode)
    (P : Law (Fin (B.b+1))) (mean : (∑ d : Fin (B.b+1), P.mass d*(d.val:ℝ)) = B.b*B.q)
    (i : Fin B.b) (p : Pattern) :
    (∑ x : Outcome B, if x i = p then (uniformCountPatterns mode B capB P).mass x else 0) = witnessLaw mode B.q p := by
  have bindEq := Law.sum_bind P (fun d : Fin (B.b+1) => uniformPatterns mode B capB d (by have := d.isLt; omega))
    (fun x : Outcome B => if x i = p then (1:ℝ) else 0)
  simp only [mul_ite,mul_one,mul_zero] at bindEq
  rw [uniformCountPatterns,bindEq]
  have marg (d : Fin (B.b+1)) := uniform_patterns_marginal mode B capB d
    (show d.val ≤ B.b by have := d.isLt; omega) i p
  simp_rw [marg]
  rw [expectation_affine]
  have mu : (∑ d : Fin (B.b+1), P.mass d*((d.val:ℝ)/B.b)) = B.q := by
    simp_rw [← mul_div_assoc]
    rw [← Finset.sum_div,mean]
    have bne : (B.b:ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne B.b)
    field_simp
  rw [mu]
  exact witness_decomposition mode B.q B.pos capB p

theorem uniform_count_patterns_bad_support (mode : Sampling) (B : Block) (capB : B.q ≤ cap mode)
    (P : Law (Fin (B.b+1))) (x : Outcome B)
    (nonzero : (uniformCountPatterns mode B capB P).mass x ≠ 0) :
    count B .truth x = 0 ∧ count B .wrongB x = 0 := by
  let L := uniformCountPatterns mode B capB P
  have zero : (∑ y : Outcome B, L.mass y*((count B .truth y+count B .wrongB y:ℕ):ℝ)) = 0 := by
    have h := uniform_count_patterns_counts mode B capB P (fun t a b => ((t+b:ℕ):ℝ))
    simpa only [Nat.zero_add,Nat.cast_zero,mul_zero,Finset.sum_const_zero] using h
  have point := (Finset.sum_eq_zero_iff_of_nonneg (fun y (_ : y ∈ Finset.univ) =>
    mul_nonneg (L.nonneg y) (Nat.cast_nonneg (count B .truth y+count B .wrongB y)))).mp zero x (Finset.mem_univ x)
  have castzero : ((count B .truth x+count B .wrongB x:ℕ):ℝ) = 0 := (mul_eq_zero.mp point).resolve_left nonzero
  have natZero : count B .truth x+count B .wrongB x = 0 := by exact_mod_cast castzero
  omega

end DependentQuartets
