module
public import DependentQuartets.CyclicPatterns
@[expose] public noncomputable section
namespace DependentQuartets
open scoped BigOperators

def countPatterns (mode : Sampling) (B : Block) (capB : B.q ≤ cap mode)
    (P : Law (Fin (B.b+1))) : Law (Outcome B) :=
  P.bind (fun d => cyclicPatterns mode B capB d)

theorem count_patterns_counts (mode : Sampling) (B : Block) (capB : B.q ≤ cap mode)
    (P : Law (Fin (B.b+1))) (F : ℕ → ℕ → ℕ → ℝ) :
    (∑ x : Outcome B, (countPatterns mode B capB P).mass x*
      F (count B .truth x) (count B .wrongA x) (count B .wrongB x)) =
        ∑ d : Fin (B.b+1), P.mass d*F 0 d 0 := by
  rw [countPatterns,Law.sum_bind]
  apply Finset.sum_congr rfl
  intro d hd
  rw [cyclic_patterns_counts mode B capB d (by have := d.isLt; omega)]

theorem expectation_affine {α : Type} [Fintype α] (P : Law α) (D : α → ℝ) (a b : ℝ) :
    (∑ x, P.mass x*(D x*a+(1-D x)*b)) =
      (∑ x, P.mass x*D x)*a+(1-(∑ x, P.mass x*D x))*b := by
  calc
    _ = (∑ x, P.mass x*D x*(a-b))+(∑ x, P.mass x*b) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro x hx
      ring
    _ = (∑ x, P.mass x*D x)*(a-b)+b := by
      rw [← Finset.sum_mul,← Finset.sum_mul,P.normalized,one_mul]
    _ = _ := by ring

theorem count_patterns_marginal (mode : Sampling) (B : Block) (capB : B.q ≤ cap mode)
    (P : Law (Fin (B.b+1))) (mean : (∑ d : Fin (B.b+1), P.mass d*(d.val:ℝ)) = B.b*B.q)
    (i : Fin B.b) (p : Pattern) :
    (∑ x : Outcome B, if x i = p then (countPatterns mode B capB P).mass x else 0) = witnessLaw mode B.q p := by
  have bindEq := Law.sum_bind P (fun d : Fin (B.b+1) => cyclicPatterns mode B capB d)
    (fun x : Outcome B => if x i = p then (1:ℝ) else 0)
  simp only [mul_ite,mul_one,mul_zero] at bindEq
  rw [countPatterns,bindEq]
  have marg (d : Fin (B.b+1)) := cyclic_patterns_marginal mode B capB d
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

theorem fixed_marginal_admissible (mode : Sampling) (B : Block) (capB : B.q ≤ cap mode)
    (P : Law (Outcome B))
    (marg : ∀ i p, (∑ x : Outcome B, if x i = p then P.mass x else 0) = witnessLaw mode B.q p) :
    ∀ i, (∑ x : Outcome B, if wrong (x i) then P.mass x else 0) ≤ B.q := by
  intro i
  have eq := Law.sum_map P (fun x => x i) (fun p => if wrong p then (1:ℝ) else 0)
  have stats := (witness_masses_concrete mode B.q B.pos capB).1
  have mapmass (p : Pattern) : (P.map (fun x => x i)).mass p = witnessLaw mode B.q p := marg i p
  simp_rw [mapmass] at eq
  simp only [mul_ite,mul_one,mul_zero] at eq
  rw [← eq]
  exact le_of_eq stats

end DependentQuartets
