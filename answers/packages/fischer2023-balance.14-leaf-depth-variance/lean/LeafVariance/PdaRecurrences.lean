import LeafVariance.PdaTrees

namespace LeafVariance

/-- Nine fixed root-grafting equations, ordered as in `degrees`. -/
def rootUpdate (A : Fin 9 → Sequence) (j : Fin 9) (n : ℕ) : ℚ :=
  match j.val with
  | 0 => 1 * (convolution (A 0) (A 0)) n
  | 1 => 1 * (convolution (A 1) (A 0)) n +
      1 * (convolution (A 0) (A 1)) n +
      1 * ((euler^[1]) (convolution (A 0) (A 0))) n
  | 2 => 2 * (convolution (A 1) (A 0)) n +
      1 * (convolution (A 2) (A 0)) n +
      2 * (convolution (A 0) (A 1)) n +
      1 * (convolution (A 0) (A 2)) n +
      1 * ((euler^[1]) (convolution (A 0) (A 0))) n
  | 3 => 1 * (convolution (A 3) (A 0)) n +
      2 * (convolution (A 1) (A 1)) n +
      2 * ((euler^[1]) (convolution (A 1) (A 0))) n +
      1 * (convolution (A 0) (A 3)) n +
      2 * ((euler^[1]) (convolution (A 0) (A 1))) n +
      1 * ((euler^[2]) (convolution (A 0) (A 0))) n
  | 4 => 2 * (convolution (A 3) (A 0)) n +
      1 * (convolution (A 4) (A 0)) n +
      4 * (convolution (A 1) (A 1)) n +
      1 * (convolution (A 1) (A 2)) n +
      3 * ((euler^[1]) (convolution (A 1) (A 0))) n +
      1 * (convolution (A 2) (A 1)) n +
      1 * ((euler^[1]) (convolution (A 2) (A 0))) n +
      2 * (convolution (A 0) (A 3)) n +
      1 * (convolution (A 0) (A 4)) n +
      3 * ((euler^[1]) (convolution (A 0) (A 1))) n +
      1 * ((euler^[1]) (convolution (A 0) (A 2))) n +
      1 * ((euler^[2]) (convolution (A 0) (A 0))) n
  | 5 => 1 * (convolution (A 5) (A 0)) n +
      3 * (convolution (A 3) (A 1)) n +
      3 * ((euler^[1]) (convolution (A 3) (A 0))) n +
      3 * (convolution (A 1) (A 3)) n +
      6 * ((euler^[1]) (convolution (A 1) (A 1))) n +
      3 * ((euler^[2]) (convolution (A 1) (A 0))) n +
      1 * (convolution (A 0) (A 5)) n +
      3 * ((euler^[1]) (convolution (A 0) (A 3))) n +
      3 * ((euler^[2]) (convolution (A 0) (A 1))) n +
      1 * ((euler^[3]) (convolution (A 0) (A 0))) n
  | 6 => 4 * (convolution (A 3) (A 0)) n +
      4 * (convolution (A 4) (A 0)) n +
      8 * (convolution (A 1) (A 1)) n +
      4 * (convolution (A 1) (A 2)) n +
      4 * ((euler^[1]) (convolution (A 1) (A 0))) n +
      1 * (convolution (A 6) (A 0)) n +
      4 * (convolution (A 2) (A 1)) n +
      2 * (convolution (A 2) (A 2)) n +
      2 * ((euler^[1]) (convolution (A 2) (A 0))) n +
      4 * (convolution (A 0) (A 3)) n +
      4 * (convolution (A 0) (A 4)) n +
      4 * ((euler^[1]) (convolution (A 0) (A 1))) n +
      1 * (convolution (A 0) (A 6)) n +
      2 * ((euler^[1]) (convolution (A 0) (A 2))) n +
      1 * ((euler^[2]) (convolution (A 0) (A 0))) n
  | 7 => 2 * (convolution (A 5) (A 0)) n +
      1 * (convolution (A 7) (A 0)) n +
      6 * (convolution (A 3) (A 1)) n +
      1 * (convolution (A 3) (A 2)) n +
      5 * ((euler^[1]) (convolution (A 3) (A 0))) n +
      2 * (convolution (A 4) (A 1)) n +
      2 * ((euler^[1]) (convolution (A 4) (A 0))) n +
      6 * (convolution (A 1) (A 3)) n +
      2 * (convolution (A 1) (A 4)) n +
      10 * ((euler^[1]) (convolution (A 1) (A 1))) n +
      2 * ((euler^[1]) (convolution (A 1) (A 2))) n +
      4 * ((euler^[2]) (convolution (A 1) (A 0))) n +
      1 * (convolution (A 2) (A 3)) n +
      2 * ((euler^[1]) (convolution (A 2) (A 1))) n +
      1 * ((euler^[2]) (convolution (A 2) (A 0))) n +
      2 * (convolution (A 0) (A 5)) n +
      1 * (convolution (A 0) (A 7)) n +
      5 * ((euler^[1]) (convolution (A 0) (A 3))) n +
      2 * ((euler^[1]) (convolution (A 0) (A 4))) n +
      4 * ((euler^[2]) (convolution (A 0) (A 1))) n +
      1 * ((euler^[2]) (convolution (A 0) (A 2))) n +
      1 * ((euler^[3]) (convolution (A 0) (A 0))) n
  | 8 => 1 * (convolution (A 8) (A 0)) n +
      4 * (convolution (A 5) (A 1)) n +
      4 * ((euler^[1]) (convolution (A 5) (A 0))) n +
      6 * (convolution (A 3) (A 3)) n +
      12 * ((euler^[1]) (convolution (A 3) (A 1))) n +
      6 * ((euler^[2]) (convolution (A 3) (A 0))) n +
      4 * (convolution (A 1) (A 5)) n +
      12 * ((euler^[1]) (convolution (A 1) (A 3))) n +
      12 * ((euler^[2]) (convolution (A 1) (A 1))) n +
      4 * ((euler^[3]) (convolution (A 1) (A 0))) n +
      1 * (convolution (A 0) (A 8)) n +
      4 * ((euler^[1]) (convolution (A 0) (A 5))) n +
      6 * ((euler^[2]) (convolution (A 0) (A 3))) n +
      4 * ((euler^[3]) (convolution (A 0) (A 1))) n +
      1 * ((euler^[4]) (convolution (A 0) (A 0))) n
  | _ => 0

def rootExpanded (j : Fin 9) (n : ℚ) (l r : Tree) : ℚ :=
  match j.val with
  | 0 => (1 * n ^ 0) * (treeMonomial 0 l * treeMonomial 0 r)
  | 1 => (1 * n ^ 0) * (treeMonomial 1 l * treeMonomial 0 r) +
      (1 * n ^ 0) * (treeMonomial 0 l * treeMonomial 1 r) +
      (1 * n ^ 1) * (treeMonomial 0 l * treeMonomial 0 r)
  | 2 => (2 * n ^ 0) * (treeMonomial 1 l * treeMonomial 0 r) +
      (1 * n ^ 0) * (treeMonomial 2 l * treeMonomial 0 r) +
      (2 * n ^ 0) * (treeMonomial 0 l * treeMonomial 1 r) +
      (1 * n ^ 0) * (treeMonomial 0 l * treeMonomial 2 r) +
      (1 * n ^ 1) * (treeMonomial 0 l * treeMonomial 0 r)
  | 3 => (1 * n ^ 0) * (treeMonomial 3 l * treeMonomial 0 r) +
      (2 * n ^ 0) * (treeMonomial 1 l * treeMonomial 1 r) +
      (2 * n ^ 1) * (treeMonomial 1 l * treeMonomial 0 r) +
      (1 * n ^ 0) * (treeMonomial 0 l * treeMonomial 3 r) +
      (2 * n ^ 1) * (treeMonomial 0 l * treeMonomial 1 r) +
      (1 * n ^ 2) * (treeMonomial 0 l * treeMonomial 0 r)
  | 4 => (2 * n ^ 0) * (treeMonomial 3 l * treeMonomial 0 r) +
      (1 * n ^ 0) * (treeMonomial 4 l * treeMonomial 0 r) +
      (4 * n ^ 0) * (treeMonomial 1 l * treeMonomial 1 r) +
      (1 * n ^ 0) * (treeMonomial 1 l * treeMonomial 2 r) +
      (3 * n ^ 1) * (treeMonomial 1 l * treeMonomial 0 r) +
      (1 * n ^ 0) * (treeMonomial 2 l * treeMonomial 1 r) +
      (1 * n ^ 1) * (treeMonomial 2 l * treeMonomial 0 r) +
      (2 * n ^ 0) * (treeMonomial 0 l * treeMonomial 3 r) +
      (1 * n ^ 0) * (treeMonomial 0 l * treeMonomial 4 r) +
      (3 * n ^ 1) * (treeMonomial 0 l * treeMonomial 1 r) +
      (1 * n ^ 1) * (treeMonomial 0 l * treeMonomial 2 r) +
      (1 * n ^ 2) * (treeMonomial 0 l * treeMonomial 0 r)
  | 5 => (1 * n ^ 0) * (treeMonomial 5 l * treeMonomial 0 r) +
      (3 * n ^ 0) * (treeMonomial 3 l * treeMonomial 1 r) +
      (3 * n ^ 1) * (treeMonomial 3 l * treeMonomial 0 r) +
      (3 * n ^ 0) * (treeMonomial 1 l * treeMonomial 3 r) +
      (6 * n ^ 1) * (treeMonomial 1 l * treeMonomial 1 r) +
      (3 * n ^ 2) * (treeMonomial 1 l * treeMonomial 0 r) +
      (1 * n ^ 0) * (treeMonomial 0 l * treeMonomial 5 r) +
      (3 * n ^ 1) * (treeMonomial 0 l * treeMonomial 3 r) +
      (3 * n ^ 2) * (treeMonomial 0 l * treeMonomial 1 r) +
      (1 * n ^ 3) * (treeMonomial 0 l * treeMonomial 0 r)
  | 6 => (4 * n ^ 0) * (treeMonomial 3 l * treeMonomial 0 r) +
      (4 * n ^ 0) * (treeMonomial 4 l * treeMonomial 0 r) +
      (8 * n ^ 0) * (treeMonomial 1 l * treeMonomial 1 r) +
      (4 * n ^ 0) * (treeMonomial 1 l * treeMonomial 2 r) +
      (4 * n ^ 1) * (treeMonomial 1 l * treeMonomial 0 r) +
      (1 * n ^ 0) * (treeMonomial 6 l * treeMonomial 0 r) +
      (4 * n ^ 0) * (treeMonomial 2 l * treeMonomial 1 r) +
      (2 * n ^ 0) * (treeMonomial 2 l * treeMonomial 2 r) +
      (2 * n ^ 1) * (treeMonomial 2 l * treeMonomial 0 r) +
      (4 * n ^ 0) * (treeMonomial 0 l * treeMonomial 3 r) +
      (4 * n ^ 0) * (treeMonomial 0 l * treeMonomial 4 r) +
      (4 * n ^ 1) * (treeMonomial 0 l * treeMonomial 1 r) +
      (1 * n ^ 0) * (treeMonomial 0 l * treeMonomial 6 r) +
      (2 * n ^ 1) * (treeMonomial 0 l * treeMonomial 2 r) +
      (1 * n ^ 2) * (treeMonomial 0 l * treeMonomial 0 r)
  | 7 => (2 * n ^ 0) * (treeMonomial 5 l * treeMonomial 0 r) +
      (1 * n ^ 0) * (treeMonomial 7 l * treeMonomial 0 r) +
      (6 * n ^ 0) * (treeMonomial 3 l * treeMonomial 1 r) +
      (1 * n ^ 0) * (treeMonomial 3 l * treeMonomial 2 r) +
      (5 * n ^ 1) * (treeMonomial 3 l * treeMonomial 0 r) +
      (2 * n ^ 0) * (treeMonomial 4 l * treeMonomial 1 r) +
      (2 * n ^ 1) * (treeMonomial 4 l * treeMonomial 0 r) +
      (6 * n ^ 0) * (treeMonomial 1 l * treeMonomial 3 r) +
      (2 * n ^ 0) * (treeMonomial 1 l * treeMonomial 4 r) +
      (10 * n ^ 1) * (treeMonomial 1 l * treeMonomial 1 r) +
      (2 * n ^ 1) * (treeMonomial 1 l * treeMonomial 2 r) +
      (4 * n ^ 2) * (treeMonomial 1 l * treeMonomial 0 r) +
      (1 * n ^ 0) * (treeMonomial 2 l * treeMonomial 3 r) +
      (2 * n ^ 1) * (treeMonomial 2 l * treeMonomial 1 r) +
      (1 * n ^ 2) * (treeMonomial 2 l * treeMonomial 0 r) +
      (2 * n ^ 0) * (treeMonomial 0 l * treeMonomial 5 r) +
      (1 * n ^ 0) * (treeMonomial 0 l * treeMonomial 7 r) +
      (5 * n ^ 1) * (treeMonomial 0 l * treeMonomial 3 r) +
      (2 * n ^ 1) * (treeMonomial 0 l * treeMonomial 4 r) +
      (4 * n ^ 2) * (treeMonomial 0 l * treeMonomial 1 r) +
      (1 * n ^ 2) * (treeMonomial 0 l * treeMonomial 2 r) +
      (1 * n ^ 3) * (treeMonomial 0 l * treeMonomial 0 r)
  | 8 => (1 * n ^ 0) * (treeMonomial 8 l * treeMonomial 0 r) +
      (4 * n ^ 0) * (treeMonomial 5 l * treeMonomial 1 r) +
      (4 * n ^ 1) * (treeMonomial 5 l * treeMonomial 0 r) +
      (6 * n ^ 0) * (treeMonomial 3 l * treeMonomial 3 r) +
      (12 * n ^ 1) * (treeMonomial 3 l * treeMonomial 1 r) +
      (6 * n ^ 2) * (treeMonomial 3 l * treeMonomial 0 r) +
      (4 * n ^ 0) * (treeMonomial 1 l * treeMonomial 5 r) +
      (12 * n ^ 1) * (treeMonomial 1 l * treeMonomial 3 r) +
      (12 * n ^ 2) * (treeMonomial 1 l * treeMonomial 1 r) +
      (4 * n ^ 3) * (treeMonomial 1 l * treeMonomial 0 r) +
      (1 * n ^ 0) * (treeMonomial 0 l * treeMonomial 8 r) +
      (4 * n ^ 1) * (treeMonomial 0 l * treeMonomial 5 r) +
      (6 * n ^ 2) * (treeMonomial 0 l * treeMonomial 3 r) +
      (4 * n ^ 3) * (treeMonomial 0 l * treeMonomial 1 r) +
      (1 * n ^ 4) * (treeMonomial 0 l * treeMonomial 0 r)
  | _ => 0

def candidate (j : Fin 9) : Sequence :=
  ![series00, series10, series01, series20, series11, series30,
    series02, series21, series40] j

theorem rootPolynomial_expanded (j : Fin 9) (n : ℚ) (l r : Tree) :
    rootPolynomial j n l r = rootExpanded j n l r := by
  fin_cases j <;> norm_num [rootPolynomial, rootExpanded, treeMonomial, degrees] <;> ring

theorem splitSum_rootExpanded (j : Fin 9) (n : ℕ) :
    splitSum n (rootExpanded j (n : ℚ)) = rootUpdate rawMoment j n := by
  change splitSum n (fun l r => rootExpanded j (n : ℚ) l r) = _
  fin_cases j <;> dsimp only [rootExpanded, rootUpdate] <;>
    simp only [splitSum_add, splitSum_scale, splitSum_product,
      Function.iterate_succ_apply', Function.iterate_zero, id_eq, euler] <;>
    delta rawMoment <;> ring

theorem rawMoment_recurrence (j : Fin 9) (n : ℕ) :
    rawMoment j n = (if j = 0 then leafSequence n else 0) + rootUpdate rawMoment j n := by
  rw [rawMoment_split]
  have hExpanded : rootPolynomial j (n : ℚ) = rootExpanded j (n : ℚ) := by
    funext l r
    exact rootPolynomial_expanded j n l r
  rw [hExpanded, splitSum_rootExpanded]

theorem candidate_zero (j : Fin 9) : candidate j 0 = 0 := by
  fin_cases j <;> norm_num [candidate, series00, series01, series02, series10,
    series11, series20, series21, series30, series40, coeffKernel]

/-- The complete table is checked by Vandermonde and the coefficient shift. -/
theorem candidate_recurrence (j : Fin 9) (n : ℕ) :
    candidate j n = (if j = 0 then leafSequence n else 0) + rootUpdate candidate j n := by
  fin_cases j <;> dsimp only [candidate, rootUpdate]
  all_goals
    delta series00 series01 series02 series10 series11 series20 series21 series30 series40
    norm_num
    simp only [Function.iterate_succ_apply', Function.iterate_zero, id_eq,
      ← neg_mul,
      leafSequence_kernel, convolution_add_left, convolution_add_right,
      convolution_sub_left, convolution_sub_right, convolution_scale_left, convolution_scale_right,
      convolution_add_left_seq, convolution_add_right_seq, convolution_sub_left_seq,
      convolution_sub_right_seq, convolution_scale_left_seq, convolution_scale_right_seq,
      kernel_convolution, kernel_convolution_seq, euler_add, euler_sub, euler_scale, euler_kernel,
      euler_add_seq, euler_sub_seq, euler_scale_seq, euler_kernel_seq]
    norm_num <;> ring

theorem rootUpdate_congr (A B : Fin 9 → Sequence) (j : Fin 9) (n : ℕ)
    (h : ∀ i k, convolution (A i) (A k) n = convolution (B i) (B k) n) :
    rootUpdate A j n = rootUpdate B j n := by
  fin_cases j <;>
    simp only [rootUpdate, Function.iterate_succ_apply', Function.iterate_zero, id_eq, euler, h]

/-- Uniqueness is by leaf number. Endpoints vanish because there is no zero-leaf tree. -/
theorem rawMoment_candidate (n : ℕ) (j : Fin 9) : rawMoment j n = candidate j n := by
  induction n using Nat.strong_induction_on generalizing j with
  | ind n ih =>
      have hc (i k : Fin 9) :
          convolution (rawMoment i) (rawMoment k) n =
            convolution (candidate i) (candidate k) n := by
        unfold convolution
        apply Finset.sum_congr rfl
        intro pq hpq
        have hp := Finset.HasAntidiagonal.mem_antidiagonal.mp hpq
        by_cases h0 : pq.1 = 0
        · simp [h0, rawMoment_zero, candidate_zero]
        by_cases h1 : pq.2 = 0
        · simp [h1, rawMoment_zero, candidate_zero]
        rw [ih pq.1 (by omega) i, ih pq.2 (by omega) k]
      rw [rawMoment_recurrence, candidate_recurrence,
        rootUpdate_congr rawMoment candidate j n hc]

end LeafVariance
