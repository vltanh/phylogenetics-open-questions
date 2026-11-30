import LeafVariance.PdaClosed

namespace LeafVariance

abbrev Sequence := ℕ → ℚ

def convolution (f g : Sequence) (n : ℕ) : ℚ :=
  ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, f ij.1 * g ij.2

def euler (f : Sequence) (n : ℕ) : ℚ := (n : ℚ) * f n

def leafSequence (n : ℕ) : ℚ := if n = 1 then 1 else 0

def series00 (n : ℕ) : ℚ :=
  (1 / 2 : ℚ) * coeffKernel 0 n + (-1 / 2 : ℚ) * coeffKernel (-1) n

theorem choose_step (a : ℚ) (n : ℕ) :
    ((n : ℚ) + 1) * Ring.choose a (n + 1) =
      (a - n) * Ring.choose a n := by
  have h := Ring.choose_smul_choose a (n := n + 1) (k := n) (by omega)
  simpa only [Nat.choose_succ_self_right, Nat.add_sub_cancel_left,
    Ring.choose_one_right, nsmul_eq_mul, Nat.cast_add, Nat.cast_one, mul_comm] using h

theorem kernel_choose (r : ℤ) (n : ℕ) :
    coeffKernel r n = (-4 : ℚ) ^ n * Ring.choose (-(r : ℚ) / 2) n := by
  induction n with
  | zero => simp [coeffKernel, Ring.choose_zero_right]
  | succ n ih =>
      have hn : (n : ℚ) + 1 ≠ 0 := by positivity
      rw [pda_kernel_succ, ih, pow_succ]
      have h := choose_step (-(r : ℚ) / 2) n
      field_simp [hn]
      simp only [neg_div] at h ⊢
      linear_combination 4 * h

/-- Generalized Vandermonde, proved from the rational binomial theorem. -/
theorem kernel_convolution (r s : ℤ) (n : ℕ) :
    convolution (coeffKernel r) (coeffKernel s) n = coeffKernel (r + s) n := by
  unfold convolution
  simp_rw [kernel_choose]
  have hsum :
      (∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n,
        ((-4 : ℚ) ^ ij.1 * Ring.choose (-(r : ℚ) / 2) ij.1) *
        ((-4 : ℚ) ^ ij.2 * Ring.choose (-(s : ℚ) / 2) ij.2)) =
      (-4 : ℚ) ^ n *
        ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n,
          Ring.choose (-(r : ℚ) / 2) ij.1 * Ring.choose (-(s : ℚ) / 2) ij.2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro ij hij
    have h := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
    rw [← h, pow_add]
    ring
  rw [hsum, ← Ring.add_choose_eq n (Commute.all _ _)]
  congr 2
  push_cast
  ring

theorem kernel_raise (r : ℤ) (n : ℕ) :
    (r : ℚ) * coeffKernel (r + 2) n =
      (2 * (n : ℚ) + r) * coeffKernel r n := by
  induction n with
  | zero => simp [coeffKernel]
  | succ n ih =>
      have hn : (n : ℚ) + 1 ≠ 0 := by positivity
      rw [pda_kernel_succ, pda_kernel_succ]
      push_cast
      field_simp [hn]
      linear_combination (4 * (n : ℚ) + 2 * (r : ℚ) + 4) * ih

theorem euler_kernel (r : ℤ) (n : ℕ) :
    euler (coeffKernel r) n =
      ((r : ℚ) / 2) * (coeffKernel (r + 2) n - coeffKernel r n) := by
  unfold euler
  linear_combination -(kernel_raise r n) / 2

theorem convolution_add_left (f g h : Sequence) (n : ℕ) :
    convolution (fun k => f k + g k) h n = convolution f h n + convolution g h n := by
  simp [convolution, add_mul, Finset.sum_add_distrib]

theorem convolution_add_right (f g h : Sequence) (n : ℕ) :
    convolution f (fun k => g k + h k) n = convolution f g n + convolution f h n := by
  simp [convolution, mul_add, Finset.sum_add_distrib]

theorem convolution_sub_left (f g h : Sequence) (n : ℕ) :
    convolution (fun k => f k - g k) h n = convolution f h n - convolution g h n := by
  simp [convolution, sub_mul, Finset.sum_sub_distrib]

theorem convolution_sub_right (f g h : Sequence) (n : ℕ) :
    convolution f (fun k => g k - h k) n = convolution f g n - convolution f h n := by
  simp [convolution, mul_sub, Finset.sum_sub_distrib]

theorem convolution_scale_left (a : ℚ) (f g : Sequence) (n : ℕ) :
    convolution (fun k => a * f k) g n = a * convolution f g n := by
  simp [convolution, mul_assoc, Finset.mul_sum]

theorem convolution_scale_right (a : ℚ) (f g : Sequence) (n : ℕ) :
    convolution f (fun k => a * g k) n = a * convolution f g n := by
  unfold convolution
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro ij hij
  ring

theorem euler_add (f g : Sequence) (n : ℕ) :
    euler (fun k => f k + g k) n = euler f n + euler g n := by
  simp [euler, mul_add]

theorem euler_scale (a : ℚ) (f : Sequence) (n : ℕ) :
    euler (fun k => a * f k) n = a * euler f n := by
  simp [euler, mul_assoc, mul_comm, mul_left_comm]

theorem euler_sub (f g : Sequence) (n : ℕ) :
    euler (fun k => f k - g k) n = euler f n - euler g n := by
  simp [euler, mul_sub]

theorem kernel_minus_two (n : ℕ) :
    coeffKernel (-2) n = coeffKernel 0 n - 4 * leafSequence n := by
  cases n with
  | zero => norm_num [coeffKernel, leafSequence]
  | succ n =>
      have h0 := pda_kernel_zero (n + 1) (by omega)
      cases n with
      | zero => norm_num [coeffKernel, leafSequence]
      | succ n =>
          have hz : ∀ m : ℕ, coeffKernel (-2) (m + 2) = 0 := by
            intro m
            induction m with
            | zero => norm_num [coeffKernel]
            | succ m ih =>
                rw [show m.succ + 2 = (m + 2) + 1 by omega, pda_kernel_succ, ih, zero_mul]
          rw [hz, h0]
          simp [leafSequence]

/-- The finite coefficient identity for the one-leaf term. -/
theorem leafSequence_kernel (n : ℕ) :
    leafSequence n = (coeffKernel 0 n - coeffKernel (-2) n) / 4 := by
  rw [kernel_minus_two]
  ring

/-- Function equalities let coefficient algebra rewrite under nested Euler operators. -/
theorem convolution_add_left_seq (f g h : Sequence) :
    convolution (fun k => f k + g k) h =
      fun k => convolution f h k + convolution g h k := by
  funext n
  exact convolution_add_left f g h n

theorem convolution_add_right_seq (f g h : Sequence) :
    convolution f (fun k => g k + h k) =
      fun k => convolution f g k + convolution f h k := by
  funext n
  exact convolution_add_right f g h n

theorem convolution_sub_left_seq (f g h : Sequence) :
    convolution (fun k => f k - g k) h =
      fun k => convolution f h k - convolution g h k := by
  funext n
  exact convolution_sub_left f g h n

theorem convolution_sub_right_seq (f g h : Sequence) :
    convolution f (fun k => g k - h k) =
      fun k => convolution f g k - convolution f h k := by
  funext n
  exact convolution_sub_right f g h n

theorem convolution_scale_left_seq (a : ℚ) (f g : Sequence) :
    convolution (fun k => a * f k) g = fun k => a * convolution f g k := by
  funext n
  exact convolution_scale_left a f g n

theorem convolution_scale_right_seq (a : ℚ) (f g : Sequence) :
    convolution f (fun k => a * g k) = fun k => a * convolution f g k := by
  funext n
  exact convolution_scale_right a f g n

theorem kernel_convolution_seq (r s : ℤ) :
    convolution (coeffKernel r) (coeffKernel s) = coeffKernel (r + s) := by
  funext n
  exact kernel_convolution r s n

theorem euler_add_seq (f g : Sequence) :
    euler (fun k => f k + g k) = fun k => euler f k + euler g k := by
  funext n
  exact euler_add f g n

theorem euler_sub_seq (f g : Sequence) :
    euler (fun k => f k - g k) = fun k => euler f k - euler g k := by
  funext n
  exact euler_sub f g n

theorem euler_scale_seq (a : ℚ) (f : Sequence) :
    euler (fun k => a * f k) = fun k => a * euler f k := by
  funext n
  exact euler_scale a f n

theorem euler_kernel_seq (r : ℤ) :
    euler (coeffKernel r) =
      fun k => ((r : ℚ) / 2) * (coeffKernel (r + 2) k - coeffKernel r k) := by
  funext n
  exact euler_kernel r n

end LeafVariance
