import RarefactionSpectrum.Defs

namespace RarefactionSpectrum
open Finset

theorem transform_succ (n m : ℕ) (w : ℕ → ℝ) :
    binomialTransform (n+1) w m = binomialTransform n w m + w n * (n.choose m : ℝ) := by
  simp only [binomialTransform, sum_range_succ]

theorem transform_vanishes (n m : ℕ) (w : ℕ → ℝ) (hnm : n ≤ m) :
    binomialTransform n w m = 0 := by
  apply sum_eq_zero
  intro c hc
  have hcm : c < m := lt_of_lt_of_le (mem_range.mp hc) hnm
  simp [Nat.choose_eq_zero_of_lt hcm]

theorem transform_top (n : ℕ) (w : ℕ → ℝ) :
    binomialTransform (n+1) w n = w n := by
  rw [transform_succ, transform_vanishes n n w le_rfl]
  simp

/-- Theorem 3(a): descending elimination recovers every coefficient exactly. -/
theorem recover_transform (n : ℕ) (w : ℕ → ℝ) :
    ∀ c < n, recover n (binomialTransform n w) c = w c := by
  induction n with
  | zero => intro c hc; omega
  | succ n ih =>
    intro c hc
    have htop := transform_top n w
    by_cases hcn : c = n
    · simp [recover, hcn, htop]
    · have hcn' : c < n := by omega
      have hg : (fun m => binomialTransform (n+1) w m -
          binomialTransform (n+1) w n * (n.choose m : ℝ)) =
          binomialTransform n w := by
        funext m
        rw [transform_succ, htop]
        ring
      simp only [recover, if_neg hcn, hg]
      exact ih c hcn'

/-- Theorem 3(b): a finite binomial transform is injective on its supported coefficients. -/
theorem transform_injective (n : ℕ) (u v : ℕ → ℝ)
    (hg : ∀ m < n, binomialTransform n u m = binomialTransform n v m) :
    ∀ c < n, u c = v c := by
  induction n generalizing u v with
  | zero => intro c hc; omega
  | succ n ih =>
    have htop : u n = v n := by
      simpa only [transform_top] using hg n (Nat.lt_succ_self n)
    have hlower : ∀ m < n, binomialTransform n u m = binomialTransform n v m := by
      intro m hm
      have hh := hg m (by omega)
      rw [transform_succ, transform_succ, htop] at hh
      exact add_right_cancel hh
    intro c hc
    by_cases hcn : c = n
    · simpa [hcn] using htop
    · exact ih u v hlower c (by omega)

theorem rooted_curve_deficit (N m : ℕ) (w : ℕ → ℝ) :
    rootedCurve N w m = total N w - binomialTransform N w m / (N.choose m : ℝ) := by
  unfold rootedCurve total binomialTransform
  simp_rw [mul_sub, mul_one, ← mul_div_assoc]
  rw [sum_sub_distrib, ← sum_div]

theorem rooted_curve_full (N : ℕ) (w : ℕ → ℝ) :
    rootedCurve N w N = total N w := by
  rw [rooted_curve_deficit, transform_vanishes N N w le_rfl]
  simp

/-- Theorem 4: equality at all nonempty rooted sample depths is exactly spectrum equality. -/
theorem rooted_curve_equivalence (N : ℕ) (u v : ℕ → ℝ) :
    (∀ m, 0 < m → m ≤ N → rootedCurve N u m = rootedCurve N v m) ↔
      (∀ c < N, u c = v c) := by
  constructor
  · intro hcurve
    by_cases hN : N = 0
    · intro c hc; omega
    have ht : total N u = total N v := by
      simpa only [rooted_curve_full] using hcurve N (by omega) le_rfl
    apply transform_injective N u v
    intro m hm
    by_cases hm0 : m = 0
    · simpa [binomialTransform, total, hm0] using ht
    · have hd : (N.choose m : ℝ) ≠ 0 := by
        exact_mod_cast (Nat.choose_pos (Nat.le_of_lt hm)).ne'
      have hh := hcurve m (by omega) (by omega)
      rw [rooted_curve_deficit, rooted_curve_deficit, ht] at hh
      have he : binomialTransform N u m / (N.choose m : ℝ) =
          binomialTransform N v m / (N.choose m : ℝ) := by linarith
      exact (div_left_inj₀ hd).mp he
  · intro hw m hm0 hm
    apply sum_congr rfl
    intro c hc
    rw [hw c (mem_range.mp hc)]

/-- Theorem 4's decoder: the full observed length supplies the missing zeroth deficit. -/
theorem recover_rooted_curve (N : ℕ) (w : ℕ → ℝ) :
    ∀ c < N,
      recover N (fun m => (N.choose m : ℝ) *
        (rootedCurve N w N - rootedCurve N w m)) c = w c := by
  have hg : (fun m => (N.choose m : ℝ) *
      (rootedCurve N w N - rootedCurve N w m)) = binomialTransform N w := by
    funext m
    rw [rooted_curve_full, rooted_curve_deficit]
    by_cases hm : m ≤ N
    · have hd : (N.choose m : ℝ) ≠ 0 := by
        exact_mod_cast (Nat.choose_pos hm).ne'
      field_simp [hd]
      ring
    · have hNm : N < m := by omega
      rw [Nat.choose_eq_zero_of_lt hNm, transform_vanishes N m w (by omega)]
      simp
  rw [hg]
  exact recover_transform N w

theorem unrooted_curve_deficit (N h m : ℕ) (w : ℕ → ℝ) (hm : 0 < m) :
    unrootedCurve N h w m =
      total h w - unrootedDeficit N h w m / (N.choose m : ℝ) := by
  unfold unrootedCurve unrootedKernel total unrootedDeficit
  simp only [if_neg hm.ne']
  simp_rw [mul_sub, mul_one, mul_add, ← mul_div_assoc]
  rw [sum_sub_distrib, sum_sub_distrib, sum_add_distrib, ← sum_div, ← sum_div]
  ring

theorem unrooted_curve_full (N h : ℕ) (w : ℕ → ℝ)
    (hN : 0 < N) (hhalf : 2*h ≤ N) :
    unrootedCurve N h w N = total h w := by
  rw [unrooted_curve_deficit N h N w hN]
  have hz : unrootedDeficit N h w N = 0 := by
    apply sum_eq_zero
    intro c hc
    have hc' := mem_range.mp hc
    have hl : c+1 < N := by omega
    have hr : N-(c+1) < N := by omega
    simp [Nat.choose_eq_zero_of_lt hl, Nat.choose_eq_zero_of_lt hr]
  rw [hz]
  simp

/-- The unit diagonal in the high-depth unrooted transform. -/
theorem unrooted_deficit_step (N h j : ℕ) (w : ℕ → ℝ)
    (hhalf : 2*h ≤ N) (hj : j+1 < h) :
    unrootedDeficit N h w (N-(j+1)) =
      (∑ c ∈ range j, w c * ((N-(c+1)).choose (N-(j+1)) : ℝ)) + w j := by
  have hm : h < N-(j+1) := by omega
  have hsmall : unrootedDeficit N h w (N-(j+1)) =
      ∑ c ∈ range h, w c * ((N-(c+1)).choose (N-(j+1)) : ℝ) := by
    apply sum_congr rfl
    intro c hc
    have hc' := mem_range.mp hc
    have hz : c+1 < N-(j+1) := by omega
    simp [Nat.choose_eq_zero_of_lt hz]
  rw [hsmall]
  have hrestrict :
      (∑ c ∈ range (j+1), w c * ((N-(c+1)).choose (N-(j+1)) : ℝ)) =
      ∑ c ∈ range h, w c * ((N-(c+1)).choose (N-(j+1)) : ℝ) := by
    apply sum_subset (range_mono (by omega))
    intro c hc hnot
    have hc' := mem_range.mp hc
    have hnot' : j+1 ≤ c := by simpa only [mem_range, not_lt] using hnot
    have hz : N-(c+1) < N-(j+1) := by omega
    simp [Nat.choose_eq_zero_of_lt hz]
  rw [← hrestrict, sum_range_succ]
  simp

/-- Theorem 5: the highest h depths determine every active unrooted coefficient.
Any bound h on the smaller split side works; universally take h = floor(N/2). -/
theorem unrooted_tail_equivalence (N h : ℕ) (u v : ℕ → ℝ)
    (hN : 0 < N) (hhalf : 2*h ≤ N) :
    (∀ m, N-h < m → m ≤ N → unrootedCurve N h u m = unrootedCurve N h v m) ↔
      (∀ c < h, u c = v c) := by
  constructor
  · intro hcurve
    by_cases hh0 : h = 0
    · intro c hc; omega
    have ht : total h u = total h v := by
      simpa only [unrooted_curve_full N h u hN hhalf,
        unrooted_curve_full N h v hN hhalf] using hcurve N (by omega) le_rfl
    have hp : ∀ j, j+1 < h → u j = v j := by
      intro j
      induction j using Nat.strong_induction_on with
      | ind j ih =>
        intro hj
        let m := N-(j+1)
        have hm0 : 0 < m := by dsimp [m]; omega
        have hmN : m ≤ N := Nat.sub_le _ _
        have hmt : N-h < m := by dsimp [m]; omega
        have hd : (N.choose m : ℝ) ≠ 0 := by
          exact_mod_cast (Nat.choose_pos hmN).ne'
        have ho := hcurve m hmt hmN
        rw [unrooted_curve_deficit N h m u hm0,
          unrooted_curve_deficit N h m v hm0, ht] at ho
        have hquot : unrootedDeficit N h u m / (N.choose m : ℝ) =
            unrootedDeficit N h v m / (N.choose m : ℝ) := by linarith
        have he := (div_left_inj₀ hd).mp hquot
        dsimp [m] at he
        rw [unrooted_deficit_step N h j u hhalf hj,
          unrooted_deficit_step N h j v hhalf hj] at he
        have hs :
            (∑ c ∈ range j, u c * ((N-(c+1)).choose (N-(j+1)) : ℝ)) =
            ∑ c ∈ range j, v c * ((N-(c+1)).choose (N-(j+1)) : ℝ) := by
          apply sum_congr rfl
          intro c hc
          rw [ih c (mem_range.mp hc) (by have := mem_range.mp hc; omega)]
        rw [hs] at he
        exact add_left_cancel he
    intro c hc
    by_cases hlast : c = h-1
    · have hh : h = (h-1)+1 := by omega
      have hs : (∑ j ∈ range (h-1), u j) = ∑ j ∈ range (h-1), v j := by
        apply sum_congr rfl
        intro j hj
        exact hp j (by have := mem_range.mp hj; omega)
      unfold total at ht
      rw [hh, sum_range_succ, sum_range_succ, hs] at ht
      simpa only [hlast] using add_left_cancel ht
    · exact hp c (by omega)
  · intro hw m hmt hmN
    apply sum_congr rfl
    intro c hc
    rw [hw c (mem_range.mp hc)]

/-- Theorem 5 also characterizes equality of the complete unrooted curve. -/
theorem unrooted_curve_equivalence (N h : ℕ) (u v : ℕ → ℝ)
    (hN : 0 < N) (hhalf : 2*h ≤ N) :
    (∀ m, 0 < m → m ≤ N → unrootedCurve N h u m = unrootedCurve N h v m) ↔
      (∀ c < h, u c = v c) := by
  constructor
  · intro hc
    apply (unrooted_tail_equivalence N h u v hN hhalf).mp
    intro m hm hmN
    exact hc m (by omega) hmN
  · intro hw m hm hmN
    apply sum_congr rfl
    intro c hc
    rw [hw c (mem_range.mp hc)]

end RarefactionSpectrum
