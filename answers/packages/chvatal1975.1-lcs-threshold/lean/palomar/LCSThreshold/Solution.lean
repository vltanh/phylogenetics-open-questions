module
public import LCSThreshold.Uniform
public section

namespace LCSThresholdChallenge
open LCSThreshold Finset Filter Topology
open scoped Classical

section
theorem lcs_le {n : ℕ} (x y : Word n) : lcs x y ≤ n :=
  LCSThreshold.lcs_le x y
end

section
theorem lcs_witness {n : ℕ} (x y : Word n) :
    ∃ w : Word (lcs x y), (List.ofFn w).Sublist (List.ofFn x) ∧
      (List.ofFn w).Sublist (List.ofFn y) :=
  LCSThreshold.lcs_witness x y
end

section
theorem common_le {n : ℕ} {x y : Word n} (l : List Bool)
    (hx : l.Sublist (List.ofFn x)) (hy : l.Sublist (List.ofFn y)) :
    l.length ≤ lcs x y :=
  LCSThreshold.common_le l hx hy
end

section
theorem lcs_comm {n : ℕ} (x y : Word n) : lcs x y = lcs y x :=
  LCSThreshold.lcs_comm x y
end

section
theorem lcs_compl {n : ℕ} (x y : Word n) :
    lcs (fun i => !(x i)) (fun i => !(y i)) = lcs x y :=
  LCSThreshold.lcs_compl x y
end

section
theorem trim {n : ℕ} (x y : Word n) (h : oneBitApart x y)
    (l : List Bool) (sub : l.Sublist (List.ofFn x)) :
    ∃ r : List Bool, r.Sublist l ∧ r.Sublist (List.ofFn y) ∧ l.length ≤ r.length + 1 :=
  LCSThreshold.trim x y h l sub
end

section
theorem one_bit_lipschitz {n : ℕ} (x x' y : Word n) (h : oneBitApart x x') :
    |(lcs x y : ℝ) - (lcs x' y : ℝ)| ≤ 1 :=
  LCSThreshold.one_bit_lipschitz x x' y h
end

section
theorem superadd (n k : ℕ) :
    expectedLcs n + expectedLcs k ≤ expectedLcs (n+k) :=
  LCSThreshold.superadd n k
end

section
theorem bounded : BddAbove (Set.range fun n : ℕ => normalizedExpectation (n + 1)) :=
  LCSThreshold.bounded
end

section
theorem constant_is_limit :
    Tendsto normalizedExpectation atTop (nhds lcsConstant) :=
  LCSThreshold.constant_is_limit
end

section
theorem finite_threshold_witness (r : ℝ) :
    r < lcsConstant ↔ ∃ n : ℕ, 0 < n ∧ r < normalizedExpectation n :=
  LCSThreshold.finite_threshold_witness r
end

section
theorem cube_mgf {I : Type} [Fintype I] (f : (I → Bool) → ℝ)
    (flip : ∀ x y : I → Bool, (∃ i, ∀ j, j ≠ i → x j = y j) → |f x - f y| ≤ 1)
    (s : ℝ) :
    avg (fun x => Real.exp (s*(f x - avg f))) ≤
      Real.cosh (s/2) ^ Fintype.card I :=
  LCSThreshold.cube_mgf f flip s
end

section
theorem pair_mgf {n : ℕ} (f : WordPair n → ℝ)
    (lip : ∀ p p', neighbors p p' → |f p - f p'| ≤ 1) (s : ℝ) :
    avg (fun p => Real.exp (s * (f p - avg f))) ≤ Real.cosh (s/2) ^ (2*n) :=
  LCSThreshold.pair_mgf f lip s
end

section
theorem folded_mgf {n : ℕ} (hn : 0 < n) (s : ℝ) :
    avg (fun p : WordPair n => Real.exp (s * ((lcs p.1 p.2 : ℝ) - expectedLcs n))) ≤
      Real.cosh (s/2) ^ (2*n-1) :=
  LCSThreshold.folded_mgf hn s
end

section
theorem exp_product {α : Type} [Fintype α] (m : ℕ) (f : α → ℝ) :
    avg (fun x : Fin m → α => Real.exp (∑ i, f (x i))) =
      (avg (fun a => Real.exp (f a))) ^ m :=
  LCSThreshold.exp_product m f
end

section
theorem exp_bound {α : Type} [Fintype α] (f : α → ℝ) (E : α → Prop) (a : ℝ)
    (hit : ∀ x, E x → a ≤ f x) :
    uniformProbability E ≤ Real.exp (-a) * avg (fun x => Real.exp (f x)) :=
  LCSThreshold.exp_bound f E a hit
end

section
theorem log_average {α : Type} [Fintype α] [Nonempty α] (f : α → ℝ) :
    Real.exp (avg f) ≤ avg (fun x => Real.exp (f x)) :=
  LCSThreshold.log_average f
end

section
theorem sample_tail {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (E : Sample n m → Prop) (t s : ℝ) (hs : 0 ≤ s)
    (hit : ∀ a, E a → normalizedExpectation n + t ≤ optimalScore a) :
    uniformProbability E ≤ Real.exp (-(s*n*m*t)) * Real.cosh (s/2) ^ ((2*n-1)*m) :=
  LCSThreshold.sample_tail hn hm E t s hs hit
end

section
theorem sharp_tail {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (E : Sample n m → Prop) (t : ℝ) (ht : 0 ≤ t)
    (hit : ∀ a, E a → normalizedExpectation n + t ≤ optimalScore a) :
    uniformProbability E ≤ Real.exp (-(2 * (n:ℝ)^2 * m * t^2 / (2*n-1))) :=
  LCSThreshold.sharp_tail hn hm E t ht hit
end

section
theorem tail_bound {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (E : Sample n m → Prop) (t : ℝ) (ht : 0 ≤ t)
    (hit : ∀ a, E a → normalizedExpectation n + t ≤ optimalScore a) :
    uniformProbability E ≤ Real.exp (-((n : ℝ) * (m : ℝ)) * t ^ 2) :=
  LCSThreshold.tail_bound hn hm E t ht hit
end

section
theorem mean_le_constant {n : ℕ} (hn : 0 < n) : normalizedExpectation n ≤ lcsConstant :=
  LCSThreshold.mean_le_constant hn
end

section
theorem optimal_score_tail {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (t : ℝ) (ht : 0 ≤ t) :
    uniformProbability (fun a : Sample n m =>
      normalizedExpectation n + t ≤ optimalScore a) ≤
        Real.exp (-((n : ℝ) * (m : ℝ)) * t ^ 2) :=
  LCSThreshold.optimal_score_tail hn hm t ht
end

section
theorem feasible_score_threshold {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (score : Sample n m → ℝ) (hscore : ∀ a, score a ≤ optimalScore a)
    (r t : ℝ) (ht : 0 ≤ t) (hnull : lcsConstant ≤ r) :
    uniformProbability (fun a : Sample n m => r + t ≤ score a) ≤
      Real.exp (-((n : ℝ) * (m : ℝ)) * t ^ 2) :=
  LCSThreshold.feasible_score_threshold hn hm score hscore r t ht hnull
end

section
theorem lower_confidence_tail {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (score : Sample n m → ℝ) (hscore : ∀ a, score a ≤ optimalScore a)
    (t : ℝ) (ht : 0 ≤ t) :
    uniformProbability (fun a : Sample n m => lcsConstant < score a - t) ≤
      Real.exp (-((n : ℝ) * (m : ℝ)) * t ^ 2) :=
  LCSThreshold.lower_confidence_tail hn hm score hscore t ht
end

section
theorem fixed_design_error (hnull : lcsConstant ≤ (4 / 5 : ℝ)) :
    uniformProbability (fun a : Sample 8192 256 =>
      (4 / 5 : ℝ) + 1 / 250 ≤ optimalScore a) ≤ Real.exp (-(524288 / 15625 : ℝ)) :=
  LCSThreshold.fixed_design_error hnull
end

section
theorem reflected_mean {n : ℕ} (i : Fin (n+1)) : avg (diff i) = 0 :=
  LCSThreshold.reflected_mean i
end

section
theorem get_common (x y : List Bool) :
    ∃ l : List Bool, l.length = common x y ∧ l.Sublist x ∧ l.Sublist y :=
  LCSThreshold.get_common x y
end

section
theorem below_common {l x y : List Bool} (hx : l.Sublist x) (hy : l.Sublist y) :
    l.length ≤ common x y :=
  LCSThreshold.below_common hx hy
end

section
theorem reflected_le {n : ℕ} (i : Fin (n+1)) (p : WordPair n) :
    2 * pref i p ≤ (lcs p.1 p.2 : ℝ) + diff i p :=
  LCSThreshold.reflected_le i p
end

section
theorem reflected_lip {n : ℕ} (i : Fin (n+1)) (p p' : WordPair n) (h : neighbors p p') :
    |diff i p - diff i p'| ≤ 1 :=
  LCSThreshold.reflected_lip i p p' h
end

section
theorem pref_sensitivity {n : ℕ} (i j : Fin (n+1)) (k : ℕ) (p : WordPair n)
    (l : i.val ≤ j.val+k) (r : j.val ≤ i.val+k) :
    pref i p ≤ pref j p + k :=
  LCSThreshold.pref_sensitivity i j k p l r
end

section
theorem grid_bound (n k : ℕ) (s : ℝ) (hs : 0 < s) :
    s * (2 * avg (diagonal (n := n)) - expectedLcs n - 2*k) ≤
      Real.log (((n/(2*k+1) : ℕ):ℝ)+1) + n*s^2/4 :=
  LCSThreshold.grid_bound n k s hs
end

section
theorem diagonal_bound (n : ℕ) (s : ℝ) (hs : 0 < s) :
    s * (2 * avg (diagonal (n := n)) - expectedLcs n) ≤
      Real.log (n+1) + n*s^2/4 :=
  LCSThreshold.diagonal_bound n s hs
end

section
theorem transfer_estimate (n : ℕ) (hn : 0 < n) (s R K : ℝ) (hs : 0 < s)
    (certificate : R ≤ avg (diagonal (n := n)) + K) :
    (2*(R-K) - (Real.log (n+1) + n*s^2/4)/s) / n ≤ normalizedExpectation n :=
  LCSThreshold.transfer_estimate n hn s R K hs certificate
end

section
theorem finite_transfer (n : ℕ) (hn : n = 2^30)
    (certificate : ((n:ℝ)-24)*(429603489/2^30) ≤ avg (diagonal (n := n)) + 32) :
    (80005:ℝ)/100000 < normalizedExpectation n ∧ (80005:ℝ)/100000 < lcsConstant :=
  LCSThreshold.finite_transfer n hn certificate
end

section
theorem accumulate {n steps : ℕ} (r K : ℝ) (rule : drift n steps r K) :
    (steps:ℝ)*r ≤ avg (diagonal (n := n)) + K :=
  LCSThreshold.accumulate r K rule
end

section
theorem asymptotic_rate (w : ℕ) (r K : ℝ)
    (rule : ∀ n, w ≤ n → drift n (n-w) r K) : 2*r ≤ lcsConstant :=
  LCSThreshold.asymptotic_rate w r K rule
end

section
theorem fixed_sharp (hnull : lcsConstant ≤ (4 / 5 : ℝ)) :
    uniformProbability (fun a : Sample 8192 256 =>
      (4 / 5 : ℝ) + 1 / 250 ≤ optimalScore a) ≤
        Real.exp (-(8589934592 / 255984375 : ℝ)) :=
  LCSThreshold.fixed_sharp hnull
end

section
theorem recorded_tail (hnull : lcsConstant ≤ (4 / 5 : ℝ)) :
    uniformProbability (fun a : Sample 8192 256 =>
      (424835 / 524288 : ℝ) ≤ optimalScore a) ≤
        Real.exp (-(730242529 / 3276600 : ℝ)) :=
  LCSThreshold.recorded_tail hnull
end

section
theorem score_summary (L : ℝ) (capture : L = 1699340) :
    let U := L/(8192*256)
    U = 424835/524288 ∧ U - 1/250 = 52842231/65536000 ∧ 4/5+1/250 < U :=
  LCSThreshold.score_summary L capture
end

section
theorem stored_range (offset v : ℝ) (lo : -496486956 ≤ offset)
    (hi : offset ≤ 7844514947) (a : 0 ≤ v) (b : v ≤ 2^24-1) :
    -1 ≤ (offset + 271*v)/2^30 ∧ (offset + 271*v)/2^30 ≤ 12 :=
  LCSThreshold.stored_range offset v lo hi a b
end

section
theorem chain_range (u r l : ℝ) (lo : -1 ≤ u) (hi : u ≤ 12)
    (a : 0 ≤ r) (b : r ≤ 1) (c : 0 ≤ l) (d : l ≤ 12) :
    -16 ≤ u+1/2-l*r ∧ u+1/2-l*r ≤ 16 :=
  LCSThreshold.chain_range u r l lo hi a b c d
end

section
theorem expand_chain (u v l r : ℝ) :
    2*((u+v)/2 + 1/2 - (l+1)*r + r) =
      (u + 1/2 - l*r) + (v + 1/2 - l*r) :=
  LCSThreshold.expand_chain u v l r
end

section
theorem expand_step (u v z R r a b : ℝ)
    (check : u + (1+(a+b)/2)*R ≤ r + (v+z)/2) :
    2*(u+R) ≤ r + (v+r/2-a*R) + (z+r/2-b*R) :=
  LCSThreshold.expand_step u v z R r a b check
end

section
theorem deterministic (rule : ∀ n : ℕ, 24 ≤ n →
    drift n (n-24) (429603489/2^30) 32) :
    (859206978:ℝ)/2^30 ≤ lcsConstant ∧ (4:ℝ)/5 < lcsConstant ∧
      ∀ n : ℕ, n = 2^30 → (80005:ℝ)/100000 < normalizedExpectation n :=
  LCSThreshold.deterministic rule
end

section
theorem grid_log (n : ℕ) (hn : 335544320 ≤ n) :
    Real.log (((n/2561 : ℕ) : ℝ)+1) ≤ 12 + (n:ℝ)/335544320 - 1 :=
  LCSThreshold.grid_log n hn
end

section
theorem uniform_witness (n : ℕ) (hn : 335544320 ≤ n)
    (rule : drift n (n-24) (429603489/2^30) 32) :
    (800001:ℝ)/1000000 < normalizedExpectation n :=
  LCSThreshold.uniform_witness n hn rule
end

end LCSThresholdChallenge
