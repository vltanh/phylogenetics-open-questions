import EpochPrediction.Defs

open scoped BigOperators
open EpochPrediction
namespace EpochPredictionChallenge

variable {F : Type*} [Fintype F] [DecidableEq F]
variable {S T : Type*} [Fintype S] [Fintype T]

private theorem denominator_pos (e : Epoch F) (f : F) :
    0 < e.cutoff + e.total f := add_pos_of_pos_of_nonneg e.cutoff_pos (e.total_nonneg f)

theorem race_partition (e : Epoch F) (f : F) :
    e.stop f + (∑ h, e.jump f h) + e.kill f = 1 := by
  simp only [Epoch.stop, Epoch.jump, Epoch.kill, ← Finset.sum_div]
  field_simp [ne_of_gt (denominator_pos e f)] <;> ring

private theorem point_mul_sum (a : F → ℝ) (f : F) :
    ∑ u, point f u * a u = a f := by
  simp [point, ite_mul]

private theorem wave_first (jump : F → F → ℝ) (k : ℕ) (f h : F) :
    wave jump (point f) (k + 1) h = ∑ u, jump f u * wave jump (point u) k h := by
  induction k generalizing h with
  | zero =>
    simp [wave, point, mul_ite, ite_mul]
  | succ k ih =>
    change (∑ v, wave jump (point f) (k + 1) v * jump v h) =
      ∑ u, jump f u * (∑ v, wave jump (point u) k v * jump v h)
    simp only [ih, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm

private theorem wave_vanish (rank : F → ℕ) (jump : F → F → ℝ)
    (decreases : ∀ u v, jump u v ≠ 0 → rank v < rank u)
    (input : F → ℝ) (k : ℕ) (f : F) (hbound : ∀ u, input u ≠ 0 → rank u < rank f + k) :
    wave jump input k f = 0 := by
  induction k generalizing f with
  | zero =>
    rw [wave]
    by_contra hz
    have hi := hbound f hz
    omega
  | succ k ih =>
    rw [wave]
    apply Finset.sum_eq_zero
    intro u _
    by_cases hz : jump u f = 0
    · rw [hz, mul_zero]
    · have hd := decreases u f hz
      rw [ih u (fun v hv => by have hi := hbound v hv; omega), zero_mul]

private theorem rate_decreases (r : Coalescence F) (d : F → ℝ) (f h : F)
    (hn : r.allowed f h / d f ≠ 0) : r.lineages h < r.lineages f := by
  apply r.decreases
  have allowed_ne : r.allowed f h ≠ 0 := by
    intro hz
    exact hn (by simp [hz])
  exact lt_of_le_of_ne (r.allowed_nonneg f h) (Ne.symm allowed_ne)

private theorem wave_absorption (rank : F → ℕ) (jump : F → F → ℝ)
    (decreases : ∀ u v, jump u v ≠ 0 → rank v < rank u)
    (bound : ℕ) (bounded : ∀ f, rank f ≤ bound) (f : F) (terminal : F → ℝ) :
    ∑ k ∈ Finset.range (bound + 1), ∑ h, wave jump (point f) k h * terminal h =
      terminal f + ∑ u, jump f u *
        (∑ k ∈ Finset.range (bound + 1), ∑ h, wave jump (point u) k h * terminal h) := by
  have zero_at_bound (u h : F) (hne : jump f u ≠ 0) :
      wave jump (point u) bound h = 0 := by
    apply wave_vanish rank jump decreases
    intro v hv
    have hvu : u = v := by simpa [point] using hv
    subst v
    have hd := decreases f u hne
    have hf := bounded f
    omega
  have split : (∑ k ∈ Finset.range (bound + 1), ∑ h, wave jump (point f) k h * terminal h) =
      terminal f + ∑ k ∈ Finset.range bound, ∑ h, wave jump (point f) (k + 1) h * terminal h := by
    rw [Finset.sum_range_succ']
    have hzero : (∑ h, wave jump (point f) 0 h * terminal h) = terminal f := point_mul_sum terminal f
    rw [hzero, add_comm]
  rw [split, add_right_inj]
  calc
    _ = ∑ k ∈ Finset.range bound, ∑ u, ∑ h, jump f u * (wave jump (point u) k h * terminal h) := by
      simp only [wave_first, Finset.sum_mul, mul_assoc]
      apply Finset.sum_congr rfl
      intro k _
      exact Finset.sum_comm
    _ = ∑ u, ∑ k ∈ Finset.range bound, ∑ h, jump f u * (wave jump (point u) k h * terminal h) :=
      Finset.sum_comm
    _ = _ := by
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro u _
      rw [Finset.sum_range_succ]
      suffices ∑ h, jump f u * (wave jump (point u) bound h * terminal h) = 0 by rw [this, add_zero]
      apply Finset.sum_eq_zero
      intro h _
      by_cases hz : jump f u = 0
      · rw [hz, zero_mul]
      · rw [zero_at_bound u h hz, zero_mul, mul_zero]

theorem first_event (e : Epoch F) (f h : F) :
    e.kernel f h = (if f = h then e.stop f else 0) +
      ∑ u, e.jump f u * e.kernel u h := by
  let terminal : F → ℝ := fun v => if v = h then e.stop v else 0
  have single (u : F) (k : ℕ) :
      ∑ v, wave e.jump (point u) k v * terminal v = wave e.jump (point u) k h * e.stop h := by
    simp [terminal, mul_ite]
  have heq := wave_absorption e.lineages e.jump
    (rate_decreases e.toCoalescence (fun v => e.cutoff + e.total v)) e.bound e.bounded f terminal
  simp only [single] at heq
  exact heq

theorem epoch_mass (e : Epoch F) (input : F → ℝ) :
    (∑ h, e.output input h) + e.lost input = ∑ h, input h := by
  let mass (k : ℕ) := ∑ h, wave e.jump input k h
  have oneStep (k : ℕ) :
      (∑ h, (wave e.jump input k h * e.stop h + wave e.jump input k h * e.kill h)) =
        mass k - mass (k + 1) := by
    dsimp [mass]
    rw [wave, Finset.sum_comm]
    simp only [← Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro f _
    have prob := race_partition e f
    linear_combination wave e.jump input k f * prob
  have telescopes (n : ℕ) :
      ∑ k ∈ Finset.range n, (mass k - mass (k + 1)) = mass 0 - mass n := by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih]; ring
  have atBound : mass (e.bound + 1) = 0 := by
    apply Finset.sum_eq_zero
    intro h _
    apply wave_vanish e.lineages e.jump (rate_decreases e.toCoalescence (fun v => e.cutoff + e.total v))
    intro f _
    have hf := e.bounded f
    omega
  simp only [Epoch.output, Epoch.lost]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  simp only [← Finset.sum_add_distrib, oneStep, telescopes, atBound, sub_zero]
  rfl

theorem root_first_event (r : Coalescence F) (complete : F → Bool)
    (htotal : ∀ f, if complete f then r.total f = 0 else 0 < r.total f) (f : F) :
    r.rootKernel complete f = (if complete f then 1 else
      ∑ h, r.rootJump f h * r.rootKernel complete h) := by
  let terminal : F → ℝ := fun v => if complete v then 1 else 0
  have weighted (u : F) (k : ℕ) :
      ∑ v, wave r.rootJump (point u) k v * terminal v =
      ∑ v, if complete v then wave r.rootJump (point u) k v else 0 := by
    simp [terminal, mul_ite]
  have heq := wave_absorption r.lineages r.rootJump
    (rate_decreases r r.total) r.bound r.bounded f terminal
  simp only [weighted] at heq
  change r.rootKernel complete f = terminal f + ∑ u, r.rootJump f u * r.rootKernel complete u at heq
  rw [heq]
  by_cases complete_f : complete f
  · have total_zero : r.total f = 0 := by simpa [complete_f] using htotal f
    simp [terminal, complete_f, Coalescence.rootJump, total_zero]
  · simp [terminal, complete_f]

theorem posterior_sums_to_one (prior : Law S) (likelihood : S → ℝ)
    (hp : 0 < expectation prior likelihood) :
    (∑ s, posterior prior likelihood s) = 1 := by
  unfold posterior
  rw [← Finset.sum_div]
  exact div_self (ne_of_gt hp)

theorem mismatch_variance (prior : Law S) (p : S → Law T) :
    independentMismatch prior p - sharedMismatch prior p =
      ∑ g, variance prior (fun s => (p s).mass g) := by
  unfold independentMismatch sharedMismatch
  rw [sub_sub_sub_cancel_left, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro g _
  unfold variance predIndependent predShared predMarginal expectation
  set mean := ∑ s, prior.mass s * (p s).mass g with hmean
  calc
    _ = (∑ s, prior.mass s * (p s).mass g ^ 2) - mean ^ 2 := by
      congr 1
      · exact Finset.sum_congr rfl fun s _ => by ring
      · ring
    _ = _ := by
      symm
      calc
        _ = ∑ s, ((prior.mass s * (p s).mass g ^ 2 - (2 * mean) * (prior.mass s * (p s).mass g)) +
            mean ^ 2 * prior.mass s) := Finset.sum_congr rfl fun s _ => by ring
        _ = _ := by
          simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, prior.total]
          rw [← hmean]
          ring

theorem marked_transition (k : ℕ) (z : Mark) (hk : 2 ≤ k)
    (hz : numMarked z ≤ k) : (∑ y, markJump k z y) = 1 := by
  fin_cases z <;> simp [markJump, numMarked, Fin.sum_univ_succ, markMerge] <;> ring

theorem triplet_disagreement (prior : Law S) (preferred : S → Fin 3)
    (q : S → ℝ) (p : S → Law (Fin 3))
    (hform : ∀ s g, (p s).mass g = tripletMass (preferred s) (q s) g)
    (huniform : ∀ g, predMarginal prior p g = 1 / 3) :
    sharedMismatch prior p = 4 / 3 * expectation prior q -
        2 / 3 * expectation prior (fun s => (q s)^2) ∧
      independentMismatch prior p = 2 / 3 := by
  constructor
  · unfold sharedMismatch predShared expectation
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum]
    have quadratic (s : S) : ∑ g, (p s).mass g * (p s).mass g =
        1 - 4 / 3 * q s + 2 / 3 * (q s) ^ 2 := by
      simp only [hform, tripletMass, Fin.sum_univ_succ, Fin.sum_univ_zero]
      generalize preferred s = i
      fin_cases i <;> norm_num <;> ring
    simp only [quadratic]
    have expand (s : S) : prior.mass s * (1 - 4 / 3 * q s + 2 / 3 * (q s) ^ 2) =
        prior.mass s - (4 / 3) * (prior.mass s * q s) +
        (2 / 3) * (prior.mass s * (q s) ^ 2) := by ring
    simp only [expand, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, prior.total]
    ring
  · unfold independentMismatch predIndependent
    norm_num [huniform, Fin.sum_univ_succ]

end EpochPredictionChallenge
