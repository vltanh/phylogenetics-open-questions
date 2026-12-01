module
public import ObservedEwens.Conditioning
import Mathlib.Tactic

public noncomputable section
namespace ObservedEwens
open Polynomial
open scoped BigOperators

/-- With perfect resolution the coarsest sufficient summary is the number of blocks. -/
theorem perfect_profile {n : ℕ} (b v : Latent n) :
    profile (perfect n) b = profile (perfect n) v ↔ b.length = v.length := by
  have hn (w : Latent n) : numerator (perfect n) w = monomial w.length (weight w) := by
    classical
    simp [numerator, perfect, mul_ite, apply_ite (monomial _)]
  have hp (w : Latent n) : profile (perfect n) w = monomial w.length 1 := by
    simp [profile, hn, eval_monomial, C_mul_monomial, (weight_pos w).ne']
  rw [hp b, hp v]
  constructor
  · intro h
    by_contra hne
    have he := congrArg (fun p : ℝ[X] => p.coeff b.length) h
    simp [coeff_monomial, Ne.symm hne] at he
  · intro h
    rw [h]

/-- An unrestricted nuisance channel can produce any chosen distribution at every
concentration. -/
theorem unknown_channel {n : ℕ} {Y : Type*} [Fintype Y] (p : Y → ℝ)
    (hp : ∀ y, 0 ≤ p y) (hs : ∑ y, p y = 1) {t : ℝ} (ht : 0 < t) :
    observed (uninformative (n := n) p hp hs) t = p := by
  funext y
  change (∑ b : Latent n, law t b * p y) = _
  simp only [← Finset.sum_mul, law, ← Finset.sum_div, normalizing_identity,
    div_self (normalizer_pos n ht).ne', one_mul]

private theorem assignments (ms : List ℕ) : (binaryCounts ms).length = 2^ms.length := by
  induction ms with
  | nil => simp [binaryCounts]
  | cons m ms ih => simp [binaryCounts, ih, pow_succ, Nat.mul_two]

theorem fair_mass_law {n : ℕ} (b : Latent n) :
    (∀ y, 0 ≤ fairMass b y) ∧ ∑ y, fairMass b y = 1 := by
  constructor
  · intro y
    unfold fairMass
    positivity
  · have total {U : Type} [Fintype U] [DecidableEq U] (xs : List U) :
        ∑ i, (xs.count i : ℝ) = xs.length := by
      induction xs with
      | nil => simp
      | cons a xs ih =>
        simp only [List.count_cons, Nat.cast_add, Finset.sum_add_distrib, ih, List.length_cons]
        simp
    simp only [fairMass, ← Finset.sum_div]
    rw [total (reports b)]
    simp [reports, assignments]

private theorem partition_rec {n : ℕ} (f : Latent (n+1) → ℚ) :
    ∑ b, f b = ∑ b : Latent n, (f b.extendLeft + ∑ j, f (b.extendMiddle j)) := by
  rw [← (OrderedFinpartition.extendEquiv n).sum_comp f, Fintype.sum_sigma]
  simp [Fintype.sum_option]

private def summand (t : ℕ) (y : Fin 5) (b : Latent 4) : ℚ :=
  ((∏ i, (Nat.factorial (b.partSize i - 1) : ℚ)) * t ^ b.length /
    (∏ i : Fin 4, ((t : ℚ) + i.val))) *
    ((reports b).count y / (2 ^ b.length))

private theorem summand_cast (t : ℕ) (y : Fin 5) (b : Latent 4) :
    (summand t y b : ℝ) = law t b * fairMass b y := by
  simp [summand, law, normalizer, weight, fairMass]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem four_draws :
    (∑ b, summand 1 1 b) / (∑ b, summand 1 2 b) = 20 / 9 ∧
      (∑ b, summand 2 1 b) / (∑ b, summand 2 2 b) = 2 := by
  simp only [partition_rec (n := 3), partition_rec (n := 2), partition_rec (n := 1),
    partition_rec (n := 0), Fintype.sum_unique, OrderedFinpartition.default_eq]
  decide +kernel

/-- Under fair two-class reporting, observing a split 3+1 versus 2+2 after four draws
has different likelihood ratios at concentrations one and two. -/
theorem observed_count_fails :
    let A : Channel 4 (Fin 5) := ⟨fairMass, fun b => (fair_mass_law b).1, fun b => (fair_mass_law b).2⟩
    observed A 1 1 / observed A 1 2 = 20 / 9 ∧ observed A 2 1 / observed A 2 2 = 2 := by
  dsimp only
  simp only [observed]
  constructor
  · have h := congrArg (fun q : ℚ => (q : ℝ)) four_draws.1
    push_cast at h
    simpa only [summand_cast, Nat.cast_one] using h
  · have h := congrArg (fun q : ℚ => (q : ℝ)) four_draws.2
    push_cast at h
    simpa only [summand_cast, Nat.cast_ofNat] using h

end ObservedEwens
