module

public import LocusQuartets.KingmanBoundedPair

set_option autoImplicit false

@[expose] public noncomputable section

namespace LocusQuartets.Kingman.Bounded

open scoped NNReal

/-- At a population join the indicated lineages arrive. Then all live
lineages in this population have the same per-pair rate for the duration
of the interval, measured in coalescent units. -/
structure Segment where
  arrivals : ℕ
  duration : ℝ≥0

abbrev Path := List Segment

def length : Path → ℝ
  | [] => 0
  | x::s => x.duration + length s

theorem length_nonneg (s : Path) : 0 ≤ length s := by
  induction s with
  | nil => exact le_rfl
  | cons x s ih => exact add_nonneg x.duration.coe_nonneg ih

def addLineages (r : ℕ) (V : Value) : Value where
  full n := V.full (n+r)
  score n := V.score (n+r)

variable {f g : Test} {m : ℕ} (N : Capacity)

/-- Work from the bottom of a population path to the top, retaining the
number of neutral arrivals at every intervening join. -/
def trace (y : Pair m → ℝ) : Path → Value → Value
  | [], V => V
  | x::s, V => addLineages x.arrivals (interval N y x.duration (trace y s V))

def through : Path → Test → Test
  | [], f => f
  | x::s, f => fun n => evolve N x.duration (through s f) (n+x.arrivals)

def clean : Path → Test → Test
  | [], f => f
  | x::s, f => fun n => untouched N x.duration 2 (clean s f) (n+x.arrivals)

theorem through_prob (s : Path) (hf : Probability f) : Probability (through N s f) := by
  induction s with
  | nil => exact hf
  | cons x s ih => exact fun n => evolve_prob N x.duration ih (n+x.arrivals)

theorem clean_prob (s : Path) (hf : Probability f) : Probability (clean N s f) := by
  induction s with
  | nil => exact hf
  | cons x s ih => exact fun n => untouched_prob N x.duration 2 ih (n+x.arrivals)

theorem through_antitone (s : Path) (hf : Probability f) (ha : Antitone f) :
    Antitone (through N s f) := by
  induction s with
  | nil => exact ha
  | cons x s ih =>
    exact fun _ _ h => evolve_antitone N x.duration (through_prob N s hf) ih (Nat.add_le_add_right h _)

theorem through_mono (s : Path) (hf : Probability f) (hg : Probability g)
    (h : f ≤ g) : through N s f ≤ through N s g := by
  induction s with
  | nil => exact h
  | cons x s ih =>
    exact fun n => evolve_mono N x.duration (through_prob N s hf) (through_prob N s hg) ih
      (n+x.arrivals)

theorem through_pos (s : Path) (hf : Probability f) (hp : ∀ n, 0 < f n) (n : ℕ) :
    0 < through N s f n := by
  induction s generalizing n with
  | nil => exact hp n
  | cons x s ih =>
    exact evolve_pos N x.duration (through_prob N s hf) ih (n+x.arrivals)

theorem through_const (s : Path) (c : ℝ) : through N s (fun _ => c) = fun _ => c := by
  induction s with
  | nil => rfl
  | cons x s ih => rw [through,ih,evolve_const]

theorem clean_const (s : Path) (c : ℝ) :
    clean N s (fun _ => c) = fun _ => Real.exp (-length s) * c := by
  induction s with
  | nil => simp [clean,length]
  | cons x s ih =>
    rw [clean,ih,untouched_const,length,neg_add,Real.exp_add,mul_assoc]

theorem clean_compare (s : Path) (hf : Probability f) (hg : Probability g)
    (ha : Antitone f) {c : ℝ} (hc : 0 ≤ c) (hle : ∀ n, g n ≤ c * f n) (n : ℕ) :
    clean N s g n ≤ Real.exp (-length s) * c * through N s f n := by
  induction s generalizing n with
  | nil => simpa [through,clean,length] using hle n
  | cons x s ih =>
    rw [clean,through,length,neg_add,Real.exp_add,mul_assoc (Real.exp _) _ c]
    exact untouched_compare N _ (through_prob N s hf) (clean_prob N s hg)
      (through_antitone N s hf ha) (mul_nonneg (Real.exp_nonneg _) hc) ih _

theorem trace_full (y : Pair m → ℝ) (s : Path) (V : Value) :
    (trace N y s V).full = through N s V.full := by
  induction s with
  | nil => rfl
  | cons x s ih => simp only [trace,addLineages,interval,ih,through]

theorem trace_fair {y : Pair m → ℝ} (hy : pairMean y = 0) (s : Path) (V : Value)
    (hv : V.score = 0) : (trace N y s V).score = 0 := by
  induction s with
  | nil => exact hv
  | cons x s ih =>
    funext n
    rw [trace,addLineages]
    dsimp only
    rw [interval_fair _ _ _ _ hy ih]
    rfl

theorem trace_early {y : Pair 2 → ℝ} (hy : pairMean y = 1) (s : Path) (V : Value)
    (hf : Probability V.full) (hr : Probability V.residual) :
    (trace N y s V).residual = clean N s V.residual := by
  induction s with
  | nil => rfl
  | cons x s ih =>
    have hf' : Probability (trace N y s V).full := by rw [trace_full]; exact through_prob N s hf
    have hr' : Probability (trace N y s V).residual := by rw [ih]; exact clean_prob N s hr
    funext n
    rw [trace, clean]
    change (interval N y x.duration _).residual (n+x.arrivals) = _
    rw [interval_early _ _ _ _ hy hf' hr', ih]

end LocusQuartets.Kingman.Bounded
