import RefinementTrap.Main

namespace RefinementTrapChallenge

abbrev Row := Fin 4
abbrev Alignment := Row → Fin 4
abbrev Pattern := Fin 6 → Bool
abbrev Weights := Fin 6 → ℝ

def Packed (a : Alignment) : Prop :=
  ∀ i j, j < a i → ∃ k, a k = j

instance (a : Alignment) : Decidable (Packed a) := by
  unfold Packed
  infer_instance

def column (a : Alignment) (j : Fin 4) : Finset Row :=
  Finset.univ.filter (fun i => a i = j)

def profile (a : Alignment) (s : Finset Row) : List (Finset Row) :=
  ((List.finRange 4).map (fun j => column a j ∩ s)).filter (fun c => decide (c ≠ ∅))

def Move (a b : Alignment) : Prop :=
  ∃ s : Finset Row, s.Nonempty ∧ s ≠ Finset.univ ∧
    profile a s = profile b s ∧ profile a sᶜ = profile b sᶜ

instance (a b : Alignment) : Decidable (Move a b) := by
  unfold Move
  infer_instance

def edges : Fin 6 → Row × Row := ![(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]

def pattern (a : Alignment) : Pattern :=
  fun e => decide (a (edges e).1 = a (edges e).2)

def evaluate (w : Weights) (p : Pattern) : ℝ :=
  ∑ e : Fin 6, if p e then w e else 0

def score (w : Weights) (a : Alignment) : ℝ := evaluate w (pattern a)

def start : Alignment := ![0, 0, 1, 1]
def reversed : Alignment := ![1, 1, 0, 0]
def target : Alignment := ![0, 1, 0, 1]
def crossed : Alignment := ![0, 1, 1, 0]
def bridge : Alignment := ![1, 0, 1, 2]

def InBasin (a : Alignment) : Prop := a = start ∨ a = reversed
instance (a : Alignment) : Decidable (InBasin a) := by
  unfold InBasin
  infer_instance

/-- The twelve non-basin equality patterns, each with an actually reachable ordering:
empty; the six single pairs; four triples; all four rows. -/
def competitor : Fin 12 → Alignment := ![
  ![0, 1, 2, 3],
  ![0, 0, 1, 2], ![1, 0, 1, 2], ![1, 0, 2, 1],
  ![0, 1, 1, 2], ![0, 1, 2, 1], ![0, 1, 2, 2],
  ![0, 0, 0, 1], ![0, 0, 1, 0], ![1, 0, 1, 1], ![0, 1, 1, 1],
  ![0, 0, 0, 0]]

/-- Exactly the twelve strict linear inequalities in Table 1 of the paper. -/
def Cone (w : Weights) : Prop :=
  ∀ i : Fin 12, score w (competitor i) < score w start

/-- Every legal successor outside the two ordered copies loses score. -/
def StrictTrap (w : Weights) : Prop :=
  ∀ a b, InBasin a → Packed b → Move a b →
    InBasin b ∨ score w b < score w a

def paramWeights (u v k : ℝ) : Weights := ![u, v, -k, -k, v, u]

/-- The conventional sum-of-pairs score with constant letter-gap score `-g`.
For two singleton rows in different columns there are exactly two letter-gap
columns after double-gap deletion. -/
def spScore (s : Weights) (g : ℝ) (a : Alignment) : ℝ :=
  ∑ e : Fin 6, if pattern a e then s e else -2 * g

def shiftedScores (w : Weights) (g : ℝ) : Weights := fun e => w e - 2 * g


theorem alignment_count : (Finset.univ.filter Packed).card = 75 := by
  exact RefinementTrap.alignment_count

theorem neighborhood_count :
    (Finset.univ.filter (fun b => Packed b ∧ Move start b)).card = 27 := by
  exact RefinementTrap.neighborhood_count

theorem neighborhood_pattern_count :
    ((Finset.univ.filter (fun b => Packed b ∧ Move start b)).image pattern).card = 13 := by
  exact RefinementTrap.neighborhood_pattern_count

theorem reversed_neighborhood_patterns :
    ((Finset.univ.filter (fun b => Packed b ∧ Move reversed b)).image pattern) =
      ((Finset.univ.filter (fun b => Packed b ∧ Move start b)).image pattern) := by
  exact RefinementTrap.reversed_neighborhood_patterns

theorem competitors_reachable : ∀ i : Fin 12,
    Packed (competitor i) ∧ Move start (competitor i) ∧ ¬ InBasin (competitor i) := by
  exact RefinementTrap.competitors_reachable

theorem classify_successor : ∀ a b : Alignment,
    InBasin a → Packed b → Move a b →
    pattern b = pattern start ∨ ∃ i : Fin 12, pattern b = pattern (competitor i) := by
  exact RefinementTrap.classify_successor

theorem classify_all : ∀ a : Alignment,
    pattern a = pattern start ∨ pattern a = pattern target ∨ pattern a = pattern crossed ∨
    ∃ i : Fin 12, pattern a = pattern (competitor i) := by
  exact RefinementTrap.classify_all

theorem basin_pattern : ∀ a : Alignment, Packed a →
    (pattern a = pattern start ↔ InBasin a) := by
  exact RefinementTrap.basin_pattern

theorem finite_witnesses :
    Packed start ∧ Packed reversed ∧ Packed target ∧ Packed bridge ∧
    Move start bridge ∧ Move bridge target ∧ ¬ InBasin bridge ∧
    ¬ Move start target ∧ ¬ Move reversed target := by
  exact RefinementTrap.finite_witnesses

theorem strictTrap_iff_cone (w : Weights) : StrictTrap w ↔ Cone w := by
  exact RefinementTrap.strictTrap_iff_cone w

theorem nondecreasing_stays {w : Weights} (hc : Cone w) {a b : Alignment}
    (ha : InBasin a) (hp : Packed b) (hm : Move a b)
    (hs : score w a ≤ score w b) : InBasin b := by
  exact RefinementTrap.nondecreasing_stays hc ha hp hm hs

theorem every_trace_stays {w : Weights} (hc : Cone w) (trace : ℕ → Alignment)
    (h0 : InBasin (trace 0))
    (hp : ∀ t, Packed (trace (t + 1)))
    (hm : ∀ t, Move (trace t) (trace (t + 1)))
    (hs : ∀ t, score w (trace t) ≤ score w (trace (t + 1))) :
    ∀ t, InBasin (trace t) := by
  exact RefinementTrap.every_trace_stays hc trace h0 hp hm hs

theorem conventional_score_identity (w : Weights) (g : ℝ) (a : Alignment) :
    spScore (shiftedScores w g) g a = score w a - 12 * g := by
  exact RefinementTrap.conventional_score_identity w g a

theorem conventional_comparison (w : Weights) (g : ℝ) (a b : Alignment) :
    (spScore (shiftedScores w g) g a ≤ spScore (shiftedScores w g) g b) ↔
      score w a ≤ score w b := by
  exact RefinementTrap.conventional_comparison w g a b

theorem family_competitor_scores (u v k : ℝ) :
    (fun i => score (paramWeights u v k) (competitor i)) =
      ![0, u, v, -k, -k, v, u, u + v - k, u + v - k,
        u + v - k, u + v - k, 2 * u + 2 * v - 2 * k] := by
  exact RefinementTrap.family_competitor_scores u v k

theorem family_named_scores (u v k : ℝ) :
    score (paramWeights u v k) start = 2 * u ∧
    score (paramWeights u v k) target = 2 * v ∧
    score (paramWeights u v k) crossed = -2 * k ∧
    score (paramWeights u v k) bridge = v := by
  exact RefinementTrap.family_named_scores u v k

theorem family_cone (u v k : ℝ) (hu : 0 < u) (huv : u < v)
    (hvu : v < 2 * u) (hk : u + v ≤ k) : Cone (paramWeights u v k) := by
  exact RefinementTrap.family_cone u v k hu huv hvu hk

theorem family_global_optimum (u v k : ℝ) (hu : 0 < u) (huv : u < v)
    (hvu : v < 2 * u) (hk : u + v ≤ k) :
    Packed target ∧ score (paramWeights u v k) target = 2 * v ∧
      ∀ a : Alignment, score (paramWeights u v k) a ≤ 2 * v := by
  exact RefinementTrap.family_global_optimum u v k hu huv hvu hk

theorem exit_barrier (u v k : ℝ) (hu : 0 < u) (huv : u < v)
    (hk : u + v ≤ k) {a b : Alignment}
    (ha : InBasin a) (hp : Packed b) (hm : Move a b) (hb : ¬ InBasin b) :
    score (paramWeights u v k) b ≤ v := by
  exact RefinementTrap.exit_barrier u v k hu huv hk ha hp hm hb

theorem barrier_attained (u v k : ℝ) :
    Packed bridge ∧ Move start bridge ∧ Move bridge target ∧ ¬ InBasin bridge ∧
      score (paramWeights u v k) bridge = v ∧
      score (paramWeights u v k) start - score (paramWeights u v k) bridge = 2 * u - v := by
  exact RefinementTrap.barrier_attained u v k

theorem half_bound {w : Weights} (hc : Cone w) :
    0 < score w start ∧ ∀ a : Alignment, score w a < 2 * score w start := by
  exact RefinementTrap.half_bound hc

theorem every_ratio (r : ℝ) (hr : (1 / 2 : ℝ) < r) (hr1 : r < 1) :
    Cone (paramWeights r 1 (r + 1)) ∧
    (∀ a : Alignment, score (paramWeights r 1 (r + 1)) a ≤ 2) ∧
    score (paramWeights r 1 (r + 1)) target = 2 ∧
    score (paramWeights r 1 (r + 1)) start /
      score (paramWeights r 1 (r + 1)) target = r := by
  exact RefinementTrap.every_ratio r hr hr1

theorem global_formula {w : Weights} (hc : Cone w) :
    IsGreatest {z : ℝ | ∃ a : Alignment, Packed a ∧ score w a = z}
      (max (score w start) (max (score w target) (score w crossed))) := by
  exact RefinementTrap.global_formula hc

theorem robust_ball (w : Weights)
    (hw : ∀ e : Fin 6, |w e - paramWeights 2 3 5 e| < (1 / 3 : ℝ)) :
    Cone w ∧ score w start < score w target ∧
      (∀ a : Alignment, score w a ≤ score w target) := by
  exact RefinementTrap.robust_ball w hw

theorem robust_radius_sharp : ∃ w : Weights,
    (∀ e : Fin 6, |w e - paramWeights 2 3 5 e| ≤ (1 / 3 : ℝ)) ∧ ¬ Cone w := by
  exact RefinementTrap.robust_radius_sharp

theorem concrete_counterexample :
    StrictTrap (paramWeights 2 3 5) ∧
    score (paramWeights 2 3 5) start = 4 ∧
    score (paramWeights 2 3 5) target = 6 ∧
    ∀ a : Alignment, score (paramWeights 2 3 5) a ≤ 6 := by
  exact RefinementTrap.concrete_counterexample

end RefinementTrapChallenge
