import Mathlib

-- BEGIN SHARED Defs
namespace QRInconsistency

open scoped BigOperators Topology

def positivePart (x : ℝ) : ℝ := max 0 x

def within (a b c d : ℝ) : ℝ := |a - b| + |c - d|

def cross (a b c d : ℝ) : ℝ :=
  |a - c| + |a - d| + |b - c| + |b - d|

def contrast (u v a b c d : ℝ) : ℝ := u - v + a + b - c - d

def cone (u v a b c d : ℝ) : Prop :=
  within a b c d < 2 * |contrast u v a b c d|

def balancedLocal (common weight u v a b c d : ℝ) : ℝ :=
  common + weight * (|u - v| / 2 + (within a b c d + cross a b c d) / 4)

def caterpillarPlus (common weight u v a b c d : ℝ) : ℝ :=
  common + weight * within a b c d / 2 + positivePart (u - v) +
    (positivePart (a - c) + positivePart (a - d) +
      positivePart (b - c) + positivePart (b - d)) / 2

def caterpillarMinus (common weight u v a b c d : ℝ) : ℝ :=
  common + weight * within a b c d / 2 + positivePart (v - u) +
    (positivePart (c - a) + positivePart (c - b) +
      positivePart (d - a) + positivePart (d - b)) / 2

def offset (weight u v a b c d : ℝ) : ℝ :=
  weight * within a b c d / 4 +
    (1 - weight) * (|u - v| / 2 + cross a b c d / 4)

abbrev QuintetVector := Fin 15 → ℝ

def leading : Finset (Fin 15) := {0}
def second : Finset (Fin 15) := {1, 2}
def side : Finset (Fin 15) := {3, 12}
def middle : Finset (Fin 15) := {4, 5, 8, 11}
def rare : Finset (Fin 15) := {6, 7, 9, 10, 13, 14}
def plusPair : Finset (Fin 15) := {4, 11}
def minusPair : Finset (Fin 15) := {5, 8}

def level (i : Fin 15) : ℕ :=
  if i ∈ leading then 4 else
  if i ∈ second ∪ side then 3 else
  if i ∈ middle then 2 else 1

def ValidOrder (f : QuintetVector) : Prop :=
  ∀ i j, level j < level i → f j ≤ f i

def invariantPenalty (f : QuintetVector) (s : Finset (Fin 15)) : ℝ :=
  (∑ i ∈ s, ∑ j ∈ s, |f i - f j|) / (2 * s.card)

def betweenPenalty (f : QuintetVector) (s t : Finset (Fin 15)) : ℝ :=
  (∑ i ∈ s, ∑ j ∈ t, positivePart (f j - f i)) / t.card

def commonInvariant (f : QuintetVector) : ℝ :=
  |f 3 - f 12| / 2 + invariantPenalty f rare

def balancedOrdinary (f : QuintetVector) : ℝ :=
  betweenPenalty f leading second + betweenPenalty f leading side +
  betweenPenalty f second middle + betweenPenalty f side middle +
  betweenPenalty f middle rare

def plusOrdinary (f : QuintetVector) : ℝ :=
  betweenPenalty f leading {1} + betweenPenalty f leading side +
  betweenPenalty f {1} plusPair + betweenPenalty f side plusPair +
  betweenPenalty f plusPair rare + betweenPenalty f {2} minusPair

def minusOrdinary (f : QuintetVector) : ℝ :=
  betweenPenalty f leading {2} + betweenPenalty f leading side +
  betweenPenalty f {2} minusPair + betweenPenalty f side minusPair +
  betweenPenalty f minusPair rare + betweenPenalty f {1} plusPair

def balancedScore (f : QuintetVector) (weight : ℝ) : ℝ :=
  balancedLocal (weight * commonInvariant f) weight
    (f 1) (f 2) (f 4) (f 11) (f 5) (f 8) + balancedOrdinary f

def plusScore (f : QuintetVector) (weight : ℝ) : ℝ :=
  caterpillarPlus (weight * commonInvariant f) weight
    (f 1) (f 2) (f 4) (f 11) (f 5) (f 8) + plusOrdinary f

def minusScore (f : QuintetVector) (weight : ℝ) : ℝ :=
  caterpillarMinus (weight * commonInvariant f) weight
    (f 1) (f 2) (f 4) (f 11) (f 5) (f 8) + minusOrdinary f

def massRare (x y z : ℝ) : ℝ := x * y ^ 3 * z / 15
def massMiddle (x y z : ℝ) : ℝ := x * y * z * (5 - 3 * y ^ 2) / 30
def massSecond (x y z : ℝ) : ℝ :=
  massMiddle x y z + y * z * (1 - x) / 3
def massSide (x y z : ℝ) : ℝ :=
  x / 3 - x * y * z / 3 + massRare x y z
def massLeading (x y z : ℝ) : ℝ :=
  1 - 2 * x / 3 - 2 * y * z / 3 + x * y * z / 3 + massRare x y z

def balancedLaw (x y z : ℝ) : QuintetVector := fun i =>
  if i ∈ leading then massLeading x y z else
  if i ∈ second then massSecond x y z else
  if i ∈ side then massSide x y z else
  if i ∈ middle then massMiddle x y z else massRare x y z

def riskRatio (x y z : ℝ) : ℝ :=
  (2 * massSecond x y z + 4 * massMiddle x y z) / massMiddle x y z

def profileGap (x y z : ℝ) : ℝ :=
  min (massLeading x y z - massSecond x y z)
    (min (massLeading x y z - massSide x y z)
      (min (massSecond x y z - massMiddle x y z)
        (min (massSide x y z - massMiddle x y z)
          (massMiddle x y z - massRare x y z))))

end QRInconsistency
-- END SHARED Defs

-- BEGIN SHARED FiniteDefs
namespace QRInconsistency

open scoped BigOperators

def History : ℕ → Type
  | 0 => Unit
  | n + 1 => Fin 15 × History n

noncomputable def expectation (p : QuintetVector) :
    (n : ℕ) → (History n → ℝ) → ℝ
  | 0, f => f ()
  | n + 1, f => ∑ i : Fin 15, p i * expectation p n (fun w => f (i, w))

def count : (n : ℕ) → History n → QuintetVector
  | 0, _ => fun _ => 0
  | n + 1, w => fun i => (if w.1 = i then 1 else 0) + count n w.2 i

noncomputable def empirical (n : ℕ) (w : History n) : QuintetVector :=
  fun i => count n w i / (n : ℝ)

noncomputable def indicator (P : Prop) : ℝ := by
  classical
  exact if P then 1 else 0

noncomputable def probability (p : QuintetVector) (n : ℕ)
    (A : History n → Prop) : ℝ := expectation p n (fun w => indicator (A w))

def rename (e : Equiv.Perm (Fin 15)) : (n : ℕ) → History n → History n
  | 0, _ => ()
  | n + 1, w => (e w.1, rename e n w.2)

/-- Six equally distributed assignments of two of the four middle coordinates
to the positive side of the contrast.  The orientations inside each pair do not
matter.  Every listed permutation is an involution. -/
def middlePermutation (k : Fin 6) : Equiv.Perm (Fin 15) :=
  match k.val with
  | 0 => Equiv.refl _
  | 1 => Equiv.swap 11 5
  | 2 => Equiv.swap 11 8
  | 3 => (Equiv.swap 4 5).trans (Equiv.swap 11 8)
  | 4 => Equiv.swap 4 8
  | _ => Equiv.swap 4 5

def ConeEvent (f : QuintetVector) : Prop := cone (f 1) (f 2) (f 4) (f 11) (f 5) (f 8)

def StrictWrong (weight : ℝ) (f : QuintetVector) : Prop :=
  plusScore f weight < balancedScore f weight ∨
  minusScore f weight < balancedScore f weight

def MiddleMass (p : QuintetVector) (q : ℝ) : Prop :=
  p 4 = q ∧ p 11 = q ∧ p 5 = q ∧ p 8 = q

def LevelGap (p : QuintetVector) (g : ℝ) : Prop :=
  ∀ i j, level j < level i → g ≤ p i - p j

noncomputable def squaredError (p : QuintetVector) (n : ℕ) (w : History n) : ℝ :=
  ∑ i : Fin 15, (count n w i - (n : ℝ) * p i) ^ 2

end QRInconsistency
-- END SHARED FiniteDefs

namespace QRInconsistencyChallenge

open QRInconsistency
open scoped BigOperators Topology

theorem profile_identities (x y z : ℝ) :
    massMiddle x y z - massRare x y z = x * y * z * (1 - y ^ 2) / 6 ∧
    massSecond x y z - massMiddle x y z = y * z * (1 - x) / 3 ∧
    massSide x y z - massMiddle x y z =
      x * (2 * (1 - z) + z * (1 - y) ^ 2 * (y + 2)) / 6 ∧
    massLeading x y z - massSide x y z = (1 - x) * (1 - 2 * y * z / 3) ∧
    massLeading x y z - massSecond x y z =
      (1 - x) * (1 - y * z) +
        x * (2 * (1 - z) + z * (1 - y) ^ 2 * (y + 2)) / 6 := by
  sorry

theorem positive_profile (x y z : ℝ)
    (hx : 0 < x ∧ x < 1) (hy : 0 < y ∧ y < 1) (hz : 0 < z ∧ z < 1) :
    0 < massRare x y z ∧
      massRare x y z < massMiddle x y z ∧
      massMiddle x y z < massSecond x y z ∧
      massMiddle x y z < massSide x y z ∧
      massSecond x y z < massLeading x y z ∧
      massSide x y z < massLeading x y z := by
  sorry

theorem law_normalizes (x y z : ℝ) : ∑ i : Fin 15, balancedLaw x y z i = 1 := by
  sorry

theorem profileGap_pos (x y z : ℝ)
    (hx : 0 < x ∧ x < 1) (hy : 0 < y ∧ y < 1) (hz : 0 < z ∧ z < 1) :
    0 < profileGap x y z := by
  sorry

theorem cross_ge_within (a b c d : ℝ) : within a b c d ≤ cross a b c d := by
  sorry

theorem gap_plus (common weight u v a b c d : ℝ) :
    caterpillarPlus common weight u v a b c d -
        balancedLocal common weight u v a b c d =
      offset weight u v a b c d + contrast u v a b c d / 2 := by
  sorry

theorem gap_minus (common weight u v a b c d : ℝ) :
    caterpillarMinus common weight u v a b c d -
        balancedLocal common weight u v a b c d =
      offset weight u v a b c d - contrast u v a b c d / 2 := by
  sorry

theorem minimum_gap (common weight u v a b c d : ℝ) :
    min (caterpillarPlus common weight u v a b c d)
        (caterpillarMinus common weight u v a b c d) -
        balancedLocal common weight u v a b c d =
      offset weight u v a b c d - |contrast u v a b c d| / 2 := by
  sorry

theorem cone_iff_wrong (common u v a b c d : ℝ) :
    cone u v a b c d ↔
      caterpillarPlus common 1 u v a b c d < balancedLocal common 1 u v a b c d ∨
      caterpillarMinus common 1 u v a b c d < balancedLocal common 1 u v a b c d := by
  sorry

theorem full_score_wrong (f : QuintetVector) (hf : ValidOrder f) :
    cone (f 1) (f 2) (f 4) (f 11) (f 5) (f 8) ↔
      plusScore f 1 < balancedScore f 1 ∨ minusScore f 1 < balancedScore f 1 := by
  sorry

theorem full_weighted_wrong (f : QuintetVector) (weight : ℝ)
    (hf : ValidOrder f) (hw : 1 ≤ weight)
    (hc : cone (f 1) (f 2) (f 4) (f 11) (f 5) (f 8)) :
    plusScore f weight < balancedScore f weight ∨
      minusScore f weight < balancedScore f weight := by
  sorry

theorem six_cones_cover (f : QuintetVector) (hne : f 4 ≠ f 11) :
    ∃ k : Fin 6, ConeEvent (fun i => f (middlePermutation k i)) := by
  sorry

theorem final_draw_gap (p : QuintetVector) (hp : ∀ i, 0 ≤ p i)
    (hpsum : ∑ i, p i = 1) {q : ℝ} (ha : p 4 = q) (hb : p 11 = q)
    (hq : q ≤ 1 / 3) (a b : ℝ) :
    2 * q ≤ ∑ i : Fin 15, p i * indicator
      (a + (if i = 4 then 1 else 0) ≠ b + (if i = 11 then 1 else 0)) := by
  sorry

theorem finite_cone_mass (p : QuintetVector) (hp : ∀ i, 0 ≤ p i)
    (hpsum : ∑ i, p i = 1) {q : ℝ} (hm : MiddleMass p q)
    (hq : q ≤ 1 / 3) (n : ℕ) :
    q / 3 ≤ probability p (n + 1) (fun w => ConeEvent (empirical (n + 1) w)) := by
  sorry

theorem total_squared_error (p : QuintetVector) (hpsum : ∑ i, p i = 1) (n : ℕ) :
    expectation p n (squaredError p n) =
      (n : ℝ) * (1 - ∑ i : Fin 15, (p i) ^ 2) := by
  sorry

theorem finite_order_concentration (p : QuintetVector) (hp : ∀ i, 0 ≤ p i)
    (hpsum : ∑ i, p i = 1) {g : ℝ} (hg : 0 < g) (hgap : LevelGap p g)
    (n : ℕ) (hn : 0 < n) :
    probability p n (fun w => ¬ValidOrder (empirical n w)) ≤ 4 / ((n : ℝ) * g ^ 2) := by
  sorry

theorem balanced_failure_bound (x y z weight : ℝ)
    (hx : 0 < x ∧ x < 1) (hy : 0 < y ∧ y < 1) (hz : 0 < z ∧ z < 1)
    (hw : 1 ≤ weight) (n : ℕ) :
    massMiddle x y z / 3 - 4 / (((n + 1 : ℕ) : ℝ) * profileGap x y z ^ 2) ≤
      probability (balancedLaw x y z) (n + 1)
        (fun w => StrictWrong weight (empirical (n + 1) w)) := by
  sorry

theorem balanced_positive_error (x y z weight : ℝ)
    (hx : 0 < x ∧ x < 1) (hy : 0 < y ∧ y < 1) (hz : 0 < z ∧ z < 1)
    (hw : 1 ≤ weight) (n : ℕ)
    (hn : 24 ≤ (((n + 1 : ℕ) : ℝ) * profileGap x y z ^ 2) * massMiddle x y z) :
    massMiddle x y z / 6 ≤ probability (balancedLaw x y z) (n + 1)
      (fun w => StrictWrong weight (empirical (n + 1) w)) := by
  sorry

theorem balanced_eventual_error (x y z weight : ℝ)
    (hx : 0 < x ∧ x < 1) (hy : 0 < y ∧ y < 1) (hz : 0 < z ∧ z < 1)
    (hw : 1 ≤ weight) :
    0 < massMiddle x y z / 6 ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      massMiddle x y z / 6 ≤ probability (balancedLaw x y z) (n + 1)
        (fun w => StrictWrong weight (empirical (n + 1) w)) := by
  sorry

theorem balanced_not_tendsto_zero (x y z weight : ℝ)
    (hx : 0 < x ∧ x < 1) (hy : 0 < y ∧ y < 1) (hz : 0 < z ∧ z < 1)
    (hw : 1 ≤ weight) :
    ¬Filter.Tendsto (fun n : ℕ => probability (balancedLaw x y z) (n + 1)
      (fun w => StrictWrong weight (empirical (n + 1) w))) Filter.atTop (nhds 0) := by
  sorry

theorem strict_witness_excludes_minimizer {ι : Type*} (score : ι → ℝ)
    (truth witness chosen : ι) (hw : score witness < score truth)
    (hm : ∀ i, score chosen ≤ score i) : chosen ≠ truth := by
  sorry

theorem ratio_gt_six (x y z : ℝ)
    (hx : 0 < x ∧ x < 1) (hy : 0 < y ∧ y < 1) (hz : 0 < z ∧ z < 1) :
    6 < riskRatio x y z := by
  sorry

theorem ratio_family (t : ℝ) (ht : 0 < t) :
    0 < 1 / (t + 1) ∧ 1 / (t + 1) < 1 ∧
      riskRatio (1 / (t + 1)) (1 / 2) (1 / 2) = 6 + 80 * t / 17 := by
  sorry

end QRInconsistencyChallenge
