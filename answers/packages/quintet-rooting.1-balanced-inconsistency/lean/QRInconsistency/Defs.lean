import Mathlib

/-!
Explicit specialization of the published QR cost to a balanced quintet and the
two caterpillars obtained by rooting either terminal edge of its two-taxon side.
The source paper counts unordered pairs in its invariant term. `weight = 2`
also covers the ordered-pair invariant convention used by the inspected code.
-/
namespace QRInconsistency

open scoped BigOperators Topology

noncomputable def positivePart (x : ℝ) : ℝ := max 0 x

noncomputable def within (a b c d : ℝ) : ℝ := |a - b| + |c - d|

noncomputable def cross (a b c d : ℝ) : ℝ :=
  |a - c| + |a - d| + |b - c| + |b - d|

noncomputable def contrast (u v a b c d : ℝ) : ℝ := u - v + a + b - c - d

noncomputable def cone (u v a b c d : ℝ) : Prop :=
  within a b c d < 2 * |contrast u v a b c d|

noncomputable def balancedLocal (common weight u v a b c d : ℝ) : ℝ :=
  common + weight * (|u - v| / 2 + (within a b c d + cross a b c d) / 4)

noncomputable def caterpillarPlus (common weight u v a b c d : ℝ) : ℝ :=
  common + weight * within a b c d / 2 + positivePart (u - v) +
    (positivePart (a - c) + positivePart (a - d) +
      positivePart (b - c) + positivePart (b - d)) / 2

noncomputable def caterpillarMinus (common weight u v a b c d : ℝ) : ℝ :=
  common + weight * within a b c d / 2 + positivePart (v - u) +
    (positivePart (c - a) + positivePart (c - b) +
      positivePart (d - a) + positivePart (d - b)) / 2

noncomputable def offset (weight u v a b c d : ℝ) : ℝ :=
  weight * within a b c d / 4 +
    (1 - weight) * (|u - v| / 2 + cross a b c d / 4)

abbrev QuintetVector := Fin 15 → ℝ

noncomputable def leading : Finset (Fin 15) := {0}
noncomputable def second : Finset (Fin 15) := {1, 2}
noncomputable def side : Finset (Fin 15) := {3, 12}
noncomputable def middle : Finset (Fin 15) := {4, 5, 8, 11}
noncomputable def rare : Finset (Fin 15) := {6, 7, 9, 10, 13, 14}
noncomputable def plusPair : Finset (Fin 15) := {4, 11}
noncomputable def minusPair : Finset (Fin 15) := {5, 8}

noncomputable def level (i : Fin 15) : ℕ :=
  if i ∈ leading then 4 else
  if i ∈ second ∪ side then 3 else
  if i ∈ middle then 2 else 1

noncomputable def ValidOrder (f : QuintetVector) : Prop :=
  ∀ i j, level j < level i → f j ≤ f i

noncomputable def invariantPenalty (f : QuintetVector) (s : Finset (Fin 15)) : ℝ :=
  (∑ i ∈ s, ∑ j ∈ s, |f i - f j|) / (2 * s.card)

noncomputable def betweenPenalty (f : QuintetVector) (s t : Finset (Fin 15)) : ℝ :=
  (∑ i ∈ s, ∑ j ∈ t, positivePart (f j - f i)) / t.card

noncomputable def commonInvariant (f : QuintetVector) : ℝ :=
  |f 3 - f 12| / 2 + invariantPenalty f rare

noncomputable def balancedOrdinary (f : QuintetVector) : ℝ :=
  betweenPenalty f leading second + betweenPenalty f leading side +
  betweenPenalty f second middle + betweenPenalty f side middle +
  betweenPenalty f middle rare

noncomputable def plusOrdinary (f : QuintetVector) : ℝ :=
  betweenPenalty f leading {1} + betweenPenalty f leading side +
  betweenPenalty f {1} plusPair + betweenPenalty f side plusPair +
  betweenPenalty f plusPair rare + betweenPenalty f {2} minusPair

noncomputable def minusOrdinary (f : QuintetVector) : ℝ :=
  betweenPenalty f leading {2} + betweenPenalty f leading side +
  betweenPenalty f {2} minusPair + betweenPenalty f side minusPair +
  betweenPenalty f minusPair rare + betweenPenalty f {1} plusPair

noncomputable def balancedScore (f : QuintetVector) (weight : ℝ) : ℝ :=
  balancedLocal (weight * commonInvariant f) weight
    (f 1) (f 2) (f 4) (f 11) (f 5) (f 8) + balancedOrdinary f

noncomputable def plusScore (f : QuintetVector) (weight : ℝ) : ℝ :=
  caterpillarPlus (weight * commonInvariant f) weight
    (f 1) (f 2) (f 4) (f 11) (f 5) (f 8) + plusOrdinary f

noncomputable def minusScore (f : QuintetVector) (weight : ℝ) : ℝ :=
  caterpillarMinus (weight * commonInvariant f) weight
    (f 1) (f 2) (f 4) (f 11) (f 5) (f 8) + minusOrdinary f

noncomputable def massRare (x y z : ℝ) : ℝ := x * y ^ 3 * z / 15
noncomputable def massMiddle (x y z : ℝ) : ℝ := x * y * z * (5 - 3 * y ^ 2) / 30
noncomputable def massSecond (x y z : ℝ) : ℝ :=
  massMiddle x y z + y * z * (1 - x) / 3
noncomputable def massSide (x y z : ℝ) : ℝ :=
  x / 3 - x * y * z / 3 + massRare x y z
noncomputable def massLeading (x y z : ℝ) : ℝ :=
  1 - 2 * x / 3 - 2 * y * z / 3 + x * y * z / 3 + massRare x y z

noncomputable def balancedLaw (x y z : ℝ) : QuintetVector := fun i =>
  if i ∈ leading then massLeading x y z else
  if i ∈ second then massSecond x y z else
  if i ∈ side then massSide x y z else
  if i ∈ middle then massMiddle x y z else massRare x y z

noncomputable def riskRatio (x y z : ℝ) : ℝ :=
  (2 * massSecond x y z + 4 * massMiddle x y z) / massMiddle x y z

noncomputable def profileGap (x y z : ℝ) : ℝ :=
  min (massLeading x y z - massSecond x y z)
    (min (massLeading x y z - massSide x y z)
      (min (massSecond x y z - massMiddle x y z)
        (min (massSide x y z - massMiddle x y z)
          (massMiddle x y z - massRare x y z))))

end QRInconsistency
