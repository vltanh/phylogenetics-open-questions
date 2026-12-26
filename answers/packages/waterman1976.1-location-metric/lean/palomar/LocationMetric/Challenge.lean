module
public import LocationMetric.StartFee
public section

namespace LocationMetricChallenge
open LocationMetric Finset
open scoped ENNReal NNReal
variable {α X : Type} [DecidableEq α] [DecidableEq X]

theorem spacing_metric (prices : Prices α) (spacing : Spacing)
    (hprice : PriceMetric prices) (hmono : Monotone spacing)
    (hcancel : ShiftedSubadditive spacing ∨ UniformIndels prices) :
    IsFiniteMetric (distance prices spacing) := by
  sorry

theorem charged_metric (d : Prices α) (f s : Spacing) (price : PriceMetric d)
    (mon : Monotone f) (m : Monotone s) (lower : f ≤ s)
    (hs : ∀ j, s j ≤ s 0 + f j) (safe : Safe d f s) :
    IsFiniteMetric (chargedDistance d f s) := by
  sorry

theorem geometric_spacing {k : ℕ} (w p : Fin k → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hsum : (∑ i : Fin k, w i) = 1)
    (hp : ∀ i, 0 < p i ∧ p i < 1) :
    Monotone (geometricSpacing w p) ∧
      ((∀ i, p i ≤ 1 / 2) → ShiftedSubadditive (geometricSpacing w p)) := by
  sorry

theorem location_example :
    distance unitPrice (fun r => 2 + r) [false, false] [true, false] = 3 ∧
    distance unitPrice (fun r => 2 + r) [false, false] [false, true] = 4 ∧
    distance unitPrice nonmonotoneSpacing [] [false, false] = 6 ∧
    distance unitPrice nonmonotoneSpacing [] [false] = 3 ∧
    distance unitPrice nonmonotoneSpacing [false] [false, false] = 1 := by
  sorry

theorem edit_recurrence (prices : Prices α) (spacing : Spacing)
    (x y : List α) (i j : ℕ) (hi : i ≤ x.length) (hj : j ≤ y.length)
    (hstart : (i, j) ≠ (0, 0)) :
    editEnding prices spacing x y i j =
      sInf {weight | ∃ (p q r : ℕ) (a b : Option α),
        EditEdge x y p q i j a b ∧ MatchingSuffix x y p q r ∧
        weight = (prices a b : ℝ≥0∞) +
          editEnding prices spacing x y (p - r) (q - r) + (spacing r : ℝ≥0∞)} := by
  sorry

theorem terminal_recurrence (prices : Prices α) (spacing : Spacing) (x y : List α) :
    distance prices spacing x y =
      sInf {weight | ∃ r : ℕ, MatchingSuffix x y x.length y.length r ∧
        weight = editEnding prices spacing x y (x.length - r) (y.length - r)} := by
  sorry

theorem suffix_update (prices : Prices α) (spacing : Spacing) (x y : List α)
    (slope : ℝ≥0) (i j : ℕ) (hi : i + 1 ≤ x.length) (hj : j + 1 ≤ y.length) :
    suffixMinimum prices spacing x y slope (i + 1) (j + 1) =
      if x[i]? = y[j]? then
        min (editEnding prices spacing x y (i + 1) (j + 1))
          (suffixMinimum prices spacing x y slope i j + (slope : ℝ≥0∞))
      else editEnding prices spacing x y (i + 1) (j + 1) := by
  sorry

theorem affine_inner_minimum (prices : Prices α) (x y : List α)
    (intercept slope : ℝ≥0) (i j : ℕ) :
    (sInf {weight : ℝ≥0∞ | ∃ r : ℕ, MatchingSuffix x y i j r ∧
      weight = editEnding prices (fun n => intercept + slope * n) x y (i - r) (j - r) +
        ((intercept + slope * r : ℝ≥0) : ℝ≥0∞)}) =
      (intercept : ℝ≥0∞) + suffixMinimum prices (fun n => intercept + slope * n) x y slope i j := by
  sorry

theorem attain (d : Prices α) (f s : Spacing) (x y : List α) :
    ∃ A, IsAlignment x y A ∧ chargedDistance d f s x y = (staged d f s 0 A : ℝ≥0∞) := by
  sorry

theorem letter_metric (c : ℝ≥0) (positive : 0 < c) :
    PriceMetric (letterPrice (α := α) c) ∧ UniformIndels (letterPrice (α := α) c) := by
  sorry

theorem block_metric (c : ℝ≥0) (pos : 0 < c) (s : Spacing) (mono : Monotone s) :
    IsFiniteMetric (blockDistance (α := α) c s) := by
  sorry

theorem block_charge (c : ℝ≥0) (s g : Spacing) (k : ℕ)
    (A B : List (Column α)) (live : A ≠ []) (edits : ∀ p ∈ A, p.1 ≠ p.2) :
    staged (letterPrice c) (continued s) g k (A ++ B) =
    g k + ((A.filterMap Prod.fst).length + (A.filterMap Prod.snd).length : ℕ) * c +
      staged (letterPrice c) (continued s) (continued s) 0 B := by
  sorry

theorem block_preserved (s : Spacing) (c : ℝ≥0) (positive : 0 < c)
    (mono : Monotone s) :
    waterman (blockDistance (α := α) c s) = blockDistance c s := by
  sorry

theorem copy_bound (c : ℝ≥0) (s g : Spacing) (k h r : ℕ) (A : List (Column α))
    (next : 0 < r) (first : g = s ∨ g = continued s ∧ 0 < k)
    (bound : ∀ u v, 0 < v → s (u+h+v) ≤ s u + (h+h : ℕ) * c + s v) :
    staged (letterPrice c) (continued s) g (k+h+r) A ≤
      g k + (h+h : ℕ) * c + staged (letterPrice c) (continued s) (continued s) r A := by
  sorry

theorem affine_copy (a b c : ℝ≥0) (cheap : b ≤ c+c) (u h v : ℕ) :
    (a + b * (u+h+v : ℕ)) ≤ a + b * u + (h+h : ℕ) * c + (a + b * v) := by
  sorry

theorem directed_le {α : Type} (P : Scores α) : directed P ≤ P := by
  sorry

theorem directed_triangle {α : Type} (P : Scores α) : Triangle (directed P) := by
  sorry

theorem greatest {α : Type} (P D : Scores α) (diag : ∀ x, D x x = 0)
    (tri : Triangle D) (bound : D ≤ P) : D ≤ directed P := by
  sorry

theorem fixed {α : Type} (P : Scores α) (diag : ∀ x, P x x = 0) :
    directed P = P ↔ Triangle P := by
  sorry

theorem preserves {α : Type} (P : Scores α) (h : IsFiniteMetric P) : waterman P = P := by
  sorry

theorem machine_metric {α : Type} (P : Scores α)
    (reach : ∀ x y, ∃ w, Route P x y w ∧ w ≠ ⊤)
    (floor : ∀ x, ∃ e, 0 < e ∧ ∀ y, x ≠ y → e ≤ P x y) :
    IsFiniteMetric (waterman P) := by
  sorry

theorem startup (D : X → X → ℝ≥0) (diag : ∀ x, D x x = 0) (c : ℝ≥0) :
    (∀ x y z, billed D c x z ≤ billed D c x y + billed D c y z) ↔
    (∀ x y z, D x z - (D x y + D y z) ≤ c) := by
  sorry

theorem sharp [Fintype X] (D : X → X → ℝ≥0) (diag : ∀ x, D x x = 0) (c : ℝ≥0) :
    (∀ x y z, billed D c x z ≤ billed D c x y + billed D c y z) ↔ defect D ≤ c := by
  sorry

theorem billed_max (D : X → X → ℝ≥0) (c : ℝ≥0) (x y : X) :
    billed (fun i j => max (D i j) (D j i)) c x y =
      max (billed D c x y) (billed D c y x) := by
  sorry

theorem protected_scores {α : Type} [DecidableEq α] (d : Prices α) (f : Spacing)
    (price : PriceMetric d) (m : Monotone f) (cancel : ShiftedSubadditive f ∨ UniformIndels d) :
    waterman (distance d f) = distance d f := by
  sorry

theorem location_effect :
    waterman (distance unitPrice (fun r => 2 + r)) [false,false] [true,false] <
    waterman (distance unitPrice (fun r => 2 + r)) [false,false] [false,true] := by
  sorry

end LocationMetricChallenge
