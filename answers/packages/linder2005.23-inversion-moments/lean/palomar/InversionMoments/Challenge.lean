module

public import InversionMoments.SparseRiskDefs
public import InversionMoments.VarianceDefs

open scoped Classical

public section

namespace InversionMomentsChallenge

open InversionMoments Filter Topology

theorem interval_character_average (n k length p : ℕ) (sign : Bool)
    (hn : 0 < n) (hLength : 1 ≤ length ∧ 2 * length ≤ n) (hp : p < n) :
    (∑ start ∈ Finset.range n,
      factor (angle n k) (invertPosition n p start length) (invertSign n p start length sign)) /
      (n : ℂ) =
    ((1 - kernel length (angle n k) / n : ℝ) : ℂ) * factor (angle n k) p sign := by
  sorry

theorem design_isUnit {L : ℕ} (theta : Fin L → ℝ)
    (hDistinct : Function.Injective (fun i => Real.cos (theta i))) :
    IsUnit (design theta) := by
  sorry

theorem exposure_identifiable (L : ℕ) (theta : Fin L → ℝ)
    (hDistinct : Function.Injective (fun i => Real.cos (theta i)))
    (eta zeta : Fin L → ℝ)
    (hMoments : ∀ k, expectedMoment (theta k) eta = expectedMoment (theta k) zeta) :
    eta = zeta := by
  sorry

theorem logarithmic_recovery_bound (L : ℕ) (theta : Fin L → ℝ) (eta : Fin L → ℝ)
    (hEta : ∀ i, 0 ≤ eta i) (inverse : Matrix (Fin L) (Fin L) ℝ)
    (hInv : inverse * design theta = 1)
    (B epsilon floor : ℝ) (hB : rowBound inverse B) (hEpsilon : 0 ≤ epsilon)
    (hSmall : epsilon < Real.exp (-2 * pathHeight eta) / 2)
    (hFloor : 0 < floor ∧ floor ≤ Real.exp (-2 * pathHeight eta) / 2)
    (observed : Fin L → ℂ)
    (hClose : ∀ k, ‖observed k - (expectedMoment (theta k) eta : ℂ)‖ ≤ epsilon) :
    ∀ l : Fin L,
      |max 0 (∑ k : Fin L, inverse l k * clippedLog floor (observed k)) - eta l| ≤
        2 * Real.exp (2 * pathHeight eta) * B * epsilon := by
  sorry

theorem inversion_involutive (n s l : ℕ) (hs : s < n) (hl : l ≤ n) (X : Order n) :
    invert s l (invert s l X) = X := by
  sorry

theorem order_preserved (n s l : ℕ) (hs : s < n) (hl : l ≤ n) (X : Order n) (hX : isOrder X) :
    isOrder (invert s l X) := by
  sorry

theorem event_normalized (n L : ℕ) (hn : 0 < n) (eta : Fin L → ℝ)
    (h : ∀ j, 0 ≤ eta j) (p : 0 < exposure eta) :
    (∀ e : Fin n × Fin L, 0 ≤ eventProbability eta e) ∧
    ∑ e : Fin n × Fin L, eventProbability eta e = 1 := by
  sorry

theorem cost_probability (n L : ℕ) (eta : Fin L → ℝ) (h : History n L) (p : permitted eta h) :
    Real.exp (-editCost eta h) = sequenceWeight eta h := by
  sorry

theorem cost_order (n L : ℕ) (eta : Fin L → ℝ) (h g : History n L)
    (p : permitted eta h) (q : permitted eta g) :
    editCost eta h ≤ editCost eta g ↔ sequenceWeight eta g ≤ sequenceWeight eta h := by
  sorry

theorem best_exists (n L : ℕ) (hn : 2 ≤ n) (eta : Fin L → ℝ) (h : ∀ j, 0 ≤ eta j)
    (X Y : Order n) (reach : ∃ g : History n L, permitted eta g ∧ applyHistory X g = Y) :
    ∃! d, bestCost eta X Y d := by
  sorry

theorem best_symmetric (n L : ℕ) (hl : L ≤ n) (eta : Fin L → ℝ)
    (X Y : Order n) (d : ℝ) (b : bestCost eta X Y d) :
    bestCost eta Y X d := by
  sorry

theorem best_triangle (n L : ℕ) (eta : Fin L → ℝ) (X Y Z : Order n) (a b c : ℝ)
    (p : bestCost eta X Y a) (q : bestCost eta Y Z b) (w : bestCost eta X Z c) :
    c ≤ a+b := by
  sorry

theorem best_positive (n L : ℕ) (hn : 2 ≤ n) (eta : Fin L → ℝ)
    (h : ∀ j, 0 ≤ eta j) (X Y : Order n) (d : ℝ)
    (b : bestCost eta X Y d) :
    0 ≤ d ∧ (d = 0 ↔ X = Y) := by
  sorry

theorem poisson_normalized (mu : ℝ) (h : 0 ≤ mu) :
    (∀ m, 0 ≤ poissonMass mu m) ∧ HasSum (poissonMass mu) 1 := by
  sorry

theorem edge_mean (n L k : ℕ) (hn : 0 < n) (eta : Fin L → ℝ)
    (heta : ∀ j, 0 ≤ eta j) (f : Order n → ℂ)
    (hf : ∀ X, randomEvent eta f X = (rateFactor n k eta : ℂ) * f X) (X : Order n) :
    HasSum (fun m : ℕ => (poissonMass (n * exposure eta) m : ℂ) * repeatEvents eta f m X)
      ((expectedMoment (angle n k) eta : ℂ) * f X) := by
  sorry

theorem path_moment (n L k : ℕ) (hn : 0 < n) (hl : 2 * L ≤ n)
    (left right : List (Fin L → ℝ)) (X : Order n)
    (hLeft : ∀ eta ∈ left, ∀ j, 0 ≤ eta j)
    (hRight : ∀ eta ∈ right, ∀ j, 0 ≤ eta j) :
    pathMean k left right X = (expectedMoment (angle n k) (left.sum+right.sum) : ℂ) := by
  sorry

theorem reading_invariant (n : ℕ) (a : Fin n) (k s t : ℕ) (b c : Bool) (X Y : Order n) :
    magnitude a k (reading s b X) (reading t c Y) = magnitude a k X Y := by
  sorry

theorem orientation_good (n : ℕ) (a : Fin n) (X Y : Order n) (v : ℝ)
    (h : ‖moment 0 X Y - (v : ℂ)‖ < v) :
    aligned a X Y ∧ ∀ k s t : ℕ, ∀ b c : Bool,
      magnitude a k (reading s b X) (reading t c Y) = ‖moment k X Y‖ := by
  sorry

theorem class_reconstruction (n L : ℕ) (hn : 2*L ≤ n) (eta : Fin L → ℝ) :
    classEstimate n L (logMeans n eta) = eta := by
  sorry

theorem total_reconstruction (n L : ℕ) (hn : 2*L ≤ n) (eta : Fin L → ℝ) :
    totalEstimate n L (logMeans n eta) = ∑ i, eta i := by
  sorry

theorem path_dft (n L : ℕ) (hn : 0 < n) (hl : 2 * L ≤ n)
    (left right : List (Fin L → ℝ)) (X : Order n)
    (hLeft : ∀ eta ∈ left, ∀ j, 0 ≤ eta j)
    (hRight : ∀ eta ∈ right, ∀ j, 0 ≤ eta j) :
    let W := fun k => -Real.log ‖pathMean k left right X‖
    classEstimate n L W = left.sum + right.sum ∧
      totalEstimate n L W = exposure (left.sum + right.sum) := by
  sorry

theorem projection_error (n L : ℕ) (hn : 2*L ≤ n) (eta : Fin L → ℝ)
    (hEta : ∀ i, 0 ≤ eta i) (c : ℝ) (hc : 0 < c)
    (hFloor : c ≤ Real.exp (-2 * pathHeight eta)) (z : ℕ → ℂ)
    (a b : ℝ) (ha : 0 ≤ a)
    (hAvg : (∑ k ∈ Finset.range n, ‖z k - (expectedMoment (angle n k) eta : ℂ)‖) ≤ n*a)
    (hZero : ‖z 0 - (expectedMoment (angle n 0) eta : ℂ)‖ ≤ b) :
    (∀ j : Fin L, |max 0 (classEstimate n L (fun k => clippedLog c (z k)) j) - eta j| ≤
      (2*a + b/2)/c) ∧
    |max 0 (totalEstimate n L (fun k => clippedLog c (z k))) - ∑ j, eta j| ≤
      (2*a + b/2)/c := by
  sorry

theorem estimate_from_readings (n L : ℕ) (hn : 2*L ≤ n) (eta : Fin L → ℝ)
    (hEta : ∀ i, 0 ≤ eta i) (floor : ℝ) (hc : 0 < floor)
    (hFloor : floor ≤ Real.exp (-2 * pathHeight eta))
    (X Y : Order n) (anchor : Fin n) (s t : ℕ) (revX revY : Bool)
    (a b : ℝ) (ha : 0 ≤ a) (hb : b < Real.exp (-2 * pathHeight eta))
    (hAvg : (∑ k ∈ Finset.range n,
      ‖moment k X Y - (expectedMoment (angle n k) eta : ℂ)‖) ≤ n*a)
    (hZero : ‖moment 0 X Y - (expectedMoment (angle n 0) eta : ℂ)‖ ≤ b) :
    let W := fun k => -Real.log (max floor
      (magnitude anchor k (reading s revX X) (reading t revY Y)))
    (∀ j : Fin L, |max 0 (classEstimate n L W j) - eta j| ≤ (2*a+b/2)/floor) ∧
    |max 0 (totalEstimate n L W) - exposure eta| ≤ (2*a+b/2)/floor := by
  sorry

theorem jump_bound (n k s l : ℕ) (hs : s<n) (X Y : Order n) (v : isOrder Y) :
    ‖moment k X (invert s l Y) - moment k X Y‖ ≤ 2*l/n := by
  sorry

theorem path_variance (n L k : ℕ) (hn : 0 < n) (hl : 2*L ≤ n)
    (left right : List (Fin L → ℝ)) (X : Order n) (hX : isOrder X)
    (hLeft : ∀ eta ∈ left, ∀ j, 0 ≤ eta j)
    (hRight : ∀ eta ∈ right, ∀ j, 0 ≤ eta j) :
    squaredMean k left right X - ‖pathMean k left right X‖^2 ≤
      8 * squaredLengths (left.sum+right.sum) / n := by
  sorry

theorem quartet_recovery (a b c d t ab ac ad bc bd cd err : ℝ) (ht : 2*err < t)
    (hab : |ab-(a+b)| ≤ err) (hac : |ac-(a+c+t)| ≤ err)
    (had : |ad-(a+d+t)| ≤ err) (hbc : |bc-(b+c+t)| ≤ err)
    (hbd : |bd-(b+d+t)| ≤ err) (hcd : |cd-(c+d)| ≤ err) :
    ab + cd < ac + bd ∧ ab + cd < ad + bc ∧
      |((ac+bd)-(ab+cd))/2 - t| ≤ 2*err ∧
      |((ab+ac)-bc)/2 - a| ≤ 3*err/2 := by
  sorry

theorem exposure_edge_error (a b c d t ab ac bd cd err : ℝ)
    (hab : |ab-(a+b)| ≤ err) (hac : |ac-(a+c+t)| ≤ err)
    (hbd : |bd-(b+d+t)| ≤ err) (hcd : |cd-(c+d)| ≤ err) :
    |((ac+bd)-(ab+cd))/2 - t| ≤ 2*err := by
  sorry

theorem length_probability_error (L K : ℕ) (eta estimate : Fin L → ℝ)
    (hEta : ∀ i, 0 ≤ eta i) (err : ℝ) (he : 0 ≤ err)
    (hEstimate : ∀ i, |estimate i - eta i| ≤ err)
    (hMass : K * err + pathHeight eta / (K+1) < exposure eta) :
    let z := fun i : Fin L => if i.val < K then max 0 (estimate i) else 0
    0 < exposure z ∧
    ∑ i, |z i / exposure z - eta i / exposure eta| ≤
      2 * (K * err + pathHeight eta / (K+1)) / exposure eta := by
  sorry

theorem orbit_exists (n L : ℕ) (hn : 2 ≤ n) (eta : Fin L → ℝ)
    (h : ∀ j, 0 ≤ eta j) (X Y : Order n)
    (reach : ∃ g : History n L, permitted eta g ∧ joins X Y g) :
    ∃! d, orbitBest eta X Y d := by
  sorry

theorem history_arms (n L : ℕ) (hl : L ≤ n) (X : Order n)
    (left right : History n L) :
    applyHistory (applyHistory X left) (left.reverse ++ right) = applyHistory X right := by
  sorry

theorem isolated_lower (n L : ℕ) (hp : 0 < L) (hl : L ≤ n) (X : Order n)
    (v : isOrder X) (h g : History n L) (hs : 2 * (h.length * L) ≤ n)
    (r : joins X (applyHistory X h) g) :
    h.length ≤ g.length + (crowded L (starts h)).card := by
  sorry

theorem sparse_cost_bound (n L : ℕ) (hn : 2 ≤ n) (hp : 0 < L) (hl : L ≤ n)
    (pi : Fin L → ℝ) (p : ∀ i, 0 < pi i) (hpi : exposure pi = 1)
    (C : ℝ) (c : ∀ i, -Real.log (pi i) ≤ C) (X : Order n) (v : isOrder X)
    (h : History n L) (hs : 2 * (h.length * L) ≤ n) :
    ∃ d, orbitBest pi X (applyHistory X h) d ∧
      ((h.length : ℝ) - (crowded L (starts h)).card) * Real.log n ≤ d ∧
      d ≤ (h.length : ℝ) * (Real.log n + C) := by
  sorry

theorem conditional_crowds (n L m : ℕ) (hn : 0 < n) :
    crowdMean n L m ≤ (m : ℝ) * ((m:ℝ)-1) * (2 * L / n) := by
  sorry

theorem sparse_risk (n L : ℕ) (hn : 2 ≤ n) (hp : 0 < L) (hl : L ≤ n)
    (pi : Fin L → ℝ) (p : ∀ i, 0 < pi i) (hpi : exposure pi = 1)
    (C : ℝ) (hc : 0 ≤ C) (c : ∀ i, -Real.log (pi i) ≤ C)
    (mu : ℝ) (hm : 0 < mu)
    (w d : (m : ℕ) → (Fin m → Fin n) → (Fin m → Fin L) → ℝ)
    (wn : ∀ m x y, 0 ≤ w m x y) (ws : ∀ m x, ∑ y, w m x y = 1)
    (hd : ∀ m x y, ∃ X, isOrder X ∧ orbitBest pi X (applyHistory X (marks x y)) (d m x y)) :
    let terms := fun m => poissonMass mu m * errorByCount n L m mu (w m) (d m)
    Summable terms ∧
      ∑' m, terms m ≤ Real.sqrt mu + mu*C/Real.log n + (2*mu^2 + mu) * (2 * L / n) := by
  sorry

theorem sparse_limit (L : ℕ) (hp : 0 < L)
    (pi : Fin L → ℝ) (p : ∀ i, 0 < pi i) (hpi : exposure pi = 1)
    (C : ℝ) (hc : 0 ≤ C) (c : ∀ i, -Real.log (pi i) ≤ C)
    (q : ℝ) (hq : 0 < q) (s : ℕ → ℝ) (hs : Tendsto s atTop (𝓝 0))
    (hdense : Tendsto (fun n : ℕ => (n:ℝ)*s n) atTop atTop)
    (w d : (n m : ℕ) → (Fin m → Fin n) → (Fin m → Fin L) → ℝ)
    (wn : ∀ n m x y, 0 ≤ w n m x y) (ws : ∀ n m x, ∑ y, w n m x y = 1)
    (hd : ∀ᶠ n in atTop, ∀ m x y, ∃ X, isOrder X ∧
      orbitBest pi X (applyHistory X (marks x y)) (d n m x y)) :
    Tendsto (fun n : ℕ =>
      let mu := q*(n*s n)
      (∑' m, poissonMass mu m * errorByCount n L m mu (w n m) (d n m)) /
        (n*s n)) atTop (𝓝 0) := by
  sorry

end InversionMomentsChallenge
