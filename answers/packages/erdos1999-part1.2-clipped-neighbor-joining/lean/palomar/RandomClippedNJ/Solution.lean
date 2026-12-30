module
public import RandomClippedNJ.Main
public section

namespace RandomClippedNJChallenge
open RandomClippedNJ Finset Filter Topology
open scoped Classical

section
theorem clipped_bounds (a : ℝ) (L : ℕ) (m : ℝ) (ha : 0 < a)
    (hL : 1 ≤ L) (hm : 0 ≤ m) :
    0 ≤ clipped a L m ∧ clipped a L m ≤ a * Real.log L :=
  RandomClippedNJ.clipped_bounds a L m ha hL hm
end

section
theorem clipped_mono (a : ℝ) (L : ℕ) (m m' : ℝ) (hL : 1 ≤ L) (hh : m ≤ m') :
    clipped a L m ≤ clipped a L m' :=
  RandomClippedNJ.clipped_mono a L m m' hL hh
end

section
theorem clipped_accuracy (a : ℝ) (L : ℕ) (m t δ : ℝ)
    (hL : 1 ≤ L) (hd : 0 < δ) (hs : δ ≤ 1/2)
    (herr : |(1 - 2*m) - Real.exp (-t)| ≤ δ * Real.exp (-t)) :
    |clipped a L m - min t (a * Real.log L)| ≤ 2 * δ :=
  RandomClippedNJ.clipped_accuracy a L m t δ hL hd hs herr
end

section
theorem separationAtScale (t v z : ℝ) (L : ℕ) (hL : 1 ≤ L)
    (hv : |v| ≤ z / Real.sqrt L) (ht : t + Real.log (2*z) ≤ Real.log L / 2)
    (hz : 0 < z) :
    |v| ≤ (z * Real.exp (t - Real.log L / 2)) * Real.exp (-t) ∧
      z * Real.exp (t - Real.log L / 2) ≤ 1/2 :=
  RandomClippedNJ.separationAtScale t v z L hL hv ht hz
end

section
theorem separated_class_bound {X : Type} [Fintype X]
    (R closeDeviation : ℝ) (K n : ℕ) (m : X → ℕ) (deviation : X → ℝ)
    (hR : 0 ≤ R) (hn : 1 ≤ n) (hK : Fintype.card X ≤ K)
    (hsize : (∑ c, m c) ≤ n) (hclose : |closeDeviation| ≤ R * K)
    (hfar : ∀ c, |deviation c| ≤ R * Real.sqrt (3 * (m c : ℝ) * Real.log n)) :
    |closeDeviation + ∑ c, deviation c| / n ≤ rowTolerance n K R :=
  RandomClippedNJ.separated_class_bound R closeDeviation K n m deviation hR hn hK hsize hclose hfar
end

section
theorem terminal_error_budget (n L r : ℕ) (minLength γ : ℝ)
    (hn : 1 ≤ n) (hL : 1 ≤ L) (hg : 0 < γ)
    (hr : Real.log L + (2 + γ) * Real.log n ≤ minLength * r) :
    (n : ℝ) ^ 2 * L * Real.exp (-minLength * r) ≤ Real.rpow (n : ℝ) (-γ) :=
  RandomClippedNJ.terminal_error_budget n L r minLength γ hn hL hg hr
end

section
theorem shorter_pair_wins {X : Type} [Fintype X]
    (d : X → X → ℝ) (i j k l : X) (μ ε : ℝ)
    (hn : 3 ≤ Fintype.card X)
    (hrow : ∀ x, |averageRow d x - μ| ≤ ε)
    (hgap : (4 * ε * Fintype.card X) / ((Fintype.card X : ℝ) - 2) <
      d k l - d i j) :
    score d i j < score d k l :=
  RandomClippedNJ.shorter_pair_wins d i j k l μ ε hn hrow hgap
end

section
theorem failure_probability_limit (wrong badRows badShortPairs absentFringe : ℕ → ℝ)
    (hwrong : ∀ n, wrong n ≤ 1)
    (hunter : ∀ᶠ n in atTop,
      1 - (badRows n + badShortPairs n + absentFringe n) ≤ wrong n)
    (hrows : Tendsto badRows atTop (nhds 0))
    (hpairs : Tendsto badShortPairs atTop (nhds 0))
    (hfringe : Tendsto absentFringe atTop (nhds 0)) :
    Tendsto wrong atTop (nhds 1) :=
  RandomClippedNJ.failure_probability_limit wrong badRows badShortPairs absentFringe hwrong hunter hrows hpairs hfringe
end

section
theorem binary_mgf_bound (s : ℕ) :
    binaryMGF (1 / (100 * ((s : ℝ) + 1) ^ 2)) s ≤ 2 :=
  RandomClippedNJ.binary_mgf_bound s
end

section
theorem favorable_gap_count (good : Finset (Equiv.Perm (Fin 5)))
    (hgood : ∀ p, p ∈ good ↔ isGoodGapOrder p) :
    good.card = 8 :=
  RandomClippedNJ.favorable_gap_count good hgood
end

section
theorem uniform_row_window (L K : ℕ → ℕ) (a C : ℝ)
    (ha : 0 < a) (hC : 0 ≤ C)
    (hL : Tendsto L atTop atTop)
    (hK : ∀ᶠ n in atTop, (K n : ℝ) ≤
      C * (Real.log (L n) + Real.log (n : ℝ)) ^ 3 * Real.log (n : ℝ))
    (hbudget : Tendsto (fun n =>
      (Real.log (L n : ℝ)) ^ 5 * (Real.log (n : ℝ)) ^ 2 / n) atTop (nhds 0)) :
    Tendsto (fun n => rowTolerance n (K n) (a * Real.log (L n))) atTop (nhds 0) :=
  RandomClippedNJ.uniform_row_window L K a C ha hC hL hK hbudget
end

section
theorem yule_row_window (L K : ℕ → ℕ) (a b α C : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hα : α < 1) (hC : 0 ≤ C)
    (hL : ∀ᶠ n in atTop, Real.log (L n : ℝ) ≤ b * Real.log (n : ℝ))
    (hK : ∀ᶠ n in atTop, (K n : ℝ) ≤ C * Real.rpow (n : ℝ) α) :
    Tendsto (fun n => rowTolerance n (K n) (a * Real.log (L n))) atTop (nhds 0) :=
  RandomClippedNJ.yule_row_window L K a b α C ha hb hα hC hL hK
end

section
theorem quadratic_row_window (L K : ℕ → ℕ) (a C : ℝ)
    (ha : 0 < a) (hC : 0 ≤ C)
    (hL : Tendsto L atTop atTop)
    (hK : ∀ᶠ n in atTop, (K n : ℝ) ≤
      C * (Real.log (L n) + Real.log (n : ℝ)) ^ 2 * Real.log (n : ℝ))
    (hbudget : Tendsto (fun n =>
      (Real.log (L n : ℝ)) ^ 4 * (Real.log (n : ℝ)) ^ 2 / n) atTop (nhds 0)) :
    Tendsto (fun n => rowTolerance n (K n) (a * Real.log (L n))) atTop (nhds 0) :=
  RandomClippedNJ.quadratic_row_window L K a C ha hC hL hK hbudget
end

section
theorem localUniformWindow (L K : ℕ → ℕ) (a C : ℝ)
    (ha : 0 < a) (hC : 0 ≤ C)
    (hK : ∀ᶠ n in atTop, (K n : ℝ) ≤ C * Real.log (n : ℝ) ^ 3)
    (hbudget : Tendsto (fun n => Real.log (L n : ℝ) * Real.log (n : ℝ)^2 / Real.sqrt n)
      atTop (nhds 0)) :
    Tendsto (fun n => rowTolerance n (K n) (a * Real.log (L n))) atTop (nhds 0) ∧
    Tendsto (fun n : ℕ =>
      C * (Real.log (L n : ℝ) + Real.log n) * Real.log n * Real.sqrt (n * Real.log n) / n)
      atTop (nhds 0) :=
  RandomClippedNJ.localUniformWindow L K a C ha hC hK hbudget
end

section
theorem polynomialSeparation (b c α : ℝ) (hb : 0 < b) (hc : 0 < c) (hα : 2 < α)
    (hgap : b < 2*c*(α+2)) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1/4 ∧
      b/2 + ε < c*((1-ε)*(α-ε) + (2-ε) - 2*ε) :=
  RandomClippedNJ.polynomialSeparation b c α hb hc hα hgap
end

section
theorem nearbyWins {X : Type} [Fintype X] (d : X → X → ℝ)
    (i j k l : X) (ε : ℝ) (hn : 3 ≤ Fintype.card X)
    (hi : averageRow d k - averageRow d i ≤ ε)
    (hj : averageRow d l - averageRow d j ≤ ε)
    (hgap : (2 * ε * Fintype.card X) / ((Fintype.card X : ℝ) - 2) <
      d k l - d i j) :
    score d i j < score d k l :=
  RandomClippedNJ.nearbyWins d i j k l ε hn hi hj hgap
end

section
theorem noCherryMinimizer {X : Type} [Fintype X] (d : X → X → ℝ)
    (cherry : X → X → Prop) («λ₀» ε : ℝ) (hn : 6 ≤ Fintype.card X)
    («hλ» : 0 < «λ₀») (herr : ε ≤ «λ₀»/8)
    (htrue : ∀ k l, cherry k l → 6 * «λ₀» - «λ₀» / 4 ≤ d k l)
    (hnear : ∀ k l, cherry k l → ∃ i j, i ≠ j ∧ d i j ≤ 5 * «λ₀» + «λ₀» / 4 ∧
       averageRow d k - averageRow d i ≤ ε ∧ averageRow d l - averageRow d j ≤ ε)
    (k l : X) (hmin : ∀ i j, i ≠ j → score d k l ≤ score d i j) :
    ¬ cherry k l :=
  RandomClippedNJ.noCherryMinimizer d cherry «λ₀» ε hn «hλ» herr htrue hnear k l hmin
end

section
theorem localRowGap {X : Type} [Fintype X] [Nonempty X] (d D : X → X → ℝ)
    (i k : X) (u A R P Q : ℝ) (hu : 0 ≤ u) (ha : 0 ≤ A) (hr : 0 ≤ R)
    (close shell : Finset X)
    (hclose : (close.card : ℝ) ≤ P) (hshell : (shell.card : ℝ) ≤ Q)
    (h : ∀ l, D k l - D i l ≤ u + (if l ∈ close then A else 0) +
      (if l ∈ shell then R else 0))
    (hi : |averageRow d i - averageRow D i| ≤ u)
    (hk : |averageRow d k - averageRow D k| ≤ u) :
    averageRow d k - averageRow d i ≤ 3*u + (P*A + Q*R) / Fintype.card X :=
  RandomClippedNJ.localRowGap d D i k u A R P Q hu ha hr close shell hclose hshell h hi hk
end

section
theorem smoothingBound {X : Type} [Fintype X] (w f : X → ℝ) (L m : ℕ)
    (R ρ p q Δ : ℝ) (hL : 0 < L) (hm : L ≤ 2*m)
    (hw : ∀ x, 0 ≤ w x) (hsum : ∑ x, w x = 1)
    (hR : 0 ≤ R) (hf : ∀ x, |f x| ≤ R)
    (hρ : |q - p| ≤ ρ) (hp : 1/4 ≤ p) (hp' : p ≤ 3/4)
    (Z : Fin m → X → ℝ)
    (horth : ∀ i j, ∑ x, w x * (Z i x * Z j x) = if i = j then p*(1-p) else 0)
    (hshift : ∀ i, Δ * (p*(1-p)) = (q - p) * ∑ x, w x * (f x * Z i x)) :
    |Δ| ≤ 4 * R * ρ / Real.sqrt L :=
  RandomClippedNJ.smoothingBound w f L m R ρ p q Δ hL hm hw hsum hR hf hρ hp hp' Z horth hshift
end

section
theorem bitLaw {I : Type} [Fintype I] (p : I → ℝ) (hp : ∀ i, p i ∈ Set.Icc (0:ℝ) 1) :
    (∀ x, 0 ≤ bitMass p x) ∧ ∑ x, bitMass p x = 1 :=
  RandomClippedNJ.bitLaw p hp
end

section
theorem orthogonal {I : Type} [Fintype I] [DecidableEq I] (p : I → ℝ) (i j : I) :
    ∑ x, bitMass p x * (centered p i x * centered p j x) =
      if i = j then p i * (1-p i) else 0 :=
  RandomClippedNJ.orthogonal p i j
end

section
theorem bitShift {I : Type} [Fintype I] [DecidableEq I] (p : I → ℝ) (i : I)
    (q : ℝ) (F : (I → Bool) → ℝ) :
    (bitMean (Function.update p i q) F - bitMean p F) * (p i * (1-p i)) =
      (q - p i) * ∑ x, bitMass p x * (F x * centered p i x) :=
  RandomClippedNJ.bitShift p i q F
end

section
theorem bitSwap {I : Type} [Fintype I] [DecidableEq I] (p : I → ℝ) (i j : I)
    (q : ℝ) (F : ℕ → ℝ) (he : p i = p j) :
    bitMean (Function.update p i q) (fun x => F (bitCount x)) =
      bitMean (Function.update p j q) (fun x => F (bitCount x)) :=
  RandomClippedNJ.bitSwap p i j q F he
end

section
theorem majorityEndpoint {I : Type} [Fintype I] [DecidableEq I] (z : I → Bool) (i : I) :
    Fintype.card I ≤ 2 * (univ.filter (fun j => z j = z i)).card ∨
    Fintype.card I ≤ 2 * (univ.filter (fun j => Function.update z i (!z i) j = (!z i))).card :=
  RandomClippedNJ.majorityEndpoint z i
end

section
theorem terminalInfluence {L : ℕ} (ρ R : ℝ) (F : ℕ → ℝ)
    (z : Fin L → Bool) (i : Fin L) (hρ : 0 ≤ ρ) (hh : ρ ≤ 1/2)
    (hR : 0 ≤ R) (hf : ∀ n, |F n| ≤ R) :
    |bitMean (mixedBits ρ (Function.update z i (!z i))) (fun x => F (bitCount x)) -
      bitMean (mixedBits ρ z) (fun x => F (bitCount x))| ≤
      4 * R * ρ / Real.sqrt L :=
  RandomClippedNJ.terminalInfluence ρ R F z i hρ hh hR hf
end

section
theorem clippedInfluence {L : ℕ} (ρ a : ℝ) (z : Fin L → Bool) (i : Fin L)
    (hρ : 0 ≤ ρ) (hh : ρ ≤ 1/2) (ha : 0 < a) :
    let f := fun x : Fin L → Bool => clipped a L ((bitCount x : ℝ)/L)
    |bitMean (mixedBits ρ (Function.update z i (!z i))) f -
      bitMean (mixedBits ρ z) f| ≤ 4 * (a * Real.log L) * ρ / Real.sqrt L :=
  RandomClippedNJ.clippedInfluence ρ a z i hρ hh ha
end

section
theorem fairComparison (L : ℕ) (F : ℕ → ℝ) (R r : ℝ)
    (hF : ∀ n, 0 ≤ F n ∧ F n ≤ R) (hinc : Monotone F)
    (hr : 0 ≤ r) (hr' : r ≤ 1) :
    let f := fun x : Fin L → Bool => F (bitCount x)
    let fair := bitMean (fun _ => 1/2) f
    let biased := bitMean (fun _ => (1-r)/2) f
    biased ≤ fair ∧ fair - biased ≤ R * Real.sqrt ((1 + r^2)^L - 1) :=
  RandomClippedNJ.fairComparison L F R r hF hinc hr hr'
end

section
theorem bitMGF {I : Type} [Fintype I] (p : I → ℝ) (hp : ∀ i, p i ∈ Set.Icc (0:ℝ) 1)
    (f : (I → Bool) → ℝ) (b s : ℝ)
    (h : ∀ x y : I → Bool, (∃ i, ∀ j, j ≠ i → x j = y j) → |f x - f y| ≤ b) :
    bitMean p (fun x => Real.exp (s * (f x - bitMean p f))) ≤
      Real.exp ((Fintype.card I : ℝ) * s^2 * b^2 / 2) :=
  RandomClippedNJ.bitMGF p hp f b s h
end

section
theorem exponentialTail {X : Type} [Fintype X] (w f : X → ℝ) (v t : ℝ)
    (hw : ∀ x, 0 ≤ w x) (hv : 0 < v) (ht : 0 ≤ t)
    (hmgf : ∀ s : ℝ, ∑ x, w x * Real.exp (s * f x) ≤ Real.exp (s^2 * v / 2)) :
    ∑ x ∈ univ.filter (fun x => t < |f x|), w x ≤ 2 * Real.exp (-t^2 / (2*v)) :=
  RandomClippedNJ.exponentialTail w f v t hw hv ht hmgf
end

section
theorem radiusTail {X : Type} [Fintype X] (w f : X → ℝ) (n : ℕ) (v : ℝ)
    (hw : ∀ x, 0 ≤ w x) (hn : 1 ≤ n) (hv : 0 < v)
    (hmgf : ∀ s : ℝ, ∑ x, w x * Real.exp (s * f x) ≤ Real.exp (s^2 * v / 2)) :
    ∑ x ∈ univ.filter (fun x => Real.sqrt (12 * v * Real.log n) < |f x|), w x ≤
      2 / (n : ℝ)^6 :=
  RandomClippedNJ.radiusTail w f n v hw hn hv hmgf
end

section
theorem terminalFresh (r l u h : ℕ) (hle : l ≤ u) (hs : 2*r < (l-h)+(u-h)) (hl : h ≤ l) :
    h ≤ u - r :=
  RandomClippedNJ.terminalFresh r l u h hle hs hl
end

section
theorem conditionalMGF {X : Type} [Fintype X] (w : X → ℝ)
    (hw : ∀ x, 0 ≤ w x) (hW : ∑ x, w x = 1) (D : ℕ → X → ℝ)
    (m : ℕ) (R s : ℝ) (hr : 0 ≤ R)
    (hD : ∀ j < m, ∀ x, |D j x| ≤ R)
    (hmean : ∀ j < m, ∀ g : X → ℝ,
      (∀ x y, (∀ i < j, D i x = D i y) → g x = g y) → ∑ x, w x * (g x * D j x) = 0) :
    ∑ x, w x * Real.exp (s * ∑ i ∈ range m, D i x) ≤ Real.exp ((m:ℝ) * s^2 * R^2 / 2) :=
  RandomClippedNJ.conditionalMGF w hw hW D m R s hr hD hmean
end

section
theorem inputTail {L : ℕ} (n : ℕ) (p : Fin L → ℝ) (a ρ : ℝ)
    (hn : 1 ≤ n) (hL : 1 < L) (hp : ∀ i, p i ∈ Set.Icc (0:ℝ) 1)
    (ha : 0 < a) (hρ : 0 < ρ) (hh : ρ ≤ 1/2) :
    ∑ z ∈ univ.filter (fun z =>
      Real.sqrt (12 * (4 * (a * Real.log L) * ρ)^2 * Real.log n) <
        |smoothed a ρ z - bitMean p (smoothed a ρ)|), bitMass p z ≤
      2 / (n : ℝ)^6 :=
  RandomClippedNJ.inputTail n p a ρ hn hL hp ha hρ hh
end

section
theorem clippedFair (L : ℕ) (a t : ℝ) (hL : 1 ≤ L) (ha : 0 < a) (ht : 0 ≤ t) :
    let f := fun x : Fin L → Bool => clipped a L ((bitCount x : ℝ) / L)
    let fair := bitMean (fun _ => 1/2) f
    let biased := bitMean (fun _ => (1-Real.exp (-t))/2) f
    biased ≤ fair ∧ fair - biased ≤ a * Real.log L *
      Real.sqrt (Real.exp (L * Real.exp (-2*t)) - 1) :=
  RandomClippedNJ.clippedFair L a t hL ha ht
end

section
theorem residualTail {X : Type} [Fintype X] (w : X → ℝ)
    (hw : ∀ x, 0 ≤ w x) (hW : ∑ x, w x = 1) (D : ℕ → X → ℝ)
    (m n : ℕ) (R : ℝ) (hr : 0 < R) (hn : 1 ≤ n) (hm : 0 < m)
    (hD : ∀ j < m, ∀ x, |D j x| ≤ R)
    (hmean : ∀ j < m, ∀ g : X → ℝ,
      (∀ x y, (∀ i < j, D i x = D i y) → g x = g y) → ∑ x, w x * (g x * D j x) = 0) :
    ∑ x ∈ univ.filter (fun x => 2*R*Real.sqrt (3*(m:ℝ)*Real.log n) <
      |∑ i ∈ range m, D i x|), w x ≤ 2 / (n : ℝ)^6 :=
  RandomClippedNJ.residualTail w hw hW D m n R hr hn hm hD hmean
end

section
theorem centeredRow {X : Type} [Fintype X] [Nonempty X] {I : Type} [Fintype I]
    (d D : X → X → ℝ) (i : X) (K : ℕ) (R u close : ℝ)
    (m : I → ℕ) (noise bias : I → ℝ) (hR : 0 ≤ R) (hu : 0 ≤ u)
    (hK : Fintype.card I ≤ K) (hsize : ∑ c, m c ≤ Fintype.card X)
    (hc : |close| ≤ R * K)
    (hn : ∀ c, |noise c| ≤ 2*R*Real.sqrt (3*(m c:ℝ)*Real.log (Fintype.card X)))
    (hb : ∀ c, |bias c| ≤ m c * u)
    (he : (∑ j, d i j) - (∑ j, D i j) = close + ∑ c, (noise c + bias c)) :
    |averageRow d i - averageRow D i| ≤ 2 * rowTolerance (Fintype.card X) K R + u :=
  RandomClippedNJ.centeredRow d D i K R u close m noise bias hR hu hK hsize hc hn hb he
end

section
theorem marginFailure {n : ℕ} (d D : Fin n → Fin n → ℝ)
    (cherry : Fin n → Fin n → Prop) (c u v : ℝ) (hn : 6 ≤ n)
    (hc : 0 < c) (he : 2*u + v ≤ c/8) (h : marginEvent d D cherry c u v) :
    allWrong d cherry :=
  RandomClippedNJ.marginFailure d D cherry c u v hn hc he h
end

section
theorem wrongLimit (X : ℕ → Type) [∀ n, Fintype (X n)]
    (w : ∀ n, X n → ℝ) (hw : ∀ n x, 0 ≤ w n x) (hw' : ∀ n, ∑ x, w n x = 1)
    (L : ℕ → ℕ) (a c : ℝ) (hc : 0 < c)
    (m D : ∀ n, X n → Fin n → Fin n → ℝ)
    (cherry : ∀ n, X n → Fin n → Fin n → Prop)
    (u v : ℕ → ℝ) (hu : Tendsto u atTop (nhds 0)) (hv : Tendsto v atTop (nhds 0))
    (A : ∀ n, Finset (X n)) (ha : Tendsto (fun n => ∑ x ∈ A n, w n x) atTop (nhds 1))
    (hm : ∀ᶠ n in atTop, ∀ x ∈ A n, marginEvent (clippedTable a (L n) (m n x))
      (D n x) (cherry n x) c (u n) (v n)) :
    Tendsto (fun n => wrongMass (w n) (fun x => clippedTable a (L n) (m n x))
      (cherry n)) atTop (nhds 1) :=
  RandomClippedNJ.wrongLimit X w hw hw' L a c hc m D cherry u v hu hv A ha hm
end

end RandomClippedNJChallenge
