import KimuraMimic.Defs

/-! Exact rational evaluation of the real-valued certificate.
The transfer lemmas connect each finite sum and each entry to its real definition. -/

namespace KimuraMimic
open scoped BigOperators

private abbrev RationalKernel := Matrix State State ℚ
private abbrev RationalEdges := Edge → RationalKernel

private def sumFour (f : State → ℚ) : ℚ := f 0 + f 1 + f 2 + f 3
private def sumTwo (f : Bool → ℚ) : ℚ := f false + f true

private def rationalKimura (a b c : ℚ) : RationalKernel :=
  let u := (1 + a*c + b*c + a*b) / 4
  let v := (1 - a*c + b*c - a*b) / 4
  let w := (1 + a*c - b*c - a*b) / 4
  let z := (1 - a*c - b*c + a*b) / 4
  !![u,v,w,z; v,u,z,w; w,z,u,v; z,w,v,u]

private def rationalJukesCantor (d : ℚ) : RationalKernel :=
  fun i j => if i = j then (1 + 3*d)/4 else (1-d)/4

private def rationalFidelity (b : Bool) : Edge → ℚ :=
  if b then ![9/16, 1/16, 5/16, 3/16, 11/12]
  else ![1/8, 1/8, 1/8, 1/8, 15/16]

private def rationalWeight (b : Bool) : ℚ := if b then 31/100 else 69/100

private def rationalClassWeight (a b c : Bool) : ℚ := rationalWeight a * rationalWeight b * rationalWeight c

private def rationalSource (a b c : Bool) : RationalEdges :=
  fun e => rationalKimura (rationalFidelity a e) (rationalFidelity b e) (rationalFidelity c e)

private def rationalTargetFidelity : Edge → ℚ :=
  ![1107/(208*64), 1591/(3420*64), 533/(192*64),
    7353/(4625*64), 27417/35260]

private def rationalTarget : RationalEdges := fun e => rationalJukesCantor (rationalTargetFidelity e)

private def rationalQuartet12 (M : RationalEdges) (x₁ x₂ x₃ x₄ : State) : ℚ :=
  sumFour fun h => sumFour fun k =>
    (1/4) * M 0 h x₁ * M 1 h x₂ * M 4 h k * M 2 k x₃ * M 3 k x₄

private def rationalQuartet13 (M : RationalEdges) (x₁ x₂ x₃ x₄ : State) : ℚ :=
  sumFour fun h => sumFour fun k =>
    (1/4) * M 0 h x₁ * M 2 h x₃ * M 4 h k * M 1 k x₂ * M 3 k x₄

private def rationalMixture (x₁ x₂ x₃ x₄ : State) : ℚ :=
  sumTwo fun a => sumTwo fun b => sumTwo fun c =>
    rationalClassWeight a b c * rationalQuartet12 (rationalSource a b c) x₁ x₂ x₃ x₄

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private theorem rationalMimic : ∀ a b c d : State,
    rationalMixture a b c d = rationalQuartet13 rationalTarget a b c d := by
  decide +kernel


private def liftEdges (M : RationalEdges) : Edges := fun e i j => (M e i j : ℝ)

private theorem cast_sumFour (f : State → ℚ) :
    (sumFour f : ℝ) = ∑ i, (f i : ℝ) := by
  simp [sumFour, Fin.sum_univ_succ, add_assoc]

private theorem cast_sumTwo (f : Bool → ℚ) :
    (sumTwo f : ℝ) = ∑ i, (f i : ℝ) := by
  simp [sumTwo, Fintype.sum_bool, add_comm]

private theorem cast_kimura (a b c : ℚ) (i j : State) :
    (rationalKimura a b c i j : ℝ) = kimura (a : ℝ) (b : ℝ) (c : ℝ) i j := by
  fin_cases i <;> fin_cases j <;> simp [rationalKimura, kimura]

private theorem cast_jukesCantor (d : ℚ) (i j : State) :
    (rationalJukesCantor d i j : ℝ) = jukesCantor (d : ℝ) i j := by
  by_cases h : i = j <;> simp [rationalJukesCantor, jukesCantor, h]

private theorem cast_fidelity (b : Bool) (e : Edge) :
    (rationalFidelity b e : ℝ) = fidelity b e := by
  cases b <;> fin_cases e <;> norm_num [rationalFidelity, fidelity]

private theorem cast_targetFidelity (e : Edge) :
    (rationalTargetFidelity e : ℝ) = targetFidelity e := by
  fin_cases e <;> norm_num [rationalTargetFidelity, targetFidelity]

private theorem cast_weight (b : Bool) : (rationalWeight b : ℝ) = weight b := by
  cases b <;> norm_num [rationalWeight, weight]

private theorem lift_source (a b c : Bool) : liftEdges (rationalSource a b c) = sourceEdges a b c := by
  funext e i j
  simp [liftEdges, rationalSource, sourceEdges, cast_kimura, cast_fidelity]

private theorem lift_target : liftEdges rationalTarget = targetEdges := by
  funext e i j
  simp [liftEdges, rationalTarget, targetEdges, cast_jukesCantor, cast_targetFidelity]

private theorem cast_quartet12 (M : RationalEdges) (a b c d : State) :
    (rationalQuartet12 M a b c d : ℝ) = quartet12 (liftEdges M) a b c d := by
  simp [rationalQuartet12, quartet12, cast_sumFour, liftEdges]

private theorem cast_quartet13 (M : RationalEdges) (a b c d : State) :
    (rationalQuartet13 M a b c d : ℝ) = quartet13 (liftEdges M) a b c d := by
  simp [rationalQuartet13, quartet13, cast_sumFour, liftEdges]

private theorem cast_mixture (a b c d : State) :
    (rationalMixture a b c d : ℝ) = mixture a b c d := by
  simp [rationalMixture, mixture, rationalClassWeight, classWeight,
    cast_sumTwo, cast_weight, cast_quartet12, lift_source]

/-- The checked rational equality gives the literal real-valued model equality. -/
theorem rational_mimic_certificate (a b c d : State) :
    mixture a b c d = quartet13 targetEdges a b c d := by
  rw [← cast_mixture, rationalMimic, cast_quartet13, lift_target]


private theorem lift_stochastic (M : RationalEdges) (e : Edge)
    (hpos : ∀ i j, 0 < M e i j) (hsum : ∀ i, sumFour (M e i) = 1) :
    StochasticPositive (liftEdges M e) := by
  constructor
  · intro i j
    change 0 < (M e i j : ℝ)
    exact_mod_cast hpos i j
  · intro i
    have h : (sumFour (M e i) : ℝ) = 1 := by exact_mod_cast hsum i
    rw [cast_sumFour] at h
    exact h

set_option maxHeartbeats 10000000 in
private theorem source_positive : ∀ a b c e i j,
    decide (0 < rationalSource a b c e i j) = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
private theorem source_rows : ∀ a b c e i,
    sumFour (rationalSource a b c e i) = 1 := by
  decide +kernel

set_option maxHeartbeats 10000000 in
private theorem target_positive : ∀ e i j,
    decide (0 < rationalTarget e i j) = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
private theorem target_rows : ∀ e i,
    sumFour (rationalTarget e i) = 1 := by
  decide +kernel

theorem rational_source_stochastic (a b c : Bool) (e : Edge) :
    StochasticPositive (sourceEdges a b c e) := by
  rw [← lift_source]
  exact lift_stochastic (rationalSource a b c) e
    (fun i j => of_decide_eq_true (source_positive a b c e i j)) (source_rows a b c e)

theorem rational_target_stochastic (e : Edge) : StochasticPositive (targetEdges e) := by
  rw [← lift_target]
  exact lift_stochastic rationalTarget e
    (fun i j => of_decide_eq_true (target_positive e i j)) (target_rows e)

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private theorem rational_distinct : ∀ (a b c x y z : Bool),
    (rationalQuartet12 (rationalSource a b c) 0 0 0 1 =
      rationalQuartet12 (rationalSource x y z) 0 0 0 1) ∧
    (rationalQuartet12 (rationalSource a b c) 0 0 0 2 =
      rationalQuartet12 (rationalSource x y z) 0 0 0 2) ∧
    (rationalQuartet12 (rationalSource a b c) 0 0 0 3 =
      rationalQuartet12 (rationalSource x y z) 0 0 0 3) →
    a = x ∧ b = y ∧ c = z := by
  decide +kernel

theorem rational_components_distinct (a b c x y z : Bool)
    (h : ∀ d, quartet12 (sourceEdges a b c) 0 0 0 d =
      quartet12 (sourceEdges x y z) 0 0 0 d) : a = x ∧ b = y ∧ c = z := by
  have hq (d : State) : rationalQuartet12 (rationalSource a b c) 0 0 0 d =
      rationalQuartet12 (rationalSource x y z) 0 0 0 d := by
    apply Rat.cast_injective (α := ℝ)
    simpa only [cast_quartet12, lift_source] using h d
  exact rational_distinct a b c x y z ⟨hq 1, hq 2, hq 3⟩

end KimuraMimic
