import ThreeStateBlocks.Model

open scoped BigOperators
namespace ThreeStateBlocksDraft

theorem stationary_and_lumping (a b w : ℚ)
    (ha : 0 < a ∧ a < 1) (hb : 0 < b ∧ b < 1) (hw : 0 < w ∧ w < 1) :
    positiveStationary (stationary a b w) (star a b w) ∧
      (∀ i j, stationary a b w i * star a b w i j =
        stationary a b w j * star a b w j i) ∧
      (∀ i u, (∑ j : Fin 3, if collapse j = u then star a b w i j else 0) =
        baseline a b (collapse i) u) := by
  have pos : 0 < a + b := add_pos ha.1 hb.1
  have hw' : 0 < 1 - w := sub_pos.mpr hw.2
  have nz := pos.ne'
  have ha0 := ha.1
  have hb0 := hb.1
  have hw0 := hw.1
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro i
    fin_cases i <;> simp [stationary] <;> positivity
  · simp [stationary, Fin.sum_univ_succ]
    field_simp
    ring
  · intro j
    fin_cases j <;> simp [star, stationary, Fin.sum_univ_succ] <;> ring
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [star, stationary] <;> ring
  · intro i u
    fin_cases i <;> fin_cases u <;> norm_num [collapse, star, baseline, Fin.sum_univ_succ]
    ring

theorem collapse_equal_emissions (a b w p0 pI : ℚ)
    (word : List Bool) :
    likelihood (stationary a b w) (star a b w) ![p0,pI,pI] word =
      likelihood (baselineStart a b) (baseline a b) ![p0,pI] word := by
  let project (x : Row 3) : Row 2 := ![x 0, x 1 + x 2]
  have start : project (stationary a b w) = baselineStart a b := by
    funext i
    fin_cases i <;> simp [project, stationary, baselineStart]
    ring
  have commute (x : Row 3) (y : Bool) :
      project (step (star a b w) ![p0,pI,pI] x y) =
        step (baseline a b) ![p0,pI] (project x) y := by
    funext i
    cases y <;> fin_cases i <;> simp [project, step, emission, star, baseline, Fin.sum_univ_succ] <;> ring
  have words (x : Row 3) : project (word.foldl (step (star a b w) ![p0,pI,pI]) x) =
      word.foldl (step (baseline a b) ![p0,pI]) (project x) := by
    induction word generalizing x with
    | nil => rfl
    | cons y tail ih => simp only [List.foldl_cons, ih, commute]
  unfold likelihood
  rw [← start, ← words]
  simp [Fin.sum_univ_succ, project]

theorem conditional_block_full_rank (P : Kernel 3) (p : Row 3)
    (hP : isStochastic P) (hDet : P.det ≠ 0) (hp : Function.Injective p) :
    LinearIndependent ℚ (twoMomentRows P p) := by
  sorry

theorem four_symbols_detect_order
    (pi : Row 3) (P : Kernel 3) (p : Row 3)
    (hP : isStochastic P) (hpi : positiveStationary pi P) (hDet : P.det ≠ 0)
    (hp : Function.Injective p) (hpBounds : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    (smallPi : Row 2) (smallP : Kernel 2) (smallMean : Row 2) :
    (probabilityBlock pi P p).rank = 3 ∧
      (probabilityBlock smallPi smallP smallMean).rank ≤ 2 := by
  sorry

theorem three_symbols_sharp (word : List Bool) (len : word.length = 3) :
    likelihood (stationary (1/8) (3/8) (1/2)) (star (1/8) (3/8) (1/2))
      ![1/2,3/8,5/8] word =
    likelihood ![1/2,1/2] (baseline (3/16) (3/16)) ![7/16,9/16] word := by
  obtain ⟨x, y, z, rfl⟩ : ∃ x y z, word = [x,y,z] := by
    match word with
    | [x,y,z] => exact ⟨x,y,z,rfl⟩
    | [] | [_] | [_,_] | _::_::_::_::_ => simp at len
  cases x <;> cases y <;> cases z <;> decide +kernel

theorem two_covariance_modes (z : StarParameter) (hz : z.conditions)
    (k : ℕ) (positive : 1 ≤ k) :
    z.covariance k =
      z.VA * (1-z.a-z.b)^k + z.VB * (1-z.b)^k := by
  sorry

theorem five_symbols_identify (z other : StarParameter)
    (hz : z.conditions) (ho : other.conditions)
    (anchored : z.mean 0 = other.mean 0 ∨
      (z.mean 0 < z.satelliteMean ↔ other.mean 0 < other.satelliteMean))
    (same : ∀ word, word.length = 5 → z.law word = other.law word) :
    z = other := by
  sorry

end ThreeStateBlocksDraft
