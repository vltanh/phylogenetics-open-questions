module

public import MDCAnomaly.Defs
public import MDCAnomaly.Linear

@[expose] public section
namespace MDCAnomaly
open MDCAnomaly.Tree

private theorem pair_branch (x : ℝ) (a b : Tree) (F : Forest → ℝ) :
    branch x [a,b] F = x * F [a,b] + (1-x) * F [fork a b] := by
  norm_num [branch, mass, paths, pairSum, fixedPair, rate, Finset.sum_range_succ,
    Finset.range_add_one, Finset.erase_insert_of_ne, Finset.erase_insert]
  ring

private theorem pair_pop (A i j : ℕ) (x : ℝ) (F : State → ℝ) :
    pop x (tag A (leaf i) + tag A (leaf j)) F =
      x * F (tag A (leaf i) + tag A (leaf j)) +
        (1-x) * F (tag A (fork (leaf i) (leaf j))) := by
  have h := project_branch A x [leaf i,leaf j] F
  rw [pair_branch] at h
  simpa [project] using h.symm

set_option maxHeartbeats 5000000

private theorem pop2 (s : State) (h : s.1 + s.2.1 = 2) (q : ℝ) (F : State → ℝ) :
    pop q s F = (q) * F s +
      (1 - q) * compressed 1 s F := by
  rw [pop, h]
  norm_num [mass, rate, Finset.sum_range_succ, Finset.range_add_one,
    Finset.erase_insert_of_ne, Finset.erase_insert, show compressed 0 s F = F s from rfl]
  ring

private theorem pop3 (s : State) (h : s.1 + s.2.1 = 3) (q : ℝ) (F : State → ℝ) :
    pop q s F = (q^3) * F s +
      (1/2*q - 1/2*q^3) * compressed 1 s F +
      (1/3 - 1/2*q + 1/6*q^3) * compressed 2 s F := by
  rw [pop, h]
  norm_num [mass, rate, Finset.sum_range_succ, Finset.range_add_one,
    Finset.erase_insert_of_ne, Finset.erase_insert, show compressed 0 s F = F s from rfl]
  ring

private theorem pop4 (s : State) (h : s.1 + s.2.1 = 4) (q : ℝ) (F : State → ℝ) :
    pop q s F = (q^6) * F s +
      (1/3*q^3 - 1/3*q^6) * compressed 1 s F +
      (1/10*q - 1/6*q^3 + 1/15*q^6) * compressed 2 s F +
      (1/18 - 1/10*q + 1/18*q^3 - 1/90*q^6) * compressed 3 s F := by
  rw [pop, h]
  norm_num [mass, rate, Finset.sum_range_succ, Finset.range_add_one,
    Finset.erase_insert_of_ne, Finset.erase_insert, show compressed 0 s F = F s from rfl]
  ring

private theorem root5 (s : State) (h : s.1 + s.2.1 = 5) (F : State → ℝ) :
    pop 0 s F = (1/180) * compressed 4 s F := by
  rw [pop, h]
  norm_num [mass, rate, Finset.sum_range_succ, Finset.range_add_one,
    Finset.erase_insert_of_ne, Finset.erase_insert]

private theorem rootValue0 : pop 0 (0, 2, 1) payoff = 0 := by
  rw [pop2 _ rfl]
  norm_num [compressed, step, advance, Nat.choose_two_right, payoff]

private theorem rootValue1 : pop 0 (0, 2, 2) payoff = 1 := by
  rw [pop2 _ rfl]
  norm_num [compressed, step, advance, Nat.choose_two_right, payoff]

private theorem rootValue2 : pop 0 (0, 2, 3) payoff = 2 := by
  rw [pop2 _ rfl]
  norm_num [compressed, step, advance, Nat.choose_two_right, payoff]

private theorem rootValue3 : pop 0 (0, 3, 1) payoff = 0 := by
  rw [pop3 _ rfl]
  norm_num [compressed, step, advance, Nat.choose_two_right, payoff]

private theorem rootValue4 : pop 0 (0, 3, 2) payoff = 1 := by
  rw [pop3 _ rfl]
  norm_num [compressed, step, advance, Nat.choose_two_right, payoff]

private theorem rootValue5 : pop 0 (1, 1, 0) payoff = 0 := by
  rw [pop2 _ rfl]
  norm_num [compressed, step, advance, Nat.choose_two_right, payoff]

private theorem rootValue6 : pop 0 (1, 1, 1) payoff = 1 := by
  rw [pop2 _ rfl]
  norm_num [compressed, step, advance, Nat.choose_two_right, payoff]

private theorem rootValue7 : pop 0 (1, 1, 2) payoff = 2 := by
  rw [pop2 _ rfl]
  norm_num [compressed, step, advance, Nat.choose_two_right, payoff]

private theorem rootValue8 : pop 0 (1, 1, 3) payoff = 3 := by
  rw [pop2 _ rfl]
  norm_num [compressed, step, advance, Nat.choose_two_right, payoff]

private theorem rootValue9 : pop 0 (1, 2, 0) payoff = 0 := by
  rw [pop3 _ rfl]
  norm_num [compressed, step, advance, Nat.choose_two_right, payoff]

private theorem rootValue10 : pop 0 (1, 2, 1) payoff = 1 := by
  rw [pop3 _ rfl]
  norm_num [compressed, step, advance, Nat.choose_two_right, payoff]

private theorem rootValue11 : pop 0 (1, 2, 2) payoff = 2 := by
  rw [pop3 _ rfl]
  norm_num [compressed, step, advance, Nat.choose_two_right, payoff]

private theorem rootValue12 : pop 0 (1, 3, 0) payoff = 0 := by
  rw [pop4 _ rfl]
  norm_num [compressed, step, advance, Nat.choose_two_right, payoff]

private theorem rootValue13 : pop 0 (1, 3, 1) payoff = 1 := by
  rw [pop4 _ rfl]
  norm_num [compressed, step, advance, Nat.choose_two_right, payoff]

private theorem rootValue14 : pop 0 (2, 1, 0) payoff = 2/3 := by
  rw [pop3 _ rfl]
  norm_num [compressed, step, advance, Nat.choose_two_right, payoff]

private theorem rootValue15 : pop 0 (2, 1, 1) payoff = 5/3 := by
  rw [pop3 _ rfl]
  norm_num [compressed, step, advance, Nat.choose_two_right, payoff]

private theorem rootValue16 : pop 0 (2, 1, 2) payoff = 8/3 := by
  rw [pop3 _ rfl]
  norm_num [compressed, step, advance, Nat.choose_two_right, payoff]

private theorem rootValue17 : pop 0 (2, 2, 0) payoff = 7/9 := by
  rw [pop4 _ rfl]
  norm_num [compressed, step, advance, Nat.choose_two_right, payoff]

private theorem rootValue18 : pop 0 (2, 2, 1) payoff = 16/9 := by
  rw [pop4 _ rfl]
  norm_num [compressed, step, advance, Nat.choose_two_right, payoff]

private theorem rootValue19 : pop 0 (2, 3, 0) payoff = 5/6 := by
  rw [root5 _ rfl]
  norm_num [compressed, step, advance, Nat.choose_two_right, payoff]

private theorem rootValue20 : pop 0 (3, 1, 0) payoff = 7/6 := by
  rw [pop4 _ rfl]
  norm_num [compressed, step, advance, Nat.choose_two_right, payoff]

private theorem rootValue21 : pop 0 (3, 1, 1) payoff = 13/6 := by
  rw [pop4 _ rfl]
  norm_num [compressed, step, advance, Nat.choose_two_right, payoff]

private theorem rootValue22 : pop 0 (3, 2, 0) payoff = 17/12 := by
  rw [root5 _ rfl]
  norm_num [compressed, step, advance, Nat.choose_two_right, payoff]

private theorem rootValue23 : pop 0 (4, 1, 0) payoff = 47/30 := by
  rw [root5 _ rfl]
  norm_num [compressed, step, advance, Nat.choose_two_right, payoff]

private noncomputable def phase (z : ℝ) (s e : State) :=
  pop z s fun t => pop 0 (t + e) payoff

private theorem phaseValue0 (z : ℝ) :
    phase z (0, 2, 1) (1, 0, 0) = 1 := by
  rw [phase, pop2 _ rfl]
  norm_num [compressed, step, advance, Nat.choose_two_right, rootValue10, rootValue6]

private theorem phaseValue1 (z : ℝ) :
    phase z (0, 2, 2) (0, 1, 0) = 1 := by
  rw [phase, pop2 _ rfl]
  norm_num [compressed, step, advance, Nat.choose_two_right, rootValue4, rootValue1]

private theorem phaseValue2 (z : ℝ) :
    phase z (0, 2, 2) (1, 0, 0) = 2 := by
  rw [phase, pop2 _ rfl]
  norm_num [compressed, step, advance, Nat.choose_two_right, rootValue11, rootValue7]
  ring

private theorem phaseValue3 (z : ℝ) :
    phase z (0, 3, 1) (1, 0, 0) = 1 := by
  rw [phase, pop3 _ rfl]
  norm_num [compressed, step, advance, Nat.choose_two_right, rootValue13, rootValue10, rootValue6]
  ring

private theorem phaseValue4 (z : ℝ) :
    phase z (1, 1, 0) (0, 1, 0) = 0 := by
  rw [phase, pop2 _ rfl]
  norm_num [compressed, step, advance, Nat.choose_two_right, rootValue9, rootValue0]

private theorem phaseValue5 (z : ℝ) :
    phase z (1, 1, 0) (1, 0, 0) = 1 - 1/3*z := by
  rw [phase, pop2 _ rfl]
  norm_num [compressed, step, advance, Nat.choose_two_right, rootValue14, rootValue6]
  ring

private theorem phaseValue6 (z : ℝ) :
    phase z (1, 1, 1) (0, 1, 0) = 1 := by
  rw [phase, pop2 _ rfl]
  norm_num [compressed, step, advance, Nat.choose_two_right, rootValue10, rootValue1]

private theorem phaseValue7 (z : ℝ) :
    phase z (1, 1, 1) (1, 0, 0) = 2 - 1/3*z := by
  rw [phase, pop2 _ rfl]
  norm_num [compressed, step, advance, Nat.choose_two_right, rootValue15, rootValue7]
  ring

private theorem phaseValue8 (z : ℝ) :
    phase z (1, 2, 0) (0, 1, 0) = 0 := by
  rw [phase, pop3 _ rfl]
  norm_num [compressed, step, advance, Nat.choose_two_right, rootValue12, rootValue3, rootValue9, rootValue0]

private theorem phaseValue9 (z : ℝ) :
    phase z (1, 2, 0) (1, 0, 0) = 1 - 1/6*z - 1/18*z^3 := by
  rw [phase, pop3 _ rfl]
  norm_num [compressed, step, advance, Nat.choose_two_right, rootValue17, rootValue10, rootValue14, rootValue6]
  ring

private theorem phaseValue10 (z : ℝ) :
    phase z (1, 2, 1) (0, 1, 0) = 1 := by
  rw [phase, pop3 _ rfl]
  norm_num [compressed, step, advance, Nat.choose_two_right, rootValue13, rootValue4, rootValue10, rootValue1]
  ring

private theorem phaseValue11 (z : ℝ) :
    phase z (1, 2, 1) (1, 0, 0) = 2 - 1/6*z - 1/18*z^3 := by
  rw [phase, pop3 _ rfl]
  norm_num [compressed, step, advance, Nat.choose_two_right, rootValue18, rootValue11, rootValue15, rootValue7]
  ring

private theorem phaseValue12 (z : ℝ) :
    phase z (1, 3, 0) (1, 0, 0) = 1 - 1/10*z - 1/18*z^3 - 1/90*z^6 := by
  rw [phase, pop4 _ rfl]
  norm_num [compressed, step, advance, Nat.choose_two_right, rootValue19, rootValue13, rootValue17, rootValue10, rootValue14, rootValue6]
  ring

private theorem phaseValue13 (z : ℝ) :
    phase z (2, 0, 0) (0, 1, 0) = 2/3*z := by
  rw [phase, pop2 _ rfl]
  norm_num [compressed, step, advance, Nat.choose_two_right, rootValue14, rootValue5]
  ring

private theorem phaseValue14 (z : ℝ) :
    phase z (2, 1, 0) (0, 1, 0) = 2/3 + 1/9*z^3 := by
  rw [phase, pop3 _ rfl]
  norm_num [compressed, step, advance, Nat.choose_two_right, rootValue17, rootValue9, rootValue10, rootValue0, rootValue1]
  ring

private theorem phaseValue15 (z : ℝ) :
    phase z (2, 1, 0) (1, 0, 0) = 5/3 - 1/2*z := by
  rw [phase, pop3 _ rfl]
  norm_num [compressed, step, advance, Nat.choose_two_right, rootValue20, rootValue14, rootValue15, rootValue6, rootValue7]
  ring

private theorem phaseValue16 (z : ℝ) :
    phase z (2, 1, 1) (0, 1, 0) = 5/3 + 1/9*z^3 := by
  rw [phase, pop3 _ rfl]
  norm_num [compressed, step, advance, Nat.choose_two_right, rootValue18, rootValue10, rootValue11, rootValue1, rootValue2]
  ring

private theorem phaseValue17 (z : ℝ) :
    phase z (2, 1, 1) (1, 0, 0) = 8/3 - 1/2*z := by
  rw [phase, pop3 _ rfl]
  norm_num [compressed, step, advance, Nat.choose_two_right, rootValue21, rootValue15, rootValue16, rootValue7, rootValue8]
  ring

private theorem phaseValue18 (z : ℝ) :
    phase z (2, 2, 0) (0, 1, 0) = 7/9 + 1/27*z^3 + 1/54*z^6 := by
  rw [phase, pop4 _ rfl]
  norm_num [compressed, step, advance, Nat.choose_two_right, rootValue19, rootValue12, rootValue13, rootValue17, rootValue3, rootValue9, rootValue4, rootValue10, rootValue0, rootValue1]
  ring

private theorem phaseValue19 (z : ℝ) :
    phase z (2, 2, 0) (1, 0, 0) = 16/9 - 4/15*z - 5/54*z^3 - 1/540*z^6 := by
  rw [phase, pop4 _ rfl]
  norm_num [compressed, step, advance, Nat.choose_two_right, rootValue22, rootValue17, rootValue18, rootValue20, rootValue10, rootValue14, rootValue11, rootValue15, rootValue6, rootValue7]
  ring

private theorem phaseValue20 (z : ℝ) :
    phase z (3, 0, 0) (0, 1, 0) = z + 1/6*z^3 := by
  rw [phase, pop3 _ rfl]
  norm_num [compressed, step, advance, Nat.choose_two_right, rootValue20, rootValue14, rootValue5]
  ring

private theorem phaseValue21 (z : ℝ) :
    phase z (3, 1, 0) (0, 1, 0) = 7/6 + 2/9*z^3 + 1/36*z^6 := by
  rw [phase, pop4 _ rfl]
  norm_num [compressed, step, advance, Nat.choose_two_right, rootValue22, rootValue17, rootValue18, rootValue9, rootValue10, rootValue11, rootValue0, rootValue1, rootValue2]
  ring

private theorem phaseValue22 (z : ℝ) :
    phase z (3, 1, 0) (1, 0, 0) = 13/6 - 3/5*z := by
  rw [phase, pop4 _ rfl]
  norm_num [compressed, step, advance, Nat.choose_two_right, rootValue23, rootValue20, rootValue21, rootValue14, rootValue15, rootValue16, rootValue6, rootValue7, rootValue8]
  ring

private theorem phaseValue23 (z : ℝ) :
    phase z (4, 0, 0) (0, 1, 0) = 6/5*z + 1/3*z^3 + 1/30*z^6 := by
  rw [phase, pop4 _ rfl]
  norm_num [compressed, step, advance, Nat.choose_two_right, rootValue23, rootValue20, rootValue14, rootValue5]
  ring

theorem weight3 (x y z : ℝ) :
    weight x y z 3 = (540 - 90*x*z - 30*x*z^3 + 36*x*y*z - 6*x*y*z^6)/540 := by
  simp only [weight, cladeWeight, flow, reference, pair_pop]
  change x * (y * phase z (1, 3, 0) (1, 0, 0) + (1-y) * phase z (1, 2, 0) (1, 0, 0)) +
    (1-x) * (y * phase z (0, 3, 1) (1, 0, 0) + (1-y) * phase z (0, 2, 1) (1, 0, 0)) = _
  rw [phaseValue12, phaseValue9, phaseValue3, phaseValue0]
  ring

theorem weight5 (x y z : ℝ) :
    weight x y z 5 = (540 - 90*x*z - 30*x*z^3 + 36*x*y*z - 6*x*y*z^6)/540 := by
  simp only [weight, cladeWeight, flow, reference, pair_pop]
  change x * (y * phase z (1, 3, 0) (1, 0, 0) + (1-y) * phase z (1, 2, 0) (1, 0, 0)) +
    (1-x) * (y * phase z (0, 3, 1) (1, 0, 0) + (1-y) * phase z (0, 2, 1) (1, 0, 0)) = _
  rw [phaseValue12, phaseValue9, phaseValue3, phaseValue0]
  ring

theorem weight6 (x y z : ℝ) :
    weight x y z 6 = (360*x + 60*x*z^3 + 60*x*y - 40*x*y*z^3 + 10*x*y*z^6)/540 := by
  simp only [weight, cladeWeight, flow, reference, pair_pop]
  change x * (y * phase z (2, 2, 0) (0, 1, 0) + (1-y) * phase z (2, 1, 0) (0, 1, 0)) +
    (1-x) * (y * phase z (1, 2, 0) (0, 1, 0) + (1-y) * phase z (1, 1, 0) (0, 1, 0)) = _
  rw [phaseValue18, phaseValue14, phaseValue8, phaseValue4]
  ring

theorem weight7 (x y z : ℝ) :
    weight x y z 7 = (540 - 180*z + 90*y*z - 30*y*z^3 + 360*x - 90*x*z + 60*x*y + 36*x*y*z - 20*x*y*z^3 - x*y*z^6)/540 := by
  simp only [weight, cladeWeight, flow, reference, pair_pop]
  change x * (y * phase z (2, 2, 0) (1, 0, 0) + (1-y) * phase z (2, 1, 0) (1, 0, 0)) +
    (1-x) * (y * phase z (1, 2, 0) (1, 0, 0) + (1-y) * phase z (1, 1, 0) (1, 0, 0)) = _
  rw [phaseValue19, phaseValue15, phaseValue9, phaseValue5]
  ring

theorem weight9 (x y z : ℝ) :
    weight x y z 9 = (540 - 90*y*z - 30*y*z^3 + 36*x*y*z - 6*x*y*z^6)/540 := by
  simp only [weight, cladeWeight, flow, reference, pair_pop]
  change x * (y * phase z (1, 3, 0) (1, 0, 0) + (1-y) * phase z (0, 3, 1) (1, 0, 0)) +
    (1-x) * (y * phase z (1, 2, 0) (1, 0, 0) + (1-y) * phase z (0, 2, 1) (1, 0, 0)) = _
  rw [phaseValue12, phaseValue3, phaseValue9, phaseValue0]
  ring

theorem weight10 (x y z : ℝ) :
    weight x y z 10 = (540 - 120*x*y + 20*x*y*z^3 + 10*x*y*z^6)/540 := by
  simp only [weight, cladeWeight, flow, reference, pair_pop]
  change x * (y * phase z (2, 2, 0) (0, 1, 0) + (1-y) * phase z (1, 2, 1) (0, 1, 0)) +
    (1-x) * (y * phase z (1, 2, 1) (0, 1, 0) + (1-y) * phase z (0, 2, 2) (0, 1, 0)) = _
  rw [phaseValue18, phaseValue10, phaseValue1]
  ring

theorem weight11 (x y z : ℝ) :
    weight x y z 11 = (1080 - 90*y*z - 30*y*z^3 - 90*x*z - 30*x*z^3 - 120*x*y + 36*x*y*z + 10*x*y*z^3 - x*y*z^6)/540 := by
  simp only [weight, cladeWeight, flow, reference, pair_pop]
  change x * (y * phase z (2, 2, 0) (1, 0, 0) + (1-y) * phase z (1, 2, 1) (1, 0, 0)) +
    (1-x) * (y * phase z (1, 2, 1) (1, 0, 0) + (1-y) * phase z (0, 2, 2) (1, 0, 0)) = _
  rw [phaseValue19, phaseValue11, phaseValue2]
  ring

theorem weight12 (x y z : ℝ) :
    weight x y z 12 = (540 - 120*x*y + 20*x*y*z^3 + 10*x*y*z^6)/540 := by
  simp only [weight, cladeWeight, flow, reference, pair_pop]
  change x * (y * phase z (2, 2, 0) (0, 1, 0) + (1-y) * phase z (1, 2, 1) (0, 1, 0)) +
    (1-x) * (y * phase z (1, 2, 1) (0, 1, 0) + (1-y) * phase z (0, 2, 2) (0, 1, 0)) = _
  rw [phaseValue18, phaseValue10, phaseValue1]
  ring

theorem weight13 (x y z : ℝ) :
    weight x y z 13 = (1080 - 90*y*z - 30*y*z^3 - 90*x*z - 30*x*z^3 - 120*x*y + 36*x*y*z + 10*x*y*z^3 - x*y*z^6)/540 := by
  simp only [weight, cladeWeight, flow, reference, pair_pop]
  change x * (y * phase z (2, 2, 0) (1, 0, 0) + (1-y) * phase z (1, 2, 1) (1, 0, 0)) +
    (1-x) * (y * phase z (1, 2, 1) (1, 0, 0) + (1-y) * phase z (0, 2, 2) (1, 0, 0)) = _
  rw [phaseValue19, phaseValue11, phaseValue2]
  ring

theorem weight14 (x y z : ℝ) :
    weight x y z 14 = (540 - 180*y + 60*y*z^3 + 360*x + 60*x*z^3 - 90*x*y + 15*x*y*z^6)/540 := by
  simp only [weight, cladeWeight, flow, reference, pair_pop]
  change x * (y * phase z (3, 1, 0) (0, 1, 0) + (1-y) * phase z (2, 1, 1) (0, 1, 0)) +
    (1-x) * (y * phase z (2, 1, 0) (0, 1, 0) + (1-y) * phase z (1, 1, 1) (0, 1, 0)) = _
  rw [phaseValue21, phaseValue16, phaseValue14, phaseValue6]
  ring

theorem weight15 (x y z : ℝ) :
    weight x y z 15 = (1080 - 180*z - 180*y - 90*y*z + 360*x - 90*x*z - 90*x*y + 36*x*y*z)/540 := by
  simp only [weight, cladeWeight, flow, reference, pair_pop]
  change x * (y * phase z (3, 1, 0) (1, 0, 0) + (1-y) * phase z (2, 1, 1) (1, 0, 0)) +
    (1-x) * (y * phase z (2, 1, 0) (1, 0, 0) + (1-y) * phase z (1, 1, 1) (1, 0, 0)) = _
  rw [phaseValue22, phaseValue17, phaseValue15, phaseValue7]
  ring

theorem weight17 (x y z : ℝ) :
    weight x y z 17 = (540 - 90*y*z - 30*y*z^3 + 36*x*y*z - 6*x*y*z^6)/540 := by
  simp only [weight, cladeWeight, flow, reference, pair_pop]
  change x * (y * phase z (1, 3, 0) (1, 0, 0) + (1-y) * phase z (0, 3, 1) (1, 0, 0)) +
    (1-x) * (y * phase z (1, 2, 0) (1, 0, 0) + (1-y) * phase z (0, 2, 1) (1, 0, 0)) = _
  rw [phaseValue12, phaseValue3, phaseValue9, phaseValue0]
  ring

theorem weight18 (x y z : ℝ) :
    weight x y z 18 = (540 - 120*x*y + 20*x*y*z^3 + 10*x*y*z^6)/540 := by
  simp only [weight, cladeWeight, flow, reference, pair_pop]
  change x * (y * phase z (2, 2, 0) (0, 1, 0) + (1-y) * phase z (1, 2, 1) (0, 1, 0)) +
    (1-x) * (y * phase z (1, 2, 1) (0, 1, 0) + (1-y) * phase z (0, 2, 2) (0, 1, 0)) = _
  rw [phaseValue18, phaseValue10, phaseValue1]
  ring

theorem weight19 (x y z : ℝ) :
    weight x y z 19 = (1080 - 90*y*z - 30*y*z^3 - 90*x*z - 30*x*z^3 - 120*x*y + 36*x*y*z + 10*x*y*z^3 - x*y*z^6)/540 := by
  simp only [weight, cladeWeight, flow, reference, pair_pop]
  change x * (y * phase z (2, 2, 0) (1, 0, 0) + (1-y) * phase z (1, 2, 1) (1, 0, 0)) +
    (1-x) * (y * phase z (1, 2, 1) (1, 0, 0) + (1-y) * phase z (0, 2, 2) (1, 0, 0)) = _
  rw [phaseValue19, phaseValue11, phaseValue2]
  ring

theorem weight20 (x y z : ℝ) :
    weight x y z 20 = (540 - 120*x*y + 20*x*y*z^3 + 10*x*y*z^6)/540 := by
  simp only [weight, cladeWeight, flow, reference, pair_pop]
  change x * (y * phase z (2, 2, 0) (0, 1, 0) + (1-y) * phase z (1, 2, 1) (0, 1, 0)) +
    (1-x) * (y * phase z (1, 2, 1) (0, 1, 0) + (1-y) * phase z (0, 2, 2) (0, 1, 0)) = _
  rw [phaseValue18, phaseValue10, phaseValue1]
  ring

theorem weight21 (x y z : ℝ) :
    weight x y z 21 = (1080 - 90*y*z - 30*y*z^3 - 90*x*z - 30*x*z^3 - 120*x*y + 36*x*y*z + 10*x*y*z^3 - x*y*z^6)/540 := by
  simp only [weight, cladeWeight, flow, reference, pair_pop]
  change x * (y * phase z (2, 2, 0) (1, 0, 0) + (1-y) * phase z (1, 2, 1) (1, 0, 0)) +
    (1-x) * (y * phase z (1, 2, 1) (1, 0, 0) + (1-y) * phase z (0, 2, 2) (1, 0, 0)) = _
  rw [phaseValue19, phaseValue11, phaseValue2]
  ring

theorem weight22 (x y z : ℝ) :
    weight x y z 22 = (540 - 180*y + 60*y*z^3 + 360*x + 60*x*z^3 - 90*x*y + 15*x*y*z^6)/540 := by
  simp only [weight, cladeWeight, flow, reference, pair_pop]
  change x * (y * phase z (3, 1, 0) (0, 1, 0) + (1-y) * phase z (2, 1, 1) (0, 1, 0)) +
    (1-x) * (y * phase z (2, 1, 0) (0, 1, 0) + (1-y) * phase z (1, 1, 1) (0, 1, 0)) = _
  rw [phaseValue21, phaseValue16, phaseValue14, phaseValue6]
  ring

theorem weight23 (x y z : ℝ) :
    weight x y z 23 = (1080 - 180*z - 180*y - 90*y*z + 360*x - 90*x*z - 90*x*y + 36*x*y*z)/540 := by
  simp only [weight, cladeWeight, flow, reference, pair_pop]
  change x * (y * phase z (3, 1, 0) (1, 0, 0) + (1-y) * phase z (2, 1, 1) (1, 0, 0)) +
    (1-x) * (y * phase z (2, 1, 0) (1, 0, 0) + (1-y) * phase z (1, 1, 1) (1, 0, 0)) = _
  rw [phaseValue22, phaseValue17, phaseValue15, phaseValue7]
  ring

theorem weight24 (x y z : ℝ) :
    weight x y z 24 = (360*y + 60*y*z^3 + 60*x*y - 40*x*y*z^3 + 10*x*y*z^6)/540 := by
  simp only [weight, cladeWeight, flow, reference, pair_pop]
  change x * (y * phase z (2, 2, 0) (0, 1, 0) + (1-y) * phase z (1, 2, 0) (0, 1, 0)) +
    (1-x) * (y * phase z (2, 1, 0) (0, 1, 0) + (1-y) * phase z (1, 1, 0) (0, 1, 0)) = _
  rw [phaseValue18, phaseValue8, phaseValue14, phaseValue4]
  ring

theorem weight25 (x y z : ℝ) :
    weight x y z 25 = (540 - 180*z + 360*y - 90*y*z + 90*x*z - 30*x*z^3 + 60*x*y + 36*x*y*z - 20*x*y*z^3 - x*y*z^6)/540 := by
  simp only [weight, cladeWeight, flow, reference, pair_pop]
  change x * (y * phase z (2, 2, 0) (1, 0, 0) + (1-y) * phase z (1, 2, 0) (1, 0, 0)) +
    (1-x) * (y * phase z (2, 1, 0) (1, 0, 0) + (1-y) * phase z (1, 1, 0) (1, 0, 0)) = _
  rw [phaseValue19, phaseValue9, phaseValue15, phaseValue5]
  ring

theorem weight26 (x y z : ℝ) :
    weight x y z 26 = (540 + 360*y + 60*y*z^3 - 180*x + 60*x*z^3 - 90*x*y + 15*x*y*z^6)/540 := by
  simp only [weight, cladeWeight, flow, reference, pair_pop]
  change x * (y * phase z (3, 1, 0) (0, 1, 0) + (1-y) * phase z (2, 1, 0) (0, 1, 0)) +
    (1-x) * (y * phase z (2, 1, 1) (0, 1, 0) + (1-y) * phase z (1, 1, 1) (0, 1, 0)) = _
  rw [phaseValue21, phaseValue14, phaseValue16, phaseValue6]
  ring

theorem weight27 (x y z : ℝ) :
    weight x y z 27 = (1080 - 180*z + 360*y - 90*y*z - 180*x - 90*x*z - 90*x*y + 36*x*y*z)/540 := by
  simp only [weight, cladeWeight, flow, reference, pair_pop]
  change x * (y * phase z (3, 1, 0) (1, 0, 0) + (1-y) * phase z (2, 1, 0) (1, 0, 0)) +
    (1-x) * (y * phase z (2, 1, 1) (1, 0, 0) + (1-y) * phase z (1, 1, 1) (1, 0, 0)) = _
  rw [phaseValue22, phaseValue15, phaseValue17, phaseValue7]
  ring

theorem weight28 (x y z : ℝ) :
    weight x y z 28 = (540 + 360*y + 60*y*z^3 - 180*x + 60*x*z^3 - 90*x*y + 15*x*y*z^6)/540 := by
  simp only [weight, cladeWeight, flow, reference, pair_pop]
  change x * (y * phase z (3, 1, 0) (0, 1, 0) + (1-y) * phase z (2, 1, 0) (0, 1, 0)) +
    (1-x) * (y * phase z (2, 1, 1) (0, 1, 0) + (1-y) * phase z (1, 1, 1) (0, 1, 0)) = _
  rw [phaseValue21, phaseValue14, phaseValue16, phaseValue6]
  ring

theorem weight29 (x y z : ℝ) :
    weight x y z 29 = (1080 - 180*z + 360*y - 90*y*z - 180*x - 90*x*z - 90*x*y + 36*x*y*z)/540 := by
  simp only [weight, cladeWeight, flow, reference, pair_pop]
  change x * (y * phase z (3, 1, 0) (1, 0, 0) + (1-y) * phase z (2, 1, 0) (1, 0, 0)) +
    (1-x) * (y * phase z (2, 1, 1) (1, 0, 0) + (1-y) * phase z (1, 1, 1) (1, 0, 0)) = _
  rw [phaseValue22, phaseValue15, phaseValue17, phaseValue7]
  ring

theorem weight30 (x y z : ℝ) :
    weight x y z 30 = (360*z + 180*y*z + 90*y*z^3 + 180*x*z + 90*x*z^3 - 72*x*y*z + 18*x*y*z^6)/540 := by
  simp only [weight, cladeWeight, flow, reference, pair_pop]
  change x * (y * phase z (4, 0, 0) (0, 1, 0) + (1-y) * phase z (3, 0, 0) (0, 1, 0)) +
    (1-x) * (y * phase z (3, 0, 0) (0, 1, 0) + (1-y) * phase z (2, 0, 0) (0, 1, 0)) = _
  rw [phaseValue23, phaseValue20, phaseValue13]
  ring

private theorem pureRoot2 : pop 0 (2, 0, 0) payoff = 0 := by
  rw [pop2 _ rfl]
  norm_num [compressed, step, advance, Nat.choose_two_right, payoff]

private theorem pureRoot3 : pop 0 (3, 0, 0) payoff = 0 := by
  rw [pop3 _ rfl]
  norm_num [compressed, step, advance, Nat.choose_two_right, payoff]

private theorem pureRoot4 : pop 0 (4, 0, 0) payoff = 0 := by
  rw [pop4 _ rfl]
  norm_num [compressed, step, advance, Nat.choose_two_right, payoff]

private theorem pureRoot5 : pop 0 (5, 0, 0) payoff = 0 := by
  rw [root5 _ rfl]
  norm_num [compressed, step, advance, Nat.choose_two_right, payoff]

private theorem purePhase2 (z : ℝ) :
    phase z (2, 0, 0) (1, 0, 0) = 0 := by
  rw [phase, pop2 _ rfl]
  norm_num [compressed, step, advance, Nat.choose_two_right, pureRoot3, pureRoot2]

private theorem purePhase3 (z : ℝ) :
    phase z (3, 0, 0) (1, 0, 0) = 0 := by
  rw [phase, pop3 _ rfl]
  norm_num [compressed, step, advance, Nat.choose_two_right, pureRoot4, pureRoot3, pureRoot2]

private theorem purePhase4 (z : ℝ) :
    phase z (4, 0, 0) (1, 0, 0) = 0 := by
  rw [phase, pop4 _ rfl]
  norm_num [compressed, step, advance, Nat.choose_two_right, pureRoot5, pureRoot4, pureRoot3, pureRoot2]

theorem weight31 (x y z : ℝ) : weight x y z 31 = 0 := by
  simp only [weight, cladeWeight, flow, reference, pair_pop]
  change x * (y * phase z (4, 0, 0) (1, 0, 0) + (1-y) * phase z (3, 0, 0) (1, 0, 0)) +
    (1-x) * (y * phase z (3, 0, 0) (1, 0, 0) + (1-y) * phase z (2, 0, 0) (1, 0, 0)) = _
  rw [purePhase4, purePhase3, purePhase2]
  ring

end MDCAnomaly
