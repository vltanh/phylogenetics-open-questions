module

public import MDCAnomaly.Compress

@[expose] public section
namespace MDCAnomaly
open MDCAnomaly.Tree

private theorem fixed_linear (x : Tree) (f : Forest) (a b : ℝ) (F G : Forest → ℝ) :
    fixedPair x f (fun g => a * F g + b * G g) =
      a * fixedPair x f F + b * fixedPair x f G := by
  induction f generalizing F G with
  | nil => simp [fixedPair]
  | cons y ys ih =>
    simp only [fixedPair]
    rw [ih (fun f => F (y :: f)) (fun f => G (y :: f))]
    ring

private theorem pair_linear (f : Forest) (a b : ℝ) (F G : Forest → ℝ) :
    pairSum f (fun g => a * F g + b * G g) = a * pairSum f F + b * pairSum f G := by
  induction f generalizing F G with
  | nil => simp [pairSum]
  | cons x xs ih =>
    simp only [pairSum, fixed_linear]
    rw [ih (fun f => F (x :: f)) (fun f => G (x :: f))]
    ring

private theorem paths_linear (r : ℕ) (f : Forest) (a b : ℝ) (F G : Forest → ℝ) :
    paths r f (fun g => a * F g + b * G g) = a * paths r f F + b * paths r f G := by
  induction r generalizing f with
  | zero => rfl
  | succ n ih =>
    simp only [paths, ih]
    exact pair_linear f a b (fun g => paths n g F) (fun g => paths n g G)

private theorem branch_linear (u : ℝ) (f : Forest) (a b : ℝ) (F G : Forest → ℝ) :
    branch u f (fun g => a * F g + b * G g) = a * branch u f F + b * branch u f G := by
  simp only [branch, paths_linear, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem walk_linear (q : ℕ → ℝ) (s : Tree) (a b : ℝ) (F G : Forest → ℝ) :
    walk q s (fun g => a * F g + b * G g) = a * walk q s F + b * walk q s G := by
  induction s generalizing F G with
  | leaf i => rfl
  | fork x y ih jh =>
    let u := q (mask (fork x y))
    have h (f : Forest) := jh (fun g => branch u (f ++ g) F) (fun g => branch u (f ++ g) G)
    simp only [walk, branch_linear]
    rw [← ih (fun f => walk q y fun g => branch u (f ++ g) F)
      (fun f => walk q y fun g => branch u (f ++ g) G)]
    exact congrArg (walk q x) (funext h)

private theorem walk_add (q : ℕ → ℝ) (s : Tree) (F G : Forest → ℝ) :
    walk q s (fun g => F g + G g) = walk q s F + walk q s G := by
  simpa using walk_linear q s 1 1 F G

theorem singleton_cost (g t : Tree) :
    ((internalMasks t).map fun A => extra A [g]).sum = dcCost g t := by
  simp [dcCost, extra]

theorem expected_score (q : ℕ → ℝ) (s t : Tree) :
    expected q s t = score (cladeWeight q s) t := by
  induction t with
  | leaf i =>
    have h : walk q s (fun _ => 0) = 0 := by
      simpa using walk_linear q s 0 0 (fun _ => 0) (fun _ => 0)
    simp [expected, score, internalMasks, h]
  | fork a b ih jh =>
    simp only [score, ← ih, ← jh, expected, internalMasks, List.map_cons,
      List.map_append, List.sum_cons, List.sum_append]
    rw [walk_add, walk_add]
    rw [one_clade]

end MDCAnomaly
