import FullTripletDP.Defs

namespace FullTripletDP

/-- The two elementary union identities used in the allocation count. -/
theorem choose2_add (m n : ℕ) :
    choose2 (m + n) = choose2 m + choose2 n + m * n := by
  induction n with
  | zero => simp [choose2]
  | succ n ih =>
      rw [Nat.add_succ, choose2, ih, choose2]
      ring

theorem choose3_add (m n : ℕ) :
    choose3 (m + n) = choose3 m + choose3 n + choose2 m * n + m * choose2 n := by
  induction n with
  | zero => simp [choose3, choose2]
  | succ n ih =>
      rw [Nat.add_succ, choose3, ih, choose3, choose2_add, choose2]
      ring

theorem pairs_partition (xs : List ℕ) :
    choose2 xs.sum = (xs.map choose2).sum + pairMass xs := by
  induction xs with
  | nil => simp [choose2, pairMass]
  | cons a xs ih =>
      simp only [List.sum_cons, List.map_cons, pairMass]
      rw [choose2_add, ih]
      ring

private theorem side_sum_add (f g : Side → ℕ) (xs : List Side) :
    sideSum (fun x => f x + g x) xs = sideSum f xs + sideSum g xs := by
  induction xs with
  | nil => simp [sideSum]
  | cons x xs ih =>
      simp only [sideSum, List.map_cons, List.sum_cons] at ih ⊢
      omega

private theorem one_two (c : Multiplicities) (x : Side) (xs : List Side) :
    sideSum (fun y => (1 + c.two x.label y.label) * y.mass) xs =
      massTotal xs + sideSum (fun y => c.two x.label y.label * y.mass) xs := by
  simpa only [Nat.add_mul, one_mul, massTotal, sideSum] using
    side_sum_add Side.mass (fun y => c.two x.label y.label * y.mass) xs

private theorem side_pair_count (x : Side) :
    x.innerPairs + x.outerPairs = choose2 x.mass := by
  exact (pairs_partition x.sizes).symm

private theorem other_two (c : Multiplicities) (x : Side) (xs : List Side) :
    sideSum (fun y => y.innerPairs + (1 + c.two y.label x.label) * y.outerPairs) xs =
      sideSum (fun y => choose2 y.mass) xs +
      sideSum (fun y => c.two y.label x.label * y.outerPairs) xs := by
  have h : (fun y : Side => y.innerPairs +
      (1 + c.two y.label x.label) * y.outerPairs) =
      (fun y => choose2 y.mass + c.two y.label x.label * y.outerPairs) := by
    funext y
    rw [Nat.add_mul, one_mul, ← side_pair_count y]
    ring
  rw [h, side_sum_add]

private theorem one_three (f : Side → Side → ℕ) (xs : List Side) :
    sidePairs (fun y z => (1 + f y z) * y.mass * z.mass) xs =
      pairMass (xs.map Side.mass) + sidePairs (fun y z => f y z * y.mass * z.mass) xs := by
  induction xs with
  | nil => simp [sidePairs, pairMass]
  | cons x xs ih =>
      have h : sideSum (fun z => (1 + f x z) * x.mass * z.mass) xs =
          x.mass * massTotal xs + sideSum (fun z => f x z * x.mass * z.mass) xs := by
        clear ih
        induction xs with
        | nil => simp [sideSum, massTotal]
        | cons y ys ih' =>
            simp only [sideSum, massTotal, List.map_cons, List.sum_cons] at ih' ⊢
            rw [ih']
            ring
      simp only [sidePairs, List.map_cons, pairMass]
      rw [h, ih]
      simp only [massTotal]
      ring

/-- Exact compositional counting for every number of sides, arbitrary
attachment sizes and arbitrary multiplicities. This is the new transport
identity in the generator representation, not merely a generic optimizer. -/
theorem compositional_count (c : Multiplicities) (xs : List Side) :
    rawCount c xs = choose3 (massTotal xs) + extraCount c xs := by
  induction xs with
  | nil => simp [rawCount, extraCount, massTotal, choose3]
  | cons x xs ih =>
      have hp : choose2 (massTotal xs) =
          sideSum (fun y => choose2 y.mass) xs + pairMass (xs.map Side.mass) := by
        simpa [massTotal, sideSum, List.map_map, Function.comp_def] using pairs_partition (xs.map Side.mass)
      simp only [rawCount, extraCount]
      rw [ih, one_two, other_two, one_three]
      change _ = choose3 (x.mass + massTotal xs) + _
      rw [choose3_add, hp, ← side_pair_count x]
      ring

private theorem side_sum_left_mul (a : ℕ) (f : Side → ℕ) (xs : List Side) :
    sideSum (fun x => a * f x) xs = a * sideSum f xs := by
  induction xs with
  | nil => simp [sideSum]
  | cons x xs ih =>
      simp only [sideSum, List.map_cons, List.sum_cons] at ih ⊢
      rw [ih]
      ring

private theorem rows_cons (c : Multiplicities) (diagonal : ∀ a, c.two a a = 0)
    (x : Side) (xs : List Side) :
    rowTerm c (x :: xs) =
      x.outerPairs * sideSum (fun y => c.two x.label y.label * y.mass) xs +
      x.mass * sideSum (fun y => c.two y.label x.label * y.outerPairs) xs + rowTerm c xs := by
  have ht : sideSum (fun y => y.outerPairs * (c.two y.label x.label * x.mass +
      sideSum (fun z => c.two y.label z.label * z.mass) xs)) xs =
      x.mass * sideSum (fun y => c.two y.label x.label * y.outerPairs) xs + rowTerm c xs := by
    have hf : (fun y : Side => y.outerPairs * (c.two y.label x.label * x.mass +
        sideSum (fun z => c.two y.label z.label * z.mass) xs)) =
        (fun y => x.mass * (c.two y.label x.label * y.outerPairs) +
          y.outerPairs * sideSum (fun z => c.two y.label z.label * z.mass) xs) := by
      funext y
      ring
    rw [hf, side_sum_add, side_sum_left_mul]
    rfl
  simp only [rowTerm, sideSum, List.map_cons, List.sum_cons, diagonal,
    zero_mul, zero_add] at ht ⊢
  rw [ht]
  ring

/-- Every side interacts with the rest only through the integer coefficient
B_i = sum_j delta_ij S_j. This extracts all independently optimizable side
terms from the direct compositional count. -/
theorem sides_separate (c : Multiplicities) (diagonal : ∀ a, c.two a a = 0)
    (xs : List Side) :
    extraCount c xs = sideSum Side.gain xs + rowTerm c xs + thirdExtra c xs := by
  induction xs with
  | nil => simp [extraCount, sideSum, rowTerm, thirdExtra]
  | cons x xs ih =>
      simp only [extraCount, thirdExtra]
      rw [ih, rows_cons c diagonal]
      simp only [sideSum, List.map_cons, List.sum_cons]
      ring

/-- The side's size-pair moment is the only statistic needed beyond the
sum of its child gains. -/
theorem side_score_moment (E : ℕ → ℕ) (B : ℕ) (xs : List ℕ) :
    sideScore E B xs = (xs.map E).sum + B * pairMass xs := by
  induction xs with
  | nil => simp [sideScore, pairMass]
  | cons a xs ih =>
      simp only [sideScore, pairMass, List.map_cons, List.sum_cons]
      rw [ih]
      ring

end FullTripletDP
