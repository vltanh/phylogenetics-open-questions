import LeafVariance.Defs

namespace LeafVariance

inductive Tree where
  | leaf : Tree
  | fork : Tree → Tree → Tree
  deriving DecidableEq, Repr

def Tree.depths : Tree → List ℚ
  | .leaf => [0]
  | .fork l r => (l.depths ++ r.depths).map (fun d => d + 1)

def Tree.leaves : Tree → ℕ
  | .leaf => 1
  | .fork l r => l.leaves + r.leaves

@[simp] theorem Tree.depths_length (t : Tree) : t.depths.length = t.leaves := by
  induction t with
  | leaf => rfl
  | fork l r hl hr => simp [Tree.depths, Tree.leaves, hl, hr]

/-- One entry for each choice of a leaf, with its two children inserted in its place. -/
def splitDepths : List ℚ → List (List ℚ)
  | [] => []
  | d :: ds => ((d + 1) :: (d + 1) :: ds) ::
      (splitDepths ds).map (List.cons d)

/-- Literal expansion of each leaf of an ordered binary tree. -/
def Tree.grow : Tree → List Tree
  | .leaf => [.fork .leaf .leaf]
  | .fork l r => (l.grow.map (fun u => .fork u r)) ++
      (r.grow.map (fun u => .fork l u))

@[simp] theorem splitDepths_length (xs : List ℚ) :
    (splitDepths xs).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons d ds ih => simp [splitDepths, ih]

theorem splitDepths_member_length (xs ys : List ℚ) (h : ys ∈ splitDepths xs) :
    ys.length = xs.length + 1 := by
  induction xs generalizing ys with
  | nil => simp [splitDepths] at h
  | cons d ds ih =>
      simp only [splitDepths, List.mem_cons, List.mem_map] at h
      rcases h with rfl | ⟨zs, hz, rfl⟩
      · simp
      · simp [ih zs hz]

theorem splitDepths_append (xs ys : List ℚ) :
    splitDepths (xs ++ ys) =
      (splitDepths xs).map (fun zs => zs ++ ys) ++
      (splitDepths ys).map (fun zs => xs ++ zs) := by
  induction xs with
  | nil => simp [splitDepths]
  | cons d ds ih =>
      simp [splitDepths, ih, List.map_append, List.map_map,
        Function.comp_def, List.append_assoc]

theorem splitDepths_shift (xs : List ℚ) (c : ℚ) :
    splitDepths (xs.map (fun d => d + c)) =
      (splitDepths xs).map (fun ys => ys.map (fun d => d + c)) := by
  induction xs with
  | nil => rfl
  | cons d ds ih =>
      simp only [List.map_cons, splitDepths, ih, List.map_map, Function.comp_def]
      rw [show d + c + 1 = d + 1 + c by ring]

theorem Tree.grow_depths (t : Tree) :
    t.grow.map Tree.depths = splitDepths t.depths := by
  induction t with
  | leaf => norm_num [Tree.grow, Tree.depths, splitDepths]
  | fork l r hl hr =>
      simp only [Tree.grow, Tree.depths, List.map_append, List.map_map,
        Function.comp_def, splitDepths_shift, splitDepths_append]
      have hleft := congrArg (List.map (fun zs => (zs ++ r.depths).map
        (fun d => d + 1))) hl
      have hright := congrArg (List.map (fun zs => (l.depths ++ zs).map
        (fun d => d + 1))) hr
      simpa only [List.map_map, List.map_append, Function.comp_def] using congrArg₂ (fun xs ys : List (List ℚ) => xs ++ ys) hleft hright

/-- The list of all leaf-splitting histories, retaining multiplicities of outcomes. -/
def depthHistories : ℕ → List (List ℚ)
  | 0 => [[0]]
  | k + 1 => (depthHistories k).flatMap splitDepths

def treeHistories : ℕ → List Tree
  | 0 => [.leaf]
  | k + 1 => (treeHistories k).flatMap Tree.grow

theorem histories_are_trees (k : ℕ) :
    (treeHistories k).map Tree.depths = depthHistories k := by
  induction k with
  | zero => rfl
  | succ k ih =>
      simp only [treeHistories, depthHistories, List.map_flatMap]
      simp_rw [Tree.grow_depths]
      rw [← List.flatMap_map, ih]

theorem history_leaf_count (k : ℕ) (xs : List ℚ) (h : xs ∈ depthHistories k) :
    xs.length = k + 1 := by
  induction k generalizing xs with
  | zero =>
      simp only [depthHistories, List.mem_singleton] at h
      subst xs
      rfl
  | succ k ih =>
      obtain ⟨ys, hy, hx⟩ := List.mem_flatMap.mp h
      rw [splitDepths_member_length ys xs hx, ih ys hy]

theorem depthHistories_length (k : ℕ) : (depthHistories k).length = k.factorial := by
  induction k with
  | zero => rfl
  | succ k ih =>
      have hm : (depthHistories k).map (fun xs => (splitDepths xs).length) =
          (depthHistories k).map (fun _ => k + 1) := by
        apply List.map_congr_left
        intro xs hxs
        rw [splitDepths_length, history_leaf_count k xs hxs]
      rw [depthHistories, List.length_flatMap, hm]
      simp [ih, Nat.factorial_succ, mul_comm]

/-- Direct finite expectation under the Yule leaf-splitting experiment.
After k splits there are k+1 leaves and k! equally likely histories. -/
def yuleExpectation (k : ℕ) (f : List ℚ → ℚ) : ℚ :=
  ((depthHistories k).map f).sum / (k.factorial : ℚ)

def leafVariance (xs : List ℚ) : ℚ :=
  (xs.map (fun d => d ^ 2)).sum / (xs.length : ℚ) -
    (xs.sum / (xs.length : ℚ)) ^ 2

def yuleActualMean (k : ℕ) : ℚ := yuleExpectation k leafVariance

def yuleActualVariance (k : ℕ) : ℚ :=
  yuleExpectation k (fun xs => leafVariance xs ^ 2) - yuleActualMean k ^ 2

abbrev Stats := Fin 5 → ℚ

def statistics (xs : List ℚ) : Stats :=
  fun i => (xs.map (fun d => d ^ i.val)).sum

def updateStats (x : Stats) (d : ℚ) : Stats := ![
  x 0 + 1,
  x 1 + d + 2,
  x 2 + d ^ 2 + 4 * d + 2,
  x 3 + d ^ 3 + 6 * d ^ 2 + 6 * d + 2,
  x 4 + d ^ 4 + 8 * d ^ 3 + 12 * d ^ 2 + 8 * d + 2]

@[simp] theorem statistics_zero (xs : List ℚ) :
    statistics xs 0 = (xs.length : ℚ) := by simp [statistics]

@[simp] theorem statistics_one (xs : List ℚ) : statistics xs 1 = xs.sum := by
  simp [statistics]

theorem statistics_cons (d : ℚ) (xs : List ℚ) :
    statistics (d :: xs) = fun i => d ^ i.val + statistics xs i := by
  funext i
  simp [statistics]

theorem updateStats_add (d e : ℚ) (x : Stats) :
    updateStats (fun i => d ^ i.val + x i) e =
      fun i => d ^ i.val + updateStats x e i := by
  funext i
  fin_cases i <;> simp [updateStats] <;> ring

theorem statistics_splitDepths (xs : List ℚ) :
    (splitDepths xs).map statistics = xs.map (updateStats (statistics xs)) := by
  induction xs with
  | nil => rfl
  | cons d ds ih =>
      simp only [splitDepths, List.map_cons, List.map_map, Function.comp_def]
      congr 1
      · funext i
        fin_cases i <;> simp [statistics, updateStats] <;> ring
      · calc
          (splitDepths ds).map (fun ys => statistics (d :: ys)) =
              ((splitDepths ds).map statistics).map
                (fun x i => d ^ i.val + x i) := by
                  simp only [List.map_map, Function.comp_def, statistics_cons]
          _ = (ds.map (updateStats (statistics ds))).map
                (fun x i => d ^ i.val + x i) := by rw [ih]
          _ = ds.map (updateStats (statistics (d :: ds))) := by
                simp only [List.map_map, Function.comp_def]
                apply List.map_congr_left
                intro e _
                rw [statistics_cons]
                exact (updateStats_add d e (statistics ds)).symm

theorem sum_map_add {α : Type*} (xs : List α) (f g : α → ℚ) :
    (xs.map (fun x => f x + g x)).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; ring

theorem sum_map_smul {α : Type*} (xs : List α) (a : ℚ) (f : α → ℚ) :
    (xs.map (fun x => a * f x)).sum = a * (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; ring

theorem sum_map_constant {α : Type*} (xs : List α) (a : ℚ) :
    (xs.map (fun _ => a)).sum = (xs.length : ℚ) * a := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, List.length_cons,
      Nat.cast_add, Nat.cast_one, ih]; ring

theorem sum_depth_polynomial (xs : List ℚ) (c : Fin 5 → ℚ) :
    (xs.map (fun d => ∑ i : Fin 5, c i * d ^ i.val)).sum =
      ∑ i : Fin 5, c i * statistics xs i := by
  induction xs with
  | nil => simp [statistics]
  | cons d ds ih =>
      simp only [List.map_cons, List.sum_cons, ih, statistics_cons, mul_add,
        Finset.sum_add_distrib]

/-- Finite polynomial certificate, applied to the actual list of leaf expansions. -/
theorem expansion_certificate (f g : Stats → ℚ) (rate : ℚ)
    (c : Stats → Fin 5 → ℚ)
    (hpoint : ∀ x d, f (updateStats x d) = f x + ∑ i : Fin 5, c x i * d ^ i.val)
    (hcollect : ∀ x, (∑ i : Fin 5, c x i * x i) = rate * f x + g x)
    (xs : List ℚ) :
    ((splitDepths xs).map (fun ys => f (statistics ys))).sum =
      ((xs.length : ℚ) + rate) * f (statistics xs) + g (statistics xs) := by
  have hm := congrArg (fun ys : List Stats => (ys.map f).sum)
    (statistics_splitDepths xs)
  simp only [List.map_map, Function.comp_def] at hm
  rw [hm]
  simp_rw [hpoint]
  rw [sum_map_add, sum_map_constant, sum_depth_polynomial, hcollect]
  ring

end LeafVariance
