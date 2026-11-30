import LeafVariance.Trees
import LeafVariance.YuleJets
import LeafVariance.PdaKernel

namespace LeafVariance

/-- Ordered full binary trees, constructed by their unique positive root split.
The empty list at n=0 removes both endpoints of each antidiagonal. -/
noncomputable def planeTrees : ℕ → List Tree
  | 0 => []
  | 1 => [.leaf]
  | n + 2 => (Finset.HasAntidiagonal.antidiagonal (n + 2)).attach.toList.flatMap fun p =>
      if hp : 0 < p.val.1 ∧ 0 < p.val.2 then
        (planeTrees p.val.1).flatMap fun l =>
          (planeTrees p.val.2).map (fun r => .fork l r)
      else []
termination_by n => n
decreasing_by
  all_goals
    have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp p.property
    omega

theorem planeTrees_leaves (n : ℕ) (t : Tree) (ht : t ∈ planeTrees n) :
    t.leaves = n := by
  induction n using Nat.strong_induction_on generalizing t with
  | ind n ih =>
      rcases n with _ | (_ | n)
      · simp [planeTrees] at ht
      · change t ∈ planeTrees 1 at ht
        simp only [planeTrees, List.mem_singleton] at ht
        subst t
        rfl
      · change t ∈ planeTrees (n+2) at ht
        rw [planeTrees] at ht
        obtain ⟨p, hp, ht⟩ := List.mem_flatMap.mp ht
        have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp p.property
        split_ifs at ht with hpos
        · obtain ⟨l, hl, ht⟩ := List.mem_flatMap.mp ht
          obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ht
          rw [Tree.leaves, ih p.val.1 (by omega) l hl,
            ih p.val.2 (by omega) r hr]
          exact hsum
        · simp at ht

noncomputable def pdaSum (n : ℕ) (f : Tree → ℚ) : ℚ :=
  ((planeTrees n).map f).sum

noncomputable def splitSum (n : ℕ) (f : Tree → Tree → ℚ) : ℚ :=
  ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n,
    ((planeTrees ij.1).map fun l =>
      ((planeTrees ij.2).map fun r => f l r).sum).sum

theorem pdaSum_add (n : ℕ) (f g : Tree → ℚ) :
    pdaSum n (fun t => f t + g t) = pdaSum n f + pdaSum n g := by
  exact sum_map_add _ _ _

theorem pdaSum_scale (n : ℕ) (a : ℚ) (f : Tree → ℚ) :
    pdaSum n (fun t => a * f t) = a * pdaSum n f := by
  exact sum_map_smul _ _ _

theorem splitSum_add (n : ℕ) (f g : Tree → Tree → ℚ) :
    splitSum n (fun l r => f l r + g l r) = splitSum n f + splitSum n g := by
  unfold splitSum
  simp_rw [sum_map_add]
  rw [Finset.sum_add_distrib]

theorem splitSum_scale (n : ℕ) (a : ℚ) (f : Tree → Tree → ℚ) :
    splitSum n (fun l r => a * f l r) = a * splitSum n f := by
  unfold splitSum
  simp_rw [sum_map_smul]
  rw [Finset.mul_sum]

theorem splitSum_product (n : ℕ) (f g : Tree → ℚ) :
    splitSum n (fun l r => f l * g r) =
      convolution (fun k => pdaSum k f) (fun k => pdaSum k g) n := by
  unfold splitSum convolution pdaSum
  apply Finset.sum_congr rfl
  intro ij hij
  simp_rw [sum_map_smul]
  rw [show ((planeTrees ij.1).map (fun l => f l *
      ((planeTrees ij.2).map g).sum)).sum =
        ((planeTrees ij.1).map (fun l =>
          ((planeTrees ij.2).map g).sum * f l)).sum by
      congr 1
      apply List.map_congr_left
      intro l hl
      ring, sum_map_smul]
  ring

/-- The only combinatorial recursion used for the uniform model. -/
theorem pdaSum_graft (n : ℕ) (f : Tree → ℚ) :
    pdaSum n f = leafSequence n * f .leaf +
      splitSum n (fun l r => f (.fork l r)) := by
  rcases n with _ | (_ | n)
  · norm_num [pdaSum, planeTrees, splitSum, leafSequence]
  · norm_num [pdaSum, planeTrees, splitSum, leafSequence, Finset.HasAntidiagonal.antidiagonal]
  · have hn : n + 2 ≠ 1 := by omega
    simp only [pdaSum, planeTrees, sum_flatMap, Finset.sum_map_toList,
      leafSequence, if_neg hn, zero_mul, zero_add]
    unfold splitSum
    conv_rhs => rw [← Finset.sum_attach]
    apply Finset.sum_congr rfl
    intro p hp
    split_ifs with hpos
    · simp [sum_flatMap, List.map_map, Function.comp_def]
    · have hz : p.val.1 = 0 ∨ p.val.2 = 0 := by omega
      rcases hz with h | h <;> simp [h, planeTrees]

def treeS (t : Tree) : ℚ := t.depths.sum

def treeQ (t : Tree) : ℚ := (t.depths.map (fun d => d ^ 2)).sum

theorem sum_shift (xs : List ℚ) :
    (xs.map (fun d => d + 1)).sum = xs.sum + xs.length := by
  induction xs with
  | nil => simp
  | cons d ds ih => simp only [List.map_cons, List.sum_cons, List.length_cons,
      Nat.cast_add, Nat.cast_one, ih]; ring

theorem sum_square_shift (xs : List ℚ) :
    (xs.map (fun d => (d + 1) ^ 2)).sum =
      (xs.map (fun d => d ^ 2)).sum + 2 * xs.sum + xs.length := by
  induction xs with
  | nil => simp
  | cons d ds ih => simp only [List.map_cons, List.sum_cons, List.length_cons,
      Nat.cast_add, Nat.cast_one, ih]; ring

theorem treeS_fork (l r : Tree) :
    treeS (.fork l r) = treeS l + treeS r + ((l.leaves + r.leaves : ℕ) : ℚ) := by
  simp [treeS, Tree.depths, List.sum_append]
  ring

theorem treeQ_fork (l r : Tree) :
    treeQ (.fork l r) = treeQ l + treeQ r +
      2 * (treeS l + treeS r) + ((l.leaves + r.leaves : ℕ) : ℚ) := by
  simp only [treeQ, Tree.depths, List.map_map, Function.comp_def, sum_square_shift,
    List.map_append, List.sum_append, List.length_append, Tree.depths_length, treeS]
  push_cast
  ring

/-- Degrees (a,b), ordered by a+2b and then by b. -/
def degrees (j : Fin 9) : ℕ × ℕ :=
  ![(0,0), (1,0), (0,1), (2,0), (1,1), (3,0), (0,2), (2,1), (4,0)] j

def treeMonomial (j : Fin 9) (t : Tree) : ℚ :=
  treeS t ^ (degrees j).1 * treeQ t ^ (degrees j).2

noncomputable def rawMoment (j : Fin 9) (n : ℕ) : ℚ := pdaSum n (treeMonomial j)

def rootPolynomial (j : Fin 9) (n : ℚ) (l r : Tree) : ℚ :=
  (treeS l + treeS r + n) ^ (degrees j).1 *
    (treeQ l + treeQ r + 2 * treeS l + 2 * treeS r + n) ^ (degrees j).2

@[simp] theorem rawMoment_zero (j : Fin 9) : rawMoment j 0 = 0 := by
  simp [rawMoment, pdaSum, planeTrees]

/-- Actual tree moments, before applying any algebraic solution. -/
theorem rawMoment_split (j : Fin 9) (n : ℕ) :
    rawMoment j n = (if j = 0 then leafSequence n else 0) +
      splitSum n (rootPolynomial j (n : ℚ)) := by
  rw [rawMoment, pdaSum_graft]
  have hleaf : leafSequence n * treeMonomial j .leaf =
      if j = 0 then leafSequence n else 0 := by
    fin_cases j <;> simp [treeMonomial, treeS, treeQ, Tree.depths, degrees]
  rw [hleaf]
  congr 1
  unfold splitSum
  apply Finset.sum_congr rfl
  intro ij hij
  have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
  congr 1
  apply List.map_congr_left
  intro l hl
  congr 1
  apply List.map_congr_left
  intro r hr
  have hcount : l.leaves + r.leaves = n := by
    rw [planeTrees_leaves ij.1 l hl, planeTrees_leaves ij.2 r hr]
    exact hsum
  simp only [treeMonomial, rootPolynomial, treeS_fork, treeQ_fork, hcount]
  congr 2 <;> ring

noncomputable def pdaActualMean (n : ℕ) : ℚ :=
  pdaSum n (fun t => leafVariance t.depths) / (planeTrees n).length

noncomputable def pdaActualVariance (n : ℕ) : ℚ :=
  pdaSum n (fun t => leafVariance t.depths ^ 2) / (planeTrees n).length -
    pdaActualMean n ^ 2

end LeafVariance
