import Collinear.Counterexample

/-! A literal finite Jukes--Cantor tree and its two ghost types.
Reference tips have distance 2t from the centre, with JC correlation 1/2 over t.
The midpoint-to-tip and midpoint-to-ghost edges both have length t.
All probabilities are exact nonnegative rationals. -/

-- BEGIN TREE DEFINITIONS
namespace Collinear.JC
noncomputable section

def kernel (a b : DNA) : ℚ≥0 := if a = b then 5 / 8 else 1 / 8
def doubleKernel (a b : DNA) : ℚ≥0 := if a = b then 7 / 16 else 3 / 16

def referenceMass (a b c : DNA) : ℚ≥0 :=
  ∑ z : DNA, (1 / 4) * doubleKernel z a * doubleKernel z b * doubleKernel z c

def midpointMass (a b c x : DNA) : ℚ≥0 :=
  ∑ z : DNA, (1 / 4) * kernel z x * kernel x a * doubleKernel z b * doubleKernel z c

def leafMass (a b c x : DNA) : ℚ≥0 :=
  ∑ u : DNA, midpointMass a b c u * kernel u x

def posterior (leaf : Bool) (a b c x : DNA) : ℚ≥0 :=
  (if leaf then leafMass a b c x else midpointMass a b c x) / referenceMass a b c

/- A literal joint term on centre z, two midpoints u,v, two ghost leaves x,y,
   and observed tips a,b,c. The third pendant edge is already composed. -/
def joint (a b c z u v x y : DNA) : ℚ≥0 :=
  (1 / 4) * kernel z u * kernel u a * kernel u x *
    kernel z v * kernel v b * kernel v y * doubleKernel z c

def background (leaf : Bool) (x : DNA) : ℚ≥0 :=
  if leaf then (if x = 0 then 223 / 424 else 67 / 424)
  else (if x = 0 then 85 / 106 else 7 / 106)

def rowX (leaf : Bool) (x : DNA) : ℚ≥0 :=
  if leaf then
    if x = 0 then 123 / 264 else if x = 1 then 51 / 264 else 45 / 264
  else if x = 0 then 45 / 66 else if x = 1 then 9 / 66 else 6 / 66

def rowY (leaf : Bool) (x : DNA) : ℚ≥0 :=
  if leaf then
    if x = 0 then 67 / 264 else if x = 1 then 103 / 264 else 47 / 264
  else if x = 0 then 17 / 66 else if x = 1 then 35 / 66 else 7 / 66

/- Branch false is the first reference pendant edge; true is the second.
   Reference column X=(A,C,A), Y=(C,A,A), B=(A,A,A). -/
def markerRow (leaf branch : Bool) (b : ℕ) (x : DNA) : ℚ≥0 :=
  if b % 2 = 0 then (if branch then rowY leaf x else rowX leaf x)
  else (if branch then rowX leaf x else rowY leaf x)

/- Columns are indexed by (block, offset), with k positions per complete block.
   A block ends with X or Y; its first k-1 positions are B. The final block
   contains only its first k-1 B positions. -/
def blockColumn (leaf branch : Bool) (k b r : ℕ) (x : DNA) : ℚ≥0 :=
  if r + 1 = k then markerRow leaf branch b x else background leaf x

def windowColumn (leaf branch : Bool) (k b r t : ℕ) (x : DNA) : ℚ≥0 :=
  if r + t < k then blockColumn leaf branch k b (r + t) x
  else blockColumn leaf branch k (b + 1) (r + t - k) x

def blockWindowScore (leaf branch : Bool) (k b : ℕ) (r : Fin k)
    (word : Fin k → DNA) : ℚ≥0 :=
  ∏ t : Fin k, windowColumn leaf branch k b r.val t.val (word t)

def pairedSwap (m : ℕ) (b : Fin (2 * m)) : Fin (2 * m) :=
  if h : b.val % 2 = 0 then
    ⟨b.val + 1, by have := b.isLt; omega⟩
  else ⟨b.val - 1, by have := b.isLt; omega⟩

/- This is the complete maximum over the two ghost types and every valid
   length-k window in (B^(k-1) X B^(k-1) Y)^m B^(k-1). -/
def branchDatabase (branch : Bool) (m k : ℕ) (word : Fin k → DNA) : ℚ≥0 :=
  Finset.univ.sup fun leaf : Bool =>
    Finset.univ.sup fun b : Fin (2 * m) =>
      Finset.univ.sup fun r : Fin k => blockWindowScore leaf branch k b.val r word

end
end Collinear.JC
-- END TREE DEFINITIONS

namespace Collinear.JC
noncomputable section

theorem kernel_positive (a b : DNA) : 0 < kernel a b := by
  unfold kernel
  split_ifs <;> norm_num

theorem kernel_stochastic (a : DNA) : (∑ b : DNA, kernel a b) = 1 := by
  fin_cases a <;> norm_num [kernel, Fin.sum_univ_succ]

theorem kernel_composition (a b : DNA) :
    (∑ x : DNA, kernel a x * kernel x b) = doubleKernel a b := by
  fin_cases a <;> fin_cases b <;> norm_num [kernel, doubleKernel, Fin.sum_univ_succ]

theorem reference_mass_positive (a b c : DNA) : 0 < referenceMass a b c := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    norm_num [referenceMass, doubleKernel, Fin.sum_univ_succ]

theorem reference_mass_stochastic :
    (∑ a : DNA, ∑ b : DNA, ∑ c : DNA, referenceMass a b c) = 1 := by
  norm_num [referenceMass, doubleKernel, Fin.sum_univ_succ]

theorem midpoint_marginal (a b c : DNA) :
    (∑ x : DNA, midpointMass a b c x) = referenceMass a b c := by
  unfold midpointMass referenceMass
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z _
  simp only [mul_assoc]
  rw [← kernel_composition z a, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  ring

theorem leaf_marginal (a b c : DNA) :
    (∑ x : DNA, leafMass a b c x) = referenceMass a b c := by
  unfold leafMass
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, kernel_stochastic, mul_one]
  exact midpoint_marginal a b c

theorem joint_other_ghosts_marginal (a b c z u x : DNA) :
    (∑ v : DNA, ∑ y : DNA, joint a b c z u v x y) =
      (1 / 4) * kernel z u * kernel u a * kernel u x *
        doubleKernel z b * doubleKernel z c := by
  have hy (v : DNA) :
      (∑ y : DNA, joint a b c z u v x y) =
        ((1 / 4) * kernel z u * kernel u a * kernel u x *
          kernel z v * kernel v b * doubleKernel z c) := by
    calc
      _ = ∑ y : DNA, ((1 / 4) * kernel z u * kernel u a * kernel u x *
          kernel z v * kernel v b * doubleKernel z c) * kernel v y := by
            apply Finset.sum_congr rfl
            intro y _
            unfold joint
            ring
      _ = _ := by rw [← Finset.mul_sum, kernel_stochastic, mul_one]
  simp_rw [hy]
  calc
    _ = ∑ v : DNA, ((1 / 4) * kernel z u * kernel u a * kernel u x *
        doubleKernel z c) * (kernel z v * kernel v b) := by
          apply Finset.sum_congr rfl
          intro v _
          ring
    _ = _ := by rw [← Finset.mul_sum, kernel_composition]; ring

theorem joint_leaf_marginal (a b c x : DNA) :
    (∑ z : DNA, ∑ u : DNA, ∑ v : DNA, ∑ y : DNA, joint a b c z u v x y) =
      leafMass a b c x := by
  simp_rw [joint_other_ghosts_marginal]
  rw [Finset.sum_comm]
  unfold leafMass midpointMass
  simp_rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro z _
  ring

theorem joint_midpoint_marginal (a b c u : DNA) :
    (∑ z : DNA, ∑ x : DNA, ∑ v : DNA, ∑ y : DNA, joint a b c z u v x y) =
      midpointMass a b c u := by
  simp_rw [joint_other_ghosts_marginal]
  unfold midpointMass
  apply Finset.sum_congr rfl
  intro z _
  calc
    _ = ∑ x : DNA, ((1 / 4) * kernel z u * kernel u a *
        doubleKernel z b * doubleKernel z c) * kernel u x := by
          apply Finset.sum_congr rfl
          intro x _
          ring
    _ = _ := by rw [← Finset.mul_sum, kernel_stochastic, mul_one]

theorem joint_stochastic :
    (∑ a : DNA, ∑ b : DNA, ∑ c : DNA, ∑ x : DNA,
      ∑ z : DNA, ∑ u : DNA, ∑ v : DNA, ∑ y : DNA, joint a b c z u v x y) = 1 := by
  simp_rw [joint_leaf_marginal, leaf_marginal]
  exact reference_mass_stochastic

theorem joint_swap (a b c z u v x y : DNA) :
    joint a b c z u v x y = joint b a c z v u y x := by
  unfold joint
  ring

theorem reference_mass_swap (a b c : DNA) :
    referenceMass a b c = referenceMass b a c := by
  unfold referenceMass
  apply Finset.sum_congr rfl
  intro z _
  ring

theorem posterior_stochastic (leaf : Bool) (a b c : DNA) :
    (∑ x : DNA, posterior leaf a b c x) = 1 := by
  cases leaf
  · change (∑ x : DNA, midpointMass a b c x / referenceMass a b c) = 1
    rw [← Finset.sum_div, midpoint_marginal]
    exact div_self (ne_of_gt (reference_mass_positive a b c))
  · change (∑ x : DNA, leafMass a b c x / referenceMass a b c) = 1
    rw [← Finset.sum_div, leaf_marginal]
    exact div_self (ne_of_gt (reference_mass_positive a b c))

theorem posterior_background (leaf : Bool) (x : DNA) :
    posterior leaf 0 0 0 x = background leaf x := by
  cases leaf <;> fin_cases x <;>
    norm_num [posterior, leafMass, midpointMass, referenceMass, kernel,
      doubleKernel, background, Fin.sum_univ_succ]

theorem posterior_X (leaf : Bool) (x : DNA) :
    posterior leaf 0 1 0 x = rowX leaf x := by
  cases leaf <;> fin_cases x <;>
    norm_num [posterior, leafMass, midpointMass, referenceMass, kernel,
      doubleKernel, rowX, Fin.sum_univ_succ]

theorem posterior_Y (leaf : Bool) (x : DNA) :
    posterior leaf 1 0 0 x = rowY leaf x := by
  cases leaf <;> fin_cases x <;>
    norm_num [posterior, leafMass, midpointMass, referenceMass, kernel,
      doubleKernel, rowY, Fin.sum_univ_succ]

theorem rows_positive (leaf : Bool) (x : DNA) :
    0 < background leaf x ∧ 0 < rowX leaf x ∧ 0 < rowY leaf x := by
  cases leaf <;> fin_cases x <;> norm_num [background, rowX, rowY]

theorem rows_stochastic (leaf : Bool) :
    (∑ x : DNA, background leaf x) = 1 ∧ (∑ x : DNA, rowX leaf x) = 1 ∧
      (∑ x : DNA, rowY leaf x) = 1 := by
  cases leaf <;> norm_num [background, rowX, rowY, Fin.sum_univ_succ]

theorem window_coordinates (k b : ℕ) (r t : Fin k) :
    (r.val + t.val < k → b * k + (r.val + t.val) = b * k + r.val + t.val) ∧
    (¬ r.val + t.val < k →
      (b + 1) * k + (r.val + t.val - k) = b * k + r.val + t.val ∧
      r.val + t.val - k + 1 < k) := by
  have hr := r.isLt
  have ht := t.isLt
  constructor
  · intro _
    omega
  · intro h
    rw [Nat.add_mul, one_mul]
    constructor <;> omega

theorem window_column_shape (leaf branch : Bool) (k b : ℕ) (r t : Fin k) (x : DNA) :
    windowColumn leaf branch k b r.val t.val x =
      if r.val + t.val + 1 = k then markerRow leaf branch b x else background leaf x := by
  have hr := r.isLt
  have ht := t.isLt
  unfold windowColumn blockColumn
  by_cases h : r.val + t.val < k
  · simp only [h, if_true]
  · have hnext : r.val + t.val - k + 1 ≠ k := by omega
    have hmarker : r.val + t.val + 1 ≠ k := by omega
    simp only [h, if_false, hnext, hmarker]

theorem paired_swap_parity (m : ℕ) (b : Fin (2 * m)) :
    ((pairedSwap m b).val % 2 = 0) ↔ ¬ (b.val % 2 = 0) := by
  unfold pairedSwap
  split_ifs <;> dsimp <;> omega

theorem paired_swap_involution (m : ℕ) (b : Fin (2 * m)) :
    pairedSwap m (pairedSwap m b) = b := by
  apply Fin.ext
  have hp := paired_swap_parity m b
  rw [pairedSwap]
  by_cases hb : b.val % 2 = 0
  · rw [dif_neg (mt hp.mp (not_not.mpr hb))]
    simp [pairedSwap, hb]
  · rw [dif_pos (hp.mpr hb)]
    simp [pairedSwap, hb]
    omega

theorem marker_swap (leaf : Bool) (m : ℕ) (b : Fin (2 * m)) (x : DNA) :
    markerRow leaf false b.val x = markerRow leaf true (pairedSwap m b).val x := by
  have h := paired_swap_parity m b
  unfold markerRow
  by_cases hb : b.val % 2 = 0
  · have hp : ¬ (pairedSwap m b).val % 2 = 0 := by tauto
    simp [hb, hp]
  · have hp : (pairedSwap m b).val % 2 = 0 := h.mpr hb
    simp [hb, hp]

theorem block_window_swap (leaf : Bool) (m k : ℕ) (b : Fin (2 * m))
    (r : Fin k) (word : Fin k → DNA) :
    blockWindowScore leaf false k b.val r word =
      blockWindowScore leaf true k (pairedSwap m b).val r word := by
  unfold blockWindowScore
  apply Finset.prod_congr rfl
  intro t ht
  rw [window_column_shape, window_column_shape, marker_swap]

theorem both_ghost_databases_equal (m k : ℕ) (word : Fin k → DNA) :
    branchDatabase false m k word = branchDatabase true m k word := by
  unfold branchDatabase
  apply le_antisymm
  · apply Finset.sup_le
    intro leaf hleaf
    apply Finset.sup_le
    intro b hb
    apply Finset.sup_le
    intro r hr
    rw [block_window_swap]
    apply Finset.le_sup_of_le (Finset.mem_univ leaf)
    apply Finset.le_sup_of_le (Finset.mem_univ (pairedSwap m b))
    apply Finset.le_sup_of_le (Finset.mem_univ r)
    exact le_rfl
  · apply Finset.sup_le
    intro leaf hleaf
    apply Finset.sup_le
    intro b hb
    apply Finset.sup_le
    intro r hr
    have heq := block_window_swap leaf m k (pairedSwap m b) r word
    rw [paired_swap_involution] at heq
    rw [← heq]
    apply Finset.le_sup_of_le (Finset.mem_univ leaf)
    apply Finset.le_sup_of_le (Finset.mem_univ (pairedSwap m b))
    apply Finset.le_sup_of_le (Finset.mem_univ r)
    exact le_rfl

theorem any_vote_aggregation_ties (m k : ℕ) (words : List (Fin k → DNA))
    (aggregate : List ℚ≥0 → ℝ) :
    aggregate (words.map (branchDatabase false m k)) =
      aggregate (words.map (branchDatabase true m k)) := by
  apply congrArg aggregate
  apply List.map_congr_left
  intro word hword
  exact both_ghost_databases_equal m k word

end
end Collinear.JC
