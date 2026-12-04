module
public import Mathlib

@[expose] public section
namespace DepthMin

inductive BinaryTree
  | leaf
  | join (left right : BinaryTree)
  deriving DecidableEq

def BinaryTree.perfect : ℕ → BinaryTree
  | 0 => .leaf
  | h+1 => .join (.perfect h) (.perfect h)

def BinaryTree.depths : BinaryTree → List ℕ
  | .leaf => [0]
  | .join a b => (a.depths ++ b.depths).map Nat.succ

def BinaryTree.height : BinaryTree → ℕ
  | .leaf => 0
  | .join a b => max a.height b.height + 1

def BinaryTree.leaves (t : BinaryTree) : ℕ := t.depths.length

theorem leaves_positive (t : BinaryTree) : 0 < t.leaves := by
  induction t with
  | leaf => simp [BinaryTree.leaves, BinaryTree.depths]
  | join a b ha hb => simpa [BinaryTree.leaves, BinaryTree.depths] using Nat.add_pos_left ha b.leaves

/-- The exact binary Kraft mass, measured in slots at level h. -/
theorem kraft_mass (t : BinaryTree) (h : ℕ) (bound : t.height ≤ h) :
    (t.depths.map (fun d => (2 : ℕ)^(h-d))).sum = 2^h := by
  induction t generalizing h with
  | leaf => simp [BinaryTree.depths]
  | join a b ia ib =>
    cases h with
    | zero => simp [BinaryTree.height] at bound
    | succ h =>
      have hh : max a.height b.height ≤ h := by simpa [BinaryTree.height] using bound
      have ha := ia h ((le_max_left _ _).trans hh)
      have hb := ib h ((le_max_right _ _).trans hh)
      simp only [BinaryTree.depths, List.map_map, Function.comp_def,
        Nat.succ_sub_succ_eq_sub, List.map_append, List.sum_append, ha, hb, pow_succ]
      omega

/-- A full binary tree with a common leaf depth is the corresponding perfect tree. -/
theorem common_depth_iff_perfect (t : BinaryTree) (h : ℕ) :
    (∀ d ∈ t.depths, d = h) ↔ t = .perfect h := by
  induction h generalizing t with
  | zero =>
    cases t with
    | leaf => simp [BinaryTree.depths, BinaryTree.perfect]
    | join a b =>
      have ha := leaves_positive a
      obtain ⟨d, hd⟩ := List.exists_mem_of_ne_nil a.depths (List.ne_nil_of_length_pos ha)
      constructor
      · intro hall
        have hz := hall (d+1) (by simpa [BinaryTree.depths, List.mem_map] using
          (show ∃ i, (i ∈ a.depths ∨ i ∈ b.depths) ∧ i+1 = d+1 from ⟨d, Or.inl hd, rfl⟩))
        omega
      · intro he
        cases he
  | succ h ih =>
    cases t with
    | leaf => simp [BinaryTree.depths, BinaryTree.perfect]
    | join a b =>
      have hf : (∀ d ∈ (a.depths ++ b.depths).map Nat.succ, d = h+1) ↔
          ((∀ d ∈ a.depths, d = h) ∧ ∀ d ∈ b.depths, d = h) := by
        simp only [List.mem_map, List.mem_append]
        constructor
        · intro hall
          constructor
          · intro d hd
            exact Nat.succ.inj (hall (d+1) ⟨d, Or.inl hd, rfl⟩)
          · intro d hd
            exact Nat.succ.inj (hall (d+1) ⟨d, Or.inr hd, rfl⟩)
        · rintro ⟨ha, hb⟩ _ ⟨d, hd | hd, rfl⟩
          · rw [ha d hd]
          · rw [hb d hd]
      rw [BinaryTree.depths, hf, ih a, ih b]
      simp [BinaryTree.perfect]

theorem perfect_leaves (h : ℕ) : (BinaryTree.perfect h).leaves = 2^h := by
  induction h with
  | zero => rfl
  | succ h ih =>
    simp only [BinaryTree.perfect, BinaryTree.leaves, BinaryTree.depths, List.length_map,
      List.length_append, pow_succ]
    change (BinaryTree.perfect h).leaves + (BinaryTree.perfect h).leaves = _
    rw [ih]
    omega

/-- The ordered-pair sum is twice the integer variance numerator. -/
theorem variance_pairwise {α : Type} (s : Finset α) (x w : α → ℤ) :
    (∑ i ∈ s, ∑ j ∈ s, w i * w j * (x i - x j)^2) =
      2 * ((∑ i ∈ s, w i) * (∑ i ∈ s, w i * x i^2) - (∑ i ∈ s, w i * x i)^2) := by
  have expand (i j : α) : w i * w j * (x i - x j)^2 =
      (w i * x i^2) * w j - (2 * (w i * x i)) * (w j * x j) + w i * (w j * x j^2) := by ring
  simp_rw [expand, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul]
  ring

/-- Zero pairwise depth dispersion is exactly a common depth. The normalized
leaf-depth variance is this pairwise sum divided by twice the square of the leaf count. -/
def depthDispersion (depths : List ℕ) : ℤ :=
  ∑ a ∈ depths.toFinset, ∑ b ∈ depths.toFinset,
    (depths.count a : ℤ) * depths.count b * ((a : ℤ) - b)^2

theorem zero_dispersion_iff (depths : List ℕ) :
    depthDispersion depths = 0 ↔ ∀ a ∈ depths, ∀ b ∈ depths, a = b := by
  classical
  have nonneg (a b : ℕ) : 0 ≤ (depths.count a : ℤ) * depths.count b * ((a : ℤ) - b)^2 := by positivity
  constructor
  · intro h a ha b hb
    have hl : (depths.count a : ℤ) * depths.count b * ((a : ℤ) - b)^2 ≤ depthDispersion depths := by
      apply le_trans (Finset.single_le_sum (f := fun d => (depths.count a : ℤ) * depths.count d *
        ((a : ℤ)-d)^2) (fun d _ => nonneg a d) (List.mem_toFinset.mpr hb))
      exact Finset.single_le_sum (fun d _ => Finset.sum_nonneg (fun e _ => nonneg d e))
        (List.mem_toFinset.mpr ha)
    by_contra hne
    have hsub : (a : ℤ) - b ≠ 0 := by omega
    have hca : (0 : ℤ) < depths.count a := by exact_mod_cast List.count_pos_iff.mpr ha
    have hcb : (0 : ℤ) < depths.count b := by exact_mod_cast List.count_pos_iff.mpr hb
    rw [h] at hl
    exact (not_lt_of_ge hl) (mul_pos (mul_pos hca hcb) (sq_pos_of_ne_zero hsub))
  · intro h
    unfold depthDispersion
    apply Finset.sum_eq_zero
    intro a ha
    apply Finset.sum_eq_zero
    intro b hb
    rw [h a (List.mem_toFinset.mp ha) b (List.mem_toFinset.mp hb), sub_self, zero_pow (by decide), mul_zero]

/-- The perfect tree is the unique zero-variance binary tree at its leaf count. -/
theorem zero_variance_at_power (t : BinaryTree) (h : ℕ)
    (count : t.leaves = 2^h) : depthDispersion t.depths = 0 ↔ t = .perfect h := by
  constructor
  · intro hz
    obtain ⟨d, hd⟩ := List.exists_mem_of_ne_nil t.depths (List.ne_nil_of_length_pos (leaves_positive t))
    have hp := (common_depth_iff_perfect t d).mp
      (fun e he => (zero_dispersion_iff t.depths).mp hz e he d hd)
    have heq : (2 : ℕ)^d = 2^h := by rw [← perfect_leaves d, ← hp, count]
    have hd' : d = h := (Nat.pow_right_injective (by decide : 1 < (2 : ℕ))) heq
    simpa [hd'] using hp
  · intro ht
    exact (zero_dispersion_iff t.depths).mpr (fun a ha b hb => by
      have hc := (common_depth_iff_perfect t h).mpr ht
      exact (hc a ha).trans (hc b hb).symm)

end DepthMin
