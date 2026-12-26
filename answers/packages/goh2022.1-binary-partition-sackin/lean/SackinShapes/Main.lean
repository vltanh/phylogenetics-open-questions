module
public import SackinShapes.Defs

public section
open scoped BigOperators
namespace SackinShapes

theorem leaves_positive (t : Shape) : 0 < t.leaves := by
  induction t with
  | leaf => decide
  | fork a b ihA ihB =>
    simp only [Shape.leaves]
    omega

theorem height_lt_leaves (t : Shape) : t.height < t.leaves := by
  induction t with
  | leaf => decide
  | fork a b ihA ihB =>
    simp only [Shape.height, Shape.leaves]
    omega

theorem canonical_idempotent (t : Shape) : t.canonical.canonical = t.canonical := by
  induction t with
  | leaf => rfl
  | fork a b ihA ihB =>
    simp only [Shape.canonical]
    split
    · rename_i order
      simp [Shape.canonical, ihA, ihB, order]
    · rename_i order
      have rev : b.canonical.code ≤ a.canonical.code := by omega
      simp [Shape.canonical, ihA, ihB, rev]

theorem height_enumeration (k : ℕ) (t : Shape) :
    t ∈ treesThroughHeight k ↔ t.canonical = t ∧ t.height ≤ k := by
  induction k generalizing t with
  | zero =>
    cases t <;> simp [treesThroughHeight, Shape.canonical, Shape.height]
  | succ k ih =>
    constructor
    · intro member
      simp only [treesThroughHeight, Finset.mem_insert, Finset.mem_image, Finset.mem_product]
        at member
      rcases member with rfl | ⟨⟨a, b⟩, ⟨ha, hb⟩, index⟩
      · simp [Shape.canonical, Shape.height]
      · rcases (ih a).mp ha with ⟨canonA, heightA⟩
        rcases (ih b).mp hb with ⟨canonB, heightB⟩
        change (Shape.fork a b).canonical = t at index
        subst t
        refine ⟨canonical_idempotent _, ?_⟩
        simp only [Shape.canonical, canonA, canonB]
        split <;> simp [Shape.height, max_le, heightA, heightB]
    · rintro ⟨canon, size⟩
      cases t with
      | leaf => simp [treesThroughHeight]
      | fork a b =>
        have childHeights : a.height ≤ k ∧ b.height ≤ k := by
          simpa [Shape.height, max_le] using size
        have children : a.canonical = a ∧ b.canonical = b := by
          simp only [Shape.canonical] at canon
          split at canon <;> simp only [Shape.fork.injEq] at canon
          · exact canon
          · obtain ⟨ab, ba⟩ := canon
            constructor
            · calc
                a.canonical = b.canonical.canonical := congrArg Shape.canonical ab.symm
                _ = b.canonical := canonical_idempotent b
                _ = a := ab
            · calc
                b.canonical = a.canonical.canonical := congrArg Shape.canonical ba.symm
                _ = a.canonical := canonical_idempotent a
                _ = b := ba
        simp only [treesThroughHeight, Finset.mem_insert, Finset.mem_image, Finset.mem_product]
        exact Or.inr ⟨(a, b), ⟨(ih a).mpr ⟨children.1, childHeights.1⟩,
          (ih b).mpr ⟨children.2, childHeights.2⟩⟩, canon⟩

theorem shapes_exact (n : ℕ) (t : Shape) :
    t ∈ shapes n ↔ t.canonical = t ∧ t.leaves = n := by
  simp only [shapes, Finset.mem_filter, height_enumeration]
  constructor
  · exact fun ⟨⟨ordered, _⟩, count⟩ => ⟨ordered, count⟩
  · rintro ⟨ordered, count⟩
    have height := height_lt_leaves t
    exact ⟨⟨ordered, by omega⟩, count⟩

theorem depth_support (t : Shape) (d : ℕ) (large : t.height < d) :
    atDepth t d = 0 := by
  induction t generalizing d with
  | leaf =>
    simp [Shape.height] at large
    simp [atDepth, Nat.ne_of_gt large]
  | fork a b ihA ihB =>
    cases d with
    | zero => omega
    | succ d =>
      simp only [Shape.height] at large
      have ha : a.height < d := by omega
      have hb : b.height < d := by omega
      simp [atDepth, ihA d ha, ihB d hb]

theorem leaf_histogram_count (t : Shape) (bound : ℕ) (large : t.height < bound) :
    (∑ d ∈ Finset.range bound, atDepth t d) = t.leaves := by
  induction t generalizing bound with
  | leaf =>
    cases bound with
    | zero => omega
    | succ bound =>
      rw [Finset.sum_range_succ']
      simp [atDepth, Shape.leaves]
  | fork a b ihA ihB =>
    cases bound with
    | zero => omega
    | succ bound =>
      simp only [Shape.height] at large
      have ha : a.height < bound := by omega
      have hb : b.height < bound := by omega
      rw [Finset.sum_range_succ']
      simp [atDepth, Finset.sum_add_distrib, ihA bound ha, ihB bound hb, Shape.leaves]

theorem leaf_histogram_moment (t : Shape) (bound : ℕ) (large : t.height < bound) :
    (∑ d ∈ Finset.range bound, d * atDepth t d) = t.sackin := by
  induction t generalizing bound with
  | leaf =>
    cases bound with
    | zero => omega
    | succ bound =>
      rw [Finset.sum_range_succ']
      simp [atDepth, Shape.sackin]
  | fork a b ihA ihB =>
    cases bound with
    | zero => omega
    | succ bound =>
      simp only [Shape.height] at large
      have ha : a.height < bound := by omega
      have hb : b.height < bound := by omega
      rw [Finset.sum_range_succ']
      simp [atDepth, Nat.add_mul, Nat.mul_add, Finset.sum_add_distrib,
        ihA bound ha, ihB bound hb, leaf_histogram_count a bound ha,
        leaf_histogram_count b bound hb, Shape.sackin, Nat.add_assoc, Nat.add_comm,
        Nat.add_left_comm]

theorem total_from_profile (n : ℕ) :
    (∑ d ∈ Finset.range n, d * actualProfile n d) = actualTotal n := by
  unfold actualProfile actualTotal
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t ht
  have hn := (shapes_exact n t).mp ht
  exact leaf_histogram_moment t n (by simpa [hn.2] using height_lt_leaves t)

theorem parameter_step (h : ℕ → ℤ) (m : ℕ → ℕ) (i : ℕ) :
    parameter h m (i + 1) = h (i + 1) + parameter h m i / 2 + m i := by
  unfold parameter
  rw [Finset.sum_range_succ (f := fun a => (2:ℚ)^a * (h a : ℚ)) (n := i + 1),
    Finset.sum_range_succ (f := fun a => (2:ℚ)^a * (m a : ℚ)) (n := i)]
  rw [pow_succ (2 : ℚ) i]
  have nonzero : (2 : ℚ) ^ i ≠ 0 := pow_ne_zero _ (by norm_num)
  field_simp
  ring

end SackinShapes
