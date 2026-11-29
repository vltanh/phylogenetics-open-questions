module

public import OneComponentNormal.Defs

@[expose] public section

namespace OneComponentNormal.Core

@[simp] theorem leaves_leaf (x : ℕ) : (leaf x).leaves = {x} := rfl
@[simp] theorem leaves_mark (x : ℕ) (t : Core) : (mark x t).leaves = t.leaves := rfl
@[simp] theorem leaves_fork (t u : Core) : (fork t u).leaves = t.leaves + u.leaves := rfl
@[simp] theorem marks_leaf (x : ℕ) : (leaf x).marks = 0 := rfl
@[simp] theorem marks_mark (x : ℕ) (t : Core) : (mark x t).marks = {x} + t.marks := rfl
@[simp] theorem marks_fork (t u : Core) : (fork t u).marks = t.marks + u.marks := rfl

/-- Every core has an ordinary descendant leaf. -/
theorem leaves_nonempty (t : Core) : t.leaves ≠ 0 := by
  induction t with
  | leaf x => simp
  | mark x t ih => exact ih
  | fork t u iht ihu =>
    intro h
    have hc := congrArg Multiset.card h
    have ht : 0 < t.leaves.card := Multiset.card_pos.mpr iht
    simp only [leaves_fork, Multiset.card_add, Multiset.card_zero] at hc
    omega

/-- The displayed minimum is an ordinary leaf. -/
theorem minLeaf_mem (t : Core) : t.minLeaf ∈ t.leaves := by
  induction t with
  | leaf x => simp [minLeaf]
  | mark x t ih => exact ih
  | fork t u iht ihu =>
    by_cases h : t.minLeaf ≤ u.minLeaf
    · simp only [minLeaf, min_eq_left h, leaves_fork, Multiset.mem_add]
      exact Or.inl iht
    · simp only [minLeaf, min_eq_right (le_of_not_ge h), leaves_fork, Multiset.mem_add]
      exact Or.inr ihu

/-- Vertex accounting for the core, with unary vertices counted once. -/
theorem size_formula (t : Core) : t.size + 1 = 2 * t.leaves.card + t.marks.card := by
  induction t with
  | leaf x => simp [size]
  | mark x t ih => simp only [size, leaves_mark, marks_mark, Multiset.card_add,
      Multiset.card_singleton]; omega
  | fork t u iht ihu => simp only [size, leaves_fork, marks_fork, Multiset.card_add]; omega

theorem height_le_size (t : Core) : t.height ≤ t.size := by
  induction t with
  | leaf x => simp [height, size]
  | mark x t ih => simpa [height, size] using Nat.succ_le_succ ih
  | fork t u iht ihu =>
    simp only [height, size]
    have : max t.height u.height ≤ t.size + u.size := max_le
      (iht.trans (Nat.le_add_right ..)) (ihu.trans (Nat.le_add_left ..))
    omega

/-- Isomorphism preserves the ordinary and reticulation labels. -/
theorem Iso.leaves_eq {t u : Core} (h : Iso t u) : t.leaves = u.leaves := by
  induction h with
  | leaf => rfl
  | mark h ih => exact ih
  | fork h₁ h₂ ih₁ ih₂ => simp [ih₁, ih₂]
  | swap h₁ h₂ ih₁ ih₂ => simp [ih₁, ih₂, add_comm]

theorem Iso.marks_eq {t u : Core} (h : Iso t u) : t.marks = u.marks := by
  induction h with
  | leaf => rfl
  | mark h ih => simp [ih]
  | fork h₁ h₂ ih₁ ih₂ => simp [ih₁, ih₂]
  | swap h₁ h₂ ih₁ ih₂ => simp [ih₁, ih₂, add_comm]

theorem Iso.minLeaf_eq {t u : Core} (h : Iso t u) : t.minLeaf = u.minLeaf := by
  induction h with
  | leaf => rfl
  | mark h ih => exact ih
  | fork h₁ h₂ ih₁ ih₂ => simp [minLeaf, ih₁, ih₂]
  | swap h₁ h₂ ih₁ ih₂ => simp [minLeaf, ih₁, ih₂, min_comm]

theorem Iso.refl (t : Core) : Iso t t := by
  induction t with
  | leaf x => exact Iso.leaf x
  | mark x t ih => exact Iso.mark ih
  | fork t u iht ihu => exact Iso.fork iht ihu

/-- Canonical cores are genuine representatives of unordered isomorphism classes. -/
theorem canonical_iso_iff_eq {t u : Core} (ht : t.Canonical) (hu : u.Canonical) :
    Iso t u ↔ t = u := by
  constructor
  · intro h
    revert ht hu
    induction h with
    | leaf => intros; rfl
    | mark h ih =>
      intro ht hu
      exact congrArg (mark _) (ih ht hu)
    | fork h₁ h₂ ih₁ ih₂ =>
      intro ht hu
      exact congrArg₂ fork (ih₁ ht.2.1 hu.2.1) (ih₂ ht.2.2 hu.2.2)
    | swap h₁ h₂ ih₁ ih₂ =>
      intro ht hu
      have h₁' := h₁.minLeaf_eq
      have h₂' := h₂.minLeaf_eq
      simp only [Canonical] at ht hu
      omega
  · rintro rfl
    exact Iso.refl t

/-- Exact semantics of the independent finite enumeration. -/
theorem mem_universe_iff (L R : Finset ℕ) (n : ℕ) (t : Core) :
    t ∈ boundedCores L R n ↔
      t.height ≤ n ∧ (∀ x ∈ t.leaves, x ∈ L) ∧ (∀ x ∈ t.marks, x ∈ R) := by
  induction n generalizing t with
  | zero =>
    cases t <;> simp [boundedCores, height]
  | succ n ih =>
    cases t with
    | leaf x => simp [boundedCores, height]
    | mark x t =>
      simp [boundedCores, height, ih, Nat.succ_le_succ_iff, and_assoc, and_left_comm,
        and_comm]
    | fork t u =>
      simp [boundedCores, height, ih, Nat.succ_le_succ_iff, max_le_iff,
        Multiset.mem_add, or_imp, forall_and, and_assoc, and_left_comm, and_comm]

/-- The independent search contains exactly the cores with the prescribed profile. -/
theorem mem_objects_iff (U S D : Finset ℕ) (t : Core) :
    t ∈ objects U S D ↔ Matches U S D t := by
  simp only [objects, Finset.mem_filter]
  constructor
  · exact And.right
  · intro h
    refine ⟨(mem_universe_iff _ _ _ _).2 ?_, h⟩
    refine ⟨?_, ?_, ?_⟩
    · have hs := size_formula t
      rw [h.1, h.2.1] at hs
      simp only [Multiset.card_add, Finset.card_val] at hs
      exact (height_le_size t).trans (by omega)
    · simpa [h.1] using (fun x (hx : x ∈ U) => hx)
    · simp only [h.2.1, Multiset.mem_add, Finset.mem_val, Finset.mem_union]
      intro x hx
      rcases hx with (hs | hd) | hd
      · exact Or.inl hs
      · exact Or.inr hd
      · exact Or.inr hd

end OneComponentNormal.Core
