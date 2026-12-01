module

public import Tuffley.Closure
public import Lean.Elab.Tactic.Omega

@[expose] public section

namespace Tuffley

variable {α ι : Type*} [Fintype α] {F : ι → Forest α} {R S : Setoid α}

theorem relationSize_le (R : Setoid α) : relationSize R ≤ Fintype.card (α × α) := by
  classical
  unfold relationSize
  exact le_trans (Finset.card_filter_le _ _) (by simp)

theorem relationSize_lt (h : R ≤ S) (hne : R ≠ S) : relationSize R < relationSize S := by
  classical
  unfold relationSize
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  constructor
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact h hp
  · intro heq
    apply hne
    apply Setoid.ext
    intro x y
    have hm := Finset.ext_iff.mp heq (x,y)
    simpa using hm

theorem stage_strict_before {n : ℕ} (hn : ¬ Stable F (stage F n)) {k : ℕ}
    (hk : k ≤ n) : stage F k ≠ stage F (k+1) := by
  intro heq
  have hs := stable_of_stage_eq heq
  have hkn := stage_eq_of_stable hs hk
  apply hn
  rw [hkn]
  exact hs

theorem stage_size_lower {n : ℕ} (hn : ¬ Stable F (stage F n)) :
    ∀ k ≤ n+1, k ≤ relationSize (stage F k) := by
  intro k
  induction k with
  | zero => intro _; exact Nat.zero_le _
  | succ k ih =>
    intro hk
    have hkn : k ≤ n := by omega
    have hcard := relationSize_lt (stage_le_succ F k) (stage_strict_before hn hkn)
    have hi := ih (by omega)
    omega

/-- At most |X|² simultaneous rounds suffice, with no bound on the number of inputs. -/
theorem closure_stable (F : ι → Forest α) : Stable F (closure F) := by
  by_contra h
  have hlow := stage_size_lower h (Fintype.card (α × α)+1) le_rfl
  have hupp := relationSize_le (stage F (Fintype.card (α × α)+1))
  omega

theorem closure_le_stable (h : Stable F R) : closure F ≤ R := stage_le_stable h _

theorem closure_le_admissible (h : Admissible F R) : closure F ≤ R :=
  stage_le_admissible h _

/-- Moulton--Steel's lower-bound existence question, for arbitrary finite taxa and any
family of semilabelled forests. The test only compares the computed partition with the
given component partitions. -/
theorem common_lower_bound_iff :
    HasCommonLowerBound F ↔ ∀ i, closure F ≤ (F i).component := by
  rw [lower_bound_iff_admissible]
  constructor
  · rintro ⟨R, hR⟩ i
    exact le_trans (closure_le_admissible hR) (hR i).1
  · intro h
    exact ⟨closure F, (stable_admissible_iff (closure_stable F)).mpr h⟩

/-- On success the closure itself constructs a rank-zero common lower bound. -/
theorem canonical_lower_bound (h : ∀ i, closure F ≤ (F i).component) :
    ∀ i, Below (zeroForest (closure F)) (F i) :=
  admissible_iff_zero_below.mp ((stable_admissible_iff (closure_stable F)).mpr h)

/-- The successful output has the finest component partition of every common lower bound.
This does not assert that it is the greatest lower bound in the Tuffley order. -/
theorem finest_lower_partition {G : Forest α} (h : ∀ i, Below G (F i)) :
    closure F ≤ G.component :=
  closure_le_admissible (fun i => ⟨(h i).1, (h i).2.2⟩)

/-- A pair merged across distinct original components is a certificate of impossibility. -/
theorem obstruction_iff : ¬ HasCommonLowerBound F ↔
    ∃ i x y, closure F x y ∧ ¬ (F i).component x y := by
  rw [common_lower_bound_iff]
  constructor
  · intro h
    by_contra hnone
    apply h
    intro i x y hxy
    by_contra hc
    exact hnone ⟨i, x, y, hxy, hc⟩
  · rintro ⟨i, x, y, hxy, hn⟩ h
    exact hn (h i hxy)

/-- Every terminating asynchronous run produces exactly the same partition. -/
theorem terminal_unique (hd : Derived F R) (hs : Stable F R) : R = closure F :=
  le_antisymm (derived_le_stable hd (closure_stable F)) (closure_le_stable hs)

end Tuffley
