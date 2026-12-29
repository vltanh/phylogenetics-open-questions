module
public import QuartetPack.Trees
import Mathlib.Tactic
@[expose] public noncomputable section
namespace QuartetPack
open Finset
open scoped Classical

variable {X : Type*} {m : X → X → ℕ}

theorem farther (h : MetricRanks m) (a b c : X) (e : m a b < m a c) :
    m a c = m b c := by
  by_cases ab : a = b
  · subst b; rfl
  by_cases ac : a = c
  · subst c; rw [h.diag] at e; omega
  by_cases bc : b = c
  · subst c; omega
  have t := h.tri _ _ _ ⟨ab, ac, bc⟩
  omega

theorem rankTable (h : MetricRanks m) : Local (compareRank m) := by
  unfold compareRank
  constructor
  · intro a b c p
    rw [h.symm b a, ← farther h a b c p]
    exact p
  · intro a b
    rw [h.diag]
    omega
  · intro a c e
    rw [h.diag]
    exact h.pos a c e
  · intro a b c p
    omega
  · intro a b c e
    have u := h.tri a b c e
    rw [h.symm b a]
    omega
  · intro a b c d _ _ _ _ p
    omega

theorem rankTest (h : MetricRanks m) (a b c d : X) :
    Edge (clusters (compareRank m)) a b c d ↔ eq20 m a b c d := by
  rw [quartet (rankTable h)]
  unfold query compareRank eq20
  have step (x y v w : X) :
      m x y < m x v ∧ m x y < m x w ↔ m x v > m x y ∧ m y w > m x y := by
    constructor
    · rintro ⟨l, r⟩
      exact ⟨l, by rw [← farther h x y w r]; exact r⟩
    · rintro ⟨l, r⟩
      have p : m y x < m y w := by rw [h.symm y x]; exact r
      exact ⟨l, by rw [← farther h y x w p]; exact r⟩
  rw [step a b c d, step c d a b, h.symm c a, h.symm d b]

variable {r : X → X → X → Prop}

theorem countRank [Finite X] (h : Local r) (a b c : X) :
    r a b c ↔ (ball r a b).ncard < (ball r a c).ncard := by
  have aa : a ∈ ball r a c := h.irr _ _
  have cc : c ∈ ball r a c := fun t => h.irr _ _ (h.swap _ _ _ t)
  constructor
  · intro hit
    have sub := internal h (A := ball r a c) (Or.inr ⟨a, c, rfl⟩) aa
      (show b ∈ ball r a c from h.thin _ _ _ hit)
    exact Set.ncard_lt_ncard (show ball r a b ⊂ ball r a c from
      ⟨sub, fun eq => eq cc hit⟩)
  · intro lt
    by_contra miss
    have sub := internal h (A := ball r a b) (Or.inr ⟨a, b, rfl⟩)
      (show a ∈ ball r a b from h.irr _ _) (show c ∈ ball r a b from miss)
    exact (not_le.mpr lt) (Set.ncard_le_ncard sub)

end QuartetPack
