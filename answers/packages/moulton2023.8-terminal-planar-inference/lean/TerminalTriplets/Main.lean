module
public import TerminalTriplets.Defs

public section
namespace TerminalTriplets
open Finset

theorem outer_iff_nonbetweenness (p : Nat → Nat) (a b c : Nat) :
    Outer p (rooted a b c) ↔ ¬ Between p a c b := by
  unfold Outer rooted Between
  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq,
    le_refl, and_true]
  omega

theorem source_order_reduction (p : Nat → Nat) (a b c : Nat)
    (ab : p a ≠ p b) (bc : p b ≠ p c) (ac : p a ≠ p c) :
    (Outer p (rooted b c a) ∧ Outer p (rooted a b c)) ↔ Between p a b c := by
  rw [outer_iff_nonbetweenness, outer_iff_nonbetweenness]
  unfold Between
  omega

theorem outgroup_charge (p : Nat → Nat) (a b c : Nat) :
    ¬ Outer p (rooted a b c) ↔ PrefixCut p a b c := by
  rw [outer_iff_nonbetweenness, not_not]
  rfl

theorem interval_iff_permitted_triplets {X C : Taxa} {p : Nat → Nat}
    (inX : C ⊆ X) (order : Ordered X p) :
    Interval X C p ↔ ∀ a ∈ C, ∀ b ∈ C, ∀ c ∈ X, c ∉ C → Outer p (rooted a b c) := by
  constructor
  · intro convex a ha b hb c hc outside
    rw [outer_iff_nonbetweenness]
    rintro (⟨left,right⟩ | ⟨left,right⟩)
    · exact outside (convex.2 a ha b hb c hc left.le right.le)
    · exact outside (convex.2 b hb a ha c hc left.le right.le)
  · intro all
    refine ⟨inX, ?_⟩
    intro a ha b hb c hc left right
    by_contra outside
    have ane : p a ≠ p c := by
      intro eq
      exact outside ((order (inX ha) hc eq) ▸ ha)
    have bne : p c ≠ p b := by
      intro eq
      exact outside ((order hc (inX hb) eq).symm ▸ hb)
    exact (outer_iff_nonbetweenness p a b c).mp (all a ha b hb c hc outside)
      (Or.inl ⟨lt_of_le_of_ne left ane, lt_of_le_of_ne right bne⟩)

theorem captured_monotone (T : Profile) (w : Triplet → Nat) {P Q : Triplet → Prop}
    (implies : ∀ t ∈ T, P t → Q t) : captured T w P ≤ captured T w Q := by
  classical
  unfold captured
  apply Finset.sum_le_sum_of_subset
  intro t ht
  obtain ⟨inT, good⟩ := Finset.mem_filter.mp ht
  exact Finset.mem_filter.mpr ⟨inT, implies t inT good⟩

theorem total_loss_by_outgroup {X : Taxa} {T : Profile}
    (data : WellFormed X T) (w : Triplet → Nat) (p : Nat → Nat) :
    (∑ c ∈ X, outgroupLoss T w p c) = captured T w (fun t => ¬ Outer p t) := by
  classical
  unfold outgroupLoss captured
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t inTable
  by_cases permitted : Outer p t
  · simp [permitted]
  · have member := (data t inTable).1 (data t inTable).2.2
    simp [permitted, eq_comm, member]

theorem weighted_order_threshold (X : Taxa) (T : Profile) (w : Triplet → Nat) (k : Nat)
    (boundary : ∀ N : Network, N.legal X → Terminal N X → ∃ p, Ordered X p ∧
      ∀ t ∈ T, N.displays t → Outer p t)
    (draw : ∀ p, Ordered X p → ∃ N : Network, N.legal X ∧ Terminal N X ∧
      ∀ t ∈ T, Outer p t → N.displays t) :
    (∃ N, N.legal X ∧ Terminal N X ∧ k ≤ captured T w N.displays) ↔
      ∃ p, Ordered X p ∧ k ≤ captured T w (Outer p) := by
  constructor
  · rintro ⟨N, legal, terminal, score⟩
    obtain ⟨p, sorted, implication⟩ := boundary N legal terminal
    exact ⟨p, sorted, score.trans (captured_monotone T w implication)⟩
  · rintro ⟨p, sorted, score⟩
    obtain ⟨N, legal, terminal, implication⟩ := draw p sorted
    exact ⟨N, legal, terminal, score.trans (captured_monotone T w implication)⟩

end TerminalTriplets
