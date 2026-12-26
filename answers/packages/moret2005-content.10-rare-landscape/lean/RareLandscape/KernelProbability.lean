module

public import RareLandscape.KernelMarginal

@[expose] public noncomputable section

open RareLandscape Finset Filter
open scoped Topology

namespace RareLandscapeProof

lemma state_total {S X V : Type*} [Fintype S] [Fintype V] [DecidableEq V]
    (P : Truth S X V) (T : Tree X V) (M : V × V → Matrix S S ℝ)
    (hM : ∀ e ∈ T.arcs, ∀ g, (∑ h, M e g h) = 1) :
    (∑ η, stateMass P T M T.arcs η) = 1 := by
  simpa only [stateAverage,mul_one,P.total] using root_kernel P T M hM (fun _ => 1) T.arcs Subset.rfl

open Classical in
lemma tree_assignment_sum {S X V : Type*} [Fintype S] [Fintype V] [DecidableEq V]
    (P : Truth S X V) (T : Tree X V) (M : V × V → Matrix S S ℝ) (y : Pattern X S) :
    TreeLaw T P.pi M y = ∑ η ∈ univ.filter (LeafMatch T y), stateMass P T M T.arcs η := by
  classical
  simp only [TreeLaw,full_mass]

/-- `lem:reset` A row-stochastic tree law has total mass one on leaf patterns. -/
theorem tree_probability {S X V : Type*} [Fintype S] [Fintype V] [DecidableEq V] [Fintype X] [DecidableEq X]
    (P : Truth S X V) (T : Tree X V) (M : V × V → Matrix S S ℝ)
    (hM : ∀ e ∈ T.arcs, ∀ g, (∑ h, M e g h) = 1) :
    (∑ y, TreeLaw T P.pi M y) = 1 := by
  classical
  have he (η : V → S) (y : Pattern X S) : LeafMatch T y η ↔ (fun x => η (T.leaf x)) = y :=
    funext_iff.symm
  simp_rw [tree_assignment_sum P,sum_filter]
  rw [sum_comm,← state_total P T M hM]
  exact sum_congr rfl (fun η _ => by simp [he])

lemma state_nonneg {S X V : Type*} [Fintype S] [Fintype V] [DecidableEq V]
    (P : Truth S X V) (T : Tree X V) (M : V × V → Matrix S S ℝ)
    (hn : ∀ e ∈ T.arcs, ∀ g h, 0 ≤ M e g h) (η : V → S) :
    0 ≤ stateMass P T M T.arcs η := by
  rw [full_mass]
  exact mul_nonneg (P.positive _).le (prod_nonneg fun e he => hn e he _ _)

lemma probability_constant_le_two {S X V : Type*} [Fintype S] [Fintype V] [DecidableEq V] [DecidableEq S]
    (P : Truth S X V) (T : Tree X V) (M : V × V → Matrix S S ℝ)
    (hn : ∀ e ∈ T.arcs, ∀ g h, 0 ≤ M e g h) (a b : X) (g : S) :
    TreeLaw T P.pi M (fun _ => g) ≤ stateAverage P T M T.arcs
      (fun η => (if η (T.leaf a) = g then 1 else 0) * (if η (T.leaf b) = g then 1 else 0)) := by
  classical
  rw [tree_assignment_sum P,sum_filter]
  refine sum_le_sum fun η _ => ?_
  split
  · rename_i h
    simp [h a,h b]
  · exact mul_nonneg (state_nonneg P T M hn η) (mul_nonneg (by split <;> norm_num)
      (by split <;> norm_num))

end RareLandscapeProof
