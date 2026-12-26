module

public import PamPosteriorTrees.Quartet

public section

open scoped BigOperators Classical

namespace PamPosteriorTrees

private def sample₁ : Fin 4 → QState Bool :=
  ![lowMask {(0, false), (0, true)}, lowMask {(1, false)}, lowMask {(1, true)}, lowMask ∅]

private def sample₂ : Fin 4 → QState Bool :=
  ![lowMask {(1, false), (1, true)}, lowMask {(0, false)}, lowMask {(0, true)}, lowMask ∅]

private theorem mixture_mass_at (states : Fin 4 → QState Bool) (x : QState Bool) :
    equalMixture states x = ∑ i, if states i = x then (1/4 : ℝ) else 0 := by
  classical
  unfold equalMixture
  rw [Finset.card_eq_sum_ones]
  push_cast
  rw [Finset.sum_div, Finset.sum_filter]

private theorem mixture_event (states : Fin 4 → QState Bool) (P : QState Bool → Prop) :
    ∑ x ∈ Finset.univ.filter P, equalMixture states x =
      ∑ i, if P (states i) then (1/4 : ℝ) else 0 := by
  classical
  simp_rw [mixture_mass_at]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : P (states i)
  · rw [ite_eq_left hi, Finset.sum_eq_single (states i)]
    · simp
    · intro j _ hj
      have hne := Ne.symm hj
      simp [hne]
    · intro hbad
      exact (hbad (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)).elim
  · rw [ite_eq_right hi]
    apply Finset.sum_eq_zero
    intro x hx
    have hne : states i ≠ x := fun he => hi (he ▸ (Finset.mem_filter.mp hx).2)
    simp [hne]

private theorem mixture_law (states : Fin 4 → QState Bool) :
    MassLaw (equalMixture states) := by
  classical
  refine ⟨fun x => div_nonneg (Nat.cast_nonneg _) (by norm_num), ?_⟩
  simpa using mixture_event states (fun _ => True)

private theorem mixture_support (states : Fin 4 → QState Bool) (x : QState Bool)
    (h : 0 < equalMixture states x) : ∃ i, states i = x := by
  classical
  by_contra! hn
  have hz : equalMixture states x = 0 := by
    rw [mixture_mass_at]
    simp [hn]
  exact h.ne' hz

private theorem demo_triangle (x : QState Bool) : hasTriangles (fun i b => demoVal (x i b)) := by
  have hr (a : Bool) : 20 ≤ demoVal a ∧ demoVal a ≤ 30 := by cases a <;> norm_num [demoVal]
  unfold hasTriangles triangle
  (repeat' apply And.intro) <;>
    linarith [(hr (x 0 false)).1, (hr (x 0 false)).2, (hr (x 0 true)).1, (hr (x 0 true)).2,
      (hr (x 1 false)).1, (hr (x 1 false)).2, (hr (x 1 true)).1, (hr (x 1 true)).2,
      (hr (x 2 false)).1, (hr (x 2 false)).2, (hr (x 2 true)).1, (hr (x 2 true)).2]

private theorem sample₁_splits (i : Fin 4) :
    ∀ s, hasSplit (blockSums demoVal (sample₁ i)) s ↔ s = ![some 0, some 1, some 1, none] i := by
  intro s
  cases s with
  | none =>
    fin_cases i <;> norm_num [hasSplit, Fin.forall_fin_succ, blockSums, sample₁, demoVal, lowMask]
  | some s =>
    fin_cases i <;> fin_cases s <;>
      norm_num [hasSplit, Fin.forall_fin_succ, blockSums, sample₁, demoVal, lowMask]

private theorem sample₂_splits (i : Fin 4) :
    ∀ s, hasSplit (blockSums demoVal (sample₂ i)) s ↔ s = ![some 1, some 0, some 0, none] i := by
  intro s
  cases s with
  | none =>
    fin_cases i <;> norm_num [hasSplit, Fin.forall_fin_succ, blockSums, sample₂, demoVal, lowMask]
  | some s =>
    fin_cases i <;> fin_cases s <;>
      norm_num [hasSplit, Fin.forall_fin_succ, blockSums, sample₂, demoVal, lowMask]

private theorem sample₁_coherent : Coherent demoVal demoMarginals firstDemo := by
  classical
  change Coherent demoVal demoMarginals (equalMixture sample₁)
  refine ⟨⟨mixture_law _, ?_⟩, ?_⟩
  · funext i b a
    unfold quartetMarginal
    rw [mixture_event]
    fin_cases i <;> cases b <;> cases a <;>
      norm_num [Fin.sum_univ_four, demoMarginals, sample₁, lowMask]
  · intro x hx
    obtain ⟨i, rfl⟩ := mixture_support sample₁ x hx
    exact (four_point_quartet _ (fun _ _ => by unfold demoVal; split <;> norm_num)).mpr
      ⟨demo_triangle _, _, (sample₁_splits i _).mpr rfl⟩

private theorem sample₂_coherent : Coherent demoVal demoMarginals secondDemo := by
  classical
  change Coherent demoVal demoMarginals (equalMixture sample₂)
  refine ⟨⟨mixture_law _, ?_⟩, ?_⟩
  · funext i b a
    unfold quartetMarginal
    rw [mixture_event]
    fin_cases i <;> cases b <;> cases a <;>
      norm_num [Fin.sum_univ_four, demoMarginals, sample₂, lowMask]
  · intro x hx
    obtain ⟨i, rfl⟩ := mixture_support sample₂ x hx
    exact (four_point_quartet _ (fun _ _ => by unfold demoVal; split <;> norm_num)).mpr
      ⟨demo_triangle _, _, (sample₂_splits i _).mpr rfl⟩

theorem demo_split_reversal :
    Coherent demoVal demoMarginals firstDemo ∧ Coherent demoVal demoMarginals secondDemo ∧
    splitMass demoVal firstDemo (some 0) = 1/4 ∧ splitMass demoVal firstDemo (some 1) = 1/2 ∧
    splitMass demoVal secondDemo (some 0) = 1/2 ∧ splitMass demoVal secondDemo (some 1) = 1/4 ∧
    splitMass demoVal firstDemo none = 1/4 ∧ splitMass demoVal secondDemo none = 1/4 := by
  classical
  refine ⟨sample₁_coherent, sample₂_coherent, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    unfold splitMass
    first
    | rw [show firstDemo = equalMixture sample₁ by rfl, mixture_event]
      simp only [sample₁_splits, Fin.sum_univ_four]
      norm_num
    | rw [show secondDemo = equalMixture sample₂ by rfl, mixture_event]
      simp only [sample₂_splits, Fin.sum_univ_four]
      norm_num

end PamPosteriorTrees
