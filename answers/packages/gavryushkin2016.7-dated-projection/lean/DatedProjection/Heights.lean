import DatedProjection.Defs

noncomputable section

namespace DatedProjection

theorem dated_diagonal {α : Type*} (l : α → ℝ) (h : Height α) (u : α) :
    dated l h u u = 0 := by
  simp [dated]

theorem dated_off_diagonal {α : Type*} (l : α → ℝ) (h : Height α)
    {u v : α} (huv : u ≠ v) :
    dated l h u v = max (h u v) (max (l u) (l v)) := by
  simp [dated, huv]

theorem dated_feasible {α : Type*} (l : α → ℝ) (h : Height α) :
    Feasible l (dated l h) := by
  intro u v huv
  rw [dated_off_diagonal l h huv]
  exact le_max_right _ _

theorem dated_extensive {α : Type*} (l : α → ℝ) (h : Height α)
    (hh : IsTimeTree h) : ∀ u v, h u v ≤ dated l h u v := by
  intro u v
  by_cases huv : u = v
  · subst v
    simp [dated, hh.diagonal]
  · rw [dated_off_diagonal l h huv]
    exact le_max_left _ _

theorem dated_isTimeTree {α : Type*} (l : α → ℝ) (h : Height α)
    (hh : IsTimeTree h) : IsTimeTree (dated l h) := by
  classical
  refine ⟨dated_diagonal l h, ?_, ?_, ?_⟩
  · intro u v
    by_cases huv : u = v
    · subst v; rfl
    · simp [dated, huv, Ne.symm huv, hh.symmetric u v, max_comm (l u) (l v)]
  · intro u v
    exact le_trans (hh.nonnegative u v) (dated_extensive l h hh u v)
  · intro u v w
    by_cases huv : u = v
    · subst v
      rw [dated_diagonal]
      exact le_trans (hh.nonnegative u w)
        (le_trans (dated_extensive l h hh u w) (le_max_left _ _))
    by_cases huw : u = w
    · subst w
      exact le_max_right _ _
    by_cases hwv : w = v
    · subst w
      exact le_max_left _ _
    rw [dated_off_diagonal l h huv]
    refine max_le ?_ (max_le ?_ ?_)
    · exact le_trans (hh.ultrametric u v w)
        (max_le_max (dated_extensive l h hh u w) (dated_extensive l h hh w v))
    · exact le_trans (le_trans (le_max_left (l u) (l w))
          (dated_feasible l h u w huw)) (le_max_left _ _)
    · exact le_trans (le_trans (le_max_right (l w) (l v))
          (dated_feasible l h w v hwv)) (le_max_right _ _)

theorem dated_fixed_iff {α : Type*} (l : α → ℝ) (h : Height α)
    (hdiag : ∀ u, h u u = 0) : dated l h = h ↔ Feasible l h := by
  classical
  constructor
  · intro heq
    rw [← heq]
    exact dated_feasible l h
  · intro hf
    funext u v
    by_cases huv : u = v
    · subst v; simp [dated, hdiag]
    · simp [dated, huv, max_eq_left (hf u v huv)]

theorem dated_idempotent {α : Type*} (l : α → ℝ) (h : Height α) :
    dated l (dated l h) = dated l h := by
  exact (dated_fixed_iff l (dated l h) (dated_diagonal l h)).2 (dated_feasible l h)

theorem dated_composition {α : Type*} (l m : α → ℝ) (h : Height α) :
    dated l (dated m h) = dated (fun u => max (l u) (m u)) h := by
  classical
  funext u v
  by_cases huv : u = v
  · subst v; simp [dated]
  · simp [dated, huv, max_assoc, max_left_comm, max_comm]

theorem dated_commute {α : Type*} (l m : α → ℝ) (h : Height α) :
    dated l (dated m h) = dated m (dated l h) := by
  rw [dated_composition, dated_composition]
  congr 1
  funext u
  exact max_comm _ _

theorem dated_cutoff {α : Type*} (l : α → ℝ) (h : Height α)
    {u v : α} (huv : u ≠ v) (s : ℝ) :
    dated l h u v ≤ s ↔ h u v ≤ s ∧ l u ≤ s ∧ l v ≤ s := by
  rw [dated_off_diagonal l h huv]
  simp only [max_le_iff]

theorem dated_monotone {α : Type*} (l m : α → ℝ) (h g : Height α)
    (hlm : ∀ u, l u ≤ m u) (hhg : ∀ u v, h u v ≤ g u v) :
    ∀ u v, dated l h u v ≤ dated m g u v := by
  classical
  intro u v
  by_cases huv : u = v
  · subst v; simp [dated]
  · simp only [dated, if_neg huv]
    exact max_le_max (hhg u v) (max_le_max (hlm u) (hlm v))

end DatedProjection
