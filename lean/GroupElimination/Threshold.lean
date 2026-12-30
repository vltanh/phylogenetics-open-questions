module
public import GroupElimination.ThresholdLaw
public import GroupElimination.ThresholdTable
public import GroupElimination.Eliminate
public import GroupElimination.Rigidity
import Mathlib.Tactic
public section
namespace GroupElimination

/-- The root-test criterion localizes without increasing the largest tree size. -/
theorem bounded_elimination_iff (W : Weights) (n : ℕ) :
    (∀ c t, 0<c → c+leaves t ≤ n → joint W c t = clade W c (leaves t)*mass W t) ↔
      (∀ c i j, 0<c → 0 < i → 0 < j → c+i+j ≤ n → RootTest W c i j) := by
  constructor
  · intro h c i j hc hi hj bound
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
    have b : c+leaves (.fork (.block i) (.block j)) ≤ n := by simp only [leaves]; omega
    simpa [joint, leaves, mass, RootTest] using h c (.fork (.block i) (.block j)) hc b
  · intro h c t hc
    induction t with
    | block a => simp [joint,mass,leaves]
    | fork l r il ir =>
      intro b
      have bl := leaves_pos l
      have br := leaves_pos r
      simp only [leaves] at b
      simp only [joint,leaves,mass,il (by omega),ir (by omega)]
      have z := h c (leaves l) (leaves r) hc bl br (by omega)
      unfold RootTest at z
      linear_combination (mass W l * mass W r) * z

/-- Seven leaves can pass every group-elimination test even for an actual infinite
sampling-consistent kernel with a noncanonical quartet. Such a kernel fails by eight. -/
theorem seven_leaf_obstruction : ∃ W : Weights,
    (∀ c t, 0<c → c+leaves t ≤ 7 → joint W c t = clade W c (leaves t)*mass W t) ∧
    (split W 2 2 ≠ 0 ∧ split W 2 2 ≠ 1/15 ∧ split W 2 2 ≠ 1/9) ∧
    ¬ (∀ c t, 0<c → c+leaves t ≤ 8 → joint W c t = clade W c (leaves t)*mass W t) := by
  obtain ⟨u,lo,hi,cubic⟩ := threshold_parameters
  obtain ⟨W,_,first,second⟩ := threshold_weights lo hi
  have data : ThresholdMoments W u := ⟨cubic,first,second⟩
  refine ⟨W, (bounded_elimination_iff W 7).mpr (fun _ _ _ => threshold_seven_tests data), ?_, ?_⟩
  · rw [quartet_probability, first]
    have nz : 2-u ≠ 0 := by linarith
    constructor
    · intro eq; apply_fun (·*(2-u)) at eq; field_simp [nz] at eq; linarith
    constructor <;> intro eq <;> field_simp [nz] at eq <;> linarith
  · intro eight
    have h := (bounded_elimination_iff W 8).mp eight
    have z := four_tests_trichotomy W (h 2 2 2 (by decide) (by decide) (by decide) (by decide))
      (h 3 2 2 (by decide) (by decide) (by decide) (by decide))
      (h 4 2 2 (by decide) (by decide) (by decide) (by decide))
      (h 2 2 4 (by decide) (by decide) (by decide) (by decide))
    rw [first] at z
    rcases z with e|e|e <;> linarith

end GroupElimination
