module
public import SidedSplits.Intervals
import Mathlib.Tactic
@[expose] public noncomputable section
namespace SidedSplits
open Finset
open scoped Classical

variable {X : Type} [DecidableEq X] [Fintype X]

theorem dir_total (w : Finset X → ℝ) (x y : X) :
    directed w x y = totalAt w x - sharedAt w x y := by
  rw [directed,totalAt,sharedAt,← sum_sub_distrib]
  apply sum_congr rfl
  intro A _
  by_cases a : x ∈ A <;> by_cases b : y ∈ A <;> simp [a,b]

theorem single_step (w : Finset X → ℝ) (f : X → ℝ) (hw : ∀ A, 0 ≤ w A)
    (valid : orderedBy w f) (z c y : X) (step : f z < f c)
    (next : ∀ a, f z < f a → f c ≤ f a) (last : f c ≤ f y) :
    directed w z y = w (univ.filter (fun i => f i ≤ f z)) + directed w c y := by
  let B := univ.filter (fun i => f i ≤ f z)
  have e (i : X) : i ∈ B ↔ f i ≤ f z := by simp [B]
  have single : w B = ∑ A ∈ (univ : Finset X).powerset, if A = B then w A else 0 := by
    simp
  rw [directed,directed,show univ.filter (fun i => f i ≤ f z) = B from rfl,single,
    ← sum_add_distrib]
  apply sum_congr rfl
  intro A _
  by_cases eq : A = B
  · subst A
    simp [e,step.not_ge,not_le.mpr (lt_of_lt_of_le step last)]
  rw [ite_eq_right eq,zero_add]
  rcases (hw A).eq_or_lt with h|p
  · simp [← h]
  have closed (i j : X) (hi : i ∈ A) (hle : f j ≤ f i) : j ∈ A := by
    by_contra hj
    linarith [valid A p i hi j hj]
  have both : z ∈ A ↔ c ∈ A := by
    refine ⟨fun hz => ?_,fun hc => closed c z hc step.le⟩
    by_contra hc
    apply eq
    ext i
    rw [e]
    refine ⟨fun hi => ?_,closed z i hz⟩
    by_contra! lt
    linarith [valid A p i hi c hc,next i lt]
  simp only [both]

theorem layers (w : Finset X → ℝ) (f : X → ℝ) (hw : ∀ A, 0 ≤ w A)
    (valid : orderedBy w f) (x y : X) :
    directed w x y ≤ max 0 (f y - f x) ∧
    (tightOn w f x y → f y - f x ≤ directed w x y) := by
  classical
  suffices h : ∀ z, f x ≤ f z → directed w z y ≤ max 0 (f y - f z) ∧
      (tightOn w f x y → f y - f z ≤ directed w z y) from h x le_rfl
  intro z
  induction z using WellFounded.induction
    (measure fun a => (univ.filter fun i => f a < f i).card).wf with
  | h z ih =>
    intro hx
    by_cases le : f y ≤ f z
    · have zero : directed w z y = 0 := by
        apply sum_eq_zero
        intro A _
        split
        · rename_i h
          by_contra ne
          have p := lt_of_le_of_ne (hw A) (Ne.symm ne)
          linarith [valid A p z h.1 y h.2]
        · rfl
      rw [zero]
      exact ⟨le_max_left _ _,fun _ => sub_nonpos.mpr le⟩
    have lt := lt_of_not_ge le
    obtain ⟨c,hc,minimal⟩ := exists_min_image (univ.filter fun i => f z < f i) f
      ⟨y,mem_filter.mpr ⟨mem_univ _,lt⟩⟩
    have step := (mem_filter.mp hc).2
    have next (a) (h : f z < f a) := minimal a (mem_filter.mpr ⟨mem_univ _,h⟩)
    have last := next y lt
    have ihc := ih c (show (univ.filter fun i => f c < f i).card <
        (univ.filter fun i => f z < f i).card from by
      apply card_lt_card
      refine ⟨fun i hi => mem_filter.mpr ⟨mem_univ _,step.trans (mem_filter.mp hi).2⟩,?_⟩
      exact fun h => (lt_irrefl _ (mem_filter.mp (h hc)).2)) (hx.trans step.le)
    rw [single_step w f hw valid z c y step next last,max_eq_right (sub_nonneg.mpr lt.le)]
    rw [max_eq_right (sub_nonneg.mpr last)] at ihc
    let A := univ.filter fun i => f i ≤ f z
    have e (i : X) : i ∈ A ↔ f i ≤ f z := by simp [A]
    constructor
    · apply add_le_of_le_sub_right
      suffices hi : w A ≤ f c - f z by linarith [ihc.1]
      rcases (hw A).eq_or_lt with h|p
      · rw [← h]; linarith
      exact valid A p z ((e z).mpr le_rfl) c (mt (e c).mp step.not_ge)
    · intro exactness
      have lo := exactness A ((e x).mpr hx) (mt (e y).mp lt.not_ge) (f c - f z)
        (sub_pos.mpr step) (fun i hi j hj => sub_le_sub
          (next j (lt_of_not_ge (mt (e j).mpr hj))) ((e i).mp hi))
      change _ ≤ w A + _
      linarith [ihc.2 exactness]

end SidedSplits
