module
public import LocationMetric.Compose
import Mathlib.Tactic
@[expose] public noncomputable section
namespace LocationMetric
open Finset
open scoped ENNReal NNReal

variable {α : Type} [DecidableEq α]

namespace Join

omit [DecidableEq α] in
theorem nonempty_paths (x y : List α) : ∃ A, IsAlignment x y A := by
  induction x with
  | nil =>
    induction y with
    | nil => exact ⟨[],by simp [IsAlignment]⟩
    | cons b y ih =>
      obtain ⟨A,h⟩ := ih
      exact ⟨_,cons_ok h none (some b) (by simp)⟩
  | cons a x ih =>
    obtain ⟨A,h⟩ := ih
    exact ⟨_,cons_ok h (some a) none (by simp)⟩

omit [DecidableEq α] in
theorem finite_paths (x y : List α) : {A | IsAlignment x y A}.Finite := by
  induction hn : x.length + y.length using Nat.strong_induction_on generalizing x y with
  | ind n ih =>
    let left := {A | IsAlignment x.tail y A ∧ 0 < x.length}
    let right := {A | IsAlignment x y.tail A ∧ 0 < y.length}
    let both := {A | IsAlignment x.tail y.tail A ∧ 0 < x.length ∧ 0 < y.length}
    have l : left.Finite := by
      by_cases h : 0 < x.length
      · exact (ih _ (show x.tail.length + y.length < n by simp; omega)
          x.tail y rfl).subset (fun _ m => m.1)
      · simp [left,h]
    have r : right.Finite := by
      by_cases h : 0 < y.length
      · exact (ih _ (show x.length + y.tail.length < n by simp; omega)
          x y.tail rfl).subset (fun _ m => m.1)
      · simp [right,h]
    have b : both.Finite := by
      by_cases h : 0 < x.length
      · exact (ih _ (show x.tail.length + y.tail.length < n by simp; omega)
          x.tail y.tail rfl).subset (fun _ m => m.1)
      · simp [both,h]
    refine ((((l.image (List.cons (x.head?,none))).union
      (r.image (List.cons (none,y.head?)))).union
        (b.image (List.cons (x.head?,y.head?)))).insert []).subset ?_
    rintro (_|⟨⟨a,c⟩,A⟩) h
    · exact Set.mem_insert _ _
    obtain ⟨rfl,rfl,valid⟩ := h
    obtain ⟨live,tail⟩ := List.forall_mem_cons.mp valid
    apply Set.mem_insert_of_mem
    cases a <;> cases c
    · contradiction
    · exact .inl (.inr ⟨A,by simpa [right,IsAlignment] using tail,rfl⟩)
    · exact .inl (.inl ⟨A,by simpa [left,IsAlignment] using tail,rfl⟩)
    · exact .inr ⟨A,by simpa [both,IsAlignment] using tail,rfl⟩

end Join

theorem attain (d : Prices α) (f s : Spacing) (x y : List α) :
    ∃ A, IsAlignment x y A ∧ chargedDistance d f s x y = (staged d f s 0 A : ℝ≥0∞) := by
  classical
  have finite := Join.finite_paths x y
  obtain ⟨A,hA⟩ := Join.nonempty_paths x y
  obtain ⟨B,mem,low⟩ := exists_min_image finite.toFinset (staged d f s 0)
    ⟨A,finite.mem_toFinset.mpr hA⟩
  refine ⟨B,finite.mem_toFinset.mp mem,le_antisymm ?_ ?_⟩
  · exact sInf_le ⟨B,finite.mem_toFinset.mp mem,rfl⟩
  · apply le_sInf
    rintro _ ⟨C,hC,rfl⟩
    exact ENNReal.coe_le_coe.mpr (low C (finite.mem_toFinset.mpr hC))

end LocationMetric
