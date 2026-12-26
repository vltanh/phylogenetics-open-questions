module
public import QuartetBootstrap.Sound
public import QuartetBootstrap.Inputs
public import QuartetBootstrap.Rows
import Mathlib.Tactic
@[expose] public noncomputable section
namespace QuartetBootstrap
open Finset
open scoped Classical

variable {b : Bool} {a : Datum}

theorem listed_counts (b : Bool) : (data b).map Datum.count = rows := by
  cases b <;> rfl

theorem checked (h : a ∈ data b) : a.valid b := List.all_eq_true.mp (data_valid b) a h

theorem exact_row (h : a ∈ data b) : a.Correct b := Datum.sound (checked h)

theorem cover (b : Bool) (c : Counts) (h : c ∈ countVectors) :
    ∃ a ∈ data b, a.count = c := by
  rw [← rows_exact,← listed_counts b,List.mem_toFinset,List.mem_map] at h
  exact h

theorem book {R : Type} [AddCommMonoid R] (b : Bool) (f : Counts → R)
    (g : Datum → R) (eq : ∀ a ∈ data b, f a.count = g a) :
    ∑ c ∈ countVectors, f c = ((data b).map g).sum := by
  rw [← rows_exact,List.sum_toFinset _ rows_nodup,← listed_counts b,List.map_map]
  exact congrArg List.sum (List.map_congr_left eq)

theorem totals_table (b : Bool) (s : Option Split) :
    splitWeight b s = ((data b).map fun a => if a.pick = s then a.mass else 0).sum := by
  apply book
  intro a ha
  rw [(exact_row ha).choice,(Datum.parse (checked ha)).1]

theorem mismatch (h : a ∈ data b) :
    (∃ s : Split, chosen (resampled b a.count) = some s ∧ rawBest (resampled b a.count) ≠ s)
      ↔ a.disagrees = true := by
  have ok := exact_row h
  rw [ok.choice]
  cases eq : a.pick with
  | none => simp [Datum.disagrees,eq]
  | some s =>
    have r := ok.rawBest_eq (by simp [eq])
    simp [r,Datum.disagrees,Datum.split,eq]

theorem historical_counts (corrected : Bool) :
    countVectors.card = 126 ∧
    (∑ c ∈ countVectors, multiplicity c) = 3125 ∧
    (∀ c ∈ countVectors, ∀ i,
      0 ≤ pendant (resampled corrected c)
        (selectMin (opposite (resampled corrected c))) i) ∧
    splitWeight corrected (some 0) = 0 ∧ splitWeight corrected (some 1) = 56 ∧
    splitWeight corrected (some 2) = 3068 ∧ splitWeight corrected none = 1 := by
  refine ⟨countVectors_card,sum_multiplicity,?_,?_,?_,?_,?_⟩
  · intro c hc i
    obtain ⟨a,ha,rfl⟩ := cover corrected c hc
    exact (exact_row ha).nonneg i
  all_goals rw [totals_table]; cases corrected <;> decide +kernel

theorem historical_unrestricted (corrected : Bool) :
    (inadmissibleRaw corrected).card = 7 ∧
    (∑ c ∈ inadmissibleRaw corrected, multiplicity c) = 125 ∧
    ∀ c ∈ inadmissibleRaw corrected,
      signedCentral (resampled corrected c) (rawBest (resampled corrected c)) < 0 := by
  have seq (f : Counts → ℕ) (g : Datum → ℕ) (eq : ∀ a ∈ data corrected, f a.count = g a) :
      ∑ c ∈ inadmissibleRaw corrected, f c =
        ((data corrected).map fun a => if a.disagrees then g a else 0).sum := by
    rw [inadmissibleRaw,sum_filter]
    apply book
    intro a ha
    simp only [mismatch ha,eq a ha]
  refine ⟨?_,?_,?_⟩
  · have h := seq (fun _ => 1) (fun _ => 1) (by simp)
    simp only [sum_const,smul_eq_mul,mul_one] at h
    rw [h]
    cases corrected <;> decide +kernel
  · rw [seq multiplicity Datum.mass (fun a ha => (Datum.parse (checked ha)).1.symm)]
    cases corrected <;> decide +kernel
  · intro c hc
    obtain ⟨mem,ne⟩ := mem_filter.mp hc
    obtain ⟨a,ha,rfl⟩ := cover corrected c mem
    have q := (mismatch ha).mp ne
    have ok := exact_row ha
    rw [ok.rawBest_eq (Bool.and_eq_true_iff.mp q).1]
    exact ok.negative q

end QuartetBootstrap
