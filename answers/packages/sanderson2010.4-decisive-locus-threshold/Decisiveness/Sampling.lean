import Decisiveness.Cuts
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.MeasureTheory.Measure.MeasureSpace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! A distribution-free finite-sample bound for failure of a crossing quota.
The two error sums are over unordered triples of taxa and unordered four-sets
of loci. No independence or measurability of the input events is required. -/
namespace Decisiveness

variable {X L Ω : Type*} [Fintype X] [Fintype L]
variable (inc : Ω → L → X → Prop)

def RawDeficit (r : ℕ) (U : Finset X) (w : Ω) : Prop :=
  countOn Finset.univ (fun l : L => ∀ x ∈ U, inc w l x) < r

def EmptyMeet (I : Finset L) (w : Ω) : Prop :=
  ¬ ∃ x : X, ∀ l ∈ I, inc w l x

def BadCut (r : ℕ) (w : Ω) : Prop :=
  ∃ f : X → Fin 4, Function.Surjective f ∧ countOn Finset.univ (Crosses (inc w) f) < r

omit [Fintype X] in
theorem bad_witness (r : ℕ) (w : Ω) (bad : BadCut inc r w) :
    (∃ U : Finset X, U.card = 3 ∧ RawDeficit inc r U w) ∨
    (∃ I : Finset L, I.card = 4 ∧ EmptyMeet inc I w) := by
  classical
  by_cases hh : FaceIntersection (inc w) (Fin 4)
  · left
    obtain ⟨f, hf, hsmall⟩ := bad
    choose rep hs using hf
    have hinj : Function.Injective rep := fun a b e =>
      (hs a).symm.trans ((congrArg f e).trans (hs b))
    obtain ⟨i, hdom⟩ := face_dominates (inc w) hh f rep hs
    let F : Finset (Fin 4) := Finset.univ.erase i
    refine ⟨F.image rep, ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ hinj]
      simp [F]
    · have sub : ∀ l, (∀ x ∈ F.image rep, inc w l x) → Crosses (inc w) f l := by
        intro l hl
        apply hdom l
        intro j hj
        exact hl (rep j) (Finset.mem_image_of_mem _ (by simpa [F] using hj))
      exact lt_of_le_of_lt (countOn_mono Finset.univ sub) hsmall
  · right
    unfold FaceIntersection at hh
    push_neg at hh
    obtain ⟨row, proper, empty⟩ := hh
    have hinj : Function.Injective row := by
      intro a b eq
      apply Classical.byContradiction
      intro ne
      obtain ⟨x, hx⟩ := proper a
      obtain ⟨j, hj⟩ := empty x
      by_cases ja : j = a
      · subst j
        exact hj (eq.symm ▸ hx b (Ne.symm ne))
      · exact hj (hx j ja)
    refine ⟨Finset.univ.image row, ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ hinj]
      simp
    · rintro ⟨x, hx⟩
      obtain ⟨j, hj⟩ := empty x
      exact hj (hx _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)))

open MeasureTheory
open scoped BigOperators ENNReal

theorem failure_probability_le [MeasurableSpace Ω] (μ : Measure Ω) (r : ℕ) :
    μ {w | BadCut inc r w} ≤
      (∑ U : {S : Finset X // S.card = 3}, μ {w | RawDeficit inc r U.val w}) +
      (∑ I : {S : Finset L // S.card = 4}, μ {w | EmptyMeet inc I.val w}) := by
  classical
  let A (U : {S : Finset X // S.card = 3}) := {w | RawDeficit inc r U.val w}
  let B (I : {S : Finset L // S.card = 4}) := {w | EmptyMeet inc I.val w}
  calc
    _ ≤ μ ((⋃ U, A U) ∪ (⋃ I, B I)) := by
      apply measure_mono
      intro w hw
      rcases bad_witness inc r w hw with ⟨U, hc, hd⟩ | ⟨I, hc, he⟩
      · exact Or.inl (Set.mem_iUnion.mpr ⟨⟨U, hc⟩, hd⟩)
      · exact Or.inr (Set.mem_iUnion.mpr ⟨⟨I, hc⟩, he⟩)
    _ ≤ μ (⋃ U, A U) + μ (⋃ I, B I) := measure_union_le _ _
    _ ≤ _ := add_le_add (measure_iUnion_fintype_le _ _) (measure_iUnion_fintype_le _ _)

end Decisiveness
