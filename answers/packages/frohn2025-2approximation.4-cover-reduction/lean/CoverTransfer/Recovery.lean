module
public import CoverTransfer.Paths
@[expose] public noncomputable section
namespace CoverTransfer
open Finset
open scoped Classical

theorem privateCost {V E : Type} [Fintype V] (T : Trace V E) :
    2 * (active T).card ≤ ∑ v, path false (T.word v) false := by
  have a : ∀ v ∈ active T, 2 ≤ path false (T.word v) false := by
    intro v h
    exact twoEnds _ (mem_filter.mp h).2
  calc
    _ = ∑ _v ∈ active T, (2:ℕ) := by simp [mul_comm]
    _ ≤ ∑ v ∈ active T, path false (T.word v) false := sum_le_sum a
    _ ≤ _ := sum_le_sum_of_subset (subset_univ _)

theorem missingCost {V E : Type} [Fintype E] (H : E → Finset V) (T : Trace V E)
    (h : legal H T) : 2 * (absent H T).card ≤ charge T (fun _ => true) := by
  let f (e : E) (i : Bool) := path (T.start e i) (T.route e i) true
  have a (e : E) (he : e ∈ absent H T) (i : Bool) : 1 ≤ f e i := by
    apply paid
    intro eq
    exact (mem_filter.mp he).2 _ (h e i).1 (eq ▸ (h e i).2)
  calc
    _ = ∑ _e ∈ absent H T, (2:ℕ) := by simp [mul_comm]
    _ ≤ ∑ e ∈ absent H T, (f e false + f e true) :=
      sum_le_sum fun e he => Nat.add_le_add (a e he false) (a e he true)
    _ ≤ _ := sum_le_sum_of_subset (subset_univ _)

theorem noPort {V E : Type} [Fintype E] (H : E → Finset V) (T : Trace V E)
    (e : E) (b : ∀ v ∈ H e, true ∉ T.word v) : e ∈ absent H T := by
  exact mem_filter.mpr ⟨mem_univ _,b⟩

theorem patch {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (H : E → Finset V) (T : Trace V E) (h : legal H T) :
    hits H (patched H T) ∧ 2 * (patched H T).card ≤ coverCost T := by
  constructor
  · intro e
    by_cases b : ∃ v ∈ H e, true ∈ T.word v
    · obtain ⟨v,hv,s⟩ := b
      exact ⟨v,hv,mem_union_left _ (mem_filter.mpr ⟨mem_univ _,s⟩)⟩
    push Not at b
    have g : e ∈ absent H T := noPort H T e b
    exact ⟨_,(h e false).1,mem_union_right _ (mem_image_of_mem _ g)⟩
  have r : (patched H T).card ≤ (active T).card + (absent H T).card :=
    (card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)
  unfold coverCost
  have a := privateCost T
  have b := missingCost H T h
  omega

theorem coverTrace {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (H : E → Finset V) (D : Finset V) (h : hits H D) :
    ∃ T, legal H T ∧ coverCost T = 2 * D.card := by
  choose g hg w using h
  let f (v : V) := decide (v ∈ D)
  refine ⟨constantTrace f (fun e _ => g e),legalConstant _ _ _ (fun e _ => hg e),?_⟩
  unfold coverCost
  rw [free f _ _ (by intro e i; simp [f,w]),add_zero]
  have k (v : V) : path false [f v] false = if v ∈ D then 2 else 0 := by
    by_cases a : v ∈ D <;> simp [path,f,a,flips,move]
  simp only [constantTrace,k,← sum_filter]
  simp [mul_comm]

end CoverTransfer
