module

public import CasterGTR.Blocks

/-! # Multiplicity on a communicating class -/

@[expose] public noncomputable section

open CasterGTR.Repeated Phylogenetics Finset Relation

namespace CasterGTR

variable {α : Type*} [Fintype α] {Q : Matrix α α ℝ} {π : α → ℝ}
  {a : α} {D : Finset α}

/-- Restrict the generator to the states indexed by D. -/
def restriction (Q : Matrix α α ℝ) (D : Finset α) : Matrix D D ℝ :=
  Q.submatrix Subtype.val Subtype.val

omit [Fintype α] in
theorem reverse_reach (hπ : ∀ i, 0 < π i) (hr : IsReversible π Q) {x y : α}
    (h : Reach Q x y) : Reach Q y x := by
  unfold Reach at *
  induction h with
  | refl => exact ReflTransGen.refl
  | @tail i j _ hij ih =>
    have hp : 0 < π j * Q j i := (hr i j) ▸ mul_pos (hπ i) hij
    exact ReflTransGen.trans (ReflTransGen.single ((mul_pos_iff_of_pos_left (hπ j)).mp hp)) ih

theorem outside_zero (hQ : IsRateMatrix Q) (hc : ∀ x, x ∈ D ↔ Reach Q a x)
    {x y : α} (hx : x ∈ D) (hy : y ∉ D) : Q x y = 0 := by
  have hn : x ≠ y := fun h => hy (h ▸ hx)
  exact le_antisymm (le_of_not_gt fun h => hy ((hc y).mpr
    (ReflTransGen.tail ((hc x).mp hx) h))) (hQ.nonneg x y hn)

private theorem sum_on_class (hQ : IsRateMatrix Q) (hc : ∀ x, x ∈ D ↔ Reach Q a x)
    (x : D) (f : α → ℝ) :
    (∑ y, restriction Q D x y * f y) = ∑ y, Q x y * f y := by
  have h := sum_subtype D (F := inferInstanceAs (Fintype D)) (p := fun y => y ∈ D) (fun _ => Iff.rfl) (fun y => Q x y * f y)
  exact h.symm.trans (sum_subset (subset_univ D) (fun y _ hy => by
    rw [outside_zero hQ hc x.property hy, zero_mul]))

private theorem restrict_mode (hQ : IsRateMatrix Q) (hc : ∀ x, x ∈ D ↔ Reach Q a x)
    {k : ℝ} {f : α → ℝ} (hf : Mode Q k f) :
    Mode (restriction Q D) k (fun x => f x) :=
  fun x => (sum_on_class hQ hc x f).trans (hf x)

variable [DecidableEq α]

private def extend (f : D → ℝ) (x : α) := if h : x ∈ D then f ⟨x,h⟩ else 0

private theorem extend_mode (hπ : ∀ i, 0 < π i) (hQ : IsRateMatrix Q)
    (hr : IsReversible π Q) (hc : ∀ x, x ∈ D ↔ Reach Q a x)
    {k : ℝ} {f : D → ℝ} (hf : Mode (restriction Q D) k f) :
    Mode Q k (extend f) := by
  intro x
  by_cases hx : x ∈ D
  · rw [← sum_on_class hQ hc ⟨x,hx⟩]
    have he (y : D) : extend f y = f y := dite_eq_left y.property
    simp_rw [he, show extend f x = f ⟨x,hx⟩ from dite_eq_left hx]
    exact hf _
  rw [show extend f x = 0 from dite_eq_right hx, mul_zero]
  refine sum_eq_zero fun y _ => ?_
  by_cases hy : y ∈ D
  · have he := hr x y
    rw [outside_zero hQ hc hy hx, mul_zero] at he
    rw [(mul_eq_zero.mp he).resolve_left (hπ x).ne', zero_mul]
  rw [show extend f y = 0 from dite_eq_right hy, mul_zero]

/-- Equal eigenvalues from separate classes do not suffice. The two
eigenfunctions must remain independent within one class. Paper `lem:minor`. -/
theorem visible_iff_class (hπ : ∀ i, 0 < π i) (hQ : IsRateMatrix Q)
    (hr : IsReversible π Q) :
    VisibleRate Q ↔ ∃ (a : α) (D : Finset α), (∀ x, x ∈ D ↔ Reach Q a x) ∧
      RepeatedRate (restriction Q D) := by
  constructor
  · rintro ⟨k,f,g,hf,hg,i,j,hij,hm⟩
    classical
    let D := univ.filter (Reach Q i)
    have hc (x : α) : x ∈ D ↔ Reach Q i x := by simp [D]
    refine ⟨i,D,hc,k,_,_,restrict_mode hQ hc hf,restrict_mode hQ hc hg,?_⟩
    exact independent_of_minor (i := ⟨i,(hc i).mpr ReflTransGen.refl⟩)
      (j := ⟨j,(hc j).mpr hij⟩) hm
  rintro ⟨a,D,hc,k,f,g,hf,hg,hi⟩
  obtain ⟨i,j,hm⟩ := minor_ne_zero hi
  refine ⟨k,_,_,extend_mode hπ hQ hr hc hf,extend_mode hπ hQ hr hc hg,i,j,
    ReflTransGen.trans (reverse_reach hπ hr ((hc i).mp i.property)) ((hc j).mp j.property),?_⟩
  have he (y : D) (w : D → ℝ) : extend w y = w y := dite_eq_left y.property
  simpa only [he] using hm

end CasterGTR
