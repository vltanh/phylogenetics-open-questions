module
public import DominantTaxa.Rename
@[expose] public noncomputable section
namespace DominantTaxa
open Finset Relation
open scoped Classical
variable {X Y V W B C D : Nodes} {a b c u v w x y z r s k : ℕ} {E F G : Arcs}
  {L : ℕ → ℕ} {P : Table} {H : ℕ → Prop}

theorem pivot_other (h : x ∈ quotientSet X C c) (l : x ≠ c) : x ∈ X \ C :=
  (mem_insert.mp h).resolve_left l

theorem replace_inside (i : x ∈ C) : replaceLabel C y x = y := by simp [replaceLabel,i]
theorem replace_out (i : x ∈ X \ C) : replaceLabel C y x = x := by
  simp [replaceLabel,(mem_sdiff.mp i).2]

theorem replace_mem (h : x ∈ quotientSet X C c) (i : c ∈ C) (y : ℕ) :
    replaceLabel C y x ∈ quotientSet X C y := by
  rcases mem_insert.mp h with rfl|g
  · rw [replace_inside i]
    exact mem_insert_self _ _
  rw [replace_out g]
  exact mem_insert_of_mem g

theorem replace_twice (h : x ∈ quotientSet X C c) (i : c ∈ C) (j : y ∈ C) :
    replaceLabel C c (replaceLabel C y x) = x := by
  rcases mem_insert.mp h with rfl|g
  · rw [replace_inside i,replace_inside j]
  rw [replace_out g,replace_out g]

theorem swap_observation (h : Dense P X) (u : C ⊆ X) (p : Represents P X C c)
    (q : Represents P X C r) (i : a ∈ quotientSet X C c)
    (j : b ∈ quotientSet X C c) (l : x ∈ quotientSet X C c) (s : P a b x) :
    P (replaceLabel C r a) (replaceLabel C r b) (replaceLabel C r x) := by
  have m := quotient_sub u p.1
  obtain ⟨ab,ax,bx⟩ := h.2.1 _ (m i) _ (m j) _ (m l) s
  by_cases e : a = c
  · subst a
    have z := pivot_other j (Ne.symm ab)
    have w := pivot_other l (Ne.symm ax)
    rw [replace_inside p.1,replace_out z,replace_out w]
    exact (q.2 _ p.1 _ z _ w).1 s
  have y := pivot_other i e
  rw [replace_out y]
  by_cases d : b = c
  · subst b
    have z := pivot_other l (Ne.symm bx)
    rw [replace_inside p.1,replace_out z,h.1 _ (m i) _ (u q.1) _ (m l)]
    exact (q.2 _ p.1 _ y _ z).1 ((h.1 _ (m i) _ (m j) _ (m l)).mp s)
  have z := pivot_other j d
  rw [replace_out z]
  rcases mem_insert.mp l with rfl|t
  · rw [replace_inside p.1]
    exact (q.2 _ p.1 _ y _ z).2 s
  rwa [replace_out t]

theorem Width.exchange (t : Width P w (quotientSet X C c)) (h : Dense P X)
    (u : C ⊆ X) (p : Represents P X C c) (q : Represents P X C r) :
    Width P w (quotientSet X C r) := by
  have iso : faithful P (quotientSet X C c) (replaceLabel C r) := by
    constructor
    · intro a i b j e
      have y := congrArg (replaceLabel C c) e
      rwa [replace_twice i p.1 q.1,replace_twice j p.1 q.1] at y
    intro a i b j x l
    refine ⟨?_,swap_observation h u p q i j l⟩
    intro g
    have y := swap_observation h u q p (replace_mem i p.1 r) (replace_mem j p.1 r)
      (replace_mem l p.1 r) g
    rwa [replace_twice i p.1 q.1,replace_twice j p.1 q.1,replace_twice l p.1 q.1] at y
  have e : (quotientSet X C c).image (replaceLabel C r) = quotientSet X C r := by
    ext x
    constructor
    · intro m
      obtain ⟨a,i,rfl⟩ := mem_image.mp m
      exact replace_mem i p.1 r
    intro g
    exact mem_image.mpr ⟨_,replace_mem g q.1 c,replace_twice g q.1 p.1⟩
  rw [← e]
  exact t.rename iso

end DominantTaxa
