module
public import RankedDistance.Neighbors
@[expose] public noncomputable section
namespace RankedDistance
open scoped Classical
open Finset
variable {n : ℕ} {X Y : Chain n} {C D P Q : Cover n} {A B H : Cluster n} {a b c : Fin n}

theorem packed.strict_small (t : packed D) (h : ¬full D)
    (v : proper C) (w : ∀ U ∈ D, uniform C U) : D.card < C.card := by
  unfold full at h
  push Not at h
  obtain ⟨x,m⟩ := h
  obtain ⟨A,i,j⟩ := v.2 x
  have l : A ∉ D := fun k => m _ k j
  have u (U) (k : U ∈ D) : Disjoint A U := by
    apply disjoint_left.mpr
    intro y a b
    exact m U k (w U k _ i _ a _ j b)
  have p : packed (insert A D) := by
    constructor
    · intro U a V b z
      rcases mem_insert.mp a with rfl|q <;> rcases mem_insert.mp b with rfl|r
      · exact (z rfl).elim
      · exact u _ r
      · exact (u _ q).symm
      exact t.1 _ q _ r z
    intro U a
    rcases mem_insert.mp a with rfl|q
    · exact v.1.2 _ i
    exact t.2 _ q
  have b := p.small v (by
    intro U a
    rcases mem_insert.mp a with rfl|q
    · exact v.1.1.uniform i
    exact w _ q)
  rw [card_insert_of_notMem l] at b
  exact b

theorem saturated {f : Signal n} (t : proper D) (v : live C f)
    (w : ∀ U ∈ D, reads C f U) (i : H ∈ D) : uniform C H := by
  intro A a x l y r b
  obtain ⟨U,u,h⟩ := t.2 y
  obtain ⟨z,j⟩ := v _ a
  have eq := t.1.1.eq u i ((w _ u y).mp h _ a r j) ((w _ i x).mp b _ a l j)
  exact eq ▸ h

theorem uniform_upper (v : markers C) (h : ¬partition C) (s : Step C Q)
    (p : partition Q) (u : uniform C H) : uniform Q H := by
  unfold partition at h
  push Not at h
  obtain ⟨A,i,B,j,ne,e⟩ := h
  obtain ⟨x,a,b⟩ := not_disjoint_iff.mp e
  rw [right_merge v s p i j ne a b]
  exact (uniform_merge i j a b).mpr ⟨u,Iff.rfl⟩

theorem reads.lower {f : Signal n} (w : reads C f H) (s : Step P C)
    (p : partition P) : RankedDistance.uniform P H := by
  intro A i x a y b h
  apply (w y).mpr
  intro V j l
  exact (w x).mp h V j (input_constant s p j _ i y b x a l)

end RankedDistance
