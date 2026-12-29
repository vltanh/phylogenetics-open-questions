module
public import AnchorTrees

@[expose] public section
namespace QuartetPenalty.AnchorTree
open Finset
variable {X : Type*} [Fintype X] [DecidableEq X]

/-- Vertices of the rooted tree include the root and one tip per label. -/
def completed (H : Family X) : Family X := (insert univ (H ∪ univ.image (fun x:X => {x}))).erase ∅

abbrev Vertex (H : Family X) := {A : Finset X // A∈completed H}

theorem mem_completed {H : Family X} {A : Finset X} :
    A∈completed H ↔ A.Nonempty ∧ (A=univ ∨ A∈H ∨ ∃ x, {x}=A) := by
  simp only [completed,mem_erase,mem_insert,mem_union,mem_image,mem_univ,true_and,
    ne_empty_iff_nonempty]

theorem completed_laminar {H : Family X} (lam : Laminar H) : Laminar (completed H) := by
  intro A hA B hB
  have single (x:X) (S:Finset X) : ({x}:Finset X)⊆S ∨ Disjoint {x} S := by
    by_cases hx : x∈S <;> simp [hx]
  obtain ⟨_,a⟩ := mem_completed.mp hA
  obtain ⟨_,b⟩ := mem_completed.mp hB
  rcases a with rfl|ha|⟨x,rfl⟩
  · exact Or.inr (Or.inl (subset_univ _))
  · rcases b with rfl|hb|⟨y,rfl⟩
    · exact Or.inl (subset_univ _)
    · exact lam _ ha _ hb
    · rcases single y A with sub|dis
      · exact Or.inr (Or.inl sub)
      · exact Or.inr (Or.inr dis.symm)
  · rcases single x B with sub|dis
    · exact Or.inl sub
    · exact Or.inr (Or.inr dis)

def label (H : Family X) (x:X) : Vertex H :=
  ⟨{x},mem_completed.mpr ⟨singleton_nonempty _,Or.inr (Or.inr ⟨_,rfl⟩)⟩⟩

def root (H : Family X) [Nonempty X] : Vertex H :=
  ⟨univ,mem_completed.mpr ⟨univ_nonempty,Or.inl rfl⟩⟩

private theorem ancestors_comparable {H : Family X} (lam : Laminar H) (A B C : Vertex H)
    (ab : A≤B) (ac : A≤C) : B≤C ∨ C≤B := by
  obtain ⟨x,hx⟩ := (mem_completed.mp A.property).1
  rcases completed_laminar lam B.val B.property C.val C.property with bc|cb|dis
  · exact Or.inl bc
  · exact Or.inr cb
  · exact (disjoint_left.mp dis (ab hx) (ac hx)).elim

/-- The directed edges are the immediate strict inclusions of vertex clades. -/
theorem unique_parent {H : Family X} (lam : Laminar H) [Nonempty X] (A : Vertex H)
    (nr : A≠root H) : ∃! B : Vertex H, A ⋖ B := by
  let : LocallyFiniteOrder (Vertex H) := Fintype.toLocallyFiniteOrder
  have less : A < root H := lt_of_le_of_ne (show A ≤ root H from subset_univ _) nr
  obtain ⟨B,edge,_⟩ := exists_covBy_le_of_lt less
  refine ⟨B,edge,?_⟩
  intro C next
  rcases ancestors_comparable lam A B C edge.le next.le with bc|cb
  · exact (next.eq_or_eq edge.le bc).resolve_left edge.ne.symm |>.symm
  · exact (edge.eq_or_eq next.le cb).resolve_left next.ne.symm

theorem reaches_root (H : Family X) [Nonempty X] (A : Vertex H) :
    Relation.ReflTransGen (· ⋖ ·) A (root H) := by
  let : LocallyFiniteOrder (Vertex H) := Fintype.toLocallyFiniteOrder
  exact le_iff_reflTransGen_covBy.mp (show A ≤ root H from subset_univ _)

/-- A clade is literally the set of tips reaching that vertex through parent edges. -/
theorem descendants (H : Family X) (A : Vertex H) (x:X) :
    Relation.ReflTransGen (· ⋖ ·) (label H x) A ↔ x∈A.val := by
  let : LocallyFiniteOrder (Vertex H) := Fintype.toLocallyFiniteOrder
  rw [←le_iff_reflTransGen_covBy]
  exact singleton_subset_iff

theorem labels_are_leaves (H : Family X) (x:X) : ¬∃ B:Vertex H, B ⋖ label H x := by
  rintro ⟨B,edge⟩
  have m : B.val={x} := (Finset.Nonempty.subset_singleton_iff
    (mem_completed.mp B.property).1).mp edge.le
  exact edge.ne (Subtype.ext m)

theorem internal_branches (H : Family X) (A : Vertex H) (internal : ∀x, A≠label H x) :
    ∃ B C : Vertex H, B≠C ∧ B ⋖ A ∧ C ⋖ A := by
  let : LocallyFiniteOrder (Vertex H) := Fintype.toLocallyFiniteOrder
  obtain ⟨x,hx⟩ := (mem_completed.mp A.property).1
  have small (y) (hy:y∈A.val) : label H y < A :=
    lt_of_le_of_ne (singleton_subset_iff.mpr hy) (Ne.symm (internal y))
  obtain ⟨B,_,ba⟩ := exists_le_covBy_of_lt (small x hx)
  have diff : (A.val \ B.val).Nonempty := sdiff_nonempty.mpr (fun ab => ba.ne (le_antisymm ba.le ab))
  obtain ⟨y,hy⟩ := diff
  obtain ⟨C,yC,ca⟩ := exists_le_covBy_of_lt (small y (mem_sdiff.mp hy).1)
  refine ⟨B,C,?_,ba,ca⟩
  rintro rfl
  exact (mem_sdiff.mp hy).2 (yC (mem_singleton_self _))

/-- Adding the root and pendant edges preserves every split test on four distinct leaves. -/
theorem completed_display (H : Family X) (q : Fin 4 ↪ X) :
    displays (completed H) (q 0) (q 1) (q 2) (q 3) ↔ displays H (q 0) (q 1) (q 2) (q 3) := by
  constructor
  · rintro ⟨A,hA,h⟩
    rcases (mem_completed.mp hA).2 with rfl|m|⟨x,rfl⟩
    · simp [divides] at h
    · exact ⟨A,m,h⟩
    · have ac : q 0≠q 1 := q.injective.ne (by decide)
      have bd : q 2≠q 3 := q.injective.ne (by decide)
      simp only [divides,mem_singleton] at h
      rcases h with ⟨e,f,_,_⟩|⟨_,_,e,f⟩
      · exact (ac (e.trans f.symm)).elim
      · exact (bd (e.trans f.symm)).elim
  · rintro ⟨A,hA,h⟩
    have nonempty : A.Nonempty := h.elim (fun m => ⟨_,m.1⟩) (fun m => ⟨_,m.2.2.1⟩)
    exact ⟨A,mem_completed.mpr ⟨nonempty,Or.inr (Or.inl hA)⟩,h⟩

end QuartetPenalty.AnchorTree
