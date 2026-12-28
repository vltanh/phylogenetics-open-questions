module
public import DominantTaxa.Hierarchy
@[expose] public noncomputable section
namespace DominantTaxa
open Finset Relation
open scoped Classical
variable {X Y V W B C D : Nodes} {a b c u v w x y z r s k : ℕ} {E F G : Arcs}
  {L : ℕ → ℕ} {P : Table} {H : ℕ → Prop}

variable {U : Nodes} {f : Nodes → ℕ}

theorem feasible.family (h : Dense P X) (r : ∀ C, Good P X C → Represents P X C (f C))
    (g : ∀ C ∈ siblings P X U, feasible k P C)
    (S : Finset Nodes) (l : S ⊆ siblings P X U) (A : Nodes) (d : A ⊆ X)
    (p : ∀ C ∈ S, Disjoint A C)
    (t : feasible k P (A ∪ S.image f)) : feasible k P (A ∪ S.biUnion id) := by
  induction S using Finset.induction_on generalizing A with
  | empty => simpa using t
  | @insert B S m ih =>
    have u := l (mem_insert_self _ _)
    have v := (sibling.mp u).1
    have j := r B v
    have q : S ⊆ siblings P X U := fun _ i => l (mem_insert_of_mem i)
    have e (C) (i : C ∈ S) : Disjoint B C :=
      sibling_pair h u (q i) (fun w => m (w.symm ▸ i))
    have dis : Disjoint (A ∪ S.biUnion id) B := by
      apply disjoint_left.mpr
      intro z i b
      rcases mem_union.mp i with a|a
      · exact disjoint_left.mp (p B (mem_insert_self _ _)) a b
      obtain ⟨C,c,y⟩ := mem_biUnion.mp a
      exact disjoint_left.mp (e C c) b y
    have su : (A ∪ S.biUnion id) ∪ B ⊆ X :=
      union_subset (union_subset d (biUnion_subset_iff_forall_subset.mpr fun _ i =>
        (sibling.mp (q i)).1.1.2.1)) v.1.2.1
    have f' : feasible k P (insert (f B) A ∪ S.biUnion id) := by
      apply ih q _ (insert_subset (v.1.2.1 j.1) d)
      · intro C i
        apply disjoint_left.mpr
        intro a b c
        rcases mem_insert.mp b with rfl|o
        · exact disjoint_left.mp (e _ i) j.1 c
        exact disjoint_left.mp (p C (mem_insert_of_mem i)) o c
      simpa [image_insert] using t
    rw [insert_union] at f'
    have fo := f'.expand (g _ u) dis h su v.1 j
    rw [biUnion_insert,id_eq,← union_assoc,union_right_comm]
    exact fo

theorem factor_iff {P : Table} {X : Finset ℕ} {k : ℕ} {r : Finset ℕ → ℕ}
    (hx : 2 ≤ X.card) (hd : Dense P X)
    (hr : ∀ C, Good P X C → Represents P X C (r C)) :
    feasible k P X ↔ ∀ U, Good P X U → 2 ≤ U.card → feasible k P (Reps P X U r) := by
  constructor
  · exact fun p U g _ => p.restrict (reps_sub g.1.2.1 hr)
  intro t
  suffices ∀ U, Good P X U → feasible k P U from
    this _ (full_good (card_pos.mp (by omega)) _)
  intro U
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    intro g
    by_cases n : 2 ≤ U.card
    case neg => exact .inl (by omega)
    have u (C) (i : C ∈ siblings P X U) := ih _ (sibling.mp i).2.1 (sibling.mp i).1
    have h := feasible.family hd hr u _ (Subset.refl _) ∅ (empty_subset _) (by simp)
      (by rw [empty_union];exact t U g n)
    rwa [empty_union,sibling_cover hd g.1.2.1 n] at h

theorem small_obstruction {P : Table} {X : Finset ℕ} {k w : ℕ} {r : Finset ℕ → ℕ}
    (hx : 2 ≤ X.card) (hd : Dense P X)
    (hr : ∀ C, Good P X C → Represents P X C (r C))
    (hw : ∀ U, Good P X U → (Reps P X U r).card ≤ w)
    (hno : ¬ feasible k P X) :
    ∃ Y ⊆ X, Y.card ≤ w ∧ ¬ feasible k P Y := by
  rw [factor_iff hx hd hr] at hno
  push Not at hno
  obtain ⟨U,p,_,j⟩ := hno
  exact ⟨_,reps_sub p.1.2.1 hr,hw U p,j⟩

end DominantTaxa
