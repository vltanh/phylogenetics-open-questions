module
public import DominantTaxa.Greedy
@[expose] public noncomputable section
namespace DominantTaxa
open Finset Relation
open scoped Classical
variable {X Y V W B C D : Nodes} {a b c u v w x y z r s k : ℕ} {E F G : Arcs}
  {L : ℕ → ℕ} {P : Table} {H : ℕ → Prop}

variable {U : Nodes} {f : Nodes → ℕ}

theorem Width.family (h : Dense P X) (r : ∀ C, Good P X C → Represents P X C (f C))
    (g : ∀ C ∈ siblings P X U, Width P w C)
    (S : Finset Nodes) (l : S ⊆ siblings P X U) (A : Nodes) (d : A ⊆ X)
    (p : ∀ C ∈ S, Disjoint A C)
    (t : Width P w (A ∪ S.image f)) : Width P w (A ∪ S.biUnion id) := by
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
    have f' : Width P w (insert (f B) A ∪ S.biUnion id) := by
      apply ih q _ (insert_subset (v.1.2.1 j.1) d)
      · intro C i
        apply disjoint_left.mpr
        intro a b c
        rcases mem_insert.mp b with rfl|o
        · exact disjoint_left.mp (e _ i) j.1 c
        exact disjoint_left.mp (p C (mem_insert_of_mem i)) o c
      simpa [image_insert] using t
    rw [insert_union] at f'
    have z : B ⊆ (A ∪ S.biUnion id) ∪ B := subset_union_right
    have fo : Width P w ((A ∪ S.biUnion id) ∪ B) := by
      apply Width.split (v.1.cut su z) (j.cut su) (g _ u)
      have e : ((A ∪ S.biUnion id) ∪ B) \ B = A ∪ S.biUnion id := by
        ext y
        simp only [mem_sdiff,mem_union]
        have k : y ∈ A ∪ S.biUnion id → y ∉ B := fun d => disjoint_left.mp dis d
        grind
      rwa [quotientSet,e]
    rw [biUnion_insert,id_eq,← union_assoc,union_right_comm]
    exact fo


theorem static_width {P : Table} {X : Nodes} {w : ℕ} {r : Nodes → ℕ}
    (hx : 2 ≤ X.card) (hd : Dense P X)
    (hr : ∀ C, Good P X C → Represents P X C (r C))
    (hw : ∀ U, Good P X U → (Reps P X U r).card ≤ w) :
    Width P w X := by
  have full := full_good (X := X) (card_pos.mp (by omega)) P
  have pos : 1 ≤ w := by
    have init := full.1.1
    rw [← sibling_cover hd (Subset.refl _) hx] at init
    obtain ⟨a,i⟩ := init
    obtain ⟨B,j,_⟩ := mem_biUnion.mp i
    have x : r B ∈ Reps P X X r := mem_image_of_mem r j
    exact le_trans (card_pos.mpr ⟨_,x⟩) (hw X full)
  suffices ∀ U, Good P X U → Width P w U from this _ full
  intro U
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    intro g
    by_cases n : 2 ≤ U.card
    case neg => exact .leaf (by omega)
    have u (C) (i : C ∈ siblings P X U) := ih _ (sibling.mp i).2.1 (sibling.mp i).1
    have h := Width.family hd hr u _ (Subset.refl _) ∅ (empty_subset _) (by simp)
      (by rw [empty_union];exact .leaf (hw U g))
    rwa [empty_union,sibling_cover hd g.1.2.1 n] at h

theorem irreducible_width {P : Table} {X : Nodes} {w : ℕ}
    (t : ∀ C, SN P X C → C = X ∨ C.card = 1) (g : Width P w X) : X.card ≤ w := by
  induction g with
  | leaf e => exact e
  | @split X C c v p _ _ l r =>
    rcases t C v with e|e
    · subst C
      exact l t
    obtain ⟨a,y⟩ := card_eq_one.mp e
    have ac : c = a := mem_singleton.mp (y ▸ p.1)
    have i := v.2.1 p.1
    have u : quotientSet X C c = X := by
      rw [quotientSet,y,← ac]
      ext x
      simp only [mem_insert,mem_sdiff,mem_singleton]
      grind
    rw [u] at r
    exact r t

end DominantTaxa
