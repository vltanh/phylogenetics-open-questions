module
public import DominantTaxa.Contract
@[expose] public noncomputable section
namespace DominantTaxa
open Finset Relation
open scoped Classical
variable {X Y V W B C D : Nodes} {a b c u v w x y z r s k : ℕ} {E F G : Arcs}
  {L : ℕ → ℕ} {P : Table} {H : ℕ → Prop}

variable {U : Nodes} {f : Nodes → ℕ}

theorem single_good (h : Dense P X) (i : a ∈ X) : Good P X {a} := by
  refine ⟨⟨singleton_nonempty _,singleton_subset_iff.mpr i,?_⟩,a,mem_singleton_self _,?_⟩
  · intro b j c l x s m
    simp only [mem_singleton] at j l
    subst b c
    exact (h.2.1 a i x (mem_sdiff.mp s).1 a i m).2.1 rfl
  intro b j _ _ _ _
  rw [mem_singleton.mp j]
  exact ⟨id,id⟩

theorem full_good (p : X.Nonempty) (P : Table) : Good P X X := by
  obtain ⟨a,i⟩ := p
  exact ⟨⟨⟨a,i⟩,Subset.refl _,by simp⟩,a,i,by simp⟩

theorem SN.laminar (p : SN P X C) (q : SN P X D) (h : Dense P X) :
    Disjoint C D ∨ C ⊆ D ∨ D ⊆ C := by
  by_contra! u
  obtain ⟨a,i,j⟩ := not_disjoint_iff.mp u.1
  obtain ⟨b,l,m⟩ := not_subset.mp u.2.1
  obtain ⟨c,n,o⟩ := not_subset.mp u.2.2
  have ia := p.2.1 i
  have ib := p.2.1 l
  have ic := q.2.1 n
  have ab : a ≠ b := fun v => m (v ▸ j)
  have ac : a ≠ c := fun v => o (v ▸ i)
  have bc : b ≠ c := fun v => o (v ▸ l)
  rcases h.2.2 _ ia _ ib _ ic ab ac bc with g|g|g
  · exact q.2.2 _ j _ n _ (mem_sdiff.mpr ⟨ib,m⟩) g
  · exact p.2.2 _ i _ l _ (mem_sdiff.mpr ⟨ic,o⟩) g
  exact p.2.2 _ l _ i _ (mem_sdiff.mpr ⟨ic,o⟩) g

def siblings (P : Table) (X U : Nodes) := U.powerset.filter (Child P X U)

theorem sibling : C ∈ siblings P X U ↔ Child P X U C := by
  simp only [siblings,mem_filter,mem_powerset]
  exact ⟨And.right,fun u => ⟨u.2.1.1,u⟩⟩

theorem sibling_pair (h : Dense P X) (a : C ∈ siblings P X U)
    (b : D ∈ siblings P X U) (ne : C ≠ D) : Disjoint C D := by
  obtain ⟨c,i,j⟩ := sibling.mp a
  obtain ⟨d,p,q⟩ := sibling.mp b
  rcases c.1.laminar d.1 h with u|u|u
  · exact u
  · exact (j ⟨D,d,Finset.ssubset_iff_subset_ne.mpr ⟨u,ne⟩,p⟩).elim
  exact (q ⟨C,c,Finset.ssubset_iff_subset_ne.mpr ⟨u,ne.symm⟩,i⟩).elim

theorem sibling_cover (h : Dense P X) (g : U ⊆ X) (n : 2 ≤ U.card) :
    (siblings P X U).biUnion id = U := by
  apply Subset.antisymm
  · exact biUnion_subset_iff_forall_subset.mpr fun _ i => (sibling.mp i).2.1.1
  intro x i
  let F := U.powerset.filter (fun C => x ∈ C ∧ Good P X C ∧ C ⊂ U)
  have sub : {x} ⊆ U := singleton_subset_iff.mpr i
  have b : {x} ⊂ U :=
    ⟨sub,fun y => by have := card_le_card y;rw [card_singleton] at this;omega⟩
  have l : {x} ∈ F := mem_filter.mpr ⟨mem_powerset.mpr sub,mem_singleton_self _,
    single_good h (g i),b⟩
  obtain ⟨C,u,v⟩ := exists_max_image F card ⟨_,l⟩
  obtain ⟨_,p,q,d⟩ := mem_filter.mp u
  refine mem_biUnion.mpr ⟨C,sibling.mpr ⟨q,d,?_⟩,p⟩
  rintro ⟨D,y,k,f⟩
  exact (card_lt_card k).not_ge (v D (mem_filter.mpr ⟨mem_powerset.mpr f.1,k.1 p,y,f⟩))

theorem reps_sub (u : U ⊆ X) (t : ∀ C, Good P X C → Represents P X C (f C)) :
    Reps P X U f ⊆ X := by
  intro i j
  obtain ⟨C,l,rfl⟩ := mem_image.mp j
  obtain ⟨g,p,_⟩ := sibling.mp l
  exact u (p.1 (t _ g).1)

end DominantTaxa
