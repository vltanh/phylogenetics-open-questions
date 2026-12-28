module
public import OrderlySplits.Rows
@[expose] public noncomputable section
namespace OrderlySplits
open scoped Classical
open Finset

variable {α : Type*} [Fintype α] [DecidableEq α]
  {F : System α} {A B C D S T U : Finset α} {x y z : α}

variable {X Q : Finset α}

def missed (F : System α) (X Q : Finset α) (x : α) : System α :=
  univ.filter fun U => Row F X Q U ∧ x ∉ U

def depth (F : System α) (X Q : Finset α) (x : α) := (missed F X Q x).card

theorem Block.lt (b : Block F X Q) (h : cornerClosed F) (i : independent F)
    (s : Row F X Q S) (u : x ∈ S) (v : y ∉ S) : depth F X Q x < depth F X Q y := by
  apply card_lt_card
  rw [ssubset_def]
  constructor
  · intro T k
    obtain ⟨w,t,l⟩ := mem_filter.mp k
    refine mem_filter.mpr ⟨w,t,?_⟩
    rcases b.nested h i s t with g|g
    · exact (l (g u)).elim
    exact fun z => v (g z)
  intro k
  exact (mem_filter.mp (k (mem_filter.mpr ⟨mem_univ _,s,v⟩))).2.2 u

theorem depth_lt (k : depth F X Q x < depth F X Q y) :
    ∃ S, Row F X Q S ∧ x ∈ S ∧ y ∉ S := by
  have j : ¬missed F X Q y ⊆ missed F X Q x := fun l => k.not_ge (card_le_card l)
  obtain ⟨S,m,n⟩ := not_subset.mp j
  obtain ⟨w,r,l⟩ := mem_filter.mp m
  exact ⟨S,r,by_contra fun f => n (mem_filter.mpr ⟨w,r,f⟩),l⟩

theorem Block.gap (b : Block F X Q) (h : cornerClosed F) (i : independent F)
    (a : hasSide F A) (m : A ⊆ X) (u : x ∈ A) (v : z ∈ A) (w : y ∉ A)
    (k : depth F X Q x ≤ depth F X Q y) (j : depth F X Q y ≤ depth F X Q z) :
    depth F X Q x = depth F X Q z := by
  by_contra e
  obtain ⟨S,s,g,n⟩ := depth_lt ((k.trans j).lt_of_ne e)
  rcases b.classify h a m with q|q|q
  · have t := s.2.2.resolve_right (by
      intro l
      rw [l] at g
      exact (mem_sdiff.mp g).2 (q u))
    have d : ¬S ⊆ A := by
      obtain ⟨l,f⟩ := sdiff_nonempty.mpr (ssubset_def.mp b.inside).2
      exact fun r => (mem_sdiff.mp f).2 (q (r (s.2.1 f)))
    obtain ⟨_,r,l⟩ := h.combine t a ⟨x,mem_inter.mpr ⟨g,u⟩⟩ d (fun r => n (r v))
      s.1 m b.proper
    have f : Row F X Q (S \ A) := by
      refine ⟨sdiff_subset.trans s.1,?_,Or.inl r⟩
      intro p hp
      exact mem_sdiff.mpr ⟨s.2.1 hp,fun c => (mem_sdiff.mp hp).2 (q c)⟩
    have o : Row F X Q (S ∪ A) := ⟨union_subset s.1 m,s.2.1.trans subset_union_left,Or.inl l⟩
    by_cases p : y ∈ S
    · exact (b.lt h i f (mem_sdiff.mpr ⟨p,w⟩) (by simp [u])).not_ge k
    exact (b.lt h i o (mem_union_right _ v) (by simp [p,w])).not_ge j
  · exact n (s.2.1 (q v))
  exact (b.lt h i q v w).not_ge j

theorem Block.smaller (b : Block F X Q) (h : cornerClosed F) (i : independent F) (t : ℕ) :
    (X.filter fun u => depth F X Q u = t).card < X.card := by
  obtain ⟨x,m⟩ := sdiff_nonempty.mpr (ssubset_def.mp b.inside).2
  obtain ⟨y,l⟩ := b.nonempty
  have r : Row F X Q (X \ Q) := ⟨sdiff_subset,Subset.rfl,Or.inr rfl⟩
  have g := b.lt h i r m (show y ∉ X \ Q by simp [l])
  apply card_lt_card
  rw [ssubset_def]
  refine ⟨filter_subset _ _,?_⟩
  intro k
  have f := (mem_filter.mp (k (mem_sdiff.mp m).1)).2
  have d := (mem_filter.mp (k ((ssubset_def.mp b.inside).1 l))).2
  exact g.ne (f.trans d.symm)

end OrderlySplits
