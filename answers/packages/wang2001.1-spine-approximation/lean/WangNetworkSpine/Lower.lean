module

public import WangNetworkSpine.Components

set_option autoImplicit false

@[expose] public section

namespace WangNetworkSpineChallenge
noncomputable section
open Finset
open scoped Classical

variable {n m : ℕ} {M : Matrix n m} {parts : Finset (Sites m)}
  {C D R : Sites m} {x y a b z : Fin m} {i j : Fin n}
  {A B Y : Labels n}

variable {N : Network n m} {v w : Fin N.size}
  {J : Labels n} {T : Finset (Sites m)}


lemma earlier (h : Realizes N M) (p : w ∈ N.parents v) : w < v := h.2.2.2.2.1 _ _ p

lemma no_loss (h : Realizes N M) (d : (N.parents v).card = 1) (p : w ∈ N.parents v) :
    N.state w ⊆ N.state v := h.2.2.2.2.2.1 _ d _ p

lemma gain_uniq (h : Realizes N M) (a : gains N v x) (b : gains N w x) : v = w :=
  h.2.2.2.2.2.2.2.1 _ _ _ a b

lemma input_state (h : Realizes N M) (i : Fin n) :
    N.state (N.leaf i) = M.row i := h.2.2.2.2.2.2.2.2.2.1 i

lemma gain_earlier (h : Realizes N M) (e : x ∈ N.state v) :
    ∃ w ≤ v, gains N w x := by
  induction v using (wellFounded_lt (α := Fin N.size)).induction with
  | h v ih =>
    have t : v ≠ N.root := by rintro rfl; simp [h.2.2.1] at e
    by_cases u : gains N v x
    · exact ⟨v,le_rfl,u⟩
    have p : ∃ y ∈ N.parents v, x ∈ N.state y := by
      rcases h.2.2.2.1 _ t with a|a
      · obtain ⟨w,b⟩ := card_pos.mp (by omega : 0 < (N.parents v).card)
        exact ⟨w,b,by by_contra z;exact u ⟨a,e,w,b,z⟩⟩
      obtain ⟨w,b,k⟩ := h.2.2.2.2.2.2.1 _ a x
      exact ⟨w,b,k.mp e⟩
    obtain ⟨w,b,k⟩ := p
    obtain ⟨y,l,z⟩ := ih _ (earlier h b) k
    exact ⟨y,l.trans (earlier h b).le,z⟩

def retics (N : Network n m) := univ.filter (fun v => (N.parents v).card = 2)

def changed (N : Network n m) (C : Sites m) :=
  univ.filter (fun v => ∃ x ∈ C, gains N v x)

lemma changed_le (h : Realizes N M) (C : Sites m) : (changed N C).card ≤ C.card := by
  have k (v) (a : v ∈ changed N C) := (mem_filter.mp a).2
  choose f hf hg using k
  rw [← card_attach]
  apply card_le_card_of_injOn (fun x => f x.val x.property)
  · exact fun x _ => hf _ x.property
  · intro a _ b _ e
    change f a.val a.property = f b.val b.property at e
    exact Subtype.ext (gain_uniq h (hg _ a.property) (e.symm ▸ hg _ b.property))

lemma source (h : Realizes N M) (C : Sites m) (v : Fin N.size) :
    ∃ w ∈ insert N.root (changed N C ∪ retics N), N.state w ∩ C = N.state v ∩ C := by
  induction v using (wellFounded_lt (α := Fin N.size)).induction with
  | h v ih =>
    by_cases u : v ∈ insert N.root (changed N C ∪ retics N)
    · exact ⟨v,u,rfl⟩
    have ne : v ≠ N.root := fun e => u (mem_insert.mpr (.inl e))
    have d := (h.2.2.2.1 _ ne).resolve_right (fun y =>
      u (mem_insert_of_mem (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,y⟩))))
    obtain ⟨w,j⟩ := card_pos.mp (by omega : 0 < (N.parents v).card)
    obtain ⟨r,a,e⟩ := ih _ (earlier h j)
    refine ⟨r,a,e.trans ?_⟩
    ext x
    simp only [mem_inter]
    constructor
    · exact fun k => ⟨no_loss h d j k.1,k.2⟩
    · rintro ⟨z,k⟩
      exact ⟨by
        by_contra q
        exact u (mem_insert_of_mem (mem_union_left _
          (mem_filter.mpr ⟨mem_univ _,x,k,d,z,w,j,q⟩))), k⟩

/-- `lem:haplotype` Each projected state originates at a gain, a recombination, or the root. -/
theorem Proof.projected_haplotype_lower {n m : ℕ} (M : Matrix n m)
    (C : Sites m) (N : Network n m) (h : Realizes N M) :
    (projections M C).card ≤ 1 + C.card + cost N := by
  have e : projections M C ⊆ (insert N.root (changed N C ∪ retics N)).image
      (fun v => N.state v ∩ C) := by
    intro p a
    obtain ⟨i,rfl⟩ := profile_iff.mp a
    obtain ⟨v,b,u⟩ := source h C (N.leaf i)
    rw [input_state h] at u
    exact mem_image.mpr ⟨v,b,u⟩
  have k := (card_le_card e).trans (card_image_le.trans
    (card_insert_le N.root (changed N C ∪ retics N)))
  have t := card_union_le (changed N C) (retics N)
  have u := changed_le h C
  change _ ≤ 1 + C.card + (retics N).card
  omega

end
end WangNetworkSpineChallenge
