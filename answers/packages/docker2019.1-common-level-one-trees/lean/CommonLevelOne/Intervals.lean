module

public import CommonLevelOne.Topology

@[expose] public section

namespace CommonLevelOne

namespace Tree

variable {α : Type} [DecidableEq α]

theorem consecutive {C : Finset α} {t : Tree α} (hc : Clade C t) :
    ∃ a b c, t.leaves = a ++ b ++ c ∧ C = b.toFinset := by
  induction t with
  | leaf x =>
    refine ⟨[],[x],[],rfl,?_⟩
    simpa [Clade] using hc
  | fork l r il ir =>
    rcases hc with e | h | h
    · refine ⟨[],(fork l r).leaves,[],by simp,?_⟩
      simpa [leaves,taxa] using e
    · obtain ⟨a,b,c,eq,et⟩ := il h
      exact ⟨a,b,c ++ r.leaves,by simp [leaves,eq],et⟩
    · obtain ⟨a,b,c,eq,et⟩ := ir h
      exact ⟨l.leaves ++ a,b,c,by simp [leaves,eq],et⟩

theorem interval_key {C : Finset α} {t : Tree α} (ht : t.leaves.Nodup)
    (hc : Clade C t) :
    ∃ p : Nat, ∀ D : Finset α, D = C ↔ D.card = C.card ∧
      ∀ x ∈ D, p ≤ t.leaves.idxOf x ∧ t.leaves.idxOf x < p + C.card := by
  obtain ⟨a,b,c,eq,hb⟩ := consecutive hc
  let rank := fun x => t.leaves.idxOf x
  have nd := ht
  rw [eq] at nd
  have hab := nd.of_append_left
  have card : C.card = b.length := by rw [hb,List.toFinset_card_of_nodup hab.of_append_right]
  have encl : ∀ x ∈ C, a.length ≤ rank x ∧ rank x < a.length + C.card := by
    intro x hx
    rw [hb,List.mem_toFinset] at hx
    have ha : x ∉ a := fun h => (List.nodup_append.mp hab).2.2 x h x hx rfl
    have hlt := List.idxOf_lt_length_of_mem hx
    unfold rank
    rw [eq,List.idxOf_append_of_mem (List.mem_append_right _ hx),
        List.idxOf_append_of_notMem ha,card]
    omega
  have bounds : C.image rank = Finset.Ico a.length (a.length + C.card) := by
    apply Finset.eq_of_subset_of_card_le
    · intro i hi
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hi
      exact Finset.mem_Ico.mpr (encl x hx)
    · have inj : Set.InjOn rank C := by
        intro x hx y _ he
        exact (List.idxOf_inj ((mem_taxa t x).mp ((clade_bounds hc).2 hx))).mp he
      rw [Nat.card_Ico,Finset.card_image_of_injOn inj]
      omega
  refine ⟨a.length,fun D => ⟨fun h => h.symm ▸ ⟨rfl,encl⟩,?_⟩⟩
  rintro ⟨hcard,hd⟩
  apply Finset.eq_of_subset_of_card_le _ hcard.ge
  intro x hx
  have hmem : rank x ∈ C.image rank := by rw [bounds]; exact Finset.mem_Ico.mpr (hd x hx)
  obtain ⟨y,hy,he⟩ := Finset.mem_image.mp hmem
  have ey := (List.idxOf_inj ((mem_taxa t y).mp ((clade_bounds hc).2 hy))).mp he
  exact ey ▸ hy

end Tree

end CommonLevelOne
