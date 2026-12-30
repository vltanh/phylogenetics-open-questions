module

public import SparseBirooted.Block

@[expose] public section

namespace SparseBirooted

variable {α : Type} [DecidableEq α]

variable {L : List α} {Q : List (Quartet α)} {x y z : α}

private theorem member_facts (g : Active L Q x y) (hz : z ∉ L)
    (q : Quartet α) (hq : q ∈ block x z (ordinary L x y)) :
    q.Valid ∧ (∀ v, q.Uses v → v ∈ z :: L) ∧ q.Uses x ∧ ¬q.Uses y ∧ q.Uses z := by
  obtain ⟨ha,hb,hc,hd,hne⟩ := block_member x z _ (g.nodup.filter _) q hq
  obtain ⟨c,cx,cy⟩ := (ordinary_mem ..).mp hc
  obtain ⟨d,dx,dy⟩ := (ordinary_mem ..).mp hd
  have xz := ne_of_mem_of_not_mem g.first hz
  have yz := ne_of_mem_of_not_mem g.second hz
  have cz := ne_of_mem_of_not_mem c hz
  have dz := ne_of_mem_of_not_mem d hz
  refine ⟨?_,?_,.inl ha.symm,?_,.inr (.inl hb.symm)⟩
  · simp [Quartet.Valid,ha,hb,xz,cx.symm,dx.symm,cz.symm,dz.symm,hne]
  · intro v hv
    simp only [Quartet.Uses,ha,hb] at hv
    rcases hv with rfl|rfl|rfl|rfl <;> simp [c,d,g.first]
  · simp [Quartet.Uses,ha,hb,g.distinct.symm,yz,cy.symm,dy.symm]

private theorem block_present (g : Active L Q x y) (h : 4 ≤ L.length) :
    ∃ q, q ∈ block x z (ordinary L x y) := by
  have hn := ordinary_size L x y g.nodup g.first g.second g.distinct
  apply List.exists_mem_of_length_pos
  rw [block_length]
  exact Nat.choose_pos (by omega)

theorem augment_active (g : Active L Q x y) (hz : z ∉ L) (h : 4 ≤ L.length) :
    Active (z :: L) (block x z (ordinary L x y) ++ Q) x y := by
  refine ⟨g.distinct,List.nodup_cons.mpr ⟨hz,g.nodup⟩,List.mem_cons_of_mem _ g.first,
    List.mem_cons_of_mem _ g.second,?_,?_,?_,?_⟩
  · intro q hq
    exact (List.mem_append.mp hq).elim (fun h => (member_facts g hz q h).1) (g.valid q)
  · intro q hq v hv
    rcases List.mem_append.mp hq with ht|ht
    · exact (member_facts g hz _ ht).2.1 v hv
    · exact List.mem_cons_of_mem _ (g.listed q ht v hv)
  · intro q hq
    rcases List.mem_append.mp hq with ht|ht
    · exact .inl (member_facts g hz _ ht).2.2.1
    · exact g.covered q ht
  · intro v hv
    rcases List.mem_cons.mp hv with rfl|ht
    · obtain ⟨q,hq⟩ := block_present (z := v) g h
      exact ⟨q,List.mem_append_left _ hq,(member_facts g hz q hq).2.2.2.2⟩
    · obtain ⟨q,hq,hh⟩ := g.used v ht
      exact ⟨q,List.mem_append_right _ hq,hh⟩

/-- `lem:block` A fresh block preserves and reflects consistency. -/
theorem augment_iff (g : Active L Q x y) (hz : z ∉ L) :
    Consistent (z :: L) (block x z (ordinary L x y) ++ Q) ↔ Consistent L Q := by
  have avoid : ∀ q ∈ Q, ¬ q.Uses z := fun q hq hu => hz (g.listed q hq z hu)
  constructor
  · rintro ⟨T,hu,hl,hd⟩
    exact (unused_taxon L Q z x g.first hz avoid).mp
      ⟨T,hu,hl,fun q hq => hd q (List.mem_append_right _ hq)⟩
  · rintro ⟨T,hu,hl,hd⟩
    have hx := (hl x).mpr g.first
    have hm (v : α) : (graft x z T).Mem v ↔ v ∈ z :: L := by
      rw [graft_mem]
      simp [hl,g.first,or_comm]
    refine ⟨graft x z T,graft_unique x z T hu (by simpa [hl] using hz),hm,?_⟩
    intro q hq
    rcases List.mem_append.mp hq with ht|ht
    · obtain ⟨hv,hw,_⟩ := member_facts g hz q ht
      have mem (a : α) (ha : q.Uses a) := (hm a).mpr (hw a ha)
      refine ⟨mem _ (.inl rfl),mem _ (.inr (.inl rfl)),mem _ (.inr (.inr (.inl rfl))),
        mem _ (.inr (.inr (.inr rfl))),.inl ?_⟩
      obtain ⟨ha,hb,_⟩ := block_member x z _ (g.nodup.filter _) q ht
      rw [ha,hb]
      simp only [Quartet.Valid,ha,hb] at hv
      exact (graft_pair x z T _ _ hx hv.2.1 hv.2.2.1 hv.2.2.2.1 hv.2.2.2.2.1).1
    · exact graft_display x z T q (avoid q ht) (hd q ht)

theorem augment_nodup (g : Active L Q x y) (hz : z ∉ L) (h : Q.Nodup) :
    (block x z (ordinary L x y) ++ Q).Nodup := by
  rw [List.nodup_append]
  refine ⟨block_nodup _ _ _ (g.nodup.filter _),h,?_⟩
  rintro q hq r hr rfl
  exact hz (g.listed _ hr z (member_facts g hz q hq).2.2.2.2)

theorem augment_single (g : Active L Q x y) (hz : z ∉ L) (h : singleCover Q x y) :
    singleCover (block x z (ordinary L x y) ++ Q) x y := by
  intro q hq
  rcases List.mem_append.mp hq with ht|ht
  · obtain ⟨_,_,a,b,_⟩ := member_facts g hz _ ht
    exact ⟨.inl a,fun u => b u.2⟩
  · exact h _ ht

theorem augment_rare (g : Active L Q x y) (hz : z ∉ L) :
    occurrences y (block x z (ordinary L x y) ++ Q) = occurrences y Q := by
  unfold occurrences
  rw [List.countP_append]
  have he : occurrences y (block x z (ordinary L x y)) = 0 := List.countP_eq_zero.mpr
    (fun q hq ht => (member_facts g hz q hq).2.2.2.1 (of_decide_eq_true ht))
  unfold occurrences at he
  rw [he, zero_add]

/-- `lem:block` A fresh block makes ordinary co-occurrence complete. -/
theorem augment_complete (g : Active L Q x y) (hz : z ∉ L) (h : 4 ≤ L.length) :
    completeIncidence (z :: L) (block x z (ordinary L x y) ++ Q) x y := by
  have hit (v : α) (hmem : v ∈ L) (hx : v ≠ x) (hy : v ≠ y) :
      ∃ q ∈ block x z (ordinary L x y), q.Uses z ∧ q.Uses v := by
    have hn := ordinary_size L x y g.nodup g.first g.second g.distinct
    have hh := block_hits x z (ordinary L x y) (g.nodup.filter _) v
      ((ordinary_mem L x y v).mpr ⟨hmem,hx,hy⟩) hx (ne_of_mem_of_not_mem hmem hz)
    have hd : 0 < occurrences v (block x z (ordinary L x y)) := by omega
    obtain ⟨q,hq,hu⟩ := List.countP_pos_iff.mp hd
    exact ⟨q,hq,(member_facts g hz q hq).2.2.2.2,of_decide_eq_true hu⟩
  intro u hu v hv hne
  obtain ⟨um,ux,uy⟩ := (ordinary_mem ..).mp hu
  obtain ⟨vm,vx,vy⟩ := (ordinary_mem ..).mp hv
  refine ⟨ux,uy,vx,vy,hne,?_⟩
  rcases List.mem_cons.mp um with hu'|hu'
  · subst u
    obtain ⟨q,hq,ht⟩ := hit v ((List.mem_cons.mp vm).resolve_left hne.symm) vx vy
    exact ⟨q,List.mem_append_left _ hq,ht⟩
  rcases List.mem_cons.mp vm with hv'|hv'
  · subst v
    obtain ⟨q,hq,a,b⟩ := hit u hu' ux uy
    exact ⟨q,List.mem_append_left _ hq,b,a⟩
  obtain ⟨q,hq,ht⟩ := block_pair x z (ordinary L x y) u v
    ((ordinary_mem ..).mpr ⟨hu',ux,uy⟩) ((ordinary_mem ..).mpr ⟨hv',vx,vy⟩) hne
  exact ⟨q,List.mem_append_left _ hq,ht⟩

/-- `lem:block` The block advances the uniform incidence bound by one round. -/
theorem augment_many (g : Active L Q x y) (hz : z ∉ L) (p : Nat) (h : p+4 ≤ L.length)
    (hprev : ∀ v ∈ ordinary L x y, p.choose 2 ≤ occurrences v Q) :
    ∀ v ∈ ordinary (z :: L) x y,
      (p+1).choose 2 ≤ occurrences v (block x z (ordinary L x y) ++ Q) := by
  have hn := ordinary_size L x y g.nodup g.first g.second g.distinct
  intro v hv
  obtain ⟨hm,hx,hy⟩ := (ordinary_mem ..).mp hv
  rw [occurrences,List.countP_append]
  rcases List.mem_cons.mp hm with he|he
  · subst v
    rw [List.countP_eq_length.mpr (fun q hq => decide_eq_true (member_facts g hz q hq).2.2.2.2),
      block_length]
    exact le_trans (Nat.choose_le_choose _ (by omega)) (Nat.le_add_right ..)
  · have hv' := (ordinary_mem ..).mpr ⟨he,hx,hy⟩
    have hh := block_hits x z (ordinary L x y) (g.nodup.filter _) v hv' hx
      (ne_of_mem_of_not_mem he hz)
    specialize hprev v hv'
    unfold occurrences at hprev hh
    rw [Nat.choose_succ_succ p 1,Nat.choose_one_right, show Nat.succ 1 = 2 by rfl]
    omega

end SparseBirooted
