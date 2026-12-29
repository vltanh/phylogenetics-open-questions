module

public import GhostTransfer.Spine

set_option autoImplicit false

@[expose] public section

namespace GhostTransfer
noncomputable section
open scoped Classical
open Finset
variable {V S : Type} [Fintype V] [DecidableEq V]
variable (I : Input V S)

namespace Sketch

variable {I} (A : Sketch I)

theorem enter_top {v : V} (h : Top I v) : A.entry v = A.base v := by
  rw [entry,A.top v h]

theorem enter_step {u v : V} (h : Retain I A.front u) (e : VEdge I u v) :
    A.entry v = .branch u := by
  rw [entry,A.previous u v e,ite_eq_left h]

theorem enter_pass {u v : V} (h : ¬ Retain I A.front u) (e : VEdge I u v) :
    A.entry v = A.entry u := by
  rw [entry,entry,A.previous u v e,ite_eq_right h,base,base,A.fixed u v e]

theorem entry_cases (v : V) :
    (A.entry v = A.base v ∧ ∃ w, Top I w ∧ VReach I w v ∧ A.front w = A.front v) ∨
    (∃ u w, A.entry v = .branch u ∧ Retain I A.front u ∧ VEdge I u w ∧
      VReach I w v ∧ A.front w = A.front v) := by
  by_cases h : Top I v
  · exact .inl ⟨A.enter_top h,v,h,.refl,rfl⟩
  have hn : v ≠ I.root := fun he => h (Or.inl he)
  have ev : VEdge I (I.parent v) v := by
    refine ⟨hn,rfl,?_⟩
    cases e : I.crossed v
    · rfl
    · exact (h (Or.inr e)).elim
  by_cases r : Retain I A.front (I.parent v)
  · exact .inr ⟨_,v,A.enter_step r ev,r,ev,.refl,rfl⟩
  have eq := A.enter_pass r ev
  have ef := A.pass _ _ r ev
  rcases entry_cases (I.parent v) with ⟨eb,w,hw,hp,ex⟩|⟨u,w,eu,hu,ew,hp,ex⟩
  · exact .inl ⟨eq.trans (eb.trans (by rw [base,base,A.fixed _ _ ev])),w,hw,hp.tail ev,ex.trans ef⟩
  · exact .inr ⟨u,w,eq.trans eu,hu,ew,hp.tail ev,ex.trans ef⟩
termination_by I.depth v
decreasing_by exact I.parent_depth v hn

theorem home {v u : V} (h : A.entry v = .branch u) :
    Retain I A.front u ∧ VReach I u v ∧ I.depth u < I.depth v := by
  rcases A.entry_cases v with ⟨hb,_⟩|⟨z,w,hz,r,e,p,_⟩
  · rw [hb,base] at h
    split at h <;> contradiction
  · rw [hz] at h
    cases h
    exact ⟨r,.head e p,(edge_depth I e).trans_le (vreache_depth I p)⟩

@[simp] theorem entry_no_hybrid (v : V) (s : S) : A.entry v ≠ .hybrid s := by
  unfold entry base
  split <;> (try split_ifs) <;> simp

@[simp] theorem entry_no_species (v : V) (s : S) : A.entry v ≠ .species s := by
  unfold entry base
  split <;> (try split_ifs) <;> simp

variable [DecidableEq S]

theorem sources_mem {x : Site A.height V S} {s : S} :
    x ∈ A.sources s ↔ ∃ v, x = A.entry v ∧ A.front v = .inr s := by
  constructor
  · intro h
    obtain ⟨l,hl,he⟩ := Finset.mem_image.mp h
    have hs := (Finset.mem_filter.mp hl).2
    exact ⟨l.val,he.symm,by rw [A.leaf l.val l.property,hs]⟩
  · rintro ⟨v,rfl,hv⟩
    obtain ⟨l,hp,hl,he⟩ := A.front_species hv
    exact mem_image.mpr ⟨l,mem_filter.mpr ⟨mem_univ _,he⟩,by rw [entry,entry,hl,base,base,A.fixed_path hp]⟩

theorem sources_pos (s : S) : 0 < (A.sources s).card := by
  obtain ⟨v,l,h⟩ := I.species_surjective s
  exact card_pos.mpr ⟨A.entry v, A.sources_mem.mpr ⟨v,rfl,by rw [A.leaf v l,h]⟩⟩

theorem aim_leaf {v : V} (h : I.event v = .leaf) :
    A.aim v = A.terminal (I.species v) := by rw [aim,A.leaf v h]

theorem aim_retained {v : V} (h : Retain I A.front v) :
    A.aim v = .branch v := by rw [aim,A.split v h]

theorem aim_eq {v w : V} (h : A.front v = A.front w) : A.aim v = A.aim w := by rw [aim,aim,h]

theorem aim_diff {v w : V} (h : A.front v ≠ A.front w) : A.aim v ≠ A.aim w := by
  unfold aim terminal
  cases e : A.front v <;> cases f : A.front w <;> simp only [e,f] at h ⊢
  all_goals (try split_ifs) <;> simp_all

@[simp] theorem aim_no_plant (v : V) : A.aim v ≠ .plant := by
  unfold aim terminal
  split <;> (try split_ifs) <;> simp

@[simp] theorem aim_no_crown (v : V) (i : Fin (A.height+1)) : A.aim v ≠ .crown i := by
  unfold aim terminal
  split <;> (try split_ifs) <;> simp

variable [Fintype S]

theorem to_branch (x : Site A.height V S) (u : V) :
    A.host.edge x (.branch u) ↔ Retain I A.front u ∧ x = A.entry u := by
  change A.wire x (.branch u) ↔ _
  constructor
  · rintro (⟨_,_,_,h⟩|⟨v,he,hv⟩|⟨s,_,_,h⟩)
    · contradiction
    · have eq : A.front v = .inl u := by
        unfold aim terminal at hv
        split at hv
        · rename_i w ew
          cases hv
          exact ew
        · split_ifs at hv
      obtain ⟨hp,hb,r⟩ := A.front_inner eq
      exact ⟨r,he.trans (by rw [entry,entry,hb,base,base,A.fixed_path hp])⟩
    · contradiction
  · rintro ⟨h,he⟩
    exact .inr (.inl ⟨u,he,(A.aim_retained h).symm⟩)

theorem to_hybrid (x : Site A.height V S) (s : S) :
    A.host.edge x (.hybrid s) ↔ 2 ≤ (A.sources s).card ∧ x ∈ A.sources s := by
  change A.wire x (.hybrid s) ↔ _
  constructor
  · rintro (⟨_,_,_,h⟩|⟨v,he,hv⟩|⟨a,_,_,h⟩)
    · contradiction
    · unfold aim terminal at hv
      split at hv
      · contradiction
      · rename_i t ht
        split at hv
        · rename_i hs
          cases hv
          exact ⟨hs,A.sources_mem.mpr ⟨v,he,ht⟩⟩
        · contradiction
    · contradiction
  · rintro ⟨h,he⟩
    obtain ⟨v,hv,e⟩ := A.sources_mem.mp he
    exact .inr (.inl ⟨v,hv,by rw [aim,e];simp [terminal,h]⟩)

theorem to_species (x : Site A.height V S) (s : S) :
    A.host.edge x (.species s) ↔ if 2 ≤ (A.sources s).card then x = .hybrid s else x ∈ A.sources s := by
  change A.wire x (.species s) ↔ _
  constructor
  · rintro (⟨_,_,_,h⟩|⟨v,he,hv⟩|⟨a,ha,he,h⟩)
    · contradiction
    · unfold aim terminal at hv
      split at hv
      · contradiction
      · rename_i t ht
        split at hv
        · contradiction
        · rename_i hs
          cases hv
          rw [ite_eq_right hs]
          exact A.sources_mem.mpr ⟨v,he,ht⟩
    · cases h
      rwa [ite_eq_left ha]
  · split
    · rename_i h
      exact fun e => .inr (.inr ⟨s,h,e,rfl⟩)
    · rename_i h
      intro he
      obtain ⟨v,hv,e⟩ := A.sources_mem.mp he
      exact .inr (.inl ⟨v,hv,by rw [aim,e];simp [terminal,h]⟩)

theorem wire_in (v : V) : A.host.edge (A.entry v) (A.aim v) := .inr (.inl ⟨v,rfl,rfl⟩)

end Sketch

end
end GhostTransfer
