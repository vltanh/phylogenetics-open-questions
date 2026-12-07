module

public import AfricanRootBackbones.TreeFacts

@[expose] public section

namespace AfricanRootBackbones

private theorem targetFreeChild_iff {α : Type} [DecidableEq α]
    (B : Finset α) (t : Tree α) (h : t.hits B = true) :
    hasTargetFreeChild B t ↔ 1 ≤ targetDepth B t := by
  cases t with
  | leaf a => simp [hasTargetFreeChild,targetDepth]
  | fork l r =>
    cases hl : l.hits B <;> cases hr : r.hits B <;>
      simp [hits_fork,hasTargetFreeChild,targetDepth,hl,hr] at h ⊢

theorem penny_pattern_iff_depth {α : Type} [DecidableEq α]
    (X B : Finset α) (t : Tree α) (hValid : t.validOn X)
    (_hSize : 2 ≤ X.card) (hTarget : B.Nonempty) (hSubset : B ⊆ X) :
    pennyPattern B t ↔ 2 ≤ targetDepth B t := by
  have hb : B ⊆ t.labels := by rw [show t.labels = X from hValid.2]; exact hSubset
  have ht := hits_of_subset (t := t) hTarget hb
  cases t with
  | leaf a => simp [pennyPattern,targetDepth]
  | fork l r =>
    cases hl : l.hits B <;> cases hr : r.hits B <;>
      simp [hits_fork,hl,hr,pennyPattern,targetDepth] at ht ⊢
    · rw [targetFreeChild_iff B r hr]; omega
    · rw [targetFreeChild_iff B l hl]; omega

theorem witness_lists_eq {α : Type} [DecidableEq α]
    (A : Finset α) (d : ℕ) (witnesses : List α) :
    witnesses ∈ witnessLists d A ↔
      witnesses.length = d ∧ witnesses.Nodup ∧ (∀ a ∈ witnesses, a ∈ A) := by
  induction d generalizing A witnesses with
  | zero => cases witnesses <;> simp [witnessLists]
  | succ d ih =>
    cases witnesses with
    | nil => simp [witnessLists]
    | cons a ws =>
      simp only [witnessLists, Finset.mem_biUnion, Finset.mem_image, List.cons.injEq]
      constructor
      · rintro ⟨b,hb,ys,hy,hba,hys⟩
        subst b
        subst ys
        obtain ⟨he,hn,hs⟩ := (ih (A.erase a) ws).mp hy
        refine ⟨by simp [he],List.nodup_cons.mpr ⟨?_,hn⟩,?_⟩
        · exact fun h => (Finset.mem_erase.mp (hs a h)).1 rfl
        · intro c hc
          rcases List.mem_cons.mp hc with rfl | hm
          · exact hb
          · exact (Finset.mem_erase.mp (hs c hm)).2
      · rintro ⟨he,hn,hs⟩
        refine ⟨a,hs a (by simp),ws,(ih (A.erase a) ws).mpr ⟨by simpa using he,hn.of_cons,?_⟩,rfl,rfl⟩
        intro c hc
        exact Finset.mem_erase.mpr ⟨fun h => (List.nodup_cons.mp hn).1 (h ▸ hc),
          hs c (List.mem_cons_of_mem a hc)⟩

private theorem separate_children {α : Type} [DecidableEq α] {off main : Tree α}
    (hn : (Tree.fork off main).leaves.Nodup) : Disjoint off.labels main.labels := by
  refine Finset.disjoint_left.mpr ?_
  have hd := (nodup_fork off main).mp hn |>.2.2
  intro a ha hb
  exact hd (by simpa using ha) (by simpa using hb)

private theorem attach_witness {α : Type} [DecidableEq α]
    (off main : Tree α) (B : Finset α) (ws : List α) (d : ℕ) (a : α)
    (ha : a ∈ off.labels) (hoff : Disjoint off.labels B)
    (hn : off.leaves.Nodup) (hdis : Disjoint off.labels main.labels)
    (hws : ws ∈ witnessLists d (main.labels \ B))
    (hshow : displaysBackbone B ws main) :
    (a::ws) ∈ witnessLists (d+1) ((off.labels ∪ main.labels) \ B) ∧
      ∃ induced, restrictTree (B ∪ (a::ws).toFinset) off = some (.leaf a) ∧
        restrictTree (B ∪ (a::ws).toFinset) main = some induced ∧
        displaysSpine B ws induced := by
  obtain ⟨hlen,hnd,hw⟩ := (witness_lists_eq _ _ _).mp hws
  have hnot : a ∉ main.labels := Finset.disjoint_left.mp hdis ha
  have hnotB : a ∉ B := Finset.disjoint_left.mp hoff ha
  let K := B ∪ (a::ws).toFinset
  have hK : off.labels ∩ K = {a} := by
    ext x
    simp only [K,Finset.mem_inter,Finset.mem_union,List.toFinset_cons,Finset.mem_insert,
      List.mem_toFinset,Finset.mem_singleton]
    constructor
    · rintro ⟨hx,hb | he | hxw⟩
      · exact False.elim (Finset.disjoint_left.mp hoff (by simpa using hx) hb)
      · exact he
      · exact False.elim (Finset.disjoint_left.mp hdis (by simpa using hx) (Finset.mem_sdiff.mp (hw x hxw)).1)
    · rintro rfl
      exact ⟨by simpa using ha,Or.inr (Or.inl rfl)⟩
  have hsmall : restrictTree K off = some (.leaf a) := by
    cases he : restrictTree K off with
    | none =>
      exact False.elim (Finset.disjoint_left.mp ((restrict_none_disjoint K off).mp he) ha (by simp [K]))
    | some u =>
      have hv := restrict_valid hn he
      rw [hK] at hv
      rw [labels_of_singleton u a hv.1 hv.2]
  have he : restrictTree K main = restrictTree (B ∪ ws.toFinset) main := by
    apply restrict_congr
    intro x hx
    have hn : x ≠ a := fun h => hnot (h ▸ hx)
    simp [K,hn]
  obtain ⟨u,hu,hs⟩ := hshow
  refine ⟨(witness_lists_eq _ _ _).mpr ⟨by simp [hlen],List.nodup_cons.mpr ⟨?_,hnd⟩,?_⟩,
    u,hsmall,he.trans hu,hs⟩
  · exact fun hh => hnot (Finset.mem_sdiff.mp (hw a hh)).1
  · intro x hx
    rcases List.mem_cons.mp hx with rfl | hh
    · exact Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ ha,hnotB⟩
    · have hx' := Finset.mem_sdiff.mp (hw x hh)
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ hx'.1,hx'.2⟩

private theorem exists_backbone {α : Type} [DecidableEq α] (B : Finset α)
    (t : Tree α) (d : ℕ) (hn : t.leaves.Nodup) (hne : B.Nonempty)
    (ht : B ⊆ t.labels) (hd : d ≤ targetDepth B t) :
    ∃ ws ∈ witnessLists d (t.labels \ B), displaysBackbone B ws t := by
  induction t generalizing d with
  | leaf a =>
    cases d with
    | zero =>
      have ha : a ∈ B := by
        obtain ⟨b,hb⟩ := hne
        have hb' : b = a := by simpa using ht hb
        exact hb' ▸ hb
      have he : B = {a} := Finset.Subset.antisymm (by simpa using ht) (Finset.singleton_subset_iff.mpr ha)
      exact ⟨[],by simp [witnessLists],.leaf a,by simp [restrictTree,ha],by simpa [displaysSpine] using he.symm⟩
    | succ d => simp [targetDepth] at hd
  | fork l r ihl ihr =>
    cases d with
    | zero =>
      cases he : restrictTree B (.fork l r) with
      | none =>
        have hm := (hits_false_iff B (.fork l r)).mpr ((restrict_none_disjoint B (.fork l r)).mp he)
        rw [hits_of_subset hne ht] at hm
        contradiction
      | some u =>
        have hv := restrict_valid hn he
        have he' : (l.fork r).labels ∩ B = B := Finset.inter_eq_right.mpr ht
        exact ⟨[],by simp [witnessLists],u,by simpa using he,by rw [displaysSpine, ← he']; exact hv.2⟩
    | succ d =>
      have hch := (nodup_fork l r).mp hn
      have hdis := separate_children hn
      cases hl : l.hits B <;> cases hr : r.hits B <;> simp [targetDepth,hl,hr] at hd
      · have hall : B ⊆ r.labels := by
          intro x hx
          have hx' := ht hx
          rw [labels_fork] at hx'
          exact (Finset.mem_union.mp hx').resolve_left (fun h =>
            Finset.disjoint_left.mp ((hits_false_iff B l).mp hl) h hx)
        obtain ⟨ws,hws,hb⟩ := ihr d hch.2.1 hall (by omega)
        obtain ⟨a,ha⟩ := labels_nonempty l
        obtain ⟨hw,u,hlo,hro,hs⟩ := attach_witness l r B ws d a ha
          ((hits_false_iff B l).mp hl) hch.1 hdis hws hb
        exact ⟨a::ws,by simpa only [labels_fork] using hw,.fork (.leaf a) u,
          by rw [restrictTree,hlo,hro],Or.inl ⟨rfl,hs⟩⟩
      · have hall : B ⊆ l.labels := by
          intro x hx
          have hx' := ht hx
          rw [labels_fork] at hx'
          exact (Finset.mem_union.mp hx').resolve_right (fun h =>
            Finset.disjoint_left.mp ((hits_false_iff B r).mp hr) h hx)
        obtain ⟨ws,hws,hb⟩ := ihl d hch.1 hall (by omega)
        obtain ⟨a,ha⟩ := labels_nonempty r
        obtain ⟨hw,u,hro,hlo,hs⟩ := attach_witness r l B ws d a ha
          ((hits_false_iff B r).mp hr) hch.2.1 hdis.symm hws hb
        exact ⟨a::ws,by simpa only [labels_fork,Finset.union_comm] using hw,.fork u (.leaf a),
          by rw [restrictTree,hlo,hro],Or.inr ⟨rfl,hs⟩⟩

private theorem spine_depth {α : Type} [DecidableEq α] (B : Finset α)
    (ws : List α) (t : Tree α) (he : B.Nonempty) (hx : ∀ a ∈ ws, a ∉ B)
    (hs : displaysSpine B ws t) : t.hits B = true ∧ targetDepth B t = ws.length := by
  induction ws generalizing t with
  | nil =>
    have heq : t.labels = B := hs
    refine ⟨hits_of_subset he heq.ge,?_⟩
    cases t with
    | leaf a => rfl
    | fork l r =>
      obtain ⟨a,ha⟩ := labels_nonempty l
      obtain ⟨b,hb⟩ := labels_nonempty r
      have hl : l.hits B = true := (hits_iff B l).mpr ⟨a,ha,by
        rw [← heq,labels_fork]; exact Finset.mem_union_left _ ha⟩
      have hr : r.hits B = true := (hits_iff B r).mpr ⟨b,hb,by
        rw [← heq,labels_fork]; exact Finset.mem_union_right _ hb⟩
      simp [targetDepth,hl,hr]
  | cons a ws ih =>
    have ha := hx a (by simp)
    have hw : ∀ x ∈ ws, x ∉ B := fun x h => hx x (List.mem_cons_of_mem a h)
    have hm : (Tree.leaf a).hits B = false := by simp [Tree.hits,Tree.leaves,ha]
    cases t with
    | leaf b => exact False.elim hs
    | fork l r =>
      rcases hs with ⟨rfl,hh⟩ | ⟨rfl,hh⟩
      · obtain ⟨hit,dept⟩ := ih r hw hh
        simp [hits_fork,hm,targetDepth,hit,dept,Nat.add_comm]
      · obtain ⟨hit,dept⟩ := ih l hw hh
        simp [hits_fork,hm,targetDepth,hit,dept,Nat.add_comm]

theorem depth_iff_backbone {α : Type} [DecidableEq α]
    (X B : Finset α) (t : Tree α) (d : ℕ) (hValid : t.validOn X)
    (_hSize : 2 ≤ X.card) (hTarget : B.Nonempty) (hSubset : B ⊆ X) :
    d ≤ targetDepth B t ↔
      ∃ witnesses ∈ witnessLists d (X \ B), displaysBackbone B witnesses t := by
  constructor
  · intro hd
    have he : t.labels = X := hValid.2
    simpa only [he] using exists_backbone B t d hValid.1 hTarget (he.symm ▸ hSubset) hd
  · rintro ⟨ws,hw,u,hu,hs⟩
    obtain ⟨hlen,_,ho⟩ := (witness_lists_eq _ _ _).mp hw
    have h := (spine_depth B ws u hTarget (fun a ha => (Finset.mem_sdiff.mp (ho a ha)).2) hs).2
    rw [hlen] at h
    rw [← h]
    exact restrict_preserves_depth_lower t Finset.subset_union_left u hu

end AfricanRootBackbones
