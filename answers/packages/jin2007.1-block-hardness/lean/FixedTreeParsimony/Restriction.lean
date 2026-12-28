module

public import FixedTreeParsimony.Resolve

set_option autoImplicit false

@[expose] public section

namespace FixedTreeParsimony

open Finset
open scoped BigOperators

noncomputable section

open scoped Classical

variable {n k : ℕ} {data : Alignment} {t : Tree} {g : Augmentation} {a : Finset Arc}

theorem coded_parcel (h : CodedTreeScoreAtMost t data k) :
    ∃ p : Parcel (row data), p.shape = t ∧ p.cost ≤ k := by
  obtain ⟨s,hs,hk⟩ := realizes_iff.mp h
  let p : Parcel (row data) := ⟨t,fun u => s (Sum.inl u),
    fun u hu => hs _ (mem_image_of_mem _ hu)⟩
  unfold energy at hk
  rw [sum_image] at hk
  · exact ⟨p,rfl,hk⟩
  · rintro ⟨u,v⟩ _ ⟨a,b⟩ _
    simp

theorem tree_stable {Q : Address → Prop} (h : Resolve.Stable (treeArcs t) Q)
    {u : Address} (hu : u ∈ addresses t) : Q [] ↔ Q u := by
  induction u using List.reverseRecOn with
  | nil => rfl
  | append_singleton u b ih =>
    obtain ⟨p,hp⟩ := has_parent hu (by simp)
    obtain ⟨c,hc⟩ := (edge_spec hp).2.2
    have he : u = p := by simpa using congrArg List.dropLast hc
    subst p
    exact (ih (edge_spec hp).1).trans (h _ hp)

theorem anchored_parcel (hn : 0 < n) (h : TreeDecision n data k) :
    ∃ p : Parcel (row data), onTaxa p.shape n ∧ p.near (row data 0) ≤ k := by
  obtain ⟨t,ht,hs⟩ := h
  obtain ⟨p,rfl,hc⟩ := coded_parcel hs
  have hrow (x) (hx : x < n) : ∃ u ∈ addresses p.shape, p.σ u = row data x := by
    obtain ⟨u,hu,hx⟩ := label_exists (t := p.shape) (x := x) (by
      rw [←List.mem_toFinset,ht.2,mem_range]; exact hx)
    exact ⟨u,hu,p.known u hu _ hx⟩
  obtain ⟨v,hv,h0⟩ := hrow 0 hn
  obtain ⟨q,hq,hk⟩ := Resolve.resolve (R := row data) (treeArcs p.shape) p.σ v hn (by
    intro x hx
    obtain ⟨u,hu,hx⟩ := hrow _ hx
    exact ⟨u,hx, fun _ h => (tree_stable h hu).mp ∘ (tree_stable h hv).mpr⟩)
  rw [h0] at hk
  exact ⟨q,hq,hk.trans hc⟩

theorem reaches (hg : g.relaxed t k) (ha : g.isSwitching a)
    {Q : Vertex → Prop} (h : Resolve.Stable a Q)
    {v : Vertex} (hv : v ∈ g.vertices) : Q g.root ↔ Q v := by
  obtain ⟨rank,hr⟩ := hg.2.2.2
  obtain ⟨s⟩ := hg.1.wiring
  induction v using WellFounded.induction (measure rank).wf with
  | h v ih =>
    by_cases hm : v = g.root
    · rw [hm]
    obtain ⟨e,he,rfl⟩ := prev (ha.2 _ hv hm)
    have hu : e.1 ∈ g.vertices := by
      rcases mem_union.mp (ha.1 he) with he|he
      · exact (s.points he).1
      · exact (hg.2.2.1 _ he).1
    exact (ih _ (hr _ (ha.1 he)) hu).trans (h _ he)

theorem switching_lower {B : ℕ} (hn : 0 < n)
    (hx : ∀ x < n, x ∈ leafLabels t) (hg : g.valid t B) (ha : g.isSwitching a)
    (hf : FitsBlock a g.vertices g.labels (pad n data) k) :
    TreeDecision n data k := by
  obtain ⟨s⟩ := hg.1.wiring
  obtain ⟨σ,hσ,hk⟩ := pad_iff.mp hf
  obtain ⟨p,hp,hc⟩ := Resolve.resolve (R := row data) a σ g.root hn (by
    intro x h
    obtain ⟨u,hu,hx⟩ := label_exists (hx x h)
    obtain ⟨hv,hl⟩ := s.node _ hu
    have hh := hσ _ hv x (hl.trans hx)
    rw [padRow,ite_eq_left h] at hh
    exact ⟨_,hh,fun _ hs => (reaches (Augmentation.relax hg) ha hs hv).mp⟩)
  exact ⟨p.shape,hp,p.coded ((Nat.le_add_right _ _).trans (hc.trans hk))⟩

theorem side_mem {x : ℕ} : x ∈ sideTaxa n ↔ 0 < x ∧ x < n := by
  simp [sideTaxa]
  constructor
  · rintro ⟨u,hu,rfl⟩
    omega
  · intro h
    exact ⟨x-1,by omega,by omega⟩

theorem cater_labels (x : ℕ) (hx : x < n) : x ∈ leafLabels (paddedCaterpillar n) := by
  have h : x = 0 ∨ x ∈ sideTaxa n := by rw [side_mem]; omega
  unfold paddedCaterpillar
  generalize sideTaxa n = xs at *
  induction xs with
  | nil => simpa [leafLabels] using h
  | cons y ys ih =>
    simp only [List.mem_cons] at h
    simp only [List.foldr_cons,leafLabels,List.mem_append,List.mem_singleton]
    exact h.elim (fun h => Or.inr (ih (Or.inl h))) (fun h => h.elim
      (fun h => Or.inl (Or.inl h)) (fun h => Or.inr (ih (Or.inr h))))

theorem addressed_label {u : Address} {x : ℕ} (h : treeLabel t u = some x) :
    x ∈ leafLabels t := by
  induction t generalizing u with
  | leaf y => cases u <;> simp [treeLabel] at h; simp [leafLabels,h]
  | fork l r ih ir =>
    cases u with
    | nil => simp at h
    | cons b u =>
      cases b
      · exact List.mem_append_left _ (ih h)
      · exact List.mem_append_right _ (ir h)

theorem pad_parcel (p : Parcel (row data)) (hp : onTaxa p.shape n) :
    ∃ q : Parcel (padRow n (row data)), q.shape = addDummyBackbone n p.shape ∧
      q.cost ≤ p.near (row data 0) := by
  let R := padRow n (row data)
  let s := row data 0
  let p' : Parcel R := ⟨p.shape,p.σ,fun u hu x h => by
    have hx : x < n := by
      have hm := List.mem_toFinset.mpr (addressed_label h)
      rwa [hp.2,mem_range] at hm
    exact (p.known u hu x h).trans (by simp [R,padRow,hx])⟩
  let g := fun x (r : Parcel R) => Parcel.fork s (Parcel.tip R (paddedTaxon n x)) r
  have build (l : List ℕ) (hl : ∀ x ∈ l, 0 < x) :
      (l.foldr g p').shape =
        l.foldr (fun x r => .fork (.leaf (paddedTaxon n x)) r) p.shape ∧
      (l.foldr g p').near s = p.near s := by
    induction l with
    | nil => exact ⟨rfl,rfl⟩
    | cons x l ih =>
      obtain ⟨hs,hc⟩ := ih (fun _ h => hl _ (List.mem_cons_of_mem _ h))
      have hx := hl _ (List.mem_cons_self ..)
      have he : R (paddedTaxon n x) = s := by
        exact ite_eq_right (by unfold paddedTaxon; omega)
      constructor
      · exact congrArg (Tree.fork (.leaf (paddedTaxon n x))) hs
      · rw [List.foldr_cons,←hc]
        simp only [g,Parcel.near,Parcel.fork_cost,Parcel.fork_top,Parcel.tip_cost,Parcel.tip_top,
          he,ham_self,add_zero,zero_add]
  obtain ⟨hs,hc⟩ := build (sideTaxa n) (fun _ h => (side_mem.mp h).1)
  exact ⟨_,hs,(Nat.le_add_right _ _).trans hc.le⟩

theorem Wiring.clone {V : Finset Vertex} {v : Vertex} {lab : Vertex → Option ℕ}
    (s : Wiring t V a v lab) :
    ∃ orig : Vertex → Address,
      (∀ u ∈ addresses t, orig (s.atV u) = u) ∧
      ∀ e ∈ treeArcs t, ∀ z ∈ s.w e, orig z = e.1 := by
  have pick (z : Vertex) : ∃ u : Address,
      (∀ w ∈ addresses t, s.atV w = z → u = w) ∧
      ∀ e ∈ treeArcs t, z ∈ s.w e → u = e.1 := by
    by_cases hm : ∃ e ∈ treeArcs t, z ∈ s.w e
    · obtain ⟨e,he,hz⟩ := hm
      exact ⟨e.1,fun w hw h => ((s.mid _ he _ hz).2.2 _ hw h).elim,
        fun f hf hv => congrArg Prod.fst (s.unique _ he _ hf _ hz hv)⟩
    have he (e) (h : e ∈ treeArcs t) : z ∉ s.w e := fun hz => hm ⟨_,h,hz⟩
    by_cases hn : ∃ u ∈ addresses t, s.atV u = z
    · obtain ⟨u,hu,rfl⟩ := hn
      exact ⟨u,fun _ hw h => s.inj hu hw h.symm,fun _ h hv => (he _ h hv).elim⟩
    exact ⟨[],fun _ h hx => (hn ⟨_,h,hx⟩).elim,fun _ h hv => (he _ h hv).elim⟩
  choose orig ho using pick
  exact ⟨orig,fun _ h => (ho _).1 _ h rfl,fun _ h v hv => (ho v).2 _ h hv⟩

theorem Wiring.transport {ι : Type} [Fintype ι] {V : Finset Vertex}
    {v : Vertex} {lab : Vertex → Option ℕ} {R : ℕ → Word ι}
    (p : Parcel R) (s : Wiring p.shape V a v lab) (hk : p.cost ≤ k) :
    Realizes a V lab R k := by
  obtain ⟨orig,ho,hm⟩ := s.clone
  let σ := fun z => p.σ (orig z)
  refine ⟨σ, ?_, le_trans ?_ hk⟩
  · intro z hz x hx
    rcases s.cover _ hz with ⟨u,hu,rfl⟩|⟨e,he,hz⟩
    · unfold σ
      rw [ho _ hu]
      exact p.known _ hu _ ((s.node _ hu).2.symm.trans hx)
    · simp [(s.mid _ he _ hz).2.1] at hx
  rw [by_site]
  unfold Parcel.cost energy price ham
  rw [sum_comm]
  apply sum_le_sum
  intro i _
  rw [sum_boole,Nat.cast_id]
  let f := fun d : Arc => (orig d.1,orig d.2)
  have aux {d} (h : d ∈ a.filter (fun e => σ e.1 i ≠ σ e.2 i)) :
      f d ∈ treeArcs p.shape ∧ d.2 = s.atV (f d).2 := by
    obtain ⟨hd,h⟩ := mem_filter.mp h
    obtain ⟨e,he,hd⟩ := (s.arcs _).mp hd
    have h1 : orig d.1 = e.1 := by
      rcases List.mem_cons.mp (line_source hd) with h|h
      · exact h.symm ▸ ho _ (edge_spec he).1
      · exact hm _ he _ h
    rcases List.mem_append.mp (line_nodes hd).2 with h'|h'
    · exact (h (by simp [σ,h1,hm _ he _ h'])).elim
    have h2 := List.mem_singleton.mp h'
    have hf : f d = e :=
      Prod.ext h1 (by change orig d.2 = e.2; rw [h2,ho _ (edge_spec he).2.1])
    exact hf.symm ▸ And.intro he h2
  apply card_le_card_of_injOn f
  · intro d hd
    exact mem_filter.mpr ⟨(aux hd).1,(mem_filter.mp hd).2⟩
  · intro d hd e he h
    exact s.one_in (mem_filter.mp hd).1 (mem_filter.mp he).1
      ((aux hd).2.trans (by rw [h]; exact (aux he).2.symm))

theorem dummy_upper {B : ℕ} (p : Parcel (row data)) (hp : onTaxa p.shape n)
    (hc : p.near (row data 0) ≤ k) (hg : g.valid (paddedCaterpillar n) B)
    (ha : g.isSwitching a)
    (hs : Subdivision (addDummyBackbone n p.shape) g.vertices a g.root g.labels) :
    AugmentationDecision (paddedCaterpillar n) B (pad n data) k := by
  obtain ⟨q,hq,hk⟩ := pad_parcel p hp
  rw [←hq] at hs
  obtain ⟨s⟩ := hs.wiring
  exact ⟨g,hg,a,ha,pad_iff.mpr (s.transport q (hk.trans hc))⟩

end
end FixedTreeParsimony
