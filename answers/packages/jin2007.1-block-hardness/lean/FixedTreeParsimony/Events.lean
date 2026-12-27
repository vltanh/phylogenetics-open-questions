module

public import FixedTreeParsimony.Draw
public import FixedTreeParsimony.CutDefs

set_option autoImplicit false

@[expose] public section

namespace FixedTreeParsimony

open Finset
open scoped BigOperators

noncomputable section

open scoped Classical

variable {t : Tree} {k : ℕ} {g : Augmentation} {a : Finset Arc}

theorem Wiring.indegree {V : Finset Vertex} {r : Vertex} {f : Vertex → Option ℕ}
    (s : Wiring t V a r f) {v : Vertex} (hv : v ∈ V) (hne : v ≠ r) :
    inDegree a v = 1 := by
  obtain ⟨z,hz⟩ := s.has_in hv hne
  refine card_eq_one.mpr ⟨(z,v),?_⟩
  ext d
  rw [mem_filter,mem_singleton]
  exact ⟨fun h => s.one_in h.1 hz h.2,by rintro rfl; exact ⟨hz,rfl⟩⟩

theorem prev {v : Vertex} (h : inDegree a v = 1) :
    ∃ e ∈ a, e.2 = v := by
  obtain ⟨e,he⟩ := card_eq_one.mp h
  exact ⟨e,mem_filter.mp (by rw [he]; exact mem_singleton_self _)⟩

theorem Augmentation.relax (hg : g.valid t k) : g.relaxed t k :=
  ⟨hg.1,hg.2.1,fun _ he => ⟨(hg.2.2.2.1 _ he).1,(hg.2.2.2.1 _ he).2.1⟩,hg.2.2.2.2.1⟩

theorem Augmentation.noTransfers (hg : g.relaxed t k) : g.isSwitching g.vertical := by
  obtain ⟨s⟩ := hg.1.wiring
  exact ⟨subset_union_left,fun _ hv hne => s.indegree hv hne⟩

theorem Augmentation.keep (hg : g.relaxed t k) (ha : g.isSwitching a)
    {d : Arc} (hd : d ∈ g.vertical) (h : ∀ f ∈ g.transfers, f.2 ≠ d.2) : d ∈ a := by
  obtain ⟨s⟩ := hg.1.wiring
  obtain ⟨u,hu,hne⟩ := s.points hd
  obtain ⟨e,he,he'⟩ := prev (ha.2 _ hu hne)
  rcases mem_union.mp (ha.1 he) with hv|hf
  · exact s.one_in hv hd he' ▸ he
  · exact (h _ hf he').elim

theorem Augmentation.take (hg : g.valid t k) : g.isSwitching g.takeTransfers := by
  constructor
  · exact union_subset (subset_union_right) (Subset.trans (filter_subset _ _) subset_union_left)
  intro v hv hne
  obtain ⟨s⟩ := hg.1.wiring
  by_cases h : ∃ f ∈ g.transfers, f.2 = v
  · obtain ⟨f,hf,rfl⟩ := h
    refine card_eq_one.mpr ⟨f,?_⟩
    ext e
    rw [mem_filter,mem_singleton]
    constructor
    · rintro ⟨he,h⟩
      rcases mem_union.mp he with he|he
      · by_contra hne'
        exact (hg.2.2.2.1 _ he).2.2.2.2.2.2 _ hf hne' |>.2.2.2 <| h
      · exact ((mem_filter.mp he).2 _ hf h.symm).elim
    · rintro rfl
      exact ⟨mem_union_left _ hf,rfl⟩
  · have h' : ∀ f ∈ g.transfers, f.2 ≠ v := fun f hf h' => h ⟨f,hf,h'⟩
    have hsub : g.takeTransfers.filter (fun e => e.2 = v) =
        g.vertical.filter (fun e => e.2 = v) := by
      ext e
      simp only [takeTransfers, mem_filter, mem_union]
      grind
    rw [inDegree,hsub]
    exact s.indegree hv hne

def donor := mark 0
def recv := mark 1
def event (x : ℕ) : Arc := (donor x, recv x)

theorem event_inj : Function.Injective event := by
  intro x y
  simp [event, donor,recv]

def network (d : Draw) (I : Finset ℕ) : Augmentation :=
  ⟨d.nodes.toFinset,d.top,tags,d.arcs,I.image event⟩

@[simp] theorem n_transfers (d : Draw) (I : Finset ℕ) :
    (network d I).transfers.card = I.card := card_image_of_injective _ event_inj

theorem take_arcs {d : Draw} {I : Finset ℕ} {e : Arc} :
    e ∈ (network d I).takeTransfers ↔
      (∃ i ∈ I, e = event i) ∨ e ∈ d.arcs ∧ ∀ i ∈ I, e.2 ≠ recv i := by
  simp only [Augmentation.takeTransfers,network,mem_union,mem_image,mem_filter]
  constructor
  · rintro (⟨i,hi,rfl⟩|⟨he,h⟩)
    · exact Or.inl ⟨_,hi,rfl⟩
    · exact Or.inr ⟨he,fun i hi => (h _ ⟨_,hi,rfl⟩).symm⟩
  · rintro (⟨i,hi,rfl⟩|⟨he,h⟩)
    · exact Or.inl ⟨_,hi,rfl⟩
    · exact Or.inr ⟨he,by rintro f ⟨i,hi,rfl⟩; exact (h _ hi).symm⟩

theorem network_valid {d : Draw} {I : Finset ℕ}
    (hn : d.nodes.Nodup) (hc : d.clean) (hb : I.card ≤ k)
    (hm : ∀ i ∈ I, donor i ∈ d.mids ∧ recv i ∈ d.mids)
    (clock co : Vertex → ℕ)
    (hv : ∀ e ∈ d.arcs, clock e.1 < clock e.2 ∧
      (if ∃ i ∈ I, e.2 = recv i then co e.1 = co e.2 else co e.1 < co e.2))
    (ht : ∀ i ∈ I, clock (donor i) = clock (recv i) ∧ co (donor i) = co (recv i)) :
    (network d I).valid d.erase k := by
  obtain ⟨s,_,hw⟩ := d.wired hn hc
  have aux {v} (h : v ∈ d.mids) :
      v ∈ d.nodes.toFinset ∧ v ≠ d.top ∧ inDegree d.arcs v = 1 ∧ outDegree d.arcs v = 1 := by
    obtain ⟨e,he,hv⟩ := Draw.locate.mp h
    exact s.mid_degree he (hw.symm ▸ hv)
  have hdis : Disjoint d.arcs (I.image event) := by
    apply disjoint_left.mpr
    intro e he hf
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hf
    exact (Nat.ne_of_lt (hv _ he).1) (ht _ hi).1
  have hdeg {v : Vertex} : inDegree (network d I).arcs v = 2 ↔ ∃ i ∈ I, v = recv i := by
    rw [inDegree,Augmentation.arcs,network,filter_union,card_union_of_disjoint
      (Disjoint.mono (filter_subset _ _) (filter_subset _ _) hdis)]
    by_cases h : ∃ i ∈ I, v = recv i
    · obtain ⟨i,hi,rfl⟩ := h
      have hh : ((I.image event).filter fun e => e.2 = recv i) = {event i} := by
        ext e
        simp only [mem_filter,mem_image,mem_singleton]
        constructor
        · rintro ⟨⟨j,_,rfl⟩,h⟩
          simp [event,recv] at h
          rw [h]
        · rintro rfl
          exact ⟨⟨_,hi,rfl⟩,rfl⟩
      rw [hh,card_singleton]
      exact iff_of_true (congrArg (· + 1) (aux (hm _ hi).2).2.2.1) ⟨_,hi,rfl⟩
    have hh : ((I.image event).filter fun e => e.2 = v) = ∅ := by
      apply filter_eq_empty_iff.mpr
      intro e he hv
      obtain ⟨i,hi,rfl⟩ := mem_image.mp he
      exact h ⟨_,hi,hv.symm⟩
    rw [hh,card_empty,Nat.add_zero]
    refine iff_of_false ?_ h
    intro h2
    obtain ⟨e,f,hne,hf⟩ := card_eq_two.mp h2
    have he := mem_filter.mp (show e ∈ d.arcs.filter (fun e => e.2 = v) by rw [hf]; simp)
    have hf' := mem_filter.mp (show f ∈ d.arcs.filter (fun e => e.2 = v) by rw [hf]; simp)
    exact hne (s.one_in he.1 hf'.1 (he.2.trans hf'.2.symm))
  refine ⟨s.subdivision, by rwa [n_transfers], hdis, ?_,?_,⟨clock,
    fun e he => (hv _ he).1,?_⟩,⟨co,?_⟩⟩
  · intro e he
    obtain ⟨i,hi,rfl⟩ := mem_image.mp he
    obtain ⟨hu,_,h1,h2⟩ := aux (hm _ hi).1
    obtain ⟨hw',_,h3,h4⟩ := aux (hm _ hi).2
    refine ⟨hu,hw',h1,h2,h3,h4,?_⟩
    intro f hf hne
    obtain ⟨j,_,rfl⟩ := mem_image.mp hf
    simpa [event,donor,recv] using hne
  · refine ⟨fun v => 2 * clock v + if ∃ i, v = recv i then 1 else 0,?_⟩
    intro e he
    rcases mem_union.mp he with he|he
    · have hh := (hv _ he).1
      dsimp only
      split <;> split <;> omega
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp he
      simp only [event,(ht i hi).1]
      simp [donor,recv]
  · intro e he
    obtain ⟨i,hi,rfl⟩ := mem_image.mp he
    exact (ht i hi).1
  · intro e he
    rw [if_congr hdeg rfl rfl]
    rcases mem_union.mp he with he|he
    · exact (hv _ he).2
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp he
      rw [ite_eq_left ⟨i,hi,rfl⟩]
      exact (ht i hi).2

end
end FixedTreeParsimony
