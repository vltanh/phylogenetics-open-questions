module

public import MasnHardness.Network

set_option autoImplicit false

@[expose] public section

namespace MasnHardnessChallenge
noncomputable section
open Finset
open scoped Classical

variable {V W α β : Type} [DecidableEq V] [DecidableEq W]
  {N : Network V α} {u v w : V} {i j : ℕ} {a : α}
  {g : α → β}

def code (N : Network V α) (v : V) :=
  if h : v ∈ N.vertices then ((equivFin N.vertices) ⟨v,h⟩).val else 0

def decode (N : Network V α) (i : ℕ) :=
  if h : i < N.vertices.card then ((equivFin N.vertices).symm ⟨i,h⟩).val else N.root

lemma decode_code (h : u ∈ N.vertices) : decode N (code N u) = u := by
  simp [code,h,decode]

lemma code_inj (N : Network V α) : Set.InjOn (code N) (↑N.vertices : Set V) := by
  intro x hx y hy h
  exact (decode_code hx).symm.trans ((congrArg (decode N) h).trans (decode_code hy))

def numbers (N : Network V α) := N.vertices.image (code N)
def pairs (N : Network V α) := N.arcs.image (Prod.map (code N) (code N))
def mark (N : Network V α) (g : α → β) (i : ℕ) :=
  if i ∈ numbers N then (N.label (decode N i)).map g else none

lemma code_mem (h : u ∈ N.vertices) : code N u ∈ numbers N := mem_image_of_mem _ h

lemma mark_code (g : α → β) (h : u ∈ N.vertices) :
    mark N g (code N u) = (N.label u).map g := by
  rw [mark,ite_eq_left (code_mem h),decode_code h]

lemma mark_in {b : β} (h : mark N g i = some b) : i ∈ numbers N := by
  by_contra t
  simp [mark,t] at h

lemma pair_in (e : Edge N u v) : (code N u,code N v) ∈ pairs N :=
  mem_image_of_mem (Prod.map (code N) (code N)) e

lemma pair_of (e : (i,j) ∈ pairs N) :
    ∃ x y, Edge N x y ∧ code N x = i ∧ code N y = j := by
  obtain ⟨⟨x,y⟩,h,p⟩ := mem_image.mp e
  exact ⟨x,y,h,Prod.mk.inj p⟩

lemma edge_decode (e : (i,j) ∈ pairs N) : Edge N (decode N i) (decode N j) := by
  obtain ⟨x,y,g,rfl,rfl⟩ := pair_of e
  rwa [decode_code (edge_src g),decode_code (edge_dst g)]

lemma pair_inj (N : Network V α) : Set.InjOn (Prod.map (code N) (code N)) ↑N.arcs :=
  ((code_inj N).prodMap (code_inj N)).mono (fun _ h => N.arc_closed _ h)

lemma code_degree {f : V × V → V} {k : ℕ × ℕ → ℕ}
    (c : ∀ e, k (Prod.map (code N) (code N) e) = code N (f e))
    (s : ∀ e ∈ N.arcs, f e ∈ N.vertices) (h : u ∈ N.vertices) :
    ((pairs N).filter fun e => k e = code N u).card =
      (N.arcs.filter fun e => f e = u).card := by
  have eq : (pairs N).filter (fun e => k e = code N u) =
      (N.arcs.filter fun e => f e = u).image (Prod.map (code N) (code N)) := by
    ext e
    rw [mem_filter,pairs,mem_image,mem_image]
    constructor
    · rintro ⟨⟨x,hx,rfl⟩,g⟩
      exact ⟨x,mem_filter.mpr ⟨hx,code_inj N (s _ hx) h ((c x).symm.trans g)⟩,rfl⟩
    · rintro ⟨x,hx,rfl⟩
      obtain ⟨t,g⟩ := mem_filter.mp hx
      exact ⟨⟨x,t,rfl⟩,by rw [c,g]⟩
  rw [eq,card_image_iff.mpr]
  exact (pair_inj N).mono (fun _ m => (mem_filter.mp m).1)

lemma code_in (h : u ∈ N.vertices) :
    (incoming (pairs N) (code N u)).card = (incoming N.arcs u).card :=
  code_degree (f:=Prod.snd) (k:=Prod.snd) (fun _ => rfl) (fun e m => (N.arc_closed e m).2) h

lemma code_out (h : u ∈ N.vertices) :
    (outgoing (pairs N) (code N u)).card = (outgoing N.arcs u).card :=
  code_degree (f:=Prod.fst) (k:=Prod.fst) (fun _ => rfl) (fun e m => (N.arc_closed e m).1) h

def number (N : Network V α) (g : α → β) (hg : Function.Injective g) : Network ℕ β where
  vertices := numbers N
  arcs := pairs N
  root := code N N.root
  label := mark N g
  root_mem := code_mem N.root_mem
  arc_closed := by
    rintro ⟨i,j⟩ e
    obtain ⟨x,y,h,rfl,rfl⟩ := pair_of e
    exact ⟨code_mem (edge_src h),code_mem (edge_dst h)⟩
  acyclic := by
    intro i h
    exact N.acyclic _ (h.lift (decode N) (fun _ _ e => edge_decode e))
  rooted := by
    intro i h
    obtain ⟨x,m,rfl⟩ := mem_image.mp h
    exact (N.rooted x m).lift (code N) (fun _ _ e => pair_in e)
  root_indegree := (code_in N.root_mem).trans N.root_indegree
  bounded_indegree := by
    intro i hi ne
    obtain ⟨x,m,rfl⟩ := mem_image.mp hi
    exact (code_in m).symm ▸ N.bounded_indegree _ m (fun e => ne (congrArg (code N) e))
  bounded_outdegree := by
    intro i hi
    obtain ⟨x,m,rfl⟩ := mem_image.mp hi
    exact (code_out m).trans_le (N.bounded_outdegree _ m)
  sink_iff := by
    intro i
    by_cases hi : i ∈ numbers N
    · obtain ⟨x,m,rfl⟩ := mem_image.mp hi
      have sink := N.sink_iff x
      rw [and_iff_right m] at sink
      rw [mark_code _ m,code_out m,and_iff_right (code_mem m)]
      simp only [Option.map_eq_some_iff]
      rw [← sink]
      exact ⟨fun ⟨_,a,h,_⟩ => ⟨a,h⟩,fun ⟨a,h⟩ => ⟨_,a,h,rfl⟩⟩
    · exact ⟨fun ⟨_,h⟩ => (hi (mark_in h)).elim,fun ⟨h,_⟩ => (hi h).elim⟩
  distinct_labels := by
    intro i j b hi hj
    obtain ⟨x,hx,rfl⟩ := mem_image.mp (mark_in hi)
    obtain ⟨y,hy,rfl⟩ := mem_image.mp (mark_in hj)
    rw [mark_code _ hx,Option.map_eq_some_iff] at hi
    rw [mark_code _ hy,Option.map_eq_some_iff] at hj
    obtain ⟨a,u,rfl⟩ := hi
    obtain ⟨c,v,e⟩ := hj
    obtain rfl := hg e
    exact congrArg _ (N.distinct_labels u v)

variable {hg : Function.Injective g}

lemma number_tree (ht : IsTree N) : IsTree (number N g hg) := by
  intro x hx ne
  obtain ⟨u,m,rfl⟩ := mem_image.mp hx
  exact (code_in m).trans (ht u m (fun h => ne (congrArg _ h)))

lemma number_reduced (ht : IsReduced N) : IsReduced (number N g hg) := by
  intro x hx hi ho
  obtain ⟨u,m,rfl⟩ := mem_image.mp hx
  exact ht u m ((code_in m).symm.trans hi) ((code_out m).symm.trans ho)

lemma number_size : (number N g hg).vertices.card = N.vertices.card := card_image_iff.mpr (code_inj N)

lemma number_labels [DecidableEq α] [DecidableEq β] : Labels (number N g hg) = (Labels N).image g := by
  ext b
  rw [labels_iff,mem_image]
  constructor
  · rintro ⟨i,h⟩
    obtain ⟨x,m,rfl⟩ := mem_image.mp (lab_mem h)
    change mark N g (code N x) = some b at h
    rw [mark_code _ m,Option.map_eq_some_iff] at h
    obtain ⟨a,h,rfl⟩ := h
    exact ⟨a,label_in h,rfl⟩
  · rintro ⟨a,h,rfl⟩
    obtain ⟨x,h⟩ := labels_iff.mp h
    exact ⟨code N x, (mark_code g (lab_mem h)).trans (by simp [h])⟩

end
end MasnHardnessChallenge
