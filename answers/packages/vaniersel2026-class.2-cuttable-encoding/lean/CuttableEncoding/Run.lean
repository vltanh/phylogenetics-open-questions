module

public import CuttableEncoding.Tree

set_option autoImplicit false

@[expose] public section

namespace CuttableEncodingProof

open CuttableEncoding

variable {V X : Type} {K : Graph V} {l : X ↪ V} {L : ℕ} {a b v z : V} {w p : List V}

def simple (K : Graph V) : SimpleGraph V :=
  ⟨K.Adj,⟨fun _ _ h => K.symmetric h⟩,⟨K.loopless⟩⟩

def forest (K : Graph V) (l : X ↪ V) (L : ℕ) : SimpleGraph V where
  Adj := ForestAdj K.Adj l L
  symm := ⟨by
    rintro a b ⟨h,ha,hb,hn⟩
    refine ⟨K.symmetric h,hb,ha,fun w hw hc => hn w hw ?_⟩
    obtain ⟨u,v,e⟩ := hc
    exact ⟨u,v,e.symm⟩⟩
  loopless := ⟨fun v h => K.loopless v h.1⟩

lemma degree_two {R : V → V → Prop} {x y : V} (h : Degree R v 2)
    (hx : R v x) (hy : R v y) (hne : x ≠ y) (hz : R v z) :
    z = x ∨ z = y := by
  classical
  obtain ⟨s,hs,hc⟩ := h
  have sub : ({x,y} : Finset V) ⊆ s := by
    simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff,hs]
    exact ⟨hx,hy⟩
  have eq := Finset.eq_of_subset_of_card_le sub (by simp [hc,hne])
  have hm := (hs z).mpr hz
  rw [← eq] at hm
  simpa using hm

lemma degree_one {R : V → V → Prop} {x y : V} (h : Degree R v 1)
    (hx : R v x) (hy : R v y) : x = y := by
  obtain ⟨s,hs,hc⟩ := h
  obtain ⟨r,rfl⟩ := Finset.card_eq_one.mp hc
  exact (Finset.mem_singleton.mp ((hs x).mpr hx)).trans
    (Finset.mem_singleton.mp ((hs y).mpr hy)).symm

lemma interior_iff : v ∈ Interior w ↔
    ∃ i, 0 < i ∧ ∃ hi : i + 1 < w.length, w[i] = v := by
  constructor
  · intro h
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp h
    have hl := hi
    simp only [Interior,List.length_take,List.length_drop] at hl
    refine ⟨1+i,by omega,by omega,?_⟩
    simp only [Interior,List.getElem_take,List.getElem_drop]
  · rintro ⟨i,hp,hi,rfl⟩
    refine List.mem_iff_getElem.mpr ⟨i-1,by
      simp only [Interior,List.length_take,List.length_drop]; omega,?_⟩
    simp only [Interior,List.getElem_take,List.getElem_drop]
    simp [show 1+(i-1)=i by omega]

lemma interior_or_end (h : v ∈ w) :
    w.head? = some v ∨ w.getLast? = some v ∨ v ∈ Interior w := by
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp h
  by_cases e : i = 0
  · left
    subst i
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hi]
  by_cases e' : i+1 = w.length
  · right; left
    rw [List.getLast?_eq_getElem?,List.getElem?_eq_getElem (by omega)]
    simp [show w.length-1=i by omega]
  exact Or.inr (Or.inr (interior_iff.mpr ⟨i,by omega,by omega,rfl⟩))

lemma interior_neighbors (path : SimplePath K.Adj a b w) (hi : v ∈ Interior w) :
    ∃ x y, x ∈ w ∧ y ∈ w ∧ K.Adj v x ∧ K.Adj v y ∧ x ≠ y := by
  obtain ⟨i,hp,hi,rfl⟩ := interior_iff.mp hi
  refine ⟨w[i-1],w[i+1],List.getElem_mem _,List.getElem_mem _,?_,
    path.1.2.2.getElem i (by omega),fun e => ?_⟩
  · have h := path.1.2.2.getElem (i-1) (by omega)
    simp only [Nat.sub_add_cancel hp] at h
    exact K.symmetric h
  · have := path.2.getElem_inj_iff.mp e
    omega

lemma covered_neighbors (path : SimplePath K.Adj a b w) (hi : v ∈ Interior w)
    (deg : Degree K.Adj v 2) (adj : K.Adj v z) : z ∈ w := by
  obtain ⟨x,y,hx,hy,h1,h2,h3⟩ := interior_neighbors path hi
  rcases degree_two deg h1 h2 h3 adj with rfl|rfl
  · exact hx
  exact hy

lemma interior_marked (h : LongRun K.Adj l L w) (hi : v ∈ Interior w) : Marked l v := by
  obtain ⟨i,_,_,rfl⟩ := interior_iff.mp hi
  exact h.2.1 _ (List.getElem_mem _)

lemma interior_closed (core : CoreBinary K.Adj l) (h : LongRun K.Adj l L w)
    (hi : v ∈ Interior w) (ha : K.Adj v z) : Marked l z := by
  obtain ⟨_,hm,a,b,hp,_,_⟩ := h
  obtain ⟨i,_,_,e⟩ := interior_iff.mp hi
  have hv : v ∈ w := e ▸ List.getElem_mem _
  exact hm z (covered_neighbors hp hi (core.2.2.1 _ (hm _ hv)) ha)

lemma endpoint_degree (h : Endpoint K.Adj l L v) :
    Degree (fun u w => K.Adj u w ∧ Marked l w) v 1 := by
  obtain ⟨w,b,⟨_,_,x,y,hp,hx,hy⟩,he⟩ := h
  rcases he with h|h
  · exact Option.some.inj (hp.1.1.symm.trans h.1) ▸ hx
  exact Option.some.inj (hp.1.2.1.symm.trans h.2) ▸ hy

lemma endpoint_retained (h : Endpoint K.Adj l L v) : Retained K.Adj l L v := by
  intro w hw hi
  obtain ⟨_,hm,a,b,hp,_,_⟩ := hw
  obtain ⟨x,y,hx,hy,h1,h2,h3⟩ := interior_neighbors hp hi
  exact h3 (degree_one (endpoint_degree h) ⟨h1,hm x hx⟩ ⟨h2,hm y hy⟩)

lemma edge_interior (hl : 3 ≤ w.length) (hc : Consecutive w a b) :
    a ∈ Interior w ∨ b ∈ Interior w := by
  have aux (x y : V) (u p : List V) (he : w = u ++ x :: y :: p) :
      x ∈ Interior w ∨ y ∈ Interior w := by
    subst w
    by_cases hu : u.length = 0
    · right
      refine interior_iff.mpr ⟨1,by decide,by omega,?_⟩
      simp [List.length_eq_zero_iff.mp hu]
    left
    refine interior_iff.mpr ⟨u.length,by omega,by simp,?_⟩
    simp
  obtain ⟨u,p,he|he⟩ := hc
  · exact aux a b u p he
  exact (aux b a u p he).symm

lemma retained_edge (hL : 2 ≤ L) (h : K.Adj a b) (ha : Retained K.Adj l L a)
    (hb : Retained K.Adj l L b) : (forest K l L).Adj a b := by
  refine ⟨h,ha,hb,fun w hw hc => ?_⟩
  rcases edge_interior ((Nat.succ_le_succ hL).trans hw.1) hc with h'|h'
  · exact ha w hw h'
  exact hb w hw h'

lemma unmarked_edge (hL : 2 ≤ L) (core : CoreBinary K.Adj l)
    (hn : ¬Marked l a) (h : K.Adj a b) : (forest K l L).Adj a b :=
  retained_edge hL h (fun _ hw hi => hn (interior_marked hw hi))
    (fun _ hw hi => hn (interior_closed core hw hi (K.symmetric h)))

end CuttableEncodingProof
