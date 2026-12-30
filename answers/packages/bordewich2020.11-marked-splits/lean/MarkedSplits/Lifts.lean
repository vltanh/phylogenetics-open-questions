module

public import MarkedSplits.Copies
public import MarkedSplits.Reduction

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace MarkedSplits

variable {P Q : Profile} {H J : Coloured} {X Y : Finset ℕ} {G : Graph}
  {A B : Finset Arc} {a b c d p q u v w z : V} {e : Arc}
variable {s : Paint} {π : V → V} {i j : Fin 4}

theorem mem_copies : w ∈ copies H s v ↔
    ∃ i, reaches (H.paths i) H.G.root v ∧ s i v = w := by
  simp [copies]

theorem mem_vertices : w ∈ (splitGraph H s).G.vertices ↔
    ∃ v ∈ H.G.vertices, w ∈ copies H s v := mem_biUnion

theorem mem_wires : e ∈ wires H s i ↔
    ∃ a b, (a,b) ∈ H.paths i ∧ (s i a,s i b) = e := by
  simp [wires]

theorem mem_arcs : e ∈ (splitGraph H s).G.arcs ↔ ∃ i, e ∈ wires H s i := by
  simp [splitGraph]

theorem Coherent.proj (hs : Coherent P H s π) (hv : v ∈ H.G.vertices)
    (hw : w ∈ copies H s v) : π w = v := by
  obtain ⟨i,_,rfl⟩ := mem_copies.mp hw
  exact hs.projection i v hv

theorem Coherent.base_eq (hs : Coherent P H s π) (hc : compact P H) :
    π H.G.root = H.G.root := by
  simpa only [hs.base] using hs.projection 0 _ hc.root_mem

theorem Coherent.tip_eq (hs : Coherent P H s π) (hc : compact P H) (ht : v ∈ tips P.taxa) :
    π v = v := by
  simpa only [hs.fixed _ _ ht] using hs.projection 0 _ (hc.tip_mem ht)

theorem Coherent.wire (hs : Coherent P H s π) (hc : compact P H)
    (he : e ∈ wires H s i) :
    (π e.1,π e.2) ∈ H.paths i ∧ s i (π e.1) = e.1 ∧ s i (π e.2) = e.2 := by
  obtain ⟨a,b,hab,rfl⟩ := mem_wires.mp he
  obtain ⟨ha,hb⟩ := hc.ends _ (hc.sub i hab)
  simp only [hs.projection i _ ha,hs.projection i _ hb]
  exact ⟨hab,trivial,trivial⟩

theorem Coherent.arc (hs : Coherent P H s π) (hc : compact P H)
    (he : e ∈ (splitGraph H s).G.arcs) :
    (π e.1,π e.2) ∈ H.G.arcs ∧ e.1 ∈ copies H s (π e.1) ∧ e.2 ∈ copies H s (π e.2) := by
  obtain ⟨i,hi⟩ := mem_arcs.mp he
  obtain ⟨hm,hp,hq⟩ := hs.wire hc hi
  have hp' := (hc.image i hm).2.1
  exact ⟨hc.sub i hm,mem_copies.mpr ⟨i,hp',hp⟩,mem_copies.mpr ⟨i,hp'.tail hm,hq⟩⟩

theorem Coherent.same_pre (hs : Coherent P H s π) (hc : compact P H)
    (he : (p,v) ∈ (splitGraph H s).G.arcs)
    (hf : (q,v) ∈ (splitGraph H s).G.arcs) (hp : π p = π q) : p = q := by
  obtain ⟨i,hi⟩ := mem_arcs.mp he
  obtain ⟨j,hj⟩ := mem_arcs.mp hf
  obtain ⟨hi,ha,hb⟩ := hs.wire hc hi
  obtain ⟨hj,hc',hd⟩ := hs.wire hc hj
  dsimp only at hi ha hb hj hc' hd
  rw [hp] at hi ha
  exact ha.symm.trans (((hs.ports i j _ (mem_inter.mpr ⟨hi,hj⟩)).mpr
    (hb.trans hd.symm)).trans hc')

theorem Coherent.same_post (hs : Coherent P H s π) (hc : compact P H)
    (he : (v,p) ∈ (splitGraph H s).G.arcs)
    (hf : (v,q) ∈ (splitGraph H s).G.arcs) (hp : π p = π q) : p = q := by
  obtain ⟨i,hi⟩ := mem_arcs.mp he
  obtain ⟨j,hj⟩ := mem_arcs.mp hf
  obtain ⟨hi,ha,hb⟩ := hs.wire hc hi
  obtain ⟨hj,hc',hd⟩ := hs.wire hc hj
  dsimp only at hi ha hb hj hc' hd
  rw [hp] at hi hb
  exact hb.symm.trans (((hs.ports i j _ (mem_inter.mpr ⟨hi,hj⟩)).mp
    (ha.trans hc'.symm)).trans hd)

theorem compact.reached (hc : compact P H) (hv : v ∈ H.G.vertices) :
    ∃ i, reaches (H.paths i) H.G.root v := by
  by_cases he : v = H.G.root
  · subst v;exact ⟨0,.refl⟩
  have hp := (hc.degree hv).1
  rw [ite_eq_right he] at hp
  obtain ⟨u,hu⟩ := card_pos.mp hp
  obtain ⟨i,hi⟩ := hc.used (mem_pre.mp hu)
  exact ⟨i,((hc.image i hi).2.1).tail hi⟩

theorem compact.positive_copies (hc : compact P H) (hv : v ∈ H.G.vertices) (s : Paint) :
    0 < (copies H s v).card := by
  obtain ⟨i,hi⟩ := hc.reached hv
  exact card_pos.mpr ⟨s i v,mem_copies.mpr ⟨i,hi,rfl⟩⟩

theorem shared_propagation {P : Profile} {H : Coloured} {s : Paint} {π : V → V}
    {i j : Fin 4} {w v : V} (hs : Coherent P H s π)
    (he : s i w = s j w) (hp : undirected (H.paths i ∩ H.paths j) w v) :
    s i v = s j v := by
  induction hp with
  | refl => exact he
  | tail _ h ih =>
    rcases h with h|h
    · exact (hs.ports i j _ h).mp ih
    · exact (hs.ports i j _ h).mpr ih

theorem Coherent.protected (hs : Coherent P H s π) (hh : covered H s)
    (hv : v ∈ conflicts H) : protectedArm H s v := by
  obtain ⟨p,i,j,w,hne,hi,hw,hpath⟩ := hh v hv
  exact ⟨p,i,j,hne,hi,shared_propagation hs hw hpath⟩

end MarkedSplits
