module

public import TripartitionFibres.Rewire

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace TripartitionFibresChallenge

attribute [local instance] Network.verticesFinite
variable {n : ℕ} {G H : Network n}
open Network

namespace Network
variable {p : Equiv.Perm ↥G.senders}

theorem strict_rule {x y : G.Vertex} (hn : x ≠ y) (hr : y ≠ G.root) :
    G.dominates x y ↔ ∀ z, G.arc z y = true → G.dominates x z :=
  ⟨fun h _ hu => dominates_back h hu hn,dominates_step hr⟩

theorem predecessor_rule (h : G.treeChildBinary) (ha : G.accepts p) {u v : G.Vertex}
    (hn : u ≠ v) (hr : v ≠ G.root) :
    G.dominates u v ↔ ∀ z, (G.reroute p).arc z v = true → G.dominates u z := by
  by_cases hx : ∃ x, G.chosen p x v
  · obtain ⟨x,hx⟩ := hx
    rw [(hx.allowed ha).2.2.2 u hn]
    constructor
    · rintro ⟨hd,hy⟩ z hz
      rcases routed_arc.mp hz with hc | hc
      · exact hd z hc
      have e : z = x := by
        obtain ⟨i,rfl,hi⟩ := hx
        obtain ⟨j,rfl,hj⟩ := hc
        have e := hi.unique_tail hj h
        exact congrArg (fun t : ↥G.senders => (p t).val) (Subtype.ext e.symm)
      exact e.symm ▸ hy
    exact fun hh => ⟨fun z hz => hh z (routed_arc.mpr (Or.inl hz)),
      hh x (routed_arc.mpr (Or.inr hx))⟩
  have hb := mt (chosen_in p v).mpr hx
  rw [strict_rule hn hr]
  exact forall_congr' fun z => imp_congr_left (by
    rw [split_arc h.valid _ _,routed_arc,or_iff_left (fun hh => hb ⟨z,hh⟩),
      or_iff_left (fun hh => hx ⟨z,hh⟩)])

theorem root_dominator {u : G.Vertex} (h : G.dominates u G.root) : u = G.root := by
  simpa using h [G.root] ⟨rfl,rfl,by simp⟩

theorem new_dom (h : G.treeChildBinary) (ha : G.accepts p) (u v : G.Vertex) :
    (G.reroute p).dominates u v ↔ G.dominates u v := by
  induction v using WellFounded.induction (measure (fun x => (G.anc x).card)).wf with
  | h v ih =>
    by_cases hv : v = G.root
    · subst v
      exact ⟨fun d => by rw [root_dominator (G := G.reroute p) d];exact dominates_self _,
        fun d => by rw [root_dominator d];exact dominates_self _⟩
    by_cases hu : u = v
    · subst u
      exact iff_of_true (dominates_self _) (dominates_self _)
    rw [strict_rule (G := G.reroute p) hu hv,predecessor_rule h ha hu hv]
    refine forall_congr' fun z => forall_congr' fun he => ?_
    have ht := new_forward ha he
    exact ih z (anc_lt h.valid ht.1 ht.2)

theorem new_align (h : G.treeChildBinary) (ha : G.accepts p) :
    Aligned G (G.reroute p) (Equiv.refl _) := by
  refine ⟨fun v => ?_,fun _ => (new_in h ha _).symm,
    fun _ _ => (new_reach h.valid ha _ _).symm,rfl,fun _ => rfl⟩
  refine Prod.ext ?_ ?_
  · ext i
    rw [mem_cluster_iff,mem_cluster_iff]
    exact (new_reach h.valid ha _ _).symm
  · ext i
    rw [mem_strict_cluster_iff,mem_strict_cluster_iff]
    exact (new_dom h ha _ _).symm

theorem new_assign (h : G.treeChildBinary) (ha : G.accepts p) :
    Aligned.Assignment G (G.reroute p) (Equiv.refl _) p :=
  fun x _ b => ⟨routed_arc.mpr (Or.inr ⟨x,rfl,b⟩),
    fun hc => (ha _ _ b).2.2.1 (((new_align h ha).cover _ _).mpr hc)⟩

end Network

theorem Aligned.same_mult {f : G.Vertex ≃ H.Vertex} (a : Aligned G H f) :
    G.multiplicity = H.multiplicity := by
  funext key
  apply Fintype.sum_equiv f
  intro u
  rw [a.prof,a.inD]

theorem Aligned.allows {f : G.Vertex ≃ H.Vertex} (a : Aligned G H f)
    (h : G.treeChildBinary) (t : H.treeChildBinary)
    {p : Equiv.Perm ↥G.senders} (ha : Aligned.Assignment G H f p) :
    G.accepts p := by
  intro u v b
  have hb := ha _ _ b
  have dom (x y) : G.dominates x y ↔ H.dominates (f x) (f y) :=
    ⟨a.dom h t,fun d => by simpa using a.symm.dom t h d⟩
  refine ⟨(a.reach _ _).mpr (edge_reaches hb.1),
    fun eq => no_loop t.valid ((congrArg f eq) ▸ hb.1),
    fun hc => hb.2 ((a.cover _ _).mp hc),fun z hn => ?_⟩
  rw [dom]
  constructor
  · intro hd
    exact ⟨fun w hw => (dom _ _).mpr (dominates_back hd
      (((a.cover _ _).mp hw).arc t.valid) (f.injective.ne hn)),
      (dom _ _).mpr (dominates_back hd hb.1 (f.injective.ne hn))⟩
  · rintro ⟨hg,hp⟩
    apply dominates_step (N := H) (v := f v) (fun e => (pos_in hb.1).ne' (e.symm ▸ t.2.2.1))
    intro x hx
    obtain ⟨w,rfl⟩ := f.surjective x
    rcases (split_arc t.valid _ _).mp hx with hc | hc
    · exact (dom _ _).mp (hg w ((a.cover _ _).mpr hc))
    · have eq := f.injective (hc.unique_tail hb t)
      rw [eq]
      exact (dom _ _).mp hp

theorem reach_rigid (h : G.treeChildBinary) (f : G.Vertex ≃ G.Vertex)
    (hl : ∀ i, f (G.leaf i) = G.leaf i)
    (hr : ∀ x y, G.reaches x y ↔ G.reaches (f x) (f y)) (x : G.Vertex) : f x = x := by
  have hc : G.cluster x = G.cluster (f x) := by
    ext i
    rw [mem_cluster_iff,mem_cluster_iff,hr,hl]
  have he : G.anc x = (G.anc (f x)).map f.symm.toEmbedding := by
    ext y
    rw [mem_map_equiv,Equiv.symm_symm,mem_anc,mem_anc,hr y x]
  have hh := congrArg Finset.card he
  rw [card_map] at hh
  by_contra hn
  rcases visible_comparable h.valid (visible h _) hc.ge with hh' | hh'
  · exact (anc_lt h.valid hh' (Ne.symm hn)).ne hh
  exact (anc_lt h.valid hh' hn).ne hh.symm

theorem perm_distinct (h : G.treeChildBinary) {p q : Equiv.Perm ↥G.senders}
    (hp : G.accepts p) (hq : G.accepts q)
    (iso : ArcIso (G.reroute p) (G.reroute q)) : p = q := by
  obtain ⟨f,hr,hl,he⟩ := iso
  have a : Relabel (G.reroute p) (G.reroute q) f := ⟨hr,hl,he⟩
  have fix := reach_rigid h f hl (fun x y => (new_reach h.valid hp x y).symm.trans
    ((a.reach _ _).trans (new_reach h.valid hq _ _)))
  apply Equiv.ext
  intro u
  obtain ⟨v,hb⟩ := mem_senders.mp u.property
  have ht : (G.reroute q).arc (p u).val v = true := by
    have hi := (new_assign h hp u v hb).1
    change (G.reroute p).arc (p u).val v = true at hi
    rw [he,fix,fix] at hi
    exact hi
  exact Subtype.ext (chosen_unique_tail h ((routed_arc.mp ht).resolve_left
    (hp u v hb).2.2.1) ⟨u,rfl,hb⟩)

theorem permanent_formula {n : ℕ} (G : Network n) (h : G.treeChildBinary) :
    IsGreatest {m : ℕ | ∃ H : Fin m → Network n,
      (∀ i, (H i).treeChildBinary ∧ G.multiplicity = (H i).multiplicity) ∧
      ∀ i j, i ≠ j → ¬ ArcIso (H i) (H j)} G.matchings.card := by
  let f := (Fintype.equivFinOfCardEq (Fintype.card_coe G.matchings)).symm
  have ok (i) := (mem_filter.mp (f i).property).2
  constructor
  · exact ⟨fun i => G.reroute (f i).val,fun i =>
      ⟨new_binary h (ok i),(new_align h (ok i)).same_mult⟩,
      fun i j hn he => hn (f.injective (Subtype.ext (perm_distinct h (ok i) (ok j) he)))⟩
  · rintro m ⟨H,hH,hi⟩
    choose e he using fun i => align h (hH i).1 (hH i).2
    choose p hp using fun i => (he i).assign h (hH i).1
    let g := fun i => (⟨p i,mem_filter.mpr ⟨mem_univ _,(he i).allows h (hH i).1 (hp i)⟩⟩ :
      ↥G.matchings)
    have hin : Function.Injective g := by
      intro i j h'
      by_contra hn
      have eq : p i = p j := congrArg Subtype.val h'
      exact hi i j hn ((he i).unique (hH i).1 (hH j).1 (he j) (hp i)
        (by rw [eq];exact hp j))
    simpa only [Fintype.card_fin,Fintype.card_coe] using Fintype.card_le_of_injective g hin

end TripartitionFibresChallenge
