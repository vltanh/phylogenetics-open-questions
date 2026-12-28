module

public import CoupledClusters.Cut

set_option autoImplicit false

@[expose] public section

namespace CoupledClustersChallenge
open CoupledClusters
noncomputable section
open Finset
open scoped Classical

variable {P : Profile} {K : Template} {t : Row} {C D : Finset ℕ}
variable {i j k c d x : ℕ} {a b z : V} {U S B : Finset V} {F G : Family}
variable {N : Graph} {X : Finset ℕ} {A : Finset Arc} {u v w z : V}

def endpoint (H : Sections N) : V → V
  | .inl x => .inl x
  | .inr i => H.par (i/2) (i%2 == 1)

def gather (N : Graph) (P : Profile) (K : Template) (H : Sections N) (u : V) :=
  (symbols P K (H.loc u)).filter (fun a => reaches (trunk N) u (endpoint H a))

structure Extraction (N : Graph) (P : Profile) (K : Template) (H : Sections N)
    (G : Row → Finset Arc) : Prop where
  n : net N P.taxa
  size : K.rank = rank N
  home : K.home = fun x => H.loc (.inl x)
  donor : K.donor = fun j s => H.loc (H.par j s)
  sw : ∀ t ∈ maximalRows P, switching N (G t)
  chosen : ∀ t ∈ maximalRows P, ∀ j, 0 < j → j ≤ K.rank →
    (H.par j (K.choice t j),H.entry j) ∈ G t
  cover : ∀ t ∈ maximalRows P, t ⊆ clades N (G t) P.taxa

lemma entry_ne (H : Sections N) (i0 : 0 < i) (hi : i ≤ rank N) : H.entry i ≠ N.root := by
  intro e
  have h := H.back i hi
  rw [e,← H.zero,H.back 0 (Nat.zero_le _)] at h
  exact ne_of_lt i0 h

lemma extract_exists (n : net N P.taxa) (h : ∀ t ∈ P.rows, Displays N P.taxa t) :
    ∃ K H G, Extraction N P K H G := by
  obtain ⟨H⟩ := sections_exist n
  have obs (t) (ht : t ∈ maximalRows P) := h t (mem_filter.mp ht).1
  let G t := if ht : t ∈ maximalRows P then (obs t ht).choose else ∅
  have sw (t) (ht : t ∈ maximalRows P) :
      switching N (G t) ∧ t ⊆ clades N (G t) P.taxa := by
    simpa only [G,ht,↓reduceDIte] using (obs t ht).choose_spec
  have sel (t) (j) (m : t ∈ maximalRows P ∧ 0 < j ∧ j ≤ rank N) :
      ∃ b, (H.par j b,H.entry j) ∈ G t := by
    have s := (sw _ m.1).1
    have eq := s.2 (H.entry j) (junction_sub n (H.valid j m.2.2)) (entry_ne H m.2.1 m.2.2)
    obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (pre (G t) (H.entry j)).card by omega)
    obtain ⟨b,rfl⟩ := (H.parents j m.2.1 m.2.2 a).mp (s.1 (mem_pre.mp ha))
    exact ⟨b,mem_pre.mp ha⟩
  let choices := fun t j => if m : t ∈ maximalRows P ∧ 0 < j ∧ j ≤ rank N then
    (sel t j m).choose else false
  let K : Template := ⟨rank N,fun j b => H.loc (H.par j b),fun x => H.loc (.inl x),choices⟩
  refine ⟨K,H,G,n,rfl,rfl,rfl,fun _ m => (sw _ m).1,?_,fun _ m => (sw _ m).2⟩
  intro t ht j p q
  have m : t ∈ maximalRows P ∧ 0 < j ∧ j ≤ rank N := ⟨ht,p,q⟩
  simpa only [K,choices,m,true_and,↓reduceDIte] using (sel t j m).choose_spec

variable {H : Sections N} {G : Row → Finset Arc}

lemma Extraction.layout (e : Extraction N P K H G) : Layout P K := by
  constructor
  · intro j p q s
    rw [e.donor]
    exact H.early _ p (e.size ▸ q) s
  · intro x hx
    rw [e.home,e.size]
    exact H.index _ (e.n.2.1 (mem_tips.mpr hx))

@[simp] lemma endpoint_slot (H : Sections N) (i) (s : Bool) :
    endpoint H (slot i s) = H.par i s := by
  cases s <;> simp [slot,endpoint,Nat.add_mod]; congr 1; omega

lemma Extraction.loc_equal (e : Extraction N P K H G) (hu : u ∈ N.vertices) (hv : v ∈ N.vertices)
    (p : reaches (trunk N) u v) : H.loc u = H.loc v := by
  have t := H.index u hu
  have b := H.index v hv
  have eq := head_unique e.n (H.valid _ t) (H.valid _ b)
    ((H.above _ hu).trans p) (H.above _ hv)
  exact (H.back _ t).symm.trans ((congrArg H.loc eq).trans (H.back _ b))

lemma gather_mem :
    a ∈ gather N P K H u ↔ a ∈ symbols P K (H.loc u) ∧ reaches (trunk N) u (endpoint H a) :=
  mem_filter

lemma Extraction.gather_sub (e : Extraction N P K H G) (hu : u ∈ N.vertices)
    (hv : v ∈ N.vertices) (p : reaches (trunk N) u v) :
    gather N P K H v ⊆ gather N P K H u := by
  intro a ha
  obtain ⟨h,r⟩ := gather_mem.mp ha
  exact gather_mem.mpr ⟨(e.loc_equal hu hv p).symm ▸ h,p.trans r⟩

lemma Extraction.crossing (e : Extraction N P K H G)
    (h : (u,v) ∈ N.arcs) (hv : v ∈ junction N) :
    0 < H.loc v ∧ H.loc v ≤ K.rank ∧ ∃ s, u = H.par (H.loc v) s := by
  have m := H.index v (junction_sub e.n hv)
  have p : 0 < H.loc v := by
    by_contra! le
    have r : v = N.root := (H.exactHead v hv).symm.trans
      ((congrArg H.entry (Nat.eq_zero_of_le_zero le)).trans H.zero)
    have z := mem_pre.mpr h
    simp [r,card_eq_zero.mp (root_pre_zero e.n)] at z
  exact ⟨p,e.size.symm ▸ m,(H.parents _ p m _).mp (by rw [H.exactHead _ hv]; exact h)⟩

lemma Extraction.at_slot (e : Extraction N P K H G) (p : 0 < j) (q : j ≤ K.rank) (s : Bool) :
    slot j s ∈ gather N P K H (H.par j s) := by
  exact gather_mem.mpr ⟨sym_slot.mpr ⟨p,q,by rw [e.donor]⟩,by rw [endpoint_slot]; exact .refl⟩

lemma Extraction.at_tip (e : Extraction N P K H G) (hx : x ∈ P.taxa) :
    Sum.inl x ∈ gather N P K H (.inl x) :=
  gather_mem.mpr ⟨sym_tip.mpr ⟨hx,by rw [e.home]⟩,.refl⟩

lemma real_child (n : net N X) (hu : u ∈ N.vertices) (m : u ∉ tips X) :
    ∃ v, (u,v) ∈ N.arcs := by
  have d := n.2.2.2.2.2 _ hu
  have pos : 0 < (post N.arcs u).card := by
    dsimp only at d
    split_ifs at d <;> simp only [Prod.mk.injEq] at d <;> first | omega | exact (m d.2.1).elim
  obtain ⟨v,m⟩ := card_pos.mp pos
  exact ⟨_,mem_post.mp m⟩

lemma Extraction.ne (e : Extraction N P K H G) (h : c ≤ K.rank) :
    (symbols P K c).Nonempty := by
  obtain ⟨d,hd⟩ := e.n.2.2.2.2.1
  let S := N.vertices.filter fun v => H.loc v = c
  have le : c ≤ rank N := e.size ▸ h
  have pos : S.Nonempty := ⟨H.entry c,mem_filter.mpr
    ⟨junction_sub e.n (H.valid c le),H.back c le⟩⟩
  obtain ⟨v,hv,max⟩ := exists_max_image S d pos
  obtain ⟨m,q⟩ := mem_filter.mp hv
  by_cases tip : v ∈ tips P.taxa
  · obtain ⟨x,hx,rfl⟩ := tip_form tip
    exact ⟨_,q ▸ (gather_mem.mp (e.at_tip hx)).1⟩
  obtain ⟨w,hw⟩ := real_child e.n m tip
  by_cases t : w ∈ junction N
  · obtain ⟨p,b,s,rfl⟩ := e.crossing hw t
    exact ⟨_,q ▸ (gather_mem.mp (e.at_slot p b s)).1⟩
  have a := (arc_vertices e.n hw).2
  have loc := e.loc_equal m a (.single (mem_filter.mpr ⟨hw,t⟩))
  exact (not_le_of_gt (hd _ hw) (max _ (mem_filter.mpr ⟨a,loc.symm.trans q⟩))).elim

lemma Extraction.nest (e : Extraction N P K H G) {u v}
    (hu : u ∈ N.vertices) (hv : v ∈ N.vertices) :
    Disjoint (gather N P K H u) (gather N P K H v) ∨
      gather N P K H u ⊆ gather N P K H v ∨ gather N P K H v ⊆ gather N P K H u := by
  rcases disjoint_or_nonempty_inter (gather N P K H u) (gather N P K H v) with h|⟨a,m⟩
  · exact Or.inl h
  obtain ⟨hu',hv'⟩ := mem_inter.mp m
  have p := (gather_mem.mp hu').2
  have q := (gather_mem.mp hv').2
  have comp {x y z} (p : reaches (trunk N) x z) (q : reaches (trunk N) y z) :
      reaches (trunk N) x y ∨ reaches (trunk N) y x := by
    obtain ⟨B,s⟩ := sw_exists e.n
    induction p with
    | refl => exact Or.inr q
    | tail r h ih =>
      rcases q.cases_tail with rfl|⟨w,w',k⟩
      · exact Or.inl (r.tail h)
      have eq := prev_unique e.n s (trunk_sub e.n s k) (trunk_sub e.n s h)
      exact ih (eq ▸ w')
  exact Or.inr ((comp q p).imp (e.gather_sub hv hu) (e.gather_sub hu hv))

end
end CoupledClustersChallenge
