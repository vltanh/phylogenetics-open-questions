module
public import StackOrientation.Defs
@[expose] public noncomputable section
namespace StackOrientation
open Finset

def Simple (G : Graph) := ∀ e ∈ G.edges, e.1 ∈ G.vertices ∧ e.2 ∈ G.vertices ∧ e.1 < e.2

variable {G H : Graph} {r v u : ℕ} {e : Arc} {A : Finset Arc}

theorem edge_comm (u v) : edge u v = edge v u := by simp [edge,min_comm,max_comm]

theorem edge_cases (u v) : edge u v = (u,v) ∨ edge u v = (v,u) := by
  rcases le_total u v with h|h
  · left; simp [edge,min_eq_left h,max_eq_right h]
  right; simp [edge,min_eq_right h,max_eq_left h]

theorem edge_eq (u v a b) : edge u v = edge a b ↔ (u=a ∧ v=b) ∨ (u=b ∧ v=a) := by
  constructor
  · intro h
    rcases edge_cases u v with i|i <;> rcases edge_cases a b with j|j <;>
      rw [i,j,Prod.mk.injEq] at h <;> tauto
  rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
  · rfl
  exact edge_comm ..

theorem Simple.endpoints (s : Simple G) (h : edge u v ∈ G.edges) :
    u ∈ G.vertices ∧ v ∈ G.vertices ∧ u ≠ v := by
  have t := s _ h
  rcases edge_cases u v with i|i <;> rw [i] at t <;> simp only at t <;>
    exact ⟨by tauto,by tauto,by omega⟩

theorem Simple.canon (s : Simple G) (h : e ∈ G.edges) : edge e.1 e.2 = e := by
  have k := (s _ h).2.2.le
  simp [edge,min_eq_left k,max_eq_right k]

theorem split_simple (s : Simple G) (he : e ∈ G.edges) (hr : r ∉ G.vertices) :
    Simple (split G e r) := by
  have te := s _ he
  have ins (x) (hx : x ∈ G.vertices) : (edge x r).1 ∈ (split G e r).vertices ∧
      (edge x r).2 ∈ (split G e r).vertices ∧ (edge x r).1 < (edge x r).2 := by
    have : x ≠ r := fun h => hr (h ▸ hx)
    simp [split,edge,min_def,max_def]
    split_ifs <;> simp_all
    omega
  intro a ha
  simp only [split,mem_insert,mem_erase] at ha
  rcases ha with rfl | rfl | ⟨-,h⟩
  · exact ins _ te.1
  · exact ins _ te.2.1
  exact ⟨mem_insert_of_mem (s a h).1,mem_insert_of_mem (s a h).2.1,(s a h).2.2⟩

theorem split_degrees (s : Simple G) (he : e ∈ G.edges) (hr : r ∉ G.vertices) :
    ∀ v, (adj (split G e r) v).card = if v = r then 2 else (adj G v).card := by
  obtain ⟨ha,hb,hab⟩ := s _ he
  have h1 : e.1 ≠ r := fun h => hr (h ▸ ha)
  have h2 : e.2 ≠ r := fun h => hr (h ▸ hb)
  have absent (w) : edge r w ∉ G.edges := fun h => hr (s.endpoints h).1
  have absent' (w) : edge w r ∉ G.edges := by rw [edge_comm]; exact absent _
  have unique : e.1 ≠ e.2 := hab.ne
  intro v
  split
  · subst v
    have eq : adj (split G e r) r = {e.1,e.2} := by
      ext w
      simp only [adj,split,mem_filter,mem_insert,mem_singleton,mem_erase,edge_eq,absent,
        h1.symm,h2.symm]
      grind
    rw [eq]; simp [unique]
  next h =>
    have swap (a b : ℕ) (heq : e = edge a b) (heq' : (a=e.1 ∧ b=e.2) ∨ (a=e.2 ∧ b=e.1))
        (hv : v = a) (hn : a ≠ b) (hb' : b ∈ G.vertices) :
        (adj (split G e r) v).card = (adj G v).card := by
      have hmem : b ∈ adj G v := by simp only [adj,mem_filter,hv,←heq]; exact ⟨hb',he⟩
      have eq : adj (split G e r) v = insert r ((adj G v).erase b) := by
        ext w
        simp only [adj,split,mem_filter,mem_insert,mem_erase,Ne,show edge v w = e ↔ w = b by
          rw [heq,hv,edge_eq]; grind,edge_eq]
        grind
      rw [eq,card_insert_of_notMem,card_erase_add_one hmem]
      intro mem
      exact hr (mem_filter.mp (mem_of_mem_erase mem)).1
    by_cases x : v = e.1
    · exact swap _ _ (s.canon he).symm (.inl ⟨rfl,rfl⟩) x unique hb
    by_cases y : v = e.2
    · exact swap _ _ (by rw [edge_comm e.2 e.1,s.canon he]) (.inr ⟨rfl,rfl⟩) y unique.symm ha
    have eq : adj (split G e r) v = adj G v := by
      ext w
      have ne : edge v w ≠ e := by
        intro q
        have l := (edge_eq v w _ _).mp (q.trans (s.canon he).symm)
        tauto
      simp only [adj,split,mem_filter,mem_insert,mem_erase,edge_eq,h,x,y]
      grind
    rw [eq]

theorem split_leaves (s : Simple G) (he : e ∈ G.edges) (hr : r ∉ G.vertices) :
    leaves (split G e r) = leaves G := by
  ext v
  simp only [leaves,mem_filter,split_degrees s he hr,show (split G e r).vertices = insert r G.vertices from rfl,mem_insert]
  split <;> grind

theorem mem_par : u ∈ parents A v ↔ (u,v) ∈ A := by
  simp [parents,mem_image]

theorem par_pos (ha : oriented H r A) (hv : v ∈ H.vertices) (hne : v ≠ r) :
    (parents A v).Nonempty := by
  have a := ha.2.2.1 v hv
  rw [allowed,ite_eq_right hne] at a
  rw [← card_pos]
  split at a <;> omega

theorem entry (ha : oriented H r A) {U : Finset ℕ} (hne : U.Nonempty)
    (hU : U ⊆ H.vertices) (hr : r ∉ U) :
    ∃ v ∈ U, ∃ u ∉ U, (u,v) ∈ A := by
  obtain ⟨f,hf⟩ := ha.2.2.2
  obtain ⟨v,hv,hmin⟩ := exists_min_image U f hne
  obtain ⟨u,hu⟩ := par_pos ha (hU hv) (by grind)
  refine ⟨v,hv,u,?_,mem_par.mp hu⟩
  exact fun h => (hf _ (mem_par.mp hu)).not_ge (hmin u h)

theorem bridge_in (ha : oriented H r A) {U : Finset ℕ} (hne : U.Nonempty)
    (hU : U ⊆ H.vertices) (hr : r ∉ U) {a b : ℕ}
    (only : ∀ v ∈ U, ∀ u ∉ U, edge u v ∈ H.edges → u = a ∧ v = b) :
    (a,b) ∈ A := by
  obtain ⟨v,hv,u,hu,huv⟩ := entry ha hne hU hr
  obtain ⟨rfl,rfl⟩ := only _ hv _ hu (ha.1 _ huv)
  exact huv

theorem oriented_pair (ha : oriented H r A) (h : edge u v ∈ H.edges) :
    (u,v) ∈ A ∨ (v,u) ∈ A := by
  have k := (ha.2.1 _ h).1
  rcases edge_cases u v with i|i <;> rw [i] at k
  · exact k
  exact k.symm

theorem no_reverse (ha : oriented H r A) (h : (u,v) ∈ A) : (v,u) ∉ A := by
  obtain ⟨f,hf⟩ := ha.2.2.2
  exact fun k => (hf _ h).asymm (hf _ k)

theorem par_card (A : Finset Arc) (v : ℕ) :
    (parents A v).card = (A.filter fun a => a.2 = v).card := by
  apply card_image_of_injOn
  intro x hx y hy heq
  exact Prod.ext heq ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)

theorem arc_degrees (s : Simple H) (ha : oriented H r A) (v) :
    (parents A v).card + (A.filter fun a => a.1 = v).card = (adj H v).card := by
  let C := A.filter fun a => a.1 = v
  have mc (u) : u ∈ C.image Prod.snd ↔ (v,u) ∈ A := by simp [C,mem_image]
  have eq : adj H v = parents A v ∪ C.image Prod.snd := by
    ext w
    rw [mem_union,mc,mem_par,adj,mem_filter]
    constructor
    · exact fun h => (oriented_pair ha h.2).symm
    intro h
    have e : edge v w ∈ H.edges := by
      rcases h with a|a
      · rw [edge_comm]; exact ha.1 _ a
      exact ha.1 _ a
    exact ⟨(s.endpoints e).2.1,e⟩
  have dj : Disjoint (parents A v) (C.image Prod.snd) :=
    disjoint_left.mpr fun w l m => no_reverse ha (mem_par.mp l) ((mc w).mp m)
  rw [eq,card_union_of_disjoint dj]
  congr 1
  symm
  apply card_image_of_injOn
  intro x hx y hy heq
  exact Prod.ext ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm) heq

theorem split_sizes (hG : Binary G) (he : e ∈ G.edges) (hr : r ∉ G.vertices)
    (hv : v ∈ (split G e r).vertices) :
    if v = r then (adj (split G e r) v).card = 2
    else (adj (split G e r) v).card = 1 ∨ (adj (split G e r) v).card = 3 := by
  rw [split_degrees hG.1 he hr]
  split
  · rfl
  next ne => exact hG.2.2.2 _ ((mem_insert.mp hv).resolve_left ne)

end StackOrientation
