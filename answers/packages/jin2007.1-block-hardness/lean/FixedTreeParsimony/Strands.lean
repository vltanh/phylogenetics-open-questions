module

public import FixedTreeParsimony.Backbone

set_option autoImplicit false

@[expose] public section

namespace FixedTreeParsimony

open Finset
open scoped BigOperators

noncomputable section

open scoped Classical

namespace Graft

def last (i : ℕ) : List ℕ → ℕ
  | [] => i
  | x :: l => last x l

def rails (n i : ℕ) : List ℕ → Arc → Prop
  | [], _ => False
  | x::l, e => e = (rail i,rail x) ∨ e = (rail x,pocket x) ∨
      e = (pocket x, .inr (paddedTaxon n x)) ∨ rails n x l e

def approach (z : Vertex) (u : List Vertex × Draw) : Finset Arc :=
  line z (u.1 ++ [u.2.top]) ∪ u.2.arcs

def paths (s : Trail) (z : Vertex) (l : List ℕ) (e : Arc) : Prop :=
  e ∈ line z (s 0 ++ [.inr 0]) ∨ ∃ x ∈ l, e ∈ line (recv x) (s x ++ [.inr x])

def dropped (l : List ℕ) (e : Arc) : Prop := ∃ x ∈ l, e = (pocket x,recv x)

def shared (n : ℕ) (s : Trail) (e : Arc) : Prop := rails n 0 (sideTaxa n) e ∨
  paths s (rail (last 0 (sideTaxa n))) (sideTaxa n) e

variable {n i : ℕ} {s : Trail} {d : Draw} {l : List ℕ} {e : Arc}

theorem base_arc :
    e ∈ approach (rail i) (upright n s l) ↔
      (rails n i l e ∨ paths s (rail (last i l)) l e) ∨ dropped l e := by
  induction l generalizing i with
  | nil => simp [approach,upright,rails,paths,last,dropped,Draw.arcs,Draw.top]
  | cons x l ih =>
    have h := ih (i := x)
    unfold approach at h
    simp only [approach,upright,Draw.top,Draw.arcs,List.nil_append,List.cons_append,
      line_cons,line_nil,union_empty,mem_union,mem_insert,notMem_empty,
      or_false,rails,last,paths,dropped,List.mem_cons] at *
    grind

theorem selected_arc :
    e ∈ insert (rail i,(chosen n d l).top) (chosen n d l).arcs ↔
      rails n i l e ∨ e ∈ insert (rail (last i l),d.top) d.arcs := by
  induction l generalizing i with
  | nil => simp [chosen,rails,last]
  | cons x l ih =>
    have h := ih (i := x)
    simp only [chosen,Draw.top,Draw.arcs,List.nil_append,List.cons_append,
      line_cons,line_nil,union_empty,mem_union,mem_insert,notMem_empty,
      or_false,rails,last] at *
    grind

theorem path_iff {z : Vertex} (p : Plan (range n) 0 d s) :
    paths s z (sideTaxa n) e ↔ ∃ x ∈ range n, e ∈ strand s 0 z x := by
  constructor
  · rintro (h|⟨x,hx,h⟩)
    · exact ⟨_,p.lead,by simpa [strand] using h⟩
    · obtain ⟨hn,hx⟩ := side_mem.mp hx
      exact ⟨x,mem_range.mpr hx,by simpa [strand,hn.ne'] using h⟩
  · rintro ⟨x,hx,h⟩
    by_cases he : x = 0
    · exact Or.inl (by simpa [strand,he] using h)
    · exact Or.inr ⟨x,side_mem.mpr ⟨Nat.pos_of_ne_zero he,mem_range.mp hx⟩,
        by simpa [strand,he] using h⟩

theorem paths_selected {z : Vertex} (p : Plan (range n) 0 d s) :
    e ∈ insert (z,d.top) d.arcs ↔
      paths s z (sideTaxa n) e ∨ ∃ x ∈ sideTaxa n, e = event x := by
  rw [p.arcs,path_iff p]
  constructor
  · rintro ⟨x,hx,⟨hn,he⟩|h⟩
    · exact Or.inr ⟨x,side_mem.mpr ⟨Nat.pos_of_ne_zero hn,mem_range.mp hx⟩,he⟩
    · exact Or.inl ⟨x,hx,h⟩
  · rintro (⟨x,hx,h⟩|⟨x,hx,h⟩)
    · exact ⟨x,hx,Or.inr h⟩
    · obtain ⟨hn,hx⟩ := side_mem.mp hx
      exact ⟨x,mem_range.mpr hx,Or.inl ⟨hn.ne',h⟩⟩

theorem rails_kind (hi : ∀ x ∈ l, i < x ∧ x < n) (ho : l.Pairwise (· < ·))
    (h : rails n i l e) :
    (∃ x y, x < y ∧ y < n ∧ e = (rail x,rail y)) ∨
    ∃ x ∈ sideTaxa n, e = (rail x,pocket x) ∨ e = (pocket x,.inr (paddedTaxon n x)) := by
  induction l generalizing i with
  | nil => exact h.elim
  | cons x l ih =>
    obtain ⟨hu,hv⟩ := hi _ (List.mem_cons_self ..)
    have hx := side_mem.mpr (show 0 < x ∧ x < n by omega)
    rcases h with rfl|rfl|rfl|h
    · exact Or.inl ⟨_,_,hu,hv,rfl⟩
    · exact Or.inr ⟨_,hx,Or.inl rfl⟩
    · exact Or.inr ⟨_,hx,Or.inr rfl⟩
    · obtain ⟨ha,hb⟩ := List.pairwise_cons.mp ho
      exact ih (fun y hy => ⟨ha _ hy,(hi _ (List.mem_cons_of_mem _ hy)).2⟩) hb h

theorem last_small (hi : i < n) (hl : ∀ x ∈ l, x < n) : last i l < n := by
  induction l generalizing i with
  | nil => exact hi
  | cons x l ih =>
    exact ih (hl _ (List.mem_cons_self ..)) (fun _ h => hl _ (List.mem_cons_of_mem _ h))

theorem side_order (n : ℕ) : (sideTaxa n).Pairwise (· < ·) := by
  exact List.pairwise_lt_range.map _ (fun _ _ h => Nat.succ_lt_succ h)

theorem shared_ok (p : Plan (range n) 0 d s) (h : shared n s e) (i : ℕ) : e.2 ≠ recv i := by
  rcases h with h|h
  · rcases rails_kind (fun _ => side_mem.mp) (side_order _) h with
      ⟨x,y,_,_,rfl⟩|⟨x,_,rfl|rfl⟩ <;> simp [rail,pocket,recv]
  · obtain ⟨x,hx,h⟩ := (path_iff p).mp h
    rcases List.mem_append.mp (line_nodes h).2 with h|h
    · obtain ⟨_,_,_,hh⟩ := p.origin hx h
      simp [hh,donor,recv]
    · simp [List.mem_singleton.mp h,recv]

def species (n : ℕ) (s : Trail) := (upright n s (sideTaxa n)).2
def switched (n : ℕ) (d : Draw) := chosen n d (sideTaxa n)
def instanceNet (n : ℕ) (s : Trail) := network (species n s) (sideTaxa n).toFinset

theorem species_arc (hn : 2 ≤ n) :
    e ∈ insert (rail 0,(species n s).top) (species n s).arcs ↔
      shared n s e ∨ dropped (sideTaxa n) e := by
  rw [shared,←base_arc]
  obtain ⟨x,l,h⟩ := full_start hn
  simp [species,h,approach,upright]

theorem switched_arc (p : Plan (range n) 0 d s) :
    e ∈ insert (rail 0,(switched n d).top) (switched n d).arcs ↔
      shared n s e ∨ ∃ x ∈ sideTaxa n, e = event x := by
  rw [switched,selected_arc,paths_selected p,shared,or_assoc]

theorem same_top (hn : 2 ≤ n) :
    (species n s).top = (switched n d).top := by
  obtain ⟨x,l,h⟩ := full_start hn
  rw [switched,species,h,upright,chosen]
  rfl

theorem fake (p : Plan (range n) 0 d s) : rail 0 ∉ (switched n d).nodes := by
  rw [switched,picked_nodes,List.mem_append]
  rintro (h|h)
  · obtain ⟨x,hx,h⟩ := List.mem_flatMap.mp h
    have hn := (side_mem.mp hx).1
    simp [frame,rail,pocket,hn.ne] at h
  · obtain ⟨x,_,h⟩ := (p.nodes _).mp h
    simp [rail,donor,recv] at h

theorem select_eq (p : Plan (range n) 0 d s) (hn : 2 ≤ n) :
    (instanceNet n s).takeTransfers = (switched n d).arcs := by
  obtain ⟨u,_,_⟩ := Draw.wired (species n s) (upright_free p) (upright_clean p)
  obtain ⟨v,_,_⟩ := Draw.wired (switched n d) (chosen_free p) (chosen_clean p)
  ext e
  have h0 : e ∈ (switched n d).arcs → e.1 ≠ rail 0 := by
    intro he h
    have hu := (v.points he).1
    rw [h] at hu
    exact fake p (List.mem_toFinset.mp hu)
  have h1 : e ∈ (species n s).arcs → e.1 ≠ rail 0 := by
    intro he h
    have hu := (u.points he).1
    rw [h,species,same_vertices p hn] at hu
    exact fake p (List.mem_toFinset.mp hu)
  rw [instanceNet,take_arcs]
  constructor
  · intro he
    have h2 : shared n s e ∨ ∃ x ∈ sideTaxa n, e = event x := by
      rcases he with ⟨x,hx,rfl⟩|⟨h,hf⟩
      · exact Or.inr ⟨_,List.mem_toFinset.mp hx,rfl⟩
      · rcases (species_arc hn).mp (mem_insert_of_mem h) with h|⟨x,hx,h⟩
        · exact Or.inl h
        · exact (hf x (List.mem_toFinset.mpr hx) (by rw [h])).elim
    rcases mem_insert.mp ((switched_arc p).mpr h2) with rfl|h
    · rcases he with ⟨x,_,h⟩|⟨h,_⟩
      · simp [event,rail,donor] at h
      · exact (h1 h rfl).elim
    · exact h
  · intro he
    rcases (switched_arc p).mp (mem_insert_of_mem he) with h|⟨x,hx,h⟩
    · rcases mem_insert.mp ((species_arc hn).mpr (Or.inl h)) with rfl|hv
      · exact (h0 he rfl).elim
      · exact Or.inr ⟨hv,fun i _ => shared_ok p h i⟩
    · exact Or.inl ⟨x,List.mem_toFinset.mpr hx,h⟩

theorem thickness (n : ℕ) : (sideTaxa n).toFinset.card = n - 1 := by
  rw [List.toFinset_card_of_nodup (sides_free n)]
  simp [sideTaxa]

end Graft

end
end FixedTreeParsimony
