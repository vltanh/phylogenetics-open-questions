module

public import FixedTreeParsimony.Trails

set_option autoImplicit false

@[expose] public section

namespace FixedTreeParsimony

open Finset
open scoped BigOperators

noncomputable section

open scoped Classical

namespace Graft

def rail := mark 2
def pocket := mark 3

def frame (n x : ℕ) : List Vertex := [rail x,pocket x,.inr (paddedTaxon n x)]

def thread (s : Trail) (x : ℕ) : List Vertex :=
  if x = 0 then s x ++ [.inr x] else recv x :: (s x ++ [.inr x])

def piece (n : ℕ) (s : Trail) (x : ℕ) : List Vertex :=
  if x = 0 then thread s x else rail x :: pocket x :: (thread s x ++ [.inr (paddedTaxon n x)])

variable {n a b : ℕ} {s : Trail} {d : Draw} {l : List ℕ}

theorem frame_inj {u : Vertex} (ha : 0 < a) (hb : 0 < b)
    (hu : u ∈ frame n a) (hv : u ∈ frame n b) : a = b := by
  simp [frame,rail,pocket] at hu hv
  rcases hu with rfl|rfl|rfl <;> simp [paddedTaxon] at hv <;> omega

theorem frame_out (p : Plan (range n) 0 d s) {v : Vertex}
    (ha : 0 < a) (hv : v ∈ frame n a) : v ∉ d.nodes := by
  intro h
  obtain ⟨x,hx,h⟩ := (p.nodes _).mp h
  simp [frame,rail,pocket] at hv
  rw [mem_range] at hx
  rcases hv with rfl|rfl|rfl <;> simp [recv,donor,paddedTaxon] at h
  omega

theorem thread_mem {x : ℕ} {v : Vertex} :
    v ∈ thread s x ↔ v ∈ s x ∨ v = .inr x ∨ (x ≠ 0 ∧ v = recv x) := by
  by_cases h : x = 0 <;> simp [thread,h]; grind

theorem thread_in (p : Plan (range n) 0 d s) {x v} (hx : x ∈ range n)
    (hv : v ∈ thread s x) : v ∈ d.nodes := by
  rw [p.nodes]
  rcases thread_mem.mp hv with h|h|⟨hn,h⟩
  · obtain ⟨i,hi,h0,h⟩ := p.origin hx h
    exact ⟨_,hi,Or.inr ⟨h0, Or.inl h⟩⟩
  · exact ⟨_,hx,Or.inl h⟩
  · exact ⟨_,hx,Or.inr ⟨hn,Or.inr h⟩⟩

theorem thread_inj (p : Plan (range n) 0 d s) {x y v}
    (hx : x ∈ range n) (hy : y ∈ range n)
    (hv : v ∈ thread s x) (hw : v ∈ thread s y) : x = y := by
  rcases thread_mem.mp hv with h|h|⟨_,h⟩ <;>
    rcases thread_mem.mp hw with h'|h'|⟨_,h'⟩
  · exact p.distinct _ hx _ hy _ h h'
  all_goals
    try obtain ⟨_,_,_,he⟩ := p.origin hx h
    try obtain ⟨_,_,_,he⟩ := p.origin hy h'
    subst v
    simp [recv,donor] at *
  all_goals assumption

theorem thread_free (p : Plan (range n) 0 d s) {x}
    (hx : x ∈ range n) : (thread s x).Nodup := by
  have h1 : (.inr x : Vertex) ∉ s x := by
    intro h
    obtain ⟨_,_,_,he⟩ := p.origin hx h
    simp [donor] at he
  have h2 : recv x ∉ s x := by
    intro h
    obtain ⟨_,_,_,he⟩ := p.origin hx h
    simp [recv,donor] at he
  have ht : (s x ++ [Sum.inr x]).Nodup := by
    rw [List.nodup_append]
    exact ⟨p.free _ hx,by simp,by
      intro v hv u hu eq
      subst u
      exact h1 ((List.mem_singleton.mp hu) ▸ hv)⟩
  unfold thread
  split
  · exact ht
  · exact List.nodup_cons.mpr ⟨by simp only [List.mem_append,h2,List.mem_singleton]; simp [recv],ht⟩

theorem piece_mem {x v} :
    v ∈ piece n s x ↔ v ∈ thread s x ∨ (0 < x ∧ v ∈ frame n x) := by
  by_cases h : x = 0
  · simp [piece,h]
  · simp [piece,h,Nat.pos_of_ne_zero h,frame]
    grind

theorem piece_free (p : Plan (range n) 0 d s) {x} (hx : x ∈ range n) :
    (piece n s x).Nodup := by
  by_cases h : x = 0
  · rw [piece,ite_eq_left h]
    exact thread_free p hx
  have ho {v} (hv : v ∈ frame n x) : v ∉ thread s x :=
    fun hh => frame_out p (Nat.pos_of_ne_zero h) hv (thread_in p hx hh)
  have ht : (thread s x ++ [Sum.inr (paddedTaxon n x)]).Nodup := by
    rw [List.nodup_append]
    exact ⟨thread_free p hx, by simp, by
      intro v hv u hu eq
      subst u
      exact ho (by rw [List.mem_singleton.mp hu]; simp [frame]) hv⟩
  rw [piece,ite_eq_right h,List.nodup_cons,List.nodup_cons]
  refine ⟨?_,?_,ht⟩
  · have he := ho (v := rail x) (by simp [frame])
    simp only [List.mem_cons,List.mem_append,he]
    simp [rail,pocket]
  · have he := ho (v := pocket x) (by simp [frame])
    simp only [List.mem_append,List.mem_singleton,he]
    simp [pocket]

theorem piece_inj (p : Plan (range n) 0 d s) {x y v}
    (hx : x ∈ range n) (hy : y ∈ range n)
    (hv : v ∈ piece n s x) (hw : v ∈ piece n s y) : x = y := by
  rcases piece_mem.mp hv with h|⟨ha,h⟩ <;> rcases piece_mem.mp hw with h'|⟨hb,h'⟩
  · exact thread_inj p hx hy h h'
  · exact (frame_out p hb h' (thread_in p hx h)).elim
  · exact (frame_out p ha h (thread_in p hy h')).elim
  · exact frame_inj ha hb h h'

theorem flat_free {P : ℕ → Prop} {f : ℕ → List Vertex}
    (hn : l.Nodup) (hp : ∀ x ∈ l, P x) (hf : ∀ x, P x → (f x).Nodup)
    (hi : ∀ x y, P x → P y → ∀ v ∈ f x, v ∈ f y → x = y) :
    (l.flatMap f).Nodup := by
  induction l with
  | nil => simp
  | cons x l ih =>
    obtain ⟨h1,h2⟩ := List.nodup_cons.mp hn
    have hx := hp _ (List.mem_cons_self ..)
    rw [List.flatMap_cons,List.nodup_append]
    refine ⟨hf _ hx,ih h2 (fun y hy => hp y (List.mem_cons_of_mem _ hy)),?_⟩
    intro v hv u hu eq
    subst u
    obtain ⟨y,hy,h⟩ := List.mem_flatMap.mp hu
    exact h1 ((hi x y hx (hp y (List.mem_cons_of_mem _ hy)) v hv h).symm ▸ hy)

theorem sides_free (n : ℕ) : (sideTaxa n).Nodup := by
  exact List.nodup_range.map (fun _ _ h => Nat.add_right_cancel h)

def upright (n : ℕ) (s : Trail) : List ℕ → List Vertex × Draw
  | [] => (s 0,.tip 0)
  | x :: l =>
    ([],.join (rail x) []
      (.join (pocket x) (recv x :: s x) (.tip x) [] (.tip (paddedTaxon n x)))
      (upright n s l).1 (upright n s l).2)

def chosen (n : ℕ) (d : Draw) : List ℕ → Draw
  | [] => d
  | x :: l => .join (rail x) [pocket x] (.tip (paddedTaxon n x)) [] (chosen n d l)

theorem vert_nodes (h : ∀ x ∈ l, 0 < x) :
    (upright n s l).1 ++ (upright n s l).2.nodes = (l ++ [0]).flatMap (piece n s) := by
  induction l with
  | nil => simp [upright,piece,thread,Draw.nodes]
  | cons x l ih =>
    have hx := (h _ (List.mem_cons_self ..)).ne'
    simp only [List.cons_append,List.flatMap_cons]
    rw [←ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]
    simp [upright,Draw.nodes,piece,thread,hx,List.append_assoc]

theorem picked_nodes : (chosen n d l).nodes = l.flatMap (frame n) ++ d.nodes := by
  induction l with
  | nil => simp [chosen]
  | cons x l ih => simp [chosen,Draw.nodes,frame,ih]

theorem side_anchor {x : ℕ} (p : Plan (range n) 0 d s) :
    x ∈ sideTaxa n ++ [0] ↔ x ∈ range n := by
  have h := mem_range.mp p.lead
  simp only [List.mem_append,List.mem_singleton,side_mem,mem_range]
  omega

theorem upright_free (p : Plan (range n) 0 d s) :
    (upright n s (sideTaxa n)).2.nodes.Nodup := by
  have hn : (sideTaxa n ++ [0]).Nodup := by
    simp [List.nodup_append,sides_free,side_mem]
    exact fun x h hx => h.ne'
  have h : ((upright n s (sideTaxa n)).1 ++ (upright n s (sideTaxa n)).2.nodes).Nodup := by
    rw [vert_nodes (fun _ h => (side_mem.mp h).1)]
    exact flat_free (P := (· ∈ range n)) hn (fun _ => (side_anchor p).mp)
      (fun _ => piece_free p) (fun _ _ hx hy _ => piece_inj p hx hy)
  exact (List.nodup_append.mp h).2.1

theorem chosen_free (p : Plan (range n) 0 d s) :
    (chosen n d (sideTaxa n)).nodes.Nodup := by
  rw [picked_nodes,List.nodup_append]
  refine ⟨?_,p.nd,?_⟩
  · exact flat_free (P := (0 < ·)) (sides_free n) (fun _ h => (side_mem.mp h).1)
      (fun _ _ => by simp [frame,rail,pocket]) (fun _ _ hx hy _ => frame_inj hx hy)
  · intro v hv u hu eq
    subst u
    obtain ⟨x,hx,h⟩ := List.mem_flatMap.mp hv
    exact frame_out p (side_mem.mp hx).1 h hu

theorem strand_vertices (p : Plan (range n) 0 d s) {v : Vertex} :
    (∃ x ∈ range n, v ∈ thread s x) ↔ v ∈ d.nodes := by
  constructor
  · rintro ⟨x,hx,hv⟩
    exact thread_in p hx hv
  · intro hv
    obtain ⟨x,hx,h⟩ := (p.nodes _).mp hv
    rcases h with h|⟨hn,h|h⟩
    · exact ⟨x,hx,thread_mem.mpr (Or.inr (Or.inl h))⟩
    · obtain ⟨y,hy,h⟩ := (p.donors v).mpr ⟨_,hx,hn,h⟩
      exact ⟨y,hy,thread_mem.mpr (Or.inl h)⟩
    · exact ⟨x,hx,thread_mem.mpr (Or.inr (Or.inr ⟨hn,h⟩))⟩

theorem full_start (hn : 2 ≤ n) :
    ∃ x l, sideTaxa n = x::l := by
  have h : 1 ∈ sideTaxa n := side_mem.mpr (by omega)
  cases he : sideTaxa n with
  | nil => simp [he] at h
  | cons x l => exact ⟨_,_,rfl⟩

theorem same_vertices (p : Plan (range n) 0 d s) (hn : 2 ≤ n) :
    (upright n s (sideTaxa n)).2.nodes.toFinset = (chosen n d (sideTaxa n)).nodes.toFinset := by
  have h1 : (upright n s (sideTaxa n)).1 = [] := by
    obtain ⟨x,l,hl⟩ := full_start hn
    rw [hl,upright]
  have he := vert_nodes (s := s) (n := n) (l := sideTaxa n) (fun _ h => (side_mem.mp h).1)
  rw [h1,List.nil_append] at he
  ext v
  simp only [he,picked_nodes,List.mem_toFinset,List.mem_flatMap,piece_mem,List.mem_append,
    List.mem_singleton,←strand_vertices p]
  have h0 := mem_range.mp p.lead
  simp only [side_mem,mem_range]
  grind

theorem upright_clean (p : Plan (range n) 0 d s) :
    (upright n s (sideTaxa n)).2.clean := by
  have hs {x} (hx : x ∈ range n) (v) (hv : v ∈ s x) : tags v = none := by
    obtain ⟨_,_,_,rfl⟩ := p.origin hx hv
    rfl
  suffices ∀ l : List ℕ, (∀ x ∈ l, x ∈ range n) →
      (∀ v ∈ (upright n s l).1, tags v = none) ∧ (upright n s l).2.clean from
    (this _ (fun _ h => mem_range.mpr (side_mem.mp h).2)).2
  intro l hl
  induction l with
  | nil => exact ⟨hs p.lead,trivial⟩
  | cons x l ih =>
    obtain ⟨ha,hb⟩ := ih (fun y hy => hl _ (List.mem_cons_of_mem _ hy))
    have hx := hs (hl _ (List.mem_cons_self ..))
    simp only [upright, Draw.clean,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,
      implies_true,and_true,true_and,rail,pocket,recv,tags_mark,hb]
    exact ⟨ha,hx⟩

theorem chosen_clean (p : Plan (range n) 0 d s) : (chosen n d l).clean := by
  induction l with
  | nil => exact p.clean
  | cons x l ih => simp [chosen,Draw.clean,rail,pocket,ih]

theorem upright_erase :
    (upright n s (sideTaxa n)).2.erase = paddedCaterpillar n := by
  unfold paddedCaterpillar
  induction sideTaxa n with
  | nil => rfl
  | cons x l ih => exact congrArg (Tree.fork (.fork (.leaf x) (.leaf (paddedTaxon n x)))) ih

theorem chosen_erase :
    (chosen n d (sideTaxa n)).erase = addDummyBackbone n d.erase := by
  unfold addDummyBackbone
  induction sideTaxa n with
  | nil => rfl
  | cons x l ih => exact congrArg (Tree.fork (.leaf (paddedTaxon n x))) ih

theorem upright_mids (l : List ℕ) :
    (upright n s l).1 ++ (upright n s l).2.mids =
      l.flatMap (fun x => recv x :: s x) ++ s 0 := by
  induction l with
  | nil => simp [upright, Draw.mids]
  | cons x l ih =>
    rw [List.flatMap_cons,List.append_assoc,←ih]
    simp [upright, Draw.mids]

theorem endpoints (p : Plan (range n) 0 d s) (hn : 2 ≤ n) (i : ℕ)
    (hi : i ∈ (sideTaxa n).toFinset) :
    donor i ∈ (upright n s (sideTaxa n)).2.mids ∧
    recv i ∈ (upright n s (sideTaxa n)).2.mids := by
  have h := upright_mids (n := n) (s := s) (sideTaxa n)
  have h1 : (upright n s (sideTaxa n)).1 = [] := by
    obtain ⟨x,l,hl⟩ := full_start hn
    rw [hl,upright]
  rw [h1,List.nil_append] at h
  rw [h]
  have hc := List.mem_toFinset.mp hi
  have hx := side_mem.mp hc
  refine ⟨?_, List.mem_append_left _ (List.mem_flatMap.mpr ⟨_,hc,List.mem_cons_self ..⟩)⟩
  obtain ⟨x,hx,hv⟩ := (p.donors _).mpr ⟨i,mem_range.mpr hx.2,hx.1.ne',rfl⟩
  by_cases he : x = 0
  · exact List.mem_append_right _ (he ▸ hv)
  · exact List.mem_append_left _ (List.mem_flatMap.mpr
      ⟨x,side_mem.mpr ⟨Nat.pos_of_ne_zero he,mem_range.mp hx⟩,List.mem_cons_of_mem _ hv⟩)

end Graft

end
end FixedTreeParsimony
