module

public import FixedTreeParsimony.Upper

set_option autoImplicit false

@[expose] public section

namespace FixedTreeParsimony

open Finset
open scoped BigOperators

noncomputable section

open scoped Classical

variable {T : Tree} {V : Finset Vertex} {a : Finset Arc}
    {r : Vertex} {lab : Vertex → Option ℕ}

theorem sibling {u : Address} {b : Bool} (h : u ++ [b] ∈ addresses T) :
    u ++ [!b] ∈ addresses T := by
  induction T generalizing u with
  | leaf x => simp [addresses] at h
  | fork l r ih ir =>
    cases u with
    | nil => simp
    | cons c u =>
      simp only [List.cons_append,addresses_branch] at *
      cases c
      · exact ih h
      · exact ir h

theorem Wiring.not_unary (s : Wiring T V a r lab) {u : Address} (hu : u ∈ addresses T) :
    outDegree a (s.atV u) ≠ 1 := by
  intro h
  obtain ⟨d,hd⟩ := card_eq_one.mp h
  have hh : d ∈ a ∧ d.1 = s.atV u := mem_filter.mp (show d ∈ a.filter (fun e => e.1 = s.atV u) by rw [hd]; simp)
  obtain ⟨e,he,h'⟩ := (s.arcs _).mp hh.1
  obtain ⟨hx,_,b,hb⟩ := edge_spec he
  have h1 : u = e.1 := by
    have hv := line_source h'
    rw [hh.2] at hv
    rcases List.mem_cons.mp hv with hv|hv
    · exact s.inj hu hx hv
    · exact ((s.mid _ he _ hv).2.2 _ hu rfl).elim
  let f := (e.1, e.1 ++ [!b])
  have h2 : e.1 ++ [!b] ∈ addresses T :=
    sibling (b := b) (by rw [←hb]; exact (edge_spec he).2.1)
  have hf : f ∈ treeArcs T := by
    simp [treeArcs,f,hx,h2]
  obtain ⟨v,hv⟩ := line_next (w := s.w f) (x := s.atV f.1) (y := s.atV f.2)
    (List.mem_cons_self ..)
  have hh' : (s.atV f.1,v) = d := by
    rw [←mem_singleton,←hd]
    exact mem_filter.mpr ⟨(s.arcs _).mpr ⟨_,hf,hv⟩,by rw [h1]⟩
  have he' := s.owners he hf h' hv (congrArg Prod.snd hh'.symm)
  have he2 := congrArg Prod.snd he'
  simp [f,hb] at he2

theorem Wiring.unary_location (s : Wiring T V a r lab) {v}
    (hv : v ∈ V) (h : outDegree a v = 1) : ∃ e ∈ treeArcs T, v ∈ s.w e := by
  rcases s.cover _ hv with ⟨u,hu,rfl⟩|h'
  · exact (s.not_unary hu h).elim
  · exact h'

theorem Draw.source (d : Draw) (hc : d.clean) {e : Arc} (he : e ∈ d.arcs) :
    tags e.1 = none := by
  induction d with
  | tip x => simp [arcs] at he
  | join x p l q r ih ir =>
    obtain ⟨ht,hp,hq,hl,hr⟩ := hc
    simp only [arcs,mem_union] at he
    rcases he with (h|h)|(h|h)
    · rcases List.mem_cons.mp (line_source h) with h|h
      · rwa [h]
      · exact hp _ h
    · exact ih hl h
    · rcases List.mem_cons.mp (line_source h) with h|h
      · rwa [h]
      · exact hq _ h
    · exact ir hr h

namespace Cut

variable {n i : ℕ} {v : Vertex} {f : Site}

theorem point_tip (f : Site) (hi : i < n) (b : Bool) :
    (point f i b,.inr (tax i b 0)) ∈ (drawing f n).arcs := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [drawing,Draw.arcs,mem_union]
    by_cases h : i = n
    · subst i
      left
      right
      cases b <;> simp [pairDraw,branch,Draw.arcs,Draw.top]
    · exact Or.inr (Or.inr (ih (by omega)))

theorem mid_name (hv : v ∈ (drawing f n).mids) : ∃ i ∈ range n, v = donor i ∨ v = recv i := by
  induction n with
  | zero => simp [drawing,Draw.mids] at hv
  | succ n ih =>
    simp only [drawing,Draw.mids,List.nil_append,List.mem_append] at hv
    rcases hv with hv|hv
    · refine ⟨_,mem_range.mpr (Nat.lt_succ_self n),?_⟩
      cases he : f n <;> simp [pairDraw,branch,Draw.mids,point,he] at hv <;> grind
    · obtain ⟨i,hi,h⟩ := ih hv
      exact ⟨_,mem_range.mpr ((mem_range.mp hi).trans (Nat.lt_succ_self _)),h⟩

theorem pendant (n : ℕ) (f : Site) : (witness n f).pendant := by
  obtain ⟨w,_,hw⟩ := Draw.wired _ (drawing_free f n) (drawing_clean f n)
  constructor
  · intro v hv _ h
    obtain ⟨e,he,hh⟩ := w.unary_location hv h
    have hm := (Draw.locate (d := drawing f n)).mpr ⟨_,he,hw ▸ hh⟩
    obtain ⟨i,hi,h'⟩ := mid_name hm
    exact ⟨_,mem_image_of_mem event hi,h'⟩
  · intro e he v hv
    obtain ⟨i,hi,rfl⟩ := mem_image.mp he
    have ht (b : Bool) : ∃ u, (point f i b,u) ∈ (witness n f).vertical ∧
        ∃ x, (witness n f).labels u = some x :=
      ⟨_,point_tip f (mem_range.mp hi) b,_,rfl⟩
    rcases hv with rfl|rfl
    · simpa [point,event] using ht (!(f i))
    · simpa [point,event] using ht (f i)

end Cut

end
end FixedTreeParsimony
