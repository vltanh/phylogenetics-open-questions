module

public import ExplicitCover.FanRows

set_option autoImplicit false

@[expose] public section

namespace ExplicitCover
open ExplicitCover.Tree Finset

namespace Stars
open Pairs

variable {T U V : Tree} {X Y A : Finset ℕ} {x y z n u v : ℕ} {o : Orientation}

variable {E : List Pick} {k : ℕ} {o : Orientation}

lemma path_size (a : u < n) (b : v < n) (ne : u ≠ v) (h : A ∈ path u v) :
    Target (blocks n n) A ∧ A.card = 2 := by
  have c : hub u ∈ (blocks n n).leaves := included a (hit_hub.mpr rfl)
  have d : hub v ∈ (blocks n n).leaves := included b (hit_hub.mpr rfl)
  have l : pin u v ∈ (blocks n n).leaves := included a (hit_slot.mpr ⟨rfl,b⟩)
  have r : pin v u ∈ (blocks n n).leaves := included b (hit_slot.mpr ⟨rfl,a⟩)
  have ac := Ne.symm (disjoint_pin u v u)
  have bd := Ne.symm (disjoint_pin v u v)
  have p : pin u v ≠ pin v u := fun e => ne (pin_inj.mp e).1
  simp only [path,mem_insert,mem_singleton] at h
  rcases h with rfl|rfl|rfl
  · exact ⟨⟨insert_nonempty ..,insert_subset c (singleton_subset_iff.mpr l)⟩,card_pair ac⟩
  · exact ⟨⟨insert_nonempty ..,insert_subset l (singleton_subset_iff.mpr r)⟩,card_pair p⟩
  exact ⟨⟨insert_nonempty ..,insert_subset d (singleton_subset_iff.mpr r)⟩,card_pair bd⟩

lemma edge_size (h : ValidGraph (range n) E) (a : A ∈ edges E) :
    Target (blocks n n) A ∧ A.card = 2 := by
  obtain ⟨e,b,c⟩ := mem_biUnion.mp a
  obtain ⟨l,r,d⟩ := h.2 e (List.mem_toFinset.mp b)
  exact path_size (mem_range.mp l) (mem_range.mp r) d.ne c

lemma upper (h : ValidGraph (range n) E) (c : VertexCover (range n) E k) :
    Requests (blocks n n) (edges E) id (fun _ => true) (k + E.length) := by
  obtain ⟨W,d,b,cover⟩ := c
  have hrow : ∀ u ∈ W, ∃ o, ∀ v < n, Hit n o (hub u) (pin u v) :=
    fun u hu => hub_row (mem_range.mp (d hu))
  choose! roots good using hrow
  have one (e : Pick) (m : e ∈ E) : ∃ o : Orientation, ∀ A ∈ path e.1 e.2,
      Extends o ((blocks n n).profile A true) ∨
      ∃ u ∈ W, Extends (roots u) ((blocks n n).profile A true) := by
    rcases e with ⟨u,v⟩
    obtain ⟨a,y,w⟩ := h.2 _ m
    replace a : u < n := mem_range.mp a
    replace y : v < n := mem_range.mp y
    change u < v at w
    rcases cover _ m with f|f
    · obtain ⟨o,l,r⟩ := pin_row y a w.ne.symm
      refine ⟨o,fun A ha => ?_⟩
      simp only [path,mem_insert,mem_singleton] at ha
      rcases ha with rfl|rfl|rfl
      · exact .inr ⟨u,f,good u f v y⟩
      · rw [pair_comm];exact .inl r
      exact .inl l
    obtain ⟨o,l,r⟩ := pin_row a y w.ne
    refine ⟨o,fun A ha => ?_⟩
    simp only [path,mem_insert,mem_singleton] at ha
    rcases ha with rfl|rfl|rfl
    · exact .inl l
    · exact .inl r
    exact .inr ⟨v,f,good v f u a⟩
  choose! row ok using one
  let T := blocks n n
  let O := W.toList.map roots ++ E.map row
  have size : O.length ≤ k + E.length := by simp [O,b]
  refine ⟨O.map T.canonical,by simpa using size,?_,?_⟩
  · intro S m
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp m
    exact (Proof.canonical_profile _ (blocks_wf ..) _).1
  intro A ha
  obtain ⟨e,y,u⟩ := mem_biUnion.mp ha
  have l := List.mem_toFinset.mp y
  have q : ∃ o ∈ O, Extends o (T.profile A true) := by
    rcases ok e l A u with t|⟨z,hz,t⟩
    · exact ⟨_,List.mem_append_right _ (List.mem_map_of_mem l),t⟩
    exact ⟨_,List.mem_append_left _ (List.mem_map_of_mem (mem_toList.mpr hz)),t⟩
  obtain ⟨o,a,s⟩ := q
  exact ⟨_,List.mem_map_of_mem a,
    ((Proof.canonical_profile T (blocks_wf ..) o).2 A (edge_size h ha).1 true).mpr s⟩

end Stars

end ExplicitCover
