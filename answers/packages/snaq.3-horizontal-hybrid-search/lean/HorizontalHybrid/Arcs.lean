module

public import HorizontalHybrid.Orient

set_option autoImplicit false

@[expose] public section

namespace HorizontalHybrid
noncomputable section
open Finset

variable {G : Network} {a b x y z u v w h : Vertex G} {e f k r : Edge G}
  {c d : List (Vertex G)} {P Q : Edge G → Prop} {U : Vertex G → Prop}
variable {dir : Edge G → Bool} {A : List (Arc G)} {age : RootVertex G → ℕ}
    {a₀ : Arc G} {u₀ v₀ : RootVertex G}

open scoped Classical

@[simp] lemma embed_eq : embed x = embed y ↔ x = y :=
  ⟨fun h => Fin.ext (congrArg (fun z : RootVertex G => z.val) h),congrArg _⟩

@[simp] lemma embed_ne (x : Vertex G) : embed x ≠ crown G := fun h =>
  x.isLt.ne (congrArg Fin.val h)

@[simp] lemma crown_ne (x : Vertex G) : crown G ≠ embed x := Ne.symm (embed_ne _)

lemma root_split (x : RootVertex G) : x = crown G ∨ ∃ v, x = embed v := by
  by_cases t : x.val = G.vertices
  · exact Or.inl (Fin.ext t)
  exact Or.inr ⟨⟨x.val,by have := x.isLt;omega⟩,rfl⟩

def top (dir : Edge G → Bool) (e : Edge G) :=
  if e ∈ G.hybrid ∨ dir e then (G.endpoint e).1 else (G.endpoint e).2

def bot (dir : Edge G → Bool) (e : Edge G) :=
  if e ∈ G.hybrid ∨ dir e then (G.endpoint e).2 else (G.endpoint e).1

lemma way (dir : Edge G → Bool) (e : Edge G) : joins e (top dir e) (bot dir e) := by
  unfold top bot
  split
  · exact atEnds _
  exact (atEnds _).rev

lemma marked_top (dir : Edge G → Bool) (m : e ∈ G.hybrid) :
    top dir e = (G.endpoint e).1 := by simp [top,m]

lemma marked_bot (dir : Edge G → Bool) (m : e ∈ G.hybrid) :
    bot dir e = (G.endpoint e).2 := by simp [bot,m]

def birth (r : Edge G) : Arc G := ⟨crown G,embed (G.endpoint r).1,false⟩

def mate (r : Edge G) : Arc G := ⟨crown G,embed (G.endpoint r).2,decide (r ∈ G.hybrid)⟩

def direct (dir : Edge G → Bool) (e : Edge G) : Arc G :=
  ⟨embed (top dir e),embed (bot dir e),decide (e ∈ G.hybrid)⟩

def pieces (r : Edge G) (dir : Edge G → Bool) (e : Edge G) : List (Arc G) :=
  if e = r then [birth r,mate r] else [direct dir e]

lemma flatten_arcs (r : Edge G) (dir : Edge G → Bool) :
    orientedArcs G r dir = (List.finRange G.edges).flatMap (pieces r dir) := by
  unfold orientedArcs
  congr 1
  ext e : 1
  by_cases h : e = r
  · subst e
    simp [pieces,birth,mate]
  by_cases m : e ∈ G.hybrid <;> cases t : dir e <;>
    simp [pieces,h,m,direct,top,bot,t]

lemma mem_arcs : a₀ ∈ orientedArcs G r dir ↔
    a₀ = birth r ∨ a₀ = mate r ∨ ∃ e, e ≠ r ∧ a₀ = direct dir e := by
  rw [flatten_arcs,List.mem_flatMap]
  constructor
  · rintro ⟨e,_,p⟩
    by_cases h : e = r
    · simp [pieces,h] at p
      exact p.imp_right Or.inl
    exact Or.inr (Or.inr ⟨e,h,by simpa [pieces,h] using p⟩)
  rintro (rfl|rfl|⟨e,p,rfl⟩)
  · exact ⟨r,List.mem_finRange _,by simp [pieces]⟩
  · exact ⟨r,List.mem_finRange _,by simp [pieces]⟩
  exact ⟨e,List.mem_finRange _,by simp [pieces,p]⟩

def incoming (r : Edge G) (dir : Edge G → Bool) (x : Vertex G) (e : Edge G) :=
  if e = r then touches e x else bot dir e = x

lemma incoming.touch (s : incoming r dir x e) : touches e x := by
  unfold incoming at s
  split at s
  · exact s
  exact s ▸ (way dir e).right

lemma incoming.terminal (s : incoming r dir x e) (d : e ≠ r) : bot dir e = x := by
  simpa [incoming,d] using s

lemma is_incoming (d : e ≠ r) (p : bot dir e = x) : incoming r dir x e := by
  simp [incoming,d,p]

lemma arc_degree (r : Edge G) (dir : Edge G → Bool) (test : Arc G → Bool) :
    ((orientedArcs G r dir).filter test).length =
      ∑ e, ((pieces r dir e).filter test).length := by
  rw [flatten_arcs,List.filter_flatMap,List.length_flatMap,← List.sum_toFinset _
    (List.nodup_finRange _),List.toFinset_finRange]

lemma crown_degrees (r : Edge G) (dir : Edge G → Bool) :
    indegree (orientedArcs G r dir) (crown G) = 0 ∧
    outdegree (orientedArcs G r dir) (crown G) = 2 := by
  unfold indegree outdegree
  rw [arc_degree,arc_degree]
  constructor
  · exact sum_eq_zero (fun e _ => by unfold pieces;split <;> simp [birth,mate,direct])
  rw [sum_eq_single r]
  · simp [pieces,birth,mate]
  · intro e _ ne
    simp [pieces,ne,direct]
  simp

lemma IsSimpleBinaryCactus.piece (n : IsSimpleBinaryCactus G)
    (r e : Edge G) (dir : Edge G → Bool) (x : Vertex G) :
    indegree (pieces r dir e) (embed x) = (if incoming r dir x e then 1 else 0) ∧
    indegree (pieces r dir e) (embed x) + outdegree (pieces r dir e) (embed x) =
      (if touches e x then 1 else 0) := by
  have t : touches e x ↔ top dir e = x ∨ bot dir e = x :=
    ⟨fun p => ((way dir e).ends p).imp Eq.symm Eq.symm,
      fun p => p.elim (fun h => h ▸ (way dir e).left) (fun h => h ▸ (way dir e).right)⟩
  by_cases b : e = r
  · subst e
    have d := n.2.1 r
    by_cases s : (G.endpoint r).1 = x
    · subst x
      simp [indegree,outdegree,pieces,incoming,touches,birth,mate,Ne.symm d]
    by_cases l : (G.endpoint r).2 = x <;>
      simp [indegree,outdegree,pieces,incoming,touches,birth,mate,s,l]
  have d := n.ne (way dir e)
  by_cases s : top dir e = x
  · subst x
    simp [indegree,outdegree,pieces,b,incoming,direct,t,Ne.symm d]
  by_cases l : bot dir e = x <;>
    simp [indegree,outdegree,pieces,b,incoming,direct,t,s,l]

def inSet (r : Edge G) (dir : Edge G → Bool) (x : Vertex G) :=
  univ.filter (incoming r dir x)

lemma inSet_mem : e ∈ inSet r dir x ↔ incoming r dir x e := by simp [inSet]

lemma IsSimpleBinaryCactus.input (n : IsSimpleBinaryCactus G)
    (r : Edge G) (dir : Edge G → Bool) (x : Vertex G) :
    indegree (orientedArcs G r dir) (embed x) = (inSet r dir x).card := by
  unfold indegree
  rw [arc_degree]
  calc
    _ = ∑ e, if incoming r dir x e then 1 else 0 := sum_congr rfl (fun e _ =>
      (n.piece r e dir x).1)
    _ = _ := by rw [sum_boole,Nat.cast_id];rfl

lemma IsSimpleBinaryCactus.incidence (n : IsSimpleBinaryCactus G)
    (r : Edge G) (dir : Edge G → Bool) (x : Vertex G) :
    indegree (orientedArcs G r dir) (embed x) +
      outdegree (orientedArcs G r dir) (embed x) = degree G x := by
  unfold indegree outdegree
  rw [arc_degree,arc_degree,← sum_add_distrib]
  calc
    _ = ∑ e, if touches e x then 1 else 0 := sum_congr rfl (fun e _ =>
      (n.piece r e dir x).2)
    _ = _ := by rw [sum_boole,Nat.cast_id];rfl

lemma has_input (d : 0 < indegree A u₀) : ∃ a ∈ A, a.child = u₀ := by
  unfold indegree at d
  obtain ⟨a,p⟩ := List.length_pos_iff_exists_mem.mp d
  obtain ⟨m,s⟩ := List.mem_filter.mp p
  exact ⟨a,m,of_decide_eq_true s⟩

lemma has_output (d : 0 < outdegree A u₀) : ∃ a ∈ A, a.parent = u₀ := by
  unfold outdegree at d
  obtain ⟨a,p⟩ := List.length_pos_iff_exists_mem.mp d
  obtain ⟨m,s⟩ := List.mem_filter.mp p
  exact ⟨a,m,of_decide_eq_true s⟩

lemma incoming.of_mark (m : e ∈ G.hybrid) (d : (G.endpoint e).2 = x) :
    incoming r dir x e := by
  by_cases b : e = r
  · rw [incoming,ite_eq_left b]
    exact Or.inr d
  exact is_incoming b ((marked_bot dir m).trans d)

lemma incoming.mark (p : incoming r dir x e) (m : e ∈ G.hybrid) (s : r ∉ G.hybrid) :
    (G.endpoint e).2 = x := (marked_bot dir m).symm.trans
  (p.terminal (fun w => s (w ▸ m)))

def orient (r : Edge G) (e : Edge G) : Bool :=
  decide (side r e (G.endpoint e).1)

lemma Screen.direction (s : Screen G r) (n : IsSimpleBinaryCactus G) (p : kept e) :
    incoming r (orient r) x e ↔ entersTree r x e := by
  by_cases d : e = r
  · subst e
    simp [incoming,entersTree,p]
  have v : entersTree r (bot (orient r) e) e := by
    by_cases m : e ∈ G.hybrid
    · rw [marked_bot _ m]
      exact s.hybrid n m p
    refine ⟨p,(way _ _).right,Or.inr ?_⟩
    by_cases t : side r e (G.endpoint e).1
    · simpa [bot,m,orient,t] using t.other (atEnds e) n p
    simp [bot,m,orient,t]
  rw [incoming,ite_eq_right d]
  refine ⟨fun b => b ▸ v,fun h => ?_⟩
  by_contra b
  rcases (way (orient r) e).ends h.2.1 with w|w
  · exact (n.cover r (way (orient r) e)).elim
      (fun t => (h.2.2.resolve_left d) (w.symm ▸ t)) (v.2.2.resolve_left d)
  exact b w.symm

end
end HorizontalHybrid
