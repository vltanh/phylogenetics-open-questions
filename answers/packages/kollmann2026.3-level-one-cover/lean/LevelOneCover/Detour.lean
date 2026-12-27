module

public import LevelOneCover.Gluing

set_option autoImplicit false

@[expose] public section

namespace LevelOneCover
open Finset Relation

namespace Network

noncomputable section

open scoped Classical

variable {N M B H T U P Q : Network} {x y z u v w a b r : ℕ}
variable {A : Finset Arc} {Y Z K : Finset ℕ} {p : Pair} {e : Arc} {S I O : List Pair}

lemma chain_walk {L : List ℕ} (p : (x::L).IsChain N.E) (hy : y ∈ L) :
    N.Before x y := by
  induction L generalizing x with
  | nil => simp at hy
  | cons a L ih =>
    rw [List.isChain_cons_cons] at p
    rcases List.mem_cons.mp hy with eq|h
    · subst y;exact p.1.path
    exact p.1.path.trans (ih p.2 h)

lemma chain_simple (h : N.Clean) {L : List ℕ} (p : L.IsChain N.E) : L.Nodup := by
  induction L with
  | nil => simp
  | cons x L ih =>
    exact List.nodup_cons.mpr ⟨fun t => h.acyc _ (chain_walk p t),ih p.tail⟩

lemma list_of_before (h : N.Before x y) :
    ∃ M, (x::(M ++ [y])).IsChain N.E := by
  induction h using TransGen.head_induction_on with
  | single e => exact ⟨[],by simpa using e⟩
  | @head v w f _ ih =>
    obtain ⟨M,t⟩ := ih
    exact ⟨w::M,List.isChain_cons_cons.mpr ⟨f,t⟩⟩

lemma tail_erase (h : N.Clean) (f : N.E x u) (t : N.Reaches u v)
    (p : N.Before v z) : (N.trim (x,y)).Before v z := by
  induction p with
  | single e =>
    exact (show (N.trim (x,y)).E _ _ from
      trim_edge.mpr ⟨fun q => h.no_back f (q.1 ▸ t),e⟩).path
  | tail r e ih =>
    exact ih.tail (trim_edge.mpr
      ⟨fun q => h.no_back f (q.1 ▸ (t.trans r.to_reflTransGen)),e⟩)

def Detour (N : Network) :=
  ∃ x y a b c, N.E x y ∧ N.E x a ∧ N.E a b ∧ N.E b c ∧ N.Before c y

lemma long_iff (h : N.Clean) : LongShortcut N ↔ N.Detour := by
  constructor
  · rintro ⟨⟨x,y⟩,L,g,he,hl,z,_,c⟩
    obtain (_|⟨x',(_|⟨a,(_|⟨b,(_|⟨w,(_|⟨u,L⟩)⟩)⟩)⟩)⟩) := L
    all_goals simp at z
    have eq : x' = x := Option.some.inj he
    subst x'
    have p : (x::a::b::w::u::L).IsChain N.E := c.imp fun _ _ e => (mem_erase.mp e).2
    rw [List.isChain_cons_cons,List.isChain_cons_cons,List.isChain_cons_cons] at p
    obtain ⟨M,m⟩ := List.getLast?_eq_some_iff.mp (show (u::L).getLast? = some y from hl)
    exact ⟨_,_,_,_,_,g,p.1,p.2.1,p.2.2.1,chain_walk p.2.2.2 (by rw [m];simp)⟩
  rintro ⟨x,y,a,b,c,g,f,k,d,p⟩
  have ab : (N.trim (x,y)).E a b := trim_edge.mpr ⟨fun t => h.ne f t.1.symm,k⟩
  have bc : (N.trim (x,y)).E b c :=
    trim_edge.mpr ⟨fun t => h.no_back f (t.1 ▸ k.desc),d⟩
  have body : (N.trim (x,y)).Before c y := tail_erase h f (k.desc.trans d.desc) p
  obtain ⟨M,q⟩ := list_of_before body
  have xa : (N.trim (x,y)).E x a := trim_edge.mpr
    ⟨fun t => h.acyc a (t.2.symm ▸ (k.path.trans (d.path.trans p))),f⟩
  let L := x::a::b::c::(M ++ [y])
  have v : L.IsChain (N.trim (x,y)).E := List.isChain_cons_cons.mpr
    ⟨xa,List.isChain_cons_cons.mpr ⟨ab,List.isChain_cons_cons.mpr ⟨bc,q⟩⟩⟩
  exact ⟨(x,y),L,g,rfl,List.getLast?_eq_some_iff.mpr ⟨x::a::b::c::M,by simp [L]⟩,
    by simp [L],chain_simple ((N.trim_below _).clean h) v,v⟩

lemma detour_mono (sub : N.arcs ⊆ M.arcs) (q : N.Detour) : M.Detour := by
  obtain ⟨x,y,a,b,c,g,f,k,d,p⟩ := q
  exact ⟨x,y,a,b,c,sub g,sub f,sub k,sub d,
    TransGen.mono (show N.E ≤ M.E from fun _ _ e => sub e) _ _ p⟩

lemma Link.upper_arc (l : B.Link H.root H) (h : H.Clean)
    (e : (B.fill H.root H).E x y) (k : y ∈ B.nodes) : B.E x y := by
  rcases fill_edge.mp e with ⟨a,f,v⟩|f
  · rw [remap_id] at v
    exact v ▸ f
  exact (h.root _ ((l.apart _ k f.right) ▸ f)).elim

lemma Link.upper_before (l : B.Link H.root H) (h : H.Clean)
    (p : (B.fill H.root H).Before x y) (k : y ∈ B.nodes) :
    B.Before x y ∧ x ∈ B.nodes := by
  induction p with
  | single f =>
    have e := l.upper_arc h f k
    exact ⟨e.path,e.left⟩
  | tail _ f ih =>
    have e := l.upper_arc h f k
    exact ⟨(ih e.left).1.tail e,(ih e.left).2⟩

lemma Link.long_iff (l : B.Link H.root H) (b : B.Binary) (h : H.Binary) :
    LongShortcut (B.fill H.root H) ↔ LongShortcut B ∨ LongShortcut H := by
  rw [Network.long_iff (l.binary b h).clean, Network.long_iff b.clean,Network.long_iff h.clean]
  constructor
  · rintro ⟨x,y,a,u,c,g,f,k,d,p⟩
    rcases fill_edge.mp g with ⟨i,r,t⟩|r
    · left
      rw [remap_id] at t
      subst i
      obtain ⟨m,n⟩ := l.upper_before h.clean p r.right
      have d' := l.upper_arc h.clean d n
      have k' := l.upper_arc h.clean k d'.left
      exact ⟨_,_,_,_,_,r,l.upper_arc h.clean f k'.left,k',d',m⟩
    right
    have f' := (l.edge r.left).mp f
    have k' := (l.edge f'.right).mp k
    have d' := (l.edge k'.right).mp d
    exact ⟨_,_,_,_,_,r,f',k',d',(l.bottom_path p d'.right).1⟩
  exact fun t => t.elim (detour_mono l.top_in) (detour_mono l.bot_in)

lemma detour_shape (h : N.Binary) (g : N.E x y) (f : N.E x a)
    (k : N.E a b) (d : N.E b u) (p : N.Before u y) :
    y ∈ N.reticulations := by
  have alt := k.path.trans (d.path.trans p)
  rcases alt.to_reflTransGen.cases_tail with eq|⟨v,t,e⟩
  · exact (h.clean.acyc _ (eq ▸ alt)).elim
  exact (binary_child h g).resolve_left (fun z => h.clean.no_back f
    (((parents_unique.mp (parent_of_one z g) _).mp e) ▸ t))

lemma no_tree_detour (h : N.Tree) : ¬LongShortcut N := by
  rw [long_iff h.1.clean]
  rintro ⟨x,y,a,b,c,g,f,k,d,p⟩
  exact notMem_empty _ (h.2 ▸ detour_shape h.1 g f k d p)

end
end Network
end LevelOneCover
