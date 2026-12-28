module

public import ExplicitCover.Listed
public import ExplicitCover.Normal

set_option autoImplicit false

@[expose] public section

namespace ExplicitCover
open Finset Raw

/-- `lem:drawing` Fresh directed graphs represent a binary tree and its restrictions. -/
theorem Proof.drawing {α : Type} (T : Tree) (ht : T.labels.Nodup)
    (W : Finset ℕ) (d : Disjoint W T.leaves) (F : Finset α) (a : α → Finset ℕ)
    (h : ∀ i ∈ F, Target T (a i)) :
    ∃ G : Network, Network.Represents T G ∧ Disjoint W G.nodes ∧ G.Tree ∧ G.Normal ∧
      ∃ f : α → Network, ∀ i ∈ F, Network.Decorates T G (a i) (f i) ∧ Subnetwork G (f i) := by
  classical
  obtain ⟨G,b,j⟩ := Network.Represents.fresh ht W d
  refine ⟨G,b,j,b.tree.1,Network.tree_normal b.tree.1,?_⟩
  have witness (i) (hi : i ∈ F) :
      ∃ P, Network.Decorates T G (a i) P ∧ Subnetwork G P := by
    obtain ⟨U,e⟩ := Tree.active (h i hi).active
    obtain ⟨M,u,v⟩ := b.decorate e
    exact ⟨M,⟨u,U,e,v⟩,u.sub b.tree.1.1⟩
  let _ : Inhabited Network := ⟨G⟩
  choose! f p q using witness
  exact ⟨f,fun i hi => ⟨p i hi,q i hi⟩⟩

/-- `lem:graphrows` The graph and tree simulations agree on reference rows and target hits. -/
theorem Proof.graph_rows (T : Tree) (G : Network) (b : Network.Represents T G)
    (A : Finset ℕ) (M : Network) (u : Network.Decorates T G A M)
    (S : List Pick) (s t : Bool) :
    (Minimal T S ↔ G.SequenceOK t S) ∧
      (Minimal T S → (Covers T S A s ↔ Reduced G M S s)) := by
  exact ⟨b.ok _,fun m => b.cover u m _⟩

/-- `thm:graphtree` Tree budgets agree under every named representation. -/
theorem Proof.graph_tree {α : Type} (T : Tree) (G : Network) (b : Network.Represents T G)
    (F : Finset α) (a : α → Finset ℕ) (f : α → Network)
    (h : ∀ i ∈ F, Network.Decorates T G (a i) (f i)) (m : α → Bool) (t : Bool) (k : ℕ) :
    G.Entries F f m t k ↔ Requests T F a m k := by
  constructor
  · rintro ⟨C,p,q,z⟩
    refine ⟨C.toList,by simpa using p,fun S hS =>
      (b.ok t).mpr (q _ (mem_toList.mp hS)),fun i hi => ?_⟩
    obtain ⟨S,n,r⟩ := z i hi
    have w := Proof.graph_rows T G b _ _ (h i hi) S (m i) t
    exact ⟨S,mem_toList.mpr n,(w.2 (w.1.mpr (q S n))).mpr r⟩
  rintro ⟨C,p,q,z⟩
  refine ⟨C.toFinset,C.toFinset_card_le.trans p,fun S hS =>
    (b.ok t).mp (q _ (List.mem_toFinset.mp hS)),fun i hi => ?_⟩
  obtain ⟨S,n,r⟩ := z i hi
  exact ⟨S,List.mem_toFinset.mpr n,((Proof.graph_rows T G b _ _ (h i hi) S (m i) t).2
    (q S n)).mp r⟩

/-- `thm:graft` Keeping the full upper network in each target enforces
survival in the substituted component. -/
theorem Proof.graft {α : Type} (B G : Network) (x : ℕ) (h : B.Link x G)
    (b : B.Binary) (g : G.Binary) (ne : B.arcs ≠ ∅) (F : Finset α)
    (f : α → Network) (d : ∀ i ∈ F, G.Display (f i)) (m : α → Bool)
    (t : Bool) (w : ∃ O, B.SequenceOK t O) (k : ℕ) :
    (B.fill x G).Entries F (fun i => B.fill x (f i)) m t k ↔
    G.Entries F f (fun _ => true) t k := by
  constructor
  · intro e
    apply translate e
    intro S ok
    obtain ⟨I,O,z⟩ := h.factor b g ok.1
    refine ⟨I,⟨(z.rows b g).1,fun a => (z.tc b g h (ok.2 a)).1⟩,fun i hi r => ?_⟩
    exact ((z.both_ok h b g b.display (d i hi) h.hole ne _).mp r).2
  intro e
  apply translate e
  obtain ⟨O,u⟩ := w
  intro I ok
  have z := compose x g ok.1 u.1
  refine ⟨_,⟨(z.full b g h).1,fun a => assemble_tc h g ok.1 u.1 (ok.2 a) (u.2 a)⟩,
    fun i hi r => ?_⟩
  exact (z.both_ok h b g b.display (d i hi) h.hole ne _).mpr
    ⟨⟨u.1.2.2,fun _ => rfl⟩,r⟩

/-- `thm:inside` Targets wholly below the substituted leaf keep ordinary coverage. -/
theorem Proof.inside {α : Type} (B G : Network) (x : ℕ) (h : B.Link x G)
    (b : B.Binary) (g : G.Binary) (F : Finset α) (f : α → Network)
    (d : ∀ i ∈ F, G.Display (f i)) (t : Bool) (w : ∃ O, B.SequenceOK t O) (k : ℕ) :
    (B.fill x G).Entries F f (fun _ => false) t k ↔
    G.Entries F f (fun _ => false) t k := by
  constructor
  · intro e
    apply translate e
    intro S ok
    obtain ⟨I,O,z⟩ := h.factor b g ok.1
    refine ⟨I,⟨(z.rows b g).1,fun a => (z.tc b g h (ok.2 a)).1⟩,fun i hi r => ?_⟩
    exact ((z.only_ok h b g (d i hi) _).mp r).1
  intro e
  apply translate e
  obtain ⟨O,u⟩ := w
  intro I ok
  have z := compose x g ok.1 u.1
  refine ⟨_,⟨(z.full b g h).1,fun a => assemble_tc h g ok.1 u.1 (ok.2 a) (u.2 a)⟩,
    fun i hi r => ?_⟩
  exact (z.only_ok h b g (d i hi) _).mpr ⟨r,by simp⟩

end ExplicitCover
