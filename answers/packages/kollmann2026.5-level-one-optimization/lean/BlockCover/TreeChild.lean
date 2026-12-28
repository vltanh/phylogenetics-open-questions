module

public import BlockCover.Missing

set_option autoImplicit false

@[expose] public section

namespace BlockCover
open Finset Relation

noncomputable section
open scoped Classical
open Network

variable {N M B H T U P Q : Network} {x y z u v w a b r : ℕ}
variable {A Y Z K : Finset ℕ} {p q : Pair} {e : Arc} {S I O : List Pair}

lemma bad_miss (h : LevelOne N) : ¬N.Good → Miss N := by
  apply level_induction h
  · intro N h a bad
    rcases a.cases h with t|⟨r,g⟩
    · exact (bad (Or.inl t.2)).elim
    exact g.bad bad
  intro B H l b k m _ ib _ n
  by_cases e : H.reticulations = ∅
  · exact Miss.above l b.1 k.1 (ib fun g => n ((l.good b.1 k.1 m).mpr ⟨g,e⟩))
  exact l.proper b k m e

lemma tree_cover (t : N.Tree) : FiniteCover N :=
  (universal_iff t.1).mpr (fun _ d => (t.restricts (d.displays t.1)).common)

lemma universal_cover (b : N.Binary) (h : Universal N) : FiniteCover N := by
  obtain ⟨S,m,_,p⟩ := h
  apply finite_iff.mpr
  intro T d
  obtain ⟨U,t,q,e⟩ := d.representative b
  exact ⟨S,⟨m.1,m.2.2,(q.finish e (p _ t).1).1⟩,m.2.1⟩

/-- A tree-child row may depend on the original row, but must handle all its hits. -/
def Dominates (N : Network) : Prop :=
  ∀ S, MinimalReduction N S → ∃ O, MinimalReduction N O ∧ TreeChildSequence O ∧
    ∀ M, N.TreeDisplay M → Reduced N M S false → Reduced N M O false

lemma good_rows (h : LevelOne N) : N.Good → FiniteCover N ∧ Dominates N := by
  apply level_induction h
  · intro N h a good
    rcases a.cases h with t|⟨r,g⟩
    · exact ⟨tree_cover t,
        fun S m => ⟨_,m,t.tc m,fun _ _ r => r⟩⟩
    have v := g.good_rows good
    obtain ⟨S,s,tc,q⟩ := v
    exact ⟨universal_cover h.1 ⟨_,s,tc,q⟩,fun _ _ => ⟨_,s,tc,fun M d _ => q M d⟩⟩
  intro B H l b k m _ ib _ good
  obtain ⟨good,e⟩ := (l.good b.1 k.1 m).mp good
  obtain ⟨f,dom⟩ := ib good
  have t : H.Tree := ⟨k.1,e⟩
  refine ⟨(finite_parts l b.1 k.1).mpr ⟨f,tree_cover t⟩,?_⟩
  intro S hs
  obtain ⟨I,O,z⟩ := l.factor b.1 k.1 hs
  obtain ⟨i,o⟩ := z.rows b.1 k.1
  obtain ⟨R,r,u,c⟩ := dom O o
  have w := compose H.root k.1 i r
  refine ⟨_,(w.full b.1 k.1 l).1,assemble_tc l k.1 i r (t.tc i) u,?_⟩
  intro M d
  rcases (l.tree_display b.1 k.1).mp d with ⟨dt,n⟩|⟨T,U,dt,du,a,rfl⟩
  · rw [z.skip_ok l b.1 k.1 dt.display n,w.skip_ok l b.1 k.1 dt.display n]
    exact c _ dt
  by_cases n : T.arcs = ∅
  · rw [empty_from_leaf n a,fill_tip,z.only_ok l b.1 k.1 du.display,w.only_ok l b.1 k.1 du.display]
    simp
  rw [z.both_ok l b.1 k.1 dt.display du.display a n,w.both_ok l b.1 k.1 dt.display du.display a n]
  exact And.imp (c _ dt) id

lemma Dominates.transform (d : Dominates N) (h : N.Binary)
    {F : Finset (List Pair)} (f : Cover N F false false) :
    ∃ G, Cover N G false true ∧ G.card ≤ F.card := by
  choose g m t c using fun s : F => d _ (f.1 s.val s.property).1
  refine ⟨F.attach.image g,⟨?_,?_⟩,card_image_le.trans (by rw [card_attach])⟩
  · intro S hs
    obtain ⟨s,_,rfl⟩ := mem_image.mp hs
    exact ⟨m s,fun _ => t s⟩
  intro M e
  obtain ⟨P,p,j,e⟩ := e.representative h
  obtain ⟨S,s,r⟩ := f.2 P (p.displays h)
  let u : F := ⟨S,s⟩
  exact ⟨_,mem_image_of_mem g (mem_attach _ u),(j.finish e (c u P p r).1).1,by simp⟩

lemma finite_optimal (f : FiniteCover N) : ∃ k, Optimal N false false k := by
  have e : ∃ k, ∃ F, Cover N F false false ∧ F.card = k := by
    obtain ⟨F,q,c⟩ := f
    refine ⟨_,F,⟨fun _ m => ⟨q _ m,by simp⟩,?_⟩,rfl⟩
    intro T d
    obtain ⟨S,m,r⟩ := c _ d
    exact ⟨_,m,r,by simp⟩
  exact ⟨Nat.find e,Nat.find_spec e,fun F h => Nat.find_min' e ⟨F,h,rfl⟩⟩

lemma good_optimal (h : LevelOne N) (g : N.Good) :
    ∃ k, Optimal N false false k ∧ Optimal N false true k := by
  obtain ⟨f,d⟩ := good_rows h g
  obtain ⟨k,op⟩ := finite_optimal f
  obtain ⟨F,p,a⟩ := op.1
  have low (G) (q : Cover N G false true) : k ≤ G.card :=
    op.2 G ⟨fun s hs => ⟨(q.1 _ hs).1,by simp⟩,q.2⟩
  obtain ⟨G,q,hg⟩ := d.transform h.1 p
  exact ⟨k,op,⟨G,q,(hg.trans a.le).antisymm (low _ q)⟩,low⟩

end
end BlockCover
