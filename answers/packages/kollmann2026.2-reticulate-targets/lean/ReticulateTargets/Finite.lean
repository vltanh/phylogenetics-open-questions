module

public import ReticulateTargets.Transport

set_option autoImplicit false

@[expose] public section

namespace ReticulateTargets
open Finset Relation

noncomputable section

open scoped Classical

open Network

variable {B H T U : Network} {x y z : ℕ} {p : Pair} {e : Arc} {S I O : List Pair}
variable {N M : Network} {tc q : Bool}

lemma tree_short (h : N.Tree) : ShortArms N := by
  intro _ _ z
  rw [h.2] at z;simp at z

lemma tree_common (h : N.Tree) (a : N.Atom) : Common N := by
  rcases a.tree_form h with ⟨_,rfl⟩|⟨σ,rfl⟩
  · exact tip_common _
  exact F_common.rename F_binary σ

lemma short_common (h : LevelOne N) : ShortArms N → Common N := by
  apply level_induction h
  · intro N h a sh
    rcases a.cases h with t|⟨r,g⟩
    · exact tree_common t a
    rcases g.short_form sh with ⟨_,σ,rfl⟩|⟨_,σ,rfl⟩
    · exact C_common.rename C_binary σ
    exact D_common.rename D_binary σ
  intro B H l b k _ _ ib ik s
  obtain ⟨p,t⟩ := (l.short_iff b.1 k.1).mp s
  exact l.common b k (ib p) (ik t)

lemma wide_miss (h : LevelOne N) : ¬ShortArms N → Miss N false true := by
  apply level_induction h
  · intro N h a sh
    rcases a.cases h with t|⟨r,g⟩
    · exact (sh (tree_short t)).elim
    exact long_miss g (by_contra fun c => sh (g.lengths.mpr c))
  intro B H l b k _ _ ib ik s
  by_cases p : ShortArms B
  · exact l.miss_inner b.1 k.1 (ik (fun e => s ((l.short_iff b.1 k.1).mpr ⟨p,e⟩)))
  exact l.miss_outer b.1 k.1 (ib p)

lemma Miss.to_tc (m : Miss N false true) : Miss N true false := by
  obtain ⟨T,t,c,_,h⟩ := m
  exact ⟨T,t,c,by simp,fun S hs _ => h S hs (by simp)⟩

lemma bad_miss (h : LevelOne N) : ¬N.Good → Miss N true false := by
  apply level_induction h
  · intro N h a bad
    by_cases p : ShortArms N
    · rcases a.cases h with t|⟨r,g⟩
      · exact (bad (Or.inl t.2)).elim
      obtain ⟨_,σ,rfl⟩ := (g.short_form p).resolve_left fun z => bad z.1
      exact D_miss.rename D_binary σ
    exact (wide_miss h p).to_tc
  intro B H l b k m _ ib _ n
  by_cases e : H.reticulations = ∅
  · exact l.miss_outer b.1 k.1 (ib fun g => n ((l.good b.1 k.1 m).mpr ⟨g,e⟩))
  exact l.proper b k m e

lemma Miss.infinite (m : Miss N tc q) (h : N.Binary) : ¬FiniteCover N tc := by
  obtain ⟨T,d,_,_,bad⟩ := m
  intro f
  obtain ⟨S,⟨s,c⟩,r⟩ := (finite_iff h tc).mp f T d
  exact bad S s c r

lemma Common.ordinary (c : Common N) (h : N.Binary) : FiniteCover N false := by
  apply (finite_iff h false).mpr
  intro M d
  obtain ⟨S,s,r⟩ := c M d
  exact ⟨_,⟨s,by simp⟩,r.weaker⟩

/-- A tree-child row may depend on the original row, but must handle all its hits. -/
def Dominates (N : Network) : Prop :=
  ∀ S, MinimalReduction N S → ∃ O, MinimalReduction N O ∧ TreeChildSequence O ∧
    ∀ M, N.Display M → Reduced N M S false → Reduced N M O false

lemma good_rows (h : LevelOne N) : N.Good → FiniteCover N false ∧ Dominates N := by
  apply level_induction h
  · intro N h a good
    rcases a.cases h with t|⟨r,g⟩
    · exact ⟨(tree_common t a).ordinary h.1,
        fun S m => ⟨_,m,t.tc m,fun _ _ r => r⟩⟩
    obtain ⟨σ,rfl⟩ := g.good_form good
    obtain ⟨S,s,tc,q⟩ := C_universal.rename C_binary σ
    exact ⟨(C_common.rename C_binary σ).ordinary h.1,
      fun _ _ => ⟨_,s,tc,fun M d _ => q M d⟩⟩
  intro B H l b k m _ ib _ good
  obtain ⟨good,e⟩ := (l.good b.1 k.1 m).mp good
  obtain ⟨f,dom⟩ := ib good
  have t : H.Tree := ⟨k.1,e⟩
  have sb : ShortArms B := by_contra fun wide => (wide_miss b wide).infinite b.1 f
  refine ⟨(short_common (l.level b k) ((l.short_iff b.1 k.1).mpr
    ⟨sb,tree_short t⟩)).ordinary (l.binary b.1 k.1),?_⟩
  intro S hs
  obtain ⟨I,O,z⟩ := l.factor b.1 k.1 hs
  obtain ⟨i,o⟩ := z.rows b.1 k.1
  obtain ⟨R,r,u,c⟩ := dom O o
  have w := compose H.root k.1 i r
  refine ⟨_,(w.full b.1 k.1 l).1,assemble_tc l k.1 i r (t.tc i) u,?_⟩
  intro M d
  rcases (l.display_iff b.1 k.1).mp d with ⟨dt,n⟩|⟨T,U,dt,du,a,rfl⟩
  · rw [z.skip_ok l b.1 k.1 dt n,w.skip_ok l b.1 k.1 dt n]
    exact c _ dt
  by_cases n : T.arcs = ∅
  · rw [empty_from_leaf n a,fill_tip,z.only_ok l b.1 k.1 du,w.only_ok l b.1 k.1 du]
    simp
  rw [z.both_ok l b.1 k.1 dt du a n,w.both_ok l b.1 k.1 dt du a n]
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
  obtain ⟨P,p,j⟩ := (sub_iff h).mp e
  obtain ⟨S,s,r⟩ := f.2 P (p.sub h)
  let u : F := ⟨S,s⟩
  exact ⟨_,mem_image_of_mem g (mem_attach _ u),
    (iso_reduced j (p.binary h) _ _ _).mpr (c u P p r)⟩

lemma finite_optimal (f : FiniteCover N tc) : ∃ k, Optimal N false tc k := by
  have e : ∃ k, ∃ F, Cover N F false tc ∧ F.card = k := by
    obtain ⟨_,q⟩ := f
    exact ⟨_,_,q,rfl⟩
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
end ReticulateTargets
