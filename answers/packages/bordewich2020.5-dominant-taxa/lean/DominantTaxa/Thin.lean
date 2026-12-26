module
public import DominantTaxa.Prune
@[expose] public noncomputable section
namespace DominantTaxa
open Finset Relation
open scoped Classical
variable {X Y V W B C D : Nodes} {a b c u v w x y z r s k : ℕ} {E F G : Arcs}
  {L : ℕ → ℕ} {P : Table} {H : ℕ → Prop}

theorem replace_at_most (t : ∀ i ∈ B, i ∈ C.erase x ∨ (x ∈ C ∧ i ∈ D))
    (l : x ∈ C → D.card ≤ 1) : B.card ≤ C.card := by
  by_cases h : x ∈ C
  · have sub : B ⊆ C.erase x ∪ D := fun i j => mem_union.mpr ((t _ j).imp_right And.right)
    have := (card_le_card sub).trans (card_union_le _ _)
    have := card_erase_add_one h
    have := l h
    omega
  exact card_le_card fun i j => (mem_erase.mp ((t _ j).resolve_right fun k => h k.1)).2

theorem thin.count (y : thin E x) (m : Rooted V E r) (v : ℕ) :
    (parents (prune E x) v).card ≤ (parents E v).card ∧
    (kids (prune E x) v).card ≤ (kids E v).card := by
  constructor
  · apply replace_at_most (x := x) (D := parents E x)
    · intro i j
      obtain ⟨p,_,g|⟨g,f⟩⟩ := (prune_mem m).mp (in_parents.mp j)
      · exact .inl (mem_erase.mpr ⟨p,in_parents.mpr g⟩)
      exact .inr ⟨in_parents.mpr f,in_parents.mpr g⟩
    exact fun i => y.2 _ (in_parents.mp i)
  apply replace_at_most (x := x) (D := kids E x)
  · intro i j
    obtain ⟨_,p,g|⟨g,f⟩⟩ := (prune_mem m).mp (in_kids.mp j)
    · exact .inl (mem_erase.mpr ⟨p,in_kids.mpr g⟩)
    exact .inr ⟨in_kids.mpr g,in_kids.mpr f⟩
  exact fun _ => y.1

theorem thin.level (h : thin E x) (m : Loose V E r X L) (z : x ∈ V) (p : cap V E k) :
    cap (V.erase x) (prune E x) k := by
  have ret (i) (j : i ∈ V.erase x) (t : (parents (prune E x) i).card = 2) :
      (parents E i).card = 2 := by
    have := (h.count m.toRooted i).1
    have := (m.deg _ (mem_erase.mp j).2).1
    omega
  by_cases v : ∃ a b, (a,x) ∈ E ∧ (x,b) ∈ E
  · obtain ⟨a,b,i,j⟩ := v
    apply p.bypass z ret i j ((m.top i).2.2.trans (m.top j).2.2).ne
    intro u w t
    rcases ((prune_mem m.toRooted).mp t).2.2 with g|⟨g,f⟩
    · exact .inl g
    exact .inr ⟨card_le_one.mp (h.2 b j) _ (in_parents.mpr g) _ (in_parents.mpr i),
      card_le_one.mp h.1 _ (in_kids.mpr f) _ (in_kids.mpr j)⟩
  apply p.delete (erase_subset _ _) ret
  rintro ⟨a,b⟩ t
  exact ((prune_mem m.toRooted).mp t).2.2.resolve_right fun e => v ⟨a,b,e⟩

theorem thin.shrink (h : thin E x) (m : Loose V E r X L) (z : x ∈ V) (p : cap V E k)
    (u : realizes V E r X L P) (g : x ∉ X.image L) (l : X.Nonempty) :
    ∃ W : Nodes, ∃ F y, W.card < V.card ∧ Loose W F y X L ∧ cap W F k ∧ realizes W F y X L P := by
  have live (i) (j : i ∈ X) : L i ∈ V.erase x :=
    mem_erase.mpr ⟨fun b => g (b ▸ mem_image_of_mem _ j),(m.sinks i j).1⟩
  have can : ∃ d ∈ V.erase x, ∀ y, (x,y) ∈ E → y = d := by
    by_cases a : (kids E x).Nonempty
    · obtain ⟨d,e⟩ := a
      obtain ⟨_,w,t⟩ := m.top (in_kids.mp e)
      exact ⟨d,mem_erase.mpr ⟨t.ne',w⟩,fun _ s => card_le_one.mp h.1 _ (in_kids.mpr s) _ e⟩
    obtain ⟨i,j⟩ := l
    exact ⟨L i,live i j,fun y t => (a ⟨y,in_kids.mpr t⟩).elim⟩
  obtain ⟨d,e,q⟩ := can
  refine ⟨_,_,_,card_erase_lt_of_mem z,⟨m.toRooted.pruned e q,?_,m.inject,?_⟩,h.level m z p,?_⟩
  · intro i j
    have := m.deg _ (mem_erase.mp j).2
    have := h.count m.toRooted i
    omega
  · intro i j
    obtain ⟨_,a,b⟩ := m.sinks i j
    obtain ⟨v,w⟩ := h.count m.toRooted (L i)
    rw [b,card_empty] at w
    exact ⟨live i j,v.trans a,card_eq_zero.mp (Nat.eq_zero_of_le_zero w)⟩
  intro a i b j c y obs
  obtain ⟨s,H,t,A,B,C⟩ := u a i b j c y obs
  exact ⟨_,H,⟨t.1.prune m.toRooted q,t.2.prune m.toRooted q⟩,A,B,C⟩

end DominantTaxa
