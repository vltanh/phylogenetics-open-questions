module
public import DominantTaxa.Thin
@[expose] public noncomputable section
namespace DominantTaxa
open Finset Relation
open scoped Classical
variable {X Y V W B C D : Nodes} {a b c u v w x y z r s k : ℕ} {E F G : Arcs}
  {L : ℕ → ℕ} {P : Table} {H : ℕ → Prop}

theorem Rooted.child (t : Rooted V E r) (g : x ∈ V) (u : x ≠ r) :
    (kids E r).Nonempty := by
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    obtain ⟨v,i⟩ := t.prev g u
    by_cases s : v = r
    · subst v
      exact ⟨x,in_kids.mpr i⟩
    exact ih _ (t.top i).2.2 (t.top i).1 s

theorem Loose.binary (t : Loose V E r X L) (g : 2 ≤ X.card)
    (h : ∀ x ∈ V, x ∉ X.image L → ¬thin E x) :
    ∃ N : Network X, N.verts = V ∧ N.arcs = E ∧ N.root = r ∧ N.lab = L := by
  have two : 1 < X.card := g
  obtain ⟨a,i,b,j,z⟩ := one_lt_card.mp two
  have o : (kids E r).Nonempty := by
    by_cases x : L a = r
    · exact t.toRooted.child (t.sinks b j).1
        (fun y => z (t.inject i j (x.trans y.symm)))
    exact t.toRooted.child (t.sinks a i).1 x
  have ne : r ∉ X.image L := by
    intro k
    obtain ⟨c,l,x⟩ := mem_image.mp k
    have e := (t.sinks c l).2.2
    rw [x] at e
    exact o.ne_empty e
  have d : (kids E r).card = 2 := by
    have v := (t.deg r t.root).2.1
    by_contra e
    exact h r t.root ne ⟨by omega,fun _ _ => by simp [t.initial]⟩
  refine ⟨⟨V,E,r,L,t.root,fun _ l => t.top l,⟨by simp [t.initial],d⟩,t.inject,?_,?_⟩,
    rfl,rfl,rfl,rfl⟩
  · intro c l
    obtain ⟨q,w,e⟩ := t.sinks _ l
    have b : L c ≠ r := fun s => ne (s ▸ mem_image_of_mem _ l)
    have := card_pos.mpr (t.incoming _ q b)
    exact ⟨q,by omega,card_eq_zero.mpr e⟩
  intro v l q f
  have a1 := card_pos.mpr (t.incoming _ l q)
  have a2 := t.deg _ l
  by_contra z
  apply h _ l f
  refine ⟨by omega,?_⟩
  intro u e
  have a3 := card_pos.mpr (show (kids E v).Nonempty from ⟨_,in_kids.mpr e⟩)
  omega

theorem model.feasible (h : model k P X) : DominantTaxa.feasible k P X := by
  by_cases g : X.card ≤ 1
  · exact .inl g
  have n : 2 ≤ X.card := by omega
  have p : X.Nonempty := card_pos.mp (by omega)
  obtain ⟨V,E,r,L,t,a,m⟩ := h
  generalize z : V.card = d
  induction d using Nat.strong_induction_on generalizing V E r with
  | ind d ih =>
    by_cases f : ∃ x ∈ V, x ∉ X.image L ∧ thin E x
    · obtain ⟨x,i,j,b⟩ := f
      obtain ⟨W,F,v,l,q,y,u⟩ := b.shrink t i a m j p
      exact ih _ (l.trans_eq z) W F v q y u rfl
    push Not at f
    obtain ⟨N,h₁,h₂,h₃,h₄⟩ := t.binary n f
    subst V E r L
    exact .inr ⟨N,a,fun a i b j c y e => (m a i b j c y e).displays i j y⟩

theorem feasible.restrict (p : feasible k P X) (sub : Y ⊆ X) : feasible k P Y := by
  by_cases g : Y.card ≤ 1
  · exact .inl g
  have bound := card_le_card sub
  obtain ⟨V,E,r,L,t,a,u⟩ := p.model (by omega)
  apply model.feasible
  exact ⟨_,_,_,_,⟨t.toRooted,t.deg,t.inject.mono sub,fun i j => t.sinks _ (sub j)⟩,a,
    fun i x j y l z => u _ (sub x) _ (sub y) _ (sub z)⟩

end DominantTaxa
