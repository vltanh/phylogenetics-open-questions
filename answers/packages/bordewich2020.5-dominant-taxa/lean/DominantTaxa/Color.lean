module
public import DominantTaxa.Graph
@[expose] public noncomputable section
namespace DominantTaxa
open Finset Relation
open scoped Classical
variable {X Y V W B C D : Nodes} {a b c u v w x y z r s k : ℕ} {E F G : Arcs}
  {L : ℕ → ℕ} {P : Table} {H : ℕ → Prop}

variable {N : Network X}

theorem displays.seen (h : displays N a b c) :
    DominantTaxa.seen N.verts N.arcs N.root (N.lab a) (N.lab b) (N.lab c) := by
  obtain ⟨F,z,u,_,l,m,t⟩ := h
  refine ⟨u,reach F u,⟨?_,?_⟩,l,m,t⟩
  · intro v _ r ne
    obtain ⟨x,p,q⟩ := (ReflTransGen.cases_tail r).resolve_left ne
    exact ⟨x,z.1 q,p⟩
  intro v i r ne
  obtain ⟨x,e⟩ := card_eq_one.mp (z.2 _ i ne)
  have j := in_parents.mp (show x ∈ parents F v by simp [e])
  exact ⟨x,z.1 j,fun y => r (ReflTransGen.tail y j)⟩

theorem paints.select (h : paints V E r s H) (t : Rooted V E r) :
    ∃ F ⊆ E, (∀ i ∈ V, i ≠ r → (parents F i).card = 1) ∧
      ∀ a b, (a,b) ∈ F → b ≠ s → (H a ↔ H b) := by
  have z (i : ℕ) (l : i ∈ V) (m : i ≠ r) :
      ∃ a, (a,i) ∈ E ∧ (i ≠ s → (H a ↔ H i)) := by
    by_cases u : i = s
    · obtain ⟨a,j⟩ := t.prev l m
      exact ⟨a,j,fun q => (q u).elim⟩
    by_cases p : H i
    · obtain ⟨a,j,k⟩ := h.1 _ l p u
      exact ⟨a,j,fun _ => iff_of_true k p⟩
    obtain ⟨a,j,k⟩ := h.2 _ l p m
    exact ⟨a,j,fun _ => iff_of_false k p⟩
  choose! f l d using z
  let F := E.filter (fun e => e.1 = f e.2)
  refine ⟨F,filter_subset _ _,?_,?_⟩
  · intro i u v
    apply card_eq_one.mpr
    refine ⟨f i,?_⟩
    ext x
    simp only [in_parents,F,mem_filter,mem_singleton]
    exact ⟨And.right,fun w => ⟨w.symm ▸ l _ u v,w⟩⟩
  intro a b i e
  obtain ⟨p,q⟩ := mem_filter.mp i
  change a = f b at q
  rw [q]
  exact d _ (t.top p).2.1 (t.not_root p) e

theorem seen.displays (p : seen N.verts N.arcs N.root (N.lab a) (N.lab b) (N.lab c))
    (i : a ∈ X) (j : b ∈ X) (k : c ∈ X) : DominantTaxa.displays N a b c := by
  obtain ⟨s,H,t,a1,b1,c1⟩ := p
  have m := N.loose
  obtain ⟨F,e,f,g⟩ := t.select m.toRooted
  have y := (N.leaf_degree a i).1
  obtain ⟨u,h,_⟩ := t.1.start m.toRooted y a1
  have start := t.outside m.toRooted (N.leaf_degree c k).1 c1
  have follow (x) (l : x ∈ N.verts) (d : H x) : reach F s x := by
    induction x using Nat.strong_induction_on with
    | ind x ih =>
      by_cases z : x = s
      · subst x
        exact .refl
      have r : x ≠ N.root := fun v => start (v ▸ d)
      obtain ⟨v,w⟩ := card_eq_one.mp (f _ l r)
      have b := in_parents.mp (show v ∈ parents F x by simp [w])
      obtain ⟨o,_,a⟩ := m.top (e b)
      exact ReflTransGen.tail (ih v a o ((g _ _ b z).mpr d)) b
  refine ⟨F,⟨e,f⟩,s,u,follow _ y a1,follow _ (N.leaf_degree b j).1 b1,?_⟩
  intro p
  apply c1
  unfold reach at p
  clear c1
  generalize N.lab c = v at p ⊢
  induction p with
  | refl => exact h
  | @tail x v _ b ih =>
    by_cases a : v = s
    · exact a.symm ▸ h
    exact (g _ _ b a).mp ih

theorem feasible.model (h : feasible k P X) (p : 2 ≤ X.card) : DominantTaxa.model k P X := by
  obtain ⟨N,t,m⟩ := h.resolve_left (by omega)
  exact ⟨_,_,_,_,N.loose,t,fun a i b j c l g => (m a i b j c l g).seen⟩

end DominantTaxa
