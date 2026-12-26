module
public import DominantTaxa.Marks
@[expose] public noncomputable section
namespace DominantTaxa
open Finset Relation
open scoped Classical
variable {X Y V W B C D : Nodes} {a b c u v w x y z r s k : ℕ} {E F G : Arcs}
  {L : ℕ → ℕ} {P : Table} {H : ℕ → Prop}

variable {O : Nodes}

theorem carrier.bound_by_parent (t : directed E) (p : carrier V E r X O L)
    (n : 3 ≤ X.card) (u : O ⊆ X)
    (ret : ∀ i ∈ V, i ≠ z → (parents E i).card ≤ 1)
    (g : z = r ∨ (parents E z).Nonempty) :
    O.card ≤ if z = r then 1 else (parents E z).card := by
  let S : Nodes := if z = r then {0} else parents E z
  have ex (a) (i : a ∈ O) : ∃ y ∈ S, ∃ s H, cutColor V E r s H ∧
      (∀ i ∈ X, H (L i) ↔ i ≠ a) ∧ compatible V E r s z H y := by
    obtain ⟨s,H,c,d⟩ := p.showOut _ i
    by_cases w : z = r
    · exact ⟨0,by simp [S,w],s,H,c,d,fun _ h => (h w).elim⟩
    by_cases b : z ∈ V ∧ z ≠ s
    · obtain ⟨y,l,m,f⟩ := c.parent b.1 w b.2
      exact ⟨y,by simp [S,w,m],s,H,c,d,fun _ _ _ => ⟨l,m,f⟩⟩
    obtain ⟨y,e⟩ := g.resolve_left w
    exact ⟨y,by simp [S,w,e],s,H,c,d,fun l _ j => (b ⟨l,j⟩).elim⟩
  choose! f a b using ex
  have h : O.card ≤ S.card := by
    apply card_le_card_of_injOn f a
    intro i m j v e
    obtain ⟨s,H,x,y,g⟩ := b _ m
    obtain ⟨d,J,z,w,k⟩ := b _ v
    rw [e] at g
    exact unique_mark t p n ret x (u m) y z (u v) w g k
  simpa [S,apply_ite card] using h

theorem carrier.inject (p : carrier V E r X O L) (n : X.card = 3) (h : 1 < O.card)
    (u : O ⊆ X) : Set.InjOn L (X : Set ℕ) := by
  intro a i b j e
  by_contra d
  have f (x) (z : x ∈ O) : x ≠ a ∧ x ≠ b := by
    obtain ⟨s,H,_,q⟩ := p.showOut _ z
    have a1 := q _ i
    rw [e] at a1
    have a2 := a1.symm.trans (q _ j)
    constructor
    · intro v
      subst x
      exact a2.mpr (Ne.symm d) rfl
    intro v
    subst x
    exact a2.mp d rfl
  have l : Disjoint O {a,b} := by
    apply disjoint_left.mpr
    intro x g
    simp [(f x g).1,(f x g).2]
  have k := card_le_card (show O ∪ {a,b} ⊆ X from
    union_subset u (insert_subset i (singleton_subset_iff.mpr j)))
  rw [card_union_of_disjoint l,n] at k
  simp [d] at k
  omega

theorem carrier.block (p : carrier V E r X O L) (n : X.card = 3) (u : O ⊆ X)
    (t : directed E) (g : ∀ i ∈ V, (parents E i).card ≤ 2) (c : cap V E k)
    (b : Block E V) : O.card ≤ k+1 := by
  have y := card_le_card u
  by_cases l : 2 ≤ k
  · omega
  let S := V.filter (fun x => (parents E x).card = 2)
  have m : S.card ≤ k := c.on (Subset.refl _) b
  have e (i) (v : i ∈ V) (d : i ∉ S) : (parents E i).card ≤ 1 := by
    have := g _ v
    simp [S,v] at d
    omega
  by_cases j : S.Nonempty
  · obtain ⟨z,a⟩ := j
    obtain ⟨v,f⟩ := mem_filter.mp a
    have h (i) (r : i ∈ V) (q : i ≠ z) := e i r (fun t =>
      q (card_le_one.mp (show S.card ≤ 1 by omega) _ t _ a))
    have w := carrier.bound_by_parent t p n.ge u h (.inr (card_pos.mp (by omega)))
    have := card_pos.mpr (show S.Nonempty from ⟨z,a⟩)
    split at w <;> omega
  have h (i) (r1 : i ∈ V) (_ : i ≠ r) := e i r1 (fun t => j ⟨i,t⟩)
  have w := carrier.bound_by_parent t p n.ge u h (.inl rfl)
  simp at w
  omega

end DominantTaxa
