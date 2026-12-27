module
public import DominantTaxa.Cut
@[expose] public noncomputable section
namespace DominantTaxa
open Finset Relation
open scoped Classical
variable {X Y V W B C D : Nodes} {a b c u v w x y z r s k : ℕ} {E F G : Arcs}
  {L : ℕ → ℕ} {P : Table} {H : ℕ → Prop}

variable {O : Nodes}

theorem cap.sub (c : cap V E k) (s : W ⊆ V) : cap W E k :=
  fun _ i => c _ (i.trans s)

theorem carrier.bound (p : carrier V E r X O L) (n : X.card = 3) (u : O ⊆ X)
    (t : directed E) (g : ∀ i ∈ V, (parents E i).card ≤ 2) (c : cap V E k) :
    O.card ≤ k+1 := by
  by_cases m : 1 < O.card
  case neg => omega
  induction V using Finset.strongInductionOn generalizing r L with
  | _ V ih =>
    have big : 3 ≤ V.card := by
      rw [← n]
      exact card_le_card_of_injOn L p.present (p.inject n m u)
    by_cases f : ∀ x ∈ V, connectedOn E (V.erase x)
    · exact p.block n u t g c ⟨big,p.origin.conn t,f⟩
    push Not at f
    obtain ⟨v,i,h⟩ := f
    obtain ⟨W,w⟩ := get_wing p.origin.1 i h
    obtain ⟨a,b⟩ := w.smaller
    by_cases l : ∀ x ∈ X, L x ∈ insert v W
    · exact ih _ b (w.keep_below t p u l) (fun _ j => g _ (b.1 j)) (c.sub b.1)
    push Not at l
    obtain ⟨x,j,y⟩ := l
    exact ih _ a (w.keep_above t p n m u j y) (fun _ j => g _ (a.1 j)) (c.sub a.1)

theorem outgroup_bound {P : Table} {X : Finset ℕ} {k : ℕ}
    (hx : X.card = 3) (hd : Dense P X) (h : feasible k P X) :
    (outgroups P X).card ≤ k+1 := by
  obtain ⟨V,E,r,L,m,c,g⟩ := h.model (by omega)
  exact (carriers hd hx m g).bound hx (filter_subset _ _) (fun _ _ e => (m.top e).2.2)
    (fun i j => (m.deg i j).1) c

end DominantTaxa
