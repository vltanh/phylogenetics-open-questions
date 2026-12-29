module
public import DominantTaxa.Labels
@[expose] public noncomputable section
namespace DominantTaxa
open Finset Relation
open scoped Classical
variable {X Y V W B C D : Nodes} {a b c u v w x y z r s k : ℕ} {E F G : Arcs}
  {L : ℕ → ℕ} {P : Table} {H : ℕ → Prop}

theorem feasible.mono {l : ℕ} (g : feasible k P X) (e : k ≤ l) : feasible l P X := by
  rcases g with h|⟨N,p,c⟩
  · exact .inl h
  exact .inr ⟨N,fun B s a b d => (p B s a b d).trans e,c⟩

theorem three_taxa {P : Table} {X : Finset ℕ} {k : ℕ}
    (hx : X.card = 3) (hd : Dense P X) :
    feasible k P X ↔ (outgroups P X).card ≤ k + 1 := by
  refine ⟨outgroup_bound hx hd,?_⟩
  intro h
  obtain ⟨x,y,z,e,m,n,o,g,l⟩ := arrange hx (filter_subset _ _) h
  by_cases v : 2 ≤ k
  · exact (use_piece hd e m n o (by decide) (by decide) (by decide) piece2.1
      piece2.2.1 (fun _ => piece2.2.2.1) (fun _ => piece2.2.2.2)).mono v
  by_cases d : 1 ≤ k
  · exact (use_piece hd e m n o (by decide) (by decide) (by decide) piece1.1
      piece1.2.1 (fun _ => piece1.2.2) (fun t => (v (g t)).elim)).mono d
  exact (use_piece hd e m n o (by decide) (by decide) (by decide) piece0.1 piece0.2
    (fun t => (d (l t)).elim) (fun t => (v (g t)).elim)).mono (Nat.zero_le _)

end DominantTaxa
