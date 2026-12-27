module

public import HybridBudget.Lower
public import HybridBudget.Normalize

set_option autoImplicit false

@[expose] public section

namespace HybridBudget

open Finset Relation

variable {V : Type} {E F R S : V → V → Prop} {a b c x y z u v w ρ : V}
    {L : ℕ → V} {X Y : Finset ℕ} {T : Table} {k r : ℕ} {t : Triplet}
variable {i j : ℕ}

def AllSeen (E : V → V → Prop) (L : ℕ → V) (X : Finset ℕ) : Prop :=
  ∀ t : Triplet, t.valid X → Seen E L t

lemma AllSeen.two [Fintype V] (h : AllSeen E L X) (g : Frame E ρ)
    (size : 3 ≤ X.card) : 2 ≤ mass E := by
  obtain ⟨x,y,z,hx,hy,hz,xy,xz,yz⟩ := two_lt_card_iff.mp size
  obtain ⟨S,s,a⟩ := h ⟨x,y,z⟩ ⟨hx,hy,hz,xy,xz,yz⟩
  obtain ⟨R,r,b⟩ := h ⟨x,z,y⟩ ⟨hx,hz,hy,xz,xy,yz.symm⟩
  obtain ⟨F,f,c⟩ := h ⟨y,z,x⟩ ⟨hy,hz,hx,yz,xy.symm,xz.symm⟩
  exact three_choices g s r f (by rintro rfl;exact conflict s a b)
    (by rintro rfl;exact conflict s a.swap c)
    (by rintro rfl;exact conflict r b.swap c.swap)

lemma AllSeen.inside [Fintype V] (h : AllSeen E L X) (g : Frame E ρ)
    (d : Closed E z) (a : i ∈ X) (b : j ∈ X) (ij : i ≠ j)
    (p : Path E z (L i)) (q : Path E z (L j)) : ∀ u ∈ X, Path E z (L u) := by
  intro u hu
  by_contra no
  have iu : i ≠ u := fun e => no (e ▸ p)
  have uj : u ≠ j := fun e => no (e.symm ▸ q)
  obtain ⟨R,r,t⟩ := h ⟨i,u,j⟩ ⟨a,hu,b,iu,ij,uj⟩
  exact conflict r t (d.close g r p q no)

lemma AllSeen.total [Fintype V] (h : AllSeen E L X) (g : Real E ρ L X)
    (size : 3 ≤ X.card) : X.card - 1 ≤ mass E := by
  induction eq : mass E using Nat.strong_induction_on generalizing E X with
  | ind n ih =>
    have two := h.two g.toFrame size
    by_cases small : X.card = 3
    · omega
    obtain ⟨z,j,d,low⟩ := bottom_join g.dag (by omega)
    have absent : ¬ (∀ u ∈ X, Path E z (L u)) := by
      intro all
      obtain ⟨a,b,c,ha,hb,hc,ab,ac,bc⟩ := two_lt_card_iff.mp size
      obtain ⟨S,s,p⟩ := h ⟨a,b,c⟩ ⟨ha,hb,hc,ab,ac,bc⟩
      obtain ⟨R,r,q⟩ := h ⟨a,c,b⟩ ⟨ha,hc,hb,ac,ab,bc.symm⟩
      exact conflict r (d.transfer_inside g.toFrame s r (all _ ha) (all _ hc)
        (fun _ _ t => sel_agree s r (low t)) p) q
    have pick : ∃ i ∈ X, ∀ u ∈ X.erase i, ¬ Path E z (L u) := by
      by_cases ex : ∃ i ∈ X, Path E z (L i)
      · obtain ⟨i,e,p⟩ := ex
        exact ⟨i,e,fun u hu q => absent (h.inside g.toFrame d (mem_erase.mp hu).2 e
          (mem_erase.mp hu).1 q p)⟩
      obtain ⟨i,e⟩ := card_pos.mp (show 0 < X.card by omega)
      exact ⟨i,e,fun u hu q => ex ⟨u,(mem_erase.mp hu).2,q⟩⟩
    obtain ⟨i,e,none⟩ := pick
    obtain ⟨R,r⟩ := exists_sel E
    let P := fun v => ¬ Path E z v
    have seen : AllSeen (Fixed E R P) L (X.erase i) :=
      fun t v => off_cone r (none _ v.1) (none _ v.2.1) (none _ v.2.2.1)
        (h t (v.subset (erase_subset _ _)))
    have lt := (smaller r P j (fun t => t .refl)).trans_eq eq
    have card := card_erase_add_one e
    have bound := ih _ lt seen ((g.fixed r P).restrict (erase_subset _ _)) (by omega) rfl
    omega

lemma AllSeen.level [Fintype V] (h : AllSeen E L X) (g : Real E ρ L X)
    (size : 3 ≤ X.card) (c : Cap E k) : X.card - 1 ≤ k := by
  induction eq : mass E using Nat.strong_induction_on generalizing E with
  | ind n ih =>
    by_cases small : mass E ≤ k
    · exact (h.total g size).trans small
    obtain ⟨z,d,⟨a,ja,ain⟩,b,jb,bout⟩ := separating_cut g.toFrame c (lt_of_not_ge small)
    obtain ⟨R,r⟩ := exists_sel E
    by_cases all : ∀ u ∈ X, Path E z (L u)
    · have seen : AllSeen (Fixed E R (Interior E z)) L X := fun t v =>
        d.1.fixed_inside g.toFrame r (all _ v.1) (all _ v.2.2.1) (h _ v)
      exact ih _ ((smaller r _ jb bout).trans_eq eq) seen (g.fixed r _)
        (c.sub (fixed_sub _ _)) rfl
    let P := fun v => ¬ Interior E z v
    have seen : AllSeen (Fixed E R P) L X := fun t v =>
      d.1.fixed_outside g.toFrame r (fun w => all (h.inside g.toFrame d.1 v.1 v.2.1
        v.2.2.2.1 w.1 w.2)) (h _ v)
    exact ih _ ((smaller r P ja (not_not.mpr ain)).trans_eq eq) seen (g.fixed r _)
      (c.sub (fixed_sub _ _)) rfl

theorem universalExact {X : Finset ℕ} {T : Table} {k r : ℕ}
    (hT : TableOn T X) (size : 3 ≤ X.card)
    (full : ∀ t : Triplet, t.valid X → Demands T t) :
    Feasible X T k r ↔ X.card - 1 ≤ k ∧ X.card - 1 ≤ r := by
  constructor
  · intro f
    obtain ⟨N,L,g,t,c,b,_⟩ := to_raw f
    have h : AllSeen (Arc N) L X := fun u v => t.demand (full u v)
    exact ⟨h.level g size c,(h.total g size).trans b⟩
  exact fun q => (universalLinear hT (card_pos.mp (by omega))).mono q.1 q.2

end HybridBudget
