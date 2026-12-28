module

public import ReflectiveLevel.Rank

set_option autoImplicit false

@[expose] public section

namespace ReflectiveLevel

open Finset Relation

variable {V X Y : Type} {E F R S : V → V → Prop} {a b c x y z u v w ρ : V}
    {L : X → V} {T : Profile X} {k r s : ℕ} {N : Network X s}
variable {i j l : X}

lemma Fixed.contains (r : Sel E R) (P : V → Prop) (L : X → V) :
    Contains (Shown (Fixed E R P) L) (Shown E L) := by
  rintro i j l ⟨dt,S,s,p⟩
  exact ⟨dt,S,r.unfix s,p⟩

lemma fix_out (r : Sel E R) (ni : ¬ Path E z (L i)) (nj : ¬ Path E z (L j))
    (nl : ¬ Path E z (L l)) (p : Shown E L i j l) :
    Shown (Fixed E R (· ≠ z)) L i j l := by
  obtain ⟨dt,S,s,q⟩ := p
  exact ⟨dt,_,r.fixed s _,close_away s (r.compose s _)
    (fun _ _ ne => (mixed_in (P:=(· ≠ z)) ne).symm) ni nj nl q⟩

lemma low_choice [Fintype V] [Fintype X] (g : Real E ρ L)
    (tr : SNTrivial (Shown E L)) (h : mass E ≤ 2)
    (p : Shown E L i j l) (q : Shown E L i l j) :
    ∃ F, Real F ρ L ∧ mass F ≤ 1 ∧ Contains (Shown F L) (Shown E L) ∧ Shown F L i l j ∧
      ∃ m : X, ∀ a b c, a ≠ m → b ≠ m → c ≠ m → Shown E L a b c → Shown F L a b c := by
  obtain ⟨dt,S,s,t⟩ := p
  obtain ⟨dt',R,r,y⟩ := q
  obtain ⟨z,jz,last⟩ := max_node g.dag (different_join s r (fun e => conflict r (e ▸ t) y))
  have no : ∀ u, Interior E z u → ¬ Join E u :=
    fun u d f => d.2 (last u f d.1)
  have cl := closed_last no
  have one := (tr.cluster cl g.toFrame (L:=L) (fun _ _ _ a => a)).resolve_right
    (fun all => conflict r (cl.transfer_inside g.toFrame s r (all i) (all l)
      (fun _ _ d => sel_agree s r (no _ d)) t) y)
  have exists_taxon : ∃ m, ∀ a, a ≠ m → ¬ Path E z (L a) := by
    by_cases any : ∃ a, Path E z (L a)
    · obtain ⟨m,d⟩ := any
      exact ⟨m,fun a ne p => ne (one p d)⟩
    exact ⟨i,fun a _ u => any ⟨a,u⟩⟩
  obtain ⟨m,out⟩ := exists_taxon
  let P := fun u => u ≠ z
  have sel : Sel (Fixed E R P) R :=
    ⟨retains r P,fun _ _ e => r.enter e.1,r.one⟩
  have lo := smaller r P jz (fun e => e rfl)
  exact ⟨_,g.fixed r P,by omega,Fixed.contains r P _,⟨dt',R,sel,y⟩,
    m,fun a b c na nb nc => fix_out r (out _ na) (out _ nb) (out _ nc)⟩

end ReflectiveLevel
