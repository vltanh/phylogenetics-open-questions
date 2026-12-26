module
public import GeodesicSharing.Overlap
@[expose] public noncomputable section
namespace GeodesicSharing
open scoped NNReal ENNReal Classical
open Finset

variable {x y z u v w a b : V} {e : Edge} {G S T L M R U : Network} {f : Edge → ℕ}
  {Z : Finset V}

structure Piece (G : Network) (f : Edge → ℕ) (Z : Finset V) (x y : V) (S : Network) : Prop extends
    Good G f x y S where
  first : x ∈ Z
  last : y ∈ Z
  ne : x ≠ y
  clear : ∀ ⦃z⦄, z ∈ nodes x y S → z ∈ Z → z = x ∨ z = y

theorem Piece.rev (p : Piece G f Z x y S) : Piece G f Z y x S :=
  ⟨p.toGood.rev,p.last,p.first,p.ne.symm,fun _ i j => (p.clear (nodes_rev i) j).symm⟩

theorem Piece.nonempty (p : Piece G f Z x y S) : S.Nonempty := p.tr.nonempty p.ne

theorem Piece.cover_aux (g : Positive G) (sep : Separates f G)
    (p : Piece G f Z x y S) (q : Good G f u v T) (r : Good G f a b U)
    (su : S ⊆ U) (tu : T ⊆ U) (m : (S ∩ T).Nonempty) (hu : u ∈ Z) (hv : v ∈ Z)
    (s : rho G a x ≤ rho G a y) (t : rho G a u ≤ rho G a v) : S ⊆ T := by
  obtain ⟨e,k⟩ := m
  obtain ⟨i,j⟩ := mem_inter.mp k
  have n : T.Nonempty := ⟨_,j⟩
  have l := p.toGood.sub_nodes (x := a) (y := b) p.nonempty su nodes_left
  have h := p.toGood.sub_nodes (x := a) (y := b) p.nonempty su nodes_right
  have c := q.sub_nodes (x := a) (y := b) n tu nodes_left
  have d := q.sub_nodes (x := a) (y := b) n tu nodes_right
  have lx := r.span g sep p.toGood l h (edge_nodes i).1 s
  have ly := r.span g sep p.toGood l h (edge_nodes i).2 s
  have lu := r.span g sep q c d (edge_nodes j).1 t
  have lv := r.span g sep q c d (edge_nodes j).2 t
  have z : rho G a e.1 ≠ rho G a e.2.1 :=
    fun eq => r.no_loop g (su i) (r.rank_inj g (edge_nodes (su i)).1 (edge_nodes (su i)).2 eq)
  have le : rho G a u ≤ rho G a x := by
    by_contra! bad
    have k := p.clear (r.between g sep p.toGood l h c bad.le (lu.1.trans lx.2)) hu
    rcases k with rfl|rfl
    · exact lt_irrefl _ bad
    exact z ((le_antisymm lx.2 lu.1).trans (le_antisymm lv.1 ly.2))
  have ge : rho G a y ≤ rho G a v := by
    by_contra! bad
    have k := p.clear (r.between g sep p.toGood l h d (lx.1.trans lu.2) bad.le) hv
    rcases k with rfl|rfl
    · exact z ((le_antisymm lu.2 lx.1).trans (le_antisymm ly.1 lv.2))
    exact lt_irrefl _ bad
  exact q.sub_of_nodes g sep p.toGood (r.between g sep q c d l le (s.trans ge))
    (r.between g sep q c d h (le.trans s) ge)

theorem Piece.cover (g : Positive G) (sep : Separates f G)
    (p : Piece G f Z x y S) (q : Good G f u v T) (r : Good G f a b U)
    (su : S ⊆ U) (tu : T ⊆ U) (m : (S ∩ T).Nonempty) (hu : u ∈ Z) (hv : v ∈ Z) :
    S ⊆ T := by
  rcases le_total (rho G a x) (rho G a y) with s|s <;>
    rcases le_total (rho G a u) (rho G a v) with t|t
  · exact p.cover_aux g sep q r su tu m hu hv s t
  · exact p.cover_aux g sep q.rev r su tu m hv hu s t
  · exact p.rev.cover_aux g sep q r su tu m hu hv s t
  exact p.rev.cover_aux g sep q.rev r su tu m hv hu s t

def Marked (G : Network) (f : Edge → ℕ) (Z : Finset V) (L R : Network) :=
  (L ∩ R).Nonempty → ∃ u ∈ Z, ∃ v ∈ Z, Good G f u v (L ∩ R)

theorem Marked.symm (m : Marked G f Z L R) : Marked G f Z R L := by
  unfold Marked
  rwa [inter_comm]

theorem Marked.mono {Z' : Finset V} (m : Marked G f Z L R) (s : Z ⊆ Z') :
    Marked G f Z' L R := by
  intro h
  obtain ⟨_,i,_,j,p⟩ := m h
  exact ⟨_,s i,_,s j,p⟩

theorem Piece.overlap (g : Positive G) (sep : Separates f G)
    (p : Piece G f Z x y S) (q : Piece G f Z u v T)
    (r : Good G f a b L) (w : Good G f z w R)
    (sl : S ⊆ L) (tr : T ⊆ R) (k : Marked G f Z L R) (m : (S ∩ T).Nonempty) : S ⊆ T := by
  obtain ⟨e,h⟩ := m
  obtain ⟨i,j⟩ := mem_inter.mp h
  obtain ⟨_,l,_,o,t⟩ := k ⟨_,mem_inter.mpr ⟨sl i,tr j⟩⟩
  have s := p.cover g sep t r sl inter_subset_left
    ⟨e,mem_inter.mpr ⟨i,mem_inter.mpr ⟨sl i,tr j⟩⟩⟩ l o
  exact p.cover g sep q.toGood w (s.trans inter_subset_right) tr ⟨e,h⟩ q.first q.last

theorem Piece.same (p : Piece G f Z x y S) (q : Piece G f Z u v S)
    (s : Encodable.encode x < Encodable.encode y) (t : Encodable.encode u < Encodable.encode v) :
    x = u ∧ y = v := by
  have h := p.clear (q.toGood.sub_nodes q.nonempty (Subset.rfl : S ⊆ S) nodes_left) q.first
  have k := p.clear (q.toGood.sub_nodes q.nonempty (Subset.rfl : S ⊆ S) nodes_right) q.last
  grind

end GeodesicSharing
