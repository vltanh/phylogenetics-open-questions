module
public import GeodesicSharing.Segment
@[expose] public noncomputable section
namespace GeodesicSharing
open scoped NNReal ENNReal Classical
open Finset

variable {x y z u v w a b : V} {e : Edge} {G S T L M R U : Network} {f : Edge → ℕ}

theorem Good.rank_inj (g : Positive G) (p : Good G f x y S)
    (a : u ∈ nodes x y S) (b : v ∈ nodes x y S)
    (eq : rho G x u = rho G x v) : u = v := by
  obtain ⟨_,_,_,t⟩ := p.ordered g a b eq.le
  rw [t.left.rho_eq,t.first p] at eq
  by_contra n
  exact eq.not_lt (lt_add_of_pos_right _ (t.mid.pos g n))

theorem Segment.inside (g : Positive G) (t : Segment G f x y u v S L M R)
    (p : Good G f x y S) (a : z ∈ nodes x y S)
    (l : rho G x u ≤ rho G x z) (r : rho G x z ≤ rho G x v) :
    z ∈ nodes u v M := by
  have m := p.profile a
  rw [t.union] at a
  rcases nodes_cases a u with i|j
  · rw [t.left.rho_eq] at l
    rw [t.left.near g i l]
    exact nodes_left
  rcases nodes_cases j v with i|k
  · exact i
  rw [t.cost] at m
  rw [t.first p] at r
  obtain ⟨_,_,h,b,d,eq⟩ := t.right.split k
  rw [b.rho_eq,eq,mass_union d] at m
  by_cases n : v = z
  · rw [← n]
    exact nodes_right
  have i := h.pos g n
  rw [← add_assoc] at m
  exact False.elim <| (ne_of_lt (add_lt_add_left (r.trans_lt (lt_add_of_pos_right _ i)) _)) m

theorem Good.between (g : Positive G) (sep : Separates f G) (p : Good G f x y S)
    (q : Good G f u v T) (hu : u ∈ nodes x y S) (hv : v ∈ nodes x y S)
    (hz : z ∈ nodes x y S) (i : rho G x u ≤ rho G x z) (j : rho G x z ≤ rho G x v) :
    z ∈ nodes u v T := by
  obtain ⟨_,_,_,t⟩ := p.ordered g hu hv (i.trans j)
  rw [q.unique sep t.mid]
  exact t.inside g p hz i j

theorem Good.span (g : Positive G) (sep : Separates f G) (p : Good G f x y S)
    (q : Good G f u v T) (hu : u ∈ nodes x y S) (hv : v ∈ nodes x y S)
    (hz : z ∈ nodes u v T) (le : rho G x u ≤ rho G x v) :
    rho G x u ≤ rho G x z ∧ rho G x z ≤ rho G x v := by
  have i : z ∈ nodes x y S := by
    rcases eq_empty_or_nonempty T with h|h
    · simp only [h,nodes,vertices_empty,mem_insert,notMem_empty,or_false] at hz
      grind
    exact q.sub_nodes h (p.sub_of_nodes g sep q hu hv) hz
  obtain ⟨A,B,C,t⟩ := p.ordered g hu hv le
  have m := p.profile i
  have k := q.profile hz
  rw [t.left.rho_eq,t.first p,t.cost] at *
  rw [q.unique sep t.mid] at k
  obtain ⟨_,_,l,r,_,_⟩ := q.split hz
  obtain ⟨_,_,a,b,_,_⟩ := p.split i
  have j := a.bound (t.left.walk.add l.walk)
  have o := b.bound (r.walk.add t.right.walk)
  rw [a.rho_eq,b.rho_eq] at m
  rw [l.rho_eq,r.rho_eq] at k
  rw [a.rho_eq]
  have o' := o.trans (show _ ≤ mass B + mass C from by rw [← k]; gcongr;exact le_add_self)
  refine ⟨le_of_add_le_add_right (a := mass B + mass C) ?_, j.trans (by rw [← k];gcongr;exact le_self_add)⟩
  exact show mass A + (mass B + mass C) ≤ _ from by
    rw [← add_assoc,← m]
    gcongr

theorem Good.common (g : Positive G) (sep : Separates f G) (p : Good G f x y S)
    (q : Good G f a b T) (n : (S ∩ T).Nonempty) :
    ∃ u v L R, Segment G f x y u v S L (S ∩ T) R ∧
      u ∈ nodes a b T ∧ v ∈ nodes a b T := by
  let B := nodes x y S ∩ nodes a b T
  have h : B.Nonempty := by
    obtain ⟨i,m⟩ := n
    obtain ⟨j,k⟩ := mem_inter.mp m
    exact ⟨_,mem_inter.mpr ⟨(edge_nodes j).1,(edge_nodes k).1⟩⟩
  obtain ⟨u,i,l⟩ := exists_min_image B (rho G x) h
  obtain ⟨v,j,r⟩ := exists_max_image B (rho G x) h
  obtain ⟨s,t⟩ := mem_inter.mp i
  obtain ⟨c,d⟩ := mem_inter.mp j
  obtain ⟨L,M,R,k⟩ := p.ordered g s c (l _ j)
  have e : S ∩ T = M := by
    refine Subset.antisymm ?_ (subset_inter k.sub (q.sub_of_nodes g sep k.mid t d))
    intro e he
    have inside {z} (m : z ∈ nodes x y S) (o : z ∈ nodes a b T) : z ∈ nodes u v M :=
      k.inside g p m (l _ (mem_inter.mpr ⟨m,o⟩)) (r _ (mem_inter.mpr ⟨m,o⟩))
    obtain ⟨m,o⟩ := mem_inter.mp he
    have le := k.mid.sub_of_nodes g sep (p.edge m)
      (inside (edge_nodes m).1 (edge_nodes o).1) (inside (edge_nodes m).2 (edge_nodes o).2)
    exact le (mem_singleton_self _)
  exact ⟨u,v,L,R,e.symm ▸ k,t,d⟩

end GeodesicSharing
