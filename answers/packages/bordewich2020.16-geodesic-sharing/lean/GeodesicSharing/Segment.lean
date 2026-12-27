module
public import GeodesicSharing.Geo
@[expose] public noncomputable section
namespace GeodesicSharing
open scoped NNReal ENNReal Classical
open Finset

variable {x y z u v w : V} {e : Edge} {G S T L M R : Network} {f : Edge → ℕ}

theorem Trace.same (t : Trace x y ∅) : x = y := by
  generalize h : (∅ : Network) = S at t
  cases t with
  | nil => rfl
  | @step _ _ _ _ e _ _ _ =>
    have k : e ∈ (∅ : Network) := h.symm ▸ mem_insert_self ..
    simp at k

theorem Trace.nonempty (t : Trace x y S) (n : x ≠ y) : S.Nonempty := by
  by_contra h
  rw [not_nonempty_iff_eq_empty.mp h] at t
  exact n t.same

theorem Good.empty (g : Positive G) (p : Good G f x x S) : S = ∅ := by
  by_contra k
  have i := mass_strict (T := S) (fun _ h => g _ (p.sub h))
    (empty_ssubset.mpr (ne_empty_iff_nonempty.mp k))
  exact (p.best (empty_subset _) (.nil _)).1.not_gt i

theorem Good.pos (g : Positive G) (p : Good G f x y S) (n : x ≠ y) : 0 < mass S :=
  sum_pos (fun _ h => g _ (p.sub h)) (p.tr.nonempty n)

theorem nodes_left : x ∈ nodes x y S := mem_insert_self ..
theorem nodes_right : y ∈ nodes x y S := mem_insert_of_mem (mem_insert_self ..)
theorem in_nodes (m : z ∈ vertices S) : z ∈ nodes x y S :=
  mem_insert_of_mem (mem_insert_of_mem m)

theorem nodes_rev (m : z ∈ nodes x y S) : z ∈ nodes y x S := by
  rwa [nodes,insert_comm] at m

theorem nodes_cases (m : z ∈ nodes x y (L ∪ R)) (u : V) :
    z ∈ nodes x u L ∨ z ∈ nodes u y R := by
  simp only [nodes,mem_insert,mem_vertices,mem_union] at *
  grind

theorem edge_nodes (h : e ∈ S) : e.1 ∈ nodes x y S ∧ e.2.1 ∈ nodes x y S :=
  ⟨in_nodes (mem_vertices.mpr ⟨_,h,.inl rfl⟩),in_nodes (mem_vertices.mpr ⟨_,h,.inr rfl⟩)⟩

theorem Good.sub_nodes (p : Good G f u v T) (n : T.Nonempty) (s : T ⊆ S)
    (h : z ∈ nodes u v T) : z ∈ nodes x y S := by
  apply in_nodes
  apply vertices_mono s
  simp only [nodes,mem_insert] at h
  obtain ⟨a,b⟩ := p.tr.ends n
  grind

def rho (G : Network) (x y : V) := (distIn G x y).toNNReal

theorem Good.rho_eq (p : Good G f x y S) : rho G x y = mass S := by
  have h := le_antisymm p.walk.bound (le_dist_iff.mpr fun _ w => p.bound w)
  simp [rho,h]

theorem Good.profile (p : Good G f x y S) (m : z ∈ nodes x y S) :
    rho G x z + rho G z y = mass S := by
  obtain ⟨_,_,a,b,d,rfl⟩ := p.split m
  rw [a.rho_eq,b.rho_eq,mass_union d]

theorem Good.far (p : Good G f x y S) (m : z ∈ nodes x y S) :
    rho G x z ≤ mass S := p.profile m ▸ self_le_add_right ..

theorem Good.near (g : Positive G) (p : Good G f x y S) (m : z ∈ nodes x y S)
    (l : mass S ≤ rho G x z) : z = y := by
  by_contra n
  obtain ⟨_,_,a,b,d,rfl⟩ := p.split m
  rw [a.rho_eq,mass_union d] at l
  exact l.not_gt (lt_add_of_pos_right _ (b.pos g n))

structure Segment (G : Network) (f : Edge → ℕ) (x y u v : V) (S L M R : Network) : Prop where
  left : Good G f x u L
  mid : Good G f u v M
  right : Good G f v y R
  union : S = L ∪ (M ∪ R)
  disj : Disjoint L (M ∪ R)
  last : Disjoint M R

theorem Segment.cost (p : Segment G f x y u v S L M R) :
    mass S = mass L + mass M + mass R := by
  rw [p.union,mass_union p.disj,mass_union p.last,add_assoc]

theorem Segment.sub (p : Segment G f x y u v S L M R) : M ⊆ S :=
  p.union.symm ▸ (subset_union_left.trans subset_union_right : M ⊆ L ∪ (M ∪ R))

theorem Segment.first (p : Segment G f x y u v S L M R) (a : Good G f x y S) :
    rho G x v = mass L + mass M := by
  rw [p.union,← union_assoc] at a
  obtain ⟨lm,lr⟩ := disjoint_union_right.mp p.disj
  rw [(a.left (p.left.tr.add p.mid.tr lm) p.right.tr
    (disjoint_union_left.mpr ⟨lr,p.last⟩)).rho_eq,mass_union lm]

theorem Good.ordered (g : Positive G) (p : Good G f x y S)
    (a : u ∈ nodes x y S) (b : v ∈ nodes x y S) (le : rho G x u ≤ rho G x v) :
    ∃ L M R, Segment G f x y u v S L M R := by
  obtain ⟨L,T,l,r,d,rfl⟩ := p.split a
  have t : v ∈ nodes u y T := by
    rcases nodes_cases b u with k|k
    · rw [l.rho_eq] at le
      rw [l.near g k le]
      exact nodes_left
    exact k
  obtain ⟨M,R,m,j,i,rfl⟩ := r.split t
  exact ⟨L,M,R,l,m,j,rfl,d,i⟩

theorem Good.segment (g : Positive G) (p : Good G f x y S)
    (a : u ∈ nodes x y S) (b : v ∈ nodes x y S) :
    ∃ T ⊆ S, Good G f u v T := by
  rcases le_total (rho G x u) (rho G x v) with l|l
  · obtain ⟨_,_,_,s⟩ := p.ordered g a b l
    exact ⟨_,s.sub,s.mid⟩
  obtain ⟨_,_,_,s⟩ := p.ordered g b a l
  exact ⟨_,s.sub,s.mid.rev⟩

theorem Good.sub_of_nodes (g : Positive G) (sep : Separates f G) (p : Good G f x y S)
    (q : Good G f u v T) (a : u ∈ nodes x y S) (b : v ∈ nodes x y S) : T ⊆ S := by
  obtain ⟨_,s,t⟩ := p.segment g a b
  rwa [q.unique sep t]

theorem Good.edge (p : Good G f x y S) (h : e ∈ S) : Good G f e.1 e.2.1 {e} := by
  have t := p.tr
  induction t with
  | nil => simp at h
  | @step a b c R i l n r ih =>
    rcases mem_insert.mp h with rfl|k
    · rw [show insert e R = {e} ∪ R by simp] at p
      have v := p.left (.single l) r (disjoint_singleton_left.mpr n)
      rcases l with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact v
      exact v.rev
    have q := p.rev
    rw [show insert i R = R ∪ {i} by simp] at q
    exact ih (q.left r.rev (.single l.symm) (disjoint_singleton_right.mpr n)).rev k

theorem Good.no_loop (g : Positive G) (p : Good G f x y S) (h : e ∈ S) : e.1 ≠ e.2.1 := by
  intro eq
  have v := p.edge h
  rw [eq] at v
  have := v.empty g
  simp at this

end GeodesicSharing
