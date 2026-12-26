module
public import GeodesicSharing.Grow
@[expose] public noncomputable section
namespace GeodesicSharing
open scoped NNReal ENNReal Classical
open Finset

variable {D : SplitData} {x y z v u : V} {Y A : Finset V} {f : Edge → ℕ} {e : Edge}
  {G S T : Network} {P : V → Network} {a : ℝ≥0} {t : Hierarchy}

theorem Good.incident (g : Positive G) (sep : Separates f G)
    (p : Good G f v y S) (l : Links e v u) (i : e ∈ S) :
    Good G f u y (S.erase e) ∧ v ∉ nodes u y (S.erase e) := by
  have edge : Good G f v u {e} := by
    rcases l with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact p.edge i
    exact (p.edge i).rev
  obtain ⟨L,R,a,b,d,eq⟩ := p.split (in_nodes (l.symm.vertex i))
  have k := a.unique sep edge
  subst L
  have m := disjoint_singleton_left.mp d
  have r : S.erase e = R := by rw [eq];simp [m]
  rw [r]
  refine ⟨b,fun h => ?_⟩
  exact m (b.sub_of_nodes g sep edge h nodes_left (mem_singleton_self _))

theorem Good.fork (g : Positive G) (sep : Separates f G)
    (p : Good G f v y S) (q : Good G f v z T)
    (l : Links e v u) (i : e ∈ S) (n : e ∉ T) : Disjoint S T := by
  apply disjoint_left.mpr
  intro a s t
  have m : a ∈ S.erase e := mem_erase.mpr ⟨by rintro rfl;contradiction,s⟩
  obtain ⟨b,h⟩ := p.incident g sep l i
  have k : a.1 ∈ nodes u y (S.erase e) := (edge_nodes m).1
  obtain ⟨L,R,w,_,_,eq⟩ := p.split (edge_nodes s).1
  have sub := p.sub_of_nodes g sep w nodes_left (edge_nodes s).1
  have r := q.sub_of_nodes g sep w nodes_left (edge_nodes t).1
  have ne : v ≠ a.1 := by rintro e;exact h (e.symm ▸ k)
  have j : L ⊆ S.erase e :=
    fun _ w => mem_erase.mpr ⟨fun eq => n (eq ▸ r w),sub w⟩
  exact h (w.sub_nodes (w.tr.nonempty ne) j nodes_left)

structure Branches (D : SplitData) (G : Network) (f : Edge → ℕ) (x v : V)
    (Y : Finset V) (P : V → Network) (a : ℝ≥0) : Prop where
  inside : Y ⊆ D.X
  good : ∀ y ∈ Y, Good G f v y (P y)
  exactLen : ∀ y ∈ Y, a + mass (P y) = hamming D.w x y
  low : ∀ y ∈ Y, ∀ z ∈ Y, Lower G (hamming D.w) y z

theorem Branches.sub (r : Branches D G f x v Y P a) (s : A ⊆ Y) :
    Branches D G f x v A P a :=
  ⟨s.trans r.inside,fun _ i => r.good _ (s i),fun _ i => r.exactLen _ (s i),
    fun _ i _ j => r.low _ (s i) _ (s j)⟩

theorem Branches.peel (g : Positive G) (sep : Separates f G)
    (r : Branches D G f x v Y P a) (l : Links e v u) (i : ∀ y ∈ Y, e ∈ P y) :
    Branches D G f x u Y (fun y => (P y).erase e) (a + e.2.2) := by
  refine ⟨r.inside,fun y m => ((r.good y m).incident g sep l (i _ m)).1,?_,r.low⟩
  intro y m
  have eq : e.2.2 + mass ((P y).erase e) = mass (P y) := by
    rw [← mass_insert (notMem_erase e (P y)),insert_erase (i _ m)]
  rw [add_assoc,eq,r.exactLen _ m]

theorem Branches.bound (hx : x ∈ D.X) (r : Branches D G f x v Y P a)
    (h : tips t = Y) : a ≤ depth D x t := by
  obtain ⟨i,l,j,k,u⟩ := common_pair D x Y hx r.inside (h ▸ tips_nonempty t)
  have w := (r.low i l j k).bound ((r.good i l).walk.rev.add (r.good j k).walk)
  have p := ham_shared D.w x i j
  rw [← r.exactLen _ l,← r.exactLen _ k,add_add_add_comm,add_assoc (hamming ..),
    add_comm (hamming ..)] at p
  unfold depth
  rw [h,u]
  by_contra! m
  exact p.not_gt (add_lt_add_of_lt_of_le (add_lt_add m m) w)

theorem Branches.split (g : Positive G) (sep : Separates f G)
    (r : Branches D G f x v Y P a) (l : Links e v u)
    (i : ∃ y ∈ Y, e ∈ P y) (j : ∃ y ∈ Y, e ∉ P y) :
    ∃ A B : Finset V, A.Nonempty ∧ B.Nonempty ∧ A ⊂ Y ∧ B ⊂ Y ∧ A ∪ B = Y ∧
      Disjoint A B ∧ Disjoint (A.biUnion P) (B.biUnion P) := by
  let A := Y.filter fun y => e ∈ P y
  let B := Y.filter fun y => e ∉ P y
  obtain ⟨y,m,b⟩ := i
  obtain ⟨z,n,c⟩ := j
  refine ⟨A,B,⟨y,mem_filter.mpr ⟨m,b⟩⟩,⟨z,mem_filter.mpr ⟨n,c⟩⟩,
    ⟨filter_subset ..,fun s => c (mem_filter.mp (s n)).2⟩,
    ⟨filter_subset ..,fun s => (mem_filter.mp (s m)).2 b⟩,?_,?_,?_⟩
  · ext;simp only [A,B,mem_filter,mem_union];tauto
  · exact disjoint_left.mpr fun _ i j => (mem_filter.mp j).2 (mem_filter.mp i).2
  apply disjoint_left.mpr
  intro a h k
  obtain ⟨p,s,t⟩ := mem_biUnion.mp h
  obtain ⟨q,d,w⟩ := mem_biUnion.mp k
  obtain ⟨pa,pb⟩ := mem_filter.mp s
  obtain ⟨qa,qb⟩ := mem_filter.mp d
  exact disjoint_left.mp ((r.good p pa).fork g sep (r.good q qa) l pb qb) t w

end GeodesicSharing
