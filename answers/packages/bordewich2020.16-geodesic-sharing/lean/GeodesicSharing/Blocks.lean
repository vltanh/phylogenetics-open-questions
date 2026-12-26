module
public import GeodesicSharing.Cross
@[expose] public noncomputable section
namespace GeodesicSharing
open scoped NNReal ENNReal Classical
open Finset Relation

variable {x y : V} {X : Finset V} {d : Dist} {E F C D : Finset Pair} {G H : Network}
  {p q : Pair} {P : Pair → Network} {f : Edge → ℕ}

theorem underlying_sub : underlying X d ⊆ pairs X := filter_subset _ _

theorem all_walks (hd : validMetric X d)
    (h : ∀ p ∈ underlying X d, WalkLen G p.1 p.2 (d p.1 p.2)) :
    ∀ p ∈ pairs X, WalkLen G p.1 p.2 (d p.1 p.2) := by
  let B := (pairs X).filter fun p => ¬WalkLen G p.1 p.2 (d p.1 p.2)
  by_contra! k
  obtain ⟨q,i,j⟩ := k
  obtain ⟨p,m,u⟩ := exists_min_image B (fun p => d p.1 p.2) ⟨q,mem_filter.mpr ⟨i,j⟩⟩
  obtain ⟨a,n⟩ := mem_filter.mp m
  have l := (mem_pairs.mp a).1
  have r := (mem_pairs.mp a).2.1
  have aux {x y} (b : x ∈ X) (c : y ∈ X) (ne : x ≠ y) (e : d x y < d p.1 p.2) :
      WalkLen G x y (d x y) := by
    rcases pair_lt b c ne with t|t
    · by_contra k
      exact e.not_ge (u _ (mem_filter.mpr ⟨t,k⟩))
    rw [hd.sym b c] at e ⊢
    by_contra k
    exact e.not_ge (u _ (mem_filter.mpr ⟨t,fun h => k h.rev⟩))
  have t : p ∉ underlying X d := fun b => n (h _ b)
  simp only [underlying,mem_filter,a,true_and] at t
  push Not at t
  obtain ⟨z,b,c,v,w⟩ := t
  have eq := le_antisymm (hd.tri l b r) w
  have o := aux l b c.symm (by rw [eq];exact lt_add_of_pos_right _ (hd.lt b r v))
  have k := aux b r v (by rw [eq];exact lt_add_of_pos_left _ (hd.lt l b c.symm))
  exact n (eq.symm ▸ o.add k)

theorem block_sub (m : C ∈ blocks d E) : C ⊆ E := by
  obtain ⟨_,_,rfl⟩ := mem_image.mp m
  exact filter_subset _ _

theorem block_cover (d : Dist) (m : p ∈ E) : ∃ C ∈ blocks d E, p ∈ C :=
  ⟨_,mem_image.mpr ⟨p,m,rfl⟩,mem_filter.mpr ⟨m,.refl⟩⟩

theorem interaction_rev (hd : validMetric X d) (hp : p ∈ pairs X) (hq : q ∈ pairs X)
    (i : interacts d p q) : interacts d q p := by
  obtain ⟨a,b,_⟩ := mem_pairs.mp hp
  obtain ⟨c,e,_⟩ := mem_pairs.mp hq
  have eq : sums d q p = sums d p q := by
    unfold sums
    rw [hd.sym c a,hd.sym e b,hd.sym c b,hd.sym e a,
      add_comm (d q.1 q.2),add_comm (d p.2 q.1)]
  unfold interacts
  rw [eq]
  exact ⟨Ne.symm i.1,i.2⟩

theorem block_eq (hd : validMetric X d) (s : E ⊆ pairs X)
    (c : C ∈ blocks d E) (e : D ∈ blocks d E) (a : p ∈ C) (b : q ∈ D)
    (m : p = q ∨ interacts d p q) : C = D := by
  let adj := fun p q => p ∈ E ∧ q ∈ E ∧ interacts d p q
  have rev {p q} (k : ReflTransGen adj p q) : ReflTransGen adj q p := by
    induction k with
    | refl => exact .refl
    | tail _ h ih => exact .head ⟨h.2.1,h.1,interaction_rev hd (s h.1) (s h.2.1) h.2.2⟩ ih
  obtain ⟨u,i,rfl⟩ := mem_image.mp c
  obtain ⟨v,j,rfl⟩ := mem_image.mp e
  obtain ⟨l,r⟩ := mem_filter.mp a
  obtain ⟨t,w⟩ := mem_filter.mp b
  have mid : ReflTransGen adj p q := by
    rcases m with rfl|n
    · exact .refl
    exact ReflTransGen.single ⟨l,t,n⟩
  have f := r.trans (mid.trans (rev w))
  ext z
  exact mem_filter.trans ((and_congr_right' (show ReflTransGen adj u z ↔ ReflTransGen adj v z from
    ⟨fun h => (rev f).trans h,fun h => f.trans h⟩)).trans mem_filter.symm)

theorem Routes.disjoint (r : Routes G f d E P) (h : realizes d E G) (sep : Separates f G)
    (hd : validMetric X d) (s : E ⊆ pairs X) :
    (↑(blocks d E) : Set (Finset Pair)).PairwiseDisjoint fun C => C.biUnion P := by
  intro C i D j ne
  apply disjoint_left.mpr
  intro e m k
  obtain ⟨p,a,b⟩ := mem_biUnion.mp m
  obtain ⟨q,c,t⟩ := mem_biUnion.mp k
  apply ne
  apply block_eq hd s i j a c
  by_cases n : p = q
  · exact .inl n
  exact .inr (r.interact h sep (block_sub i a) (block_sub j c) n ⟨e,mem_inter.mpr ⟨b,t⟩⟩)

theorem restrict (h : realizes d E G) (s : F ⊆ E)
    (m : H ⊆ G) (w : ∀ p ∈ F, WalkLen H p.1 p.2 (d p.1 p.2)) : realizes d F H := by
  apply realize_of_walks (fun _ a => h.1 _ (m a)) _ w
  intro x i y j
  exact le_dist_iff.mpr fun a p =>
    le_dist_iff.mp (h.2.1 _ (terminals_mono s i) _ (terminals_mono s j)) a (p.mono m)

theorem realizes.sub (h : realizes d E G) (s : F ⊆ E) : realizes d F G :=
  restrict h s Subset.rfl fun _ i => realized_walk h (s i)

theorem Routes.take (r : Routes G f d E P) (h : realizes d E G)
    (s : F ⊆ E) : F.biUnion P ⊆ G ∧ realizes d F (F.biUnion P) := by
  have m : F.biUnion P ⊆ G := by
    intro e a
    obtain ⟨p,i,j⟩ := mem_biUnion.mp a
    exact (r.good _ (s i)).sub j
  refine ⟨m,restrict h s m ?_⟩
  intro p i
  rw [← r.cost _ (s i)]
  exact (r.good _ (s i)).tr.walk fun _ j => mem_biUnion.mpr ⟨p,i,j⟩

end GeodesicSharing
