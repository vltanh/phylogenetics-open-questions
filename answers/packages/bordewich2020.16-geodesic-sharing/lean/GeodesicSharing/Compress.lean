module
public import GeodesicSharing.Marks
@[expose] public noncomputable section
namespace GeodesicSharing
open scoped NNReal ENNReal Classical
open Finset

variable {x y z : V} {G H S T : Network} {d : Dist} {f : Edge → ℕ} {Z : Finset V}
  {E : Finset Pair} {P : Pair → Network} {a : ℝ≥0}

theorem Good.pieces (p : Good G f x y S) (i : x ∈ Z) (j : y ∈ Z)
    (h : ∀ ⦃u v T⦄, Piece G f Z u v T → T ⊆ S → WalkLen H u v (mass T))
    (g : Positive G) : WalkLen H x y (mass S) := by
  induction S using Finset.strongInductionOn generalizing x y with
  | _ S ih =>
    by_cases n : x = y
    · subst y
      rw [p.empty g,mass_empty]
      exact .nil _
    by_cases k : ∀ ⦃z⦄, z ∈ nodes x y S → z ∈ Z → z = x ∨ z = y
    · exact h ⟨p,i,j,n,k⟩ Subset.rfl
    push Not at k
    obtain ⟨z,m,t,l,r⟩ := k
    obtain ⟨L,R,u,v,b,e⟩ := p.split m
    have sl : L ⊆ S := by rw [e];exact subset_union_left
    have sr : R ⊆ S := by rw [e];exact subset_union_right
    have dl : L ⊂ S := ⟨sl,fun s => by
      obtain ⟨w,q⟩ := v.tr.nonempty r
      exact disjoint_left.mp b (s (sr q)) q⟩
    have dr : R ⊂ S := ⟨sr,fun s => by
      obtain ⟨w,q⟩ := u.tr.nonempty (Ne.symm l)
      exact disjoint_left.mp b q (s (sl q))⟩
    rw [e,mass_union b]
    exact (ih _ dl u i t fun _ _ _ c a => h c (a.trans sl)).add
      (ih _ dr v t j fun _ _ _ c a => h c (a.trans sr))

theorem WalkLen.expand (p : WalkLen H x y a)
    (h : ∀ e ∈ H, WalkLen G e.1 e.2.1 e.2.2) : WalkLen G x y a := by
  induction p with
  | nil => exact .nil _
  | step m _ ih =>
    rcases m with k|k
    · exact (h _ k).add ih
    exact (h _ k).rev.add ih

theorem realize_of_walks (g : Positive G)
    (h : ∀ x ∈ terminals E, ∀ y ∈ terminals E, (d x y : ℝ≥0∞) ≤ distIn G x y)
    (k : ∀ p ∈ E, WalkLen G p.1 p.2 (d p.1 p.2)) : realizes d E G :=
  ⟨g,h,fun p m => le_antisymm (k p m).bound (h _ (term1 m) _ (term2 m))⟩

theorem compress (rg : realizes d E G) :
    ∃ H, realizes d E H ∧ mass H ≤ mass G ∧ (vertices H).card ≤ limit E ∧
      ∀ e ∈ H, e.2.2 = rho G e.1 e.2.1 := by
  have g : Positive G := rg.1
  obtain ⟨f,sep⟩ := separate G
  obtain ⟨P,r⟩ := choose_routes f rg
  obtain ⟨Z,z,s,t⟩ := marks g sep r.good
  let B := fun (p : Pair) => ∃ S, Piece G f Z p.1 p.2 S ∧ ∃ q ∈ E, S ⊆ P q
  let H : Network := ((pairs Z).filter B).image fun p => (p.1,p.2,rho G p.1 p.2)
  have usePiece {u v S q} (k : Piece G f Z u v S) (a : q ∈ E) (b : S ⊆ P q)
      (m : (u,v) ∈ pairs Z) : (u,v,mass S) ∈ H := by
    rw [← k.toGood.rho_eq]
    exact mem_image.mpr ⟨(u,v),mem_filter.mpr ⟨m,S,k,q,a,b⟩,rfl⟩
  have get (e : Edge) (m : e ∈ H) : ∃ S, Piece G f Z e.1 e.2.1 S ∧
      (∃ q ∈ E, S ⊆ P q) ∧ mass S = e.2.2 ∧ Encodable.encode e.1 < Encodable.encode e.2.1 := by
    obtain ⟨p,k,rfl⟩ := mem_image.mp m
    obtain ⟨i,S,j,l⟩ := mem_filter.mp k
    exact ⟨S,j,l,j.toGood.rho_eq.symm,(mem_pairs.mp i).2.2⟩
  choose! U u b l c using get
  refine ⟨H,realize_of_walks ?_ ?_ ?_,?_,?_,?_⟩
  · intro e m
    rw [← l e m]
    exact (u e m).toGood.pos g (u e m).ne
  · intro x i y j
    rw [le_dist_iff]
    intro a w
    apply le_dist_iff.mp (rg.2.1 x i y j) a
    exact w.expand fun e m => by rw [← l e m];exact (u e m).toGood.walk
  · intro q m
    rw [← r.cost _ m]
    apply (r.good q m).pieces (z (term1 m)) (z (term2 m)) _ g
    intro x y S i j
    apply WalkLen.single
    rcases pair_lt i.first i.last i.ne with k|k
    · exact .inl (usePiece i m j k)
    exact .inr (usePiece i.rev m j k)
  · have dis : (↑H : Set Edge).PairwiseDisjoint U := by
      intro e he a ha ne
      by_contra bad
      obtain ⟨w,i,j⟩ := not_disjoint_iff.mp bad
      obtain ⟨p,hp,sp⟩ := b _ he
      obtain ⟨q,hq,sq⟩ := b _ ha
      have h := r.good _ hp
      have k := r.good _ hq
      have m := t p hp q hq
      have a1 := (u e he).overlap g sep (u a ha) h k sp sq m ⟨w,mem_inter.mpr ⟨i,j⟩⟩
      have a2 := (u a ha).overlap g sep (u e he) k h sq sp m.symm ⟨w,mem_inter.mpr ⟨j,i⟩⟩
      have eq := Subset.antisymm a1 a2
      have res := (u e he).same (eq.symm ▸ u a ha) (c e he) (c a ha)
      exact ne (Prod.ext res.1 (Prod.ext res.2 (by rw [← l e he,← l a ha,eq])))
    have sub : H.biUnion U ⊆ G := by
      intro e m
      obtain ⟨a,i,j⟩ := mem_biUnion.mp m
      exact (u a i).sub j
    calc
      mass H = ∑ e ∈ H, mass (U e) := sum_congr rfl fun e he => (l e he).symm
      _ = mass (H.biUnion U) := (sum_biUnion dis).symm
      _ ≤ mass G := mass_mono sub
  · apply le_trans _ s
    apply card_le_card
    intro x i
    obtain ⟨e,m,j⟩ := mem_vertices.mp i
    rcases j with rfl|rfl
    · exact (u _ m).first
    exact (u _ m).last
  intro e m
  exact (l e m).symm.trans (u e m).toGood.rho_eq.symm

end GeodesicSharing
