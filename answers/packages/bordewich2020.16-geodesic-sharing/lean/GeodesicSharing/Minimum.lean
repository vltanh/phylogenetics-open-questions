module
public import GeodesicSharing.Template
@[expose] public noncomputable section
namespace GeodesicSharing
open scoped NNReal ENNReal Classical
open Finset

variable {x y : V} {X W : Finset V} {d : Dist} {E : Finset Pair} {G H : Network}

def unitEdge (n : V → V) (e : Edge) : Edge := (n e.1,n e.2.1,1)

theorem Trace.units (p : Trace x y G) (n : V → V) (h : Set.InjOn (unitEdge n) G) :
    Trace (n x) (n y) (G.image (unitEdge n)) := by
  induction p with
  | nil => rw [image_empty];exact .nil _
  | @step x y z S e l i _ ih =>
    rw [image_insert]
    refine .step ?_ ?_ (ih (h.mono (coe_subset.mpr (subset_insert ..))))
    · rcases l with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact .inl ⟨rfl,rfl⟩
      exact .inr ⟨rfl,rfl⟩
    intro m
    obtain ⟨a,b,c⟩ := mem_image.mp m
    exact i (h (mem_insert_of_mem b) (mem_insert_self ..) c ▸ b)

theorem vertices_unit (n : V → V) : vertices (H.image (unitEdge n)) ⊆ (vertices H).image n := by
  intro v m
  obtain ⟨u,h,k⟩ := mem_vertices.mp m
  obtain ⟨e,i,rfl⟩ := mem_image.mp h
  rcases k with rfl|rfl
  · exact mem_image.mpr ⟨e.1,mem_vertices.mpr ⟨_,i,.inl rfl⟩,rfl⟩
  exact mem_image.mpr ⟨e.2.1,mem_vertices.mpr ⟨_,i,.inr rfl⟩,rfl⟩

theorem cover_cost (hd : validMetric X d) (s : E ⊆ pairs X) (b : limit E ≤ W.card) (j : Disjoint W (terminals E))
    (r : realizes d E G) : ∃ a ∈ costs (terminals E ∪ W) X d E, a ≤ mass G := by
  obtain ⟨H,h,m,k,c⟩ := compress r
  obtain ⟨n,u,fix,inv⟩ := name_space (vertices H) id (Set.injOn_id _) (k.trans b) j
  let l := unitEdge n
  let A := H.image l
  let w (e : Edge) := min (rho G (u e.1) (u e.2.1)) (diam X d)
  let f := potential X d E H ∘ u
  have o (e : Edge) (i : e ∈ H) : e.1 ∈ vertices H ∧ e.2.1 ∈ vertices H :=
    ⟨mem_vertices.mpr ⟨_,i,.inl rfl⟩,mem_vertices.mpr ⟨_,i,.inr rfl⟩⟩
  have rev (e : Edge) (i : e ∈ H) : u (l e).1 = e.1 ∧ u (l e).2.1 = e.2.1 :=
    ⟨(inv _ (o e i).1).2,(inv _ (o e i).2).2⟩
  have inj : Set.InjOn l H := by
    intro e i a v eq
    have p := rev e i
    rw [eq] at p
    have l1 := p.1.symm.trans (rev a v).1
    have l2 := p.2.symm.trans (rev a v).2
    exact Prod.ext l1 (Prod.ext l2 (by rw [c e i,c a v,l1,l2]))
  have price (T : Network) (i : T ⊆ H) : bill w (T.image l) ≤ mass T := by
    unfold bill mass
    rw [sum_image (inj.mono (coe_subset.mpr i))]
    exact sum_le_sum fun e a => by
      have p := rev e (i a)
      unfold w
      rw [p.1,p.2,← c e (i a)]
      exact min_le_left ..
  refine ⟨bill w A,?_,(price H Subset.rfl).trans m⟩
  apply Set.mem_iUnion.mpr
  refine ⟨A,Set.mem_iUnion.mpr ⟨?_,⟨(f,w),?_,rfl⟩⟩⟩
  · refine mem_filter.mpr ⟨mem_powerset.mpr ?_,
      (card_le_card (vertices_unit n)).trans (card_image_le.trans k)⟩
    intro e i
    obtain ⟨a,p,rfl⟩ := mem_image.mp i
    exact mem_image.mpr ⟨(n a.1,n a.2.1),mem_product.mpr
      ⟨(inv _ (o a p).1).1,(inv _ (o a p).2).1⟩,rfl⟩
  refine ⟨⟨?_,⟨fun _ _ => potential_bound s,fun _ => min_le_right ..⟩⟩,?_,?_,?_⟩
  · exact ⟨fun _ _ => bot_le,fun _ => bot_le⟩
  · intro e i
    obtain ⟨a,p,rfl⟩ := mem_image.mp i
    change Close (f (l a).1) (f (l a).2.1) (w (l a))
    simp only [w,f,Function.comp_apply,(rev a p).1,(rev a p).2,← c a p]
    intro z
    have safe := potential_fits (G := H) (d := d) s a p z
    rcases le_total a.2.2 (diam X d) with t|t
    · rwa [min_eq_left t]
    rw [min_eq_right t]
    exact ⟨(potential_bound s).trans le_add_self,(potential_bound s).trans le_add_self⟩
  · intro x i
    change potential X d E H (u x) = _
    rw [(fix _ i).2]
    exact potential_eq hd s h i
  intro q i
  obtain ⟨T,t,a,o⟩ := trace_of_dist (h.2.2 q i)
  refine ⟨T.image l,mem_powerset.mpr (image_mono l t),?_,(price T t).trans_eq o⟩
  have p := a.units n (inj.mono (coe_subset.mpr t))
  change Trace (n q.1) (n q.2) (T.image l) at p
  rw [show n q.1 = q.1 from (fix _ (term1 i)).1,show n q.2 = q.2 from (fix _ (term2 i)).1] at p
  exact p

theorem opt_le (r : realizes d E G) : opt d E ≤ len G := sInf_le ⟨G,r,rfl⟩

theorem local_size (X : Finset V) (d : Dist) (hd : validMetric X d)
    (E : Finset Pair) (he : E ⊆ pairs X) :
    ∃ G : Network, realizes d E G ∧ len G = opt d E ∧
      (vertices G).card ≤ 2 * E.card + 2 * E.card.choose 2 := by
  obtain ⟨W,b,j⟩ := fresh (terminals E) (limit E)
  obtain ⟨H,r⟩ := direct hd he
  obtain ⟨a,i,_⟩ := cover_cost hd he b.ge j r
  obtain ⟨v,m,k⟩ := compact_costs.exists_isMinOn ⟨a,i⟩ continuous_id.continuousOn
  obtain ⟨G,g,l,c⟩ := realize_cost hd he m
  refine ⟨G,g,le_antisymm ?_ (opt_le g),c⟩
  apply le_sInf
  rintro _ ⟨T,t,rfl⟩
  obtain ⟨u,o,p⟩ := cover_cost hd he b.ge j t
  rw [len_eq,len_eq,ENNReal.coe_le_coe]
  exact l.trans ((show v ≤ u from k o).trans p)

end GeodesicSharing
