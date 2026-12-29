module

public import AllLevelsAPX.Prune

@[expose] public section

noncomputable section
namespace AllLevelsAPX
open Finset
open scoped Classical BigOperators

variable {N : Network} {k n m a b i : ℕ} {f : ℕ → ℕ}

theorem prune_frame (valid : Valid N n k) (hf : restrictedInjection k n f)
    (yes : realizesFrame k N f) : realizesFrame k (trim N (markerSides k).length f) id := by
  let m := (markerSides k).length
  let W := trim N m f
  intro a ha
  obtain ⟨p,q,_,_⟩ := marker_profile ha
  have live := trimmed_tip valid hf p
  have hit := yes _ ha
  unfold rename at hit ⊢
  rw [display_query] at hit ⊢
  obtain ⟨S,sw,w,_,first,second,last⟩ := hit
  let R := S.filter (fun e => e.2 ∈ W.V)
  have sr : Switching W R := by
    constructor
    · intro e he
      obtain ⟨h,hv⟩ := mem_filter.mp he
      exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨List.mem_toFinset.mp (sw.1 h),
        decide_eq_true hv⟩)
    · intro v hv ne
      have eq : R.filter (fun e => e.2 = v) = S.filter (fun e => e.2 = v) := by
        ext ⟨x,y⟩
        simp only [R,mem_filter]
        grind
      rw [eq]; exact sw.2 _ (mem_filter.mp hv).1 ne
  have down {u v : ℕ} (h : reaches S u v) (hv : v ∈ W.V) :
      u ∈ W.V ∧ reaches R u v := by
    induction h with
    | refl => exact ⟨hv,.refl⟩
    | tail _ e ih =>
      obtain ⟨hu,path⟩ := ih (ancestor_step valid.1 (sw.edge e) hv)
      exact ⟨hu,path.tail (mem_filter.mpr ⟨e,hv⟩)⟩
  obtain ⟨hw,l⟩ := down first live
  refine ⟨R,sr,w,hw,l,(down second (trimmed_tip valid hf q)).2,?_⟩
  exact fun path => last (Relation.ReflTransGen.mono (r := fun u v => (u,v) ∈ R)
    (fun _ _ e => (mem_filter.mp e).1) _ _ path)

def lift_marked (N : Network) (k : ℕ) (f : ℕ → ℕ)
    (c : Subdivision k (trim N (markerSides k).length f) id) : Subdivision k N f where
  C := c.C
  embed := c.embed
  seg := c.seg
  p := c.p
  q := c.q
  ix := c.ix
  connected := block_up (filter_subset _ _) List.filter_sublist.subset c.connected
  count := c.count
  inject := c.inject
  paths := c.paths
  lengths := c.lengths
  disjoint := c.disjoint
  edges := fun e he => ⟨(List.mem_filter.mp (c.edges e he).1).1,(c.edges e he).2⟩
  markers := c.markers
  attach := by
    intro i hi
    obtain ⟨⟨p,q,e,reach⟩,h⟩ := c.attach i hi
    exact ⟨⟨p,q,(List.mem_filter.mp e).1,Relation.ReflTransGen.mono
      (r := (trim N (markerSides k).length f).toGraph.rel)
      (fun _ _ e => (List.mem_filter.mp e).1) _ _ reach⟩,h⟩
  ordered := c.ordered

theorem projection (k : ℕ) (hk : 1 ≤ k) (rigid : FrameRigidity k) :
    Projects k := by
  intro n N valid f hf yes
  obtain ⟨c,hc⟩ := rigid _ (prune hk valid hf) (prune_frame valid hf yes)
  exact ⟨lift_marked N k f c,hc⟩

theorem lift_frame_of_rigidity (k n : ℕ) (hk : 1 ≤ k) (N : Network) (hN : Valid N n k)
    (f : ℕ → ℕ) (hf : restrictedInjection k n f) (display : realizesFrame k N f)
    (rigid : FrameRigidity k) : jointPlacement k N f := by
  obtain ⟨c,_⟩ := projection k hk rigid n N hN f hf display
  exact lift_subdivision hk hN c

theorem repair_of_rigidity (k : ℕ) (hk : 1 ≤ k) (D : Digraph) (ok : D.valid) (b : Bool)
    (N : Network) (hN : Valid N (support (observations k D b)).card k) (rigid : FrameRigidity k) :
    ∃ rank : ℕ → ℕ, Set.InjOn rank (↑(range D.n) : Set ℕ) ∧
      score N (renumbered (observations k D b)) ≤ baseline k D b + forward D rank :=
  repair_of_projection k hk D ok b N hN (pattern_active k hk) (projection k hk rigid _ _ hN)

theorem canonical (k : ℕ) (hk : 1 ≤ k) (D : Digraph) (ok : D.valid) (b : Bool)
    (rank : ℕ → ℕ) (hr : Set.InjOn rank (↑(range D.n) : Set ℕ)) :
    ∃ N : Network, Valid N (support (observations k D b)).card k ∧ oneBlob N ∧
      score N (renumbered (observations k D b)) = baseline k D b + forward D rank :=
  canonical_of_expansion k hk D ok b rank hr (pattern_active k hk) (expansion_exists k hk)

theorem affine_optimum_of_rigidity (k : ℕ) (hk : 1 ≤ k) (D : Digraph) (ok : D.valid)
    (b : Bool) (rigid : FrameRigidity k) :
    targetOpt k (observations k D b) = baseline k D b + sourceOpt D :=
  affine_optimum_of_geometry k hk D ok b (pattern_active k hk)
    (projection k hk rigid) (expansion_exists k hk)

theorem l_constants_of_rigidity (k : ℕ) (hk : 1 ≤ k) (D : Digraph) (ok : D.valid)
    (rigid : FrameRigidity k) :
    targetOpt k (observations k D false) ≤ (2*localSize k+1)*sourceOpt D ∧
    targetOpt k (observations k D true) ≤ (2*(localSize k+80*linkSize k)+1)*sourceOpt D :=
  l_constants_of_projection k hk D ok (pattern_active k hk) (projection k hk rigid)

theorem direct_model (k : ℕ) (hk : 1 ≤ k) (D : Digraph) (ok : D.valid)
    (r : ℕ → ℕ) (hr : Set.InjOn r (↑(range D.n) : Set ℕ)) :
    ∃ N : Network, Valid N (support (direct k D)).card k ∧ oneBlob N ∧
      score N (renumbered (direct k D)) = baseDirect k D + forward D r :=
  direct_canonical k hk D ok r hr (pattern_active k hk) (expansion_exists k hk)

theorem direct_bound (k : ℕ) (hk : 1 ≤ k) (D : Digraph) (ok : D.valid)
    (rigid : FrameRigidity k) :
    targetOpt k (direct k D) = baseDirect k D + sourceOpt D ∧
      ∃ N, Valid N (support (direct k D)).card k ∧ oneBlob N ∧
        score N (renumbered (direct k D)) = targetOpt k (direct k D) :=
  direct_optimum k hk D ok (pattern_active k hk) (projection k hk rigid) (expansion_exists k hk)

theorem recover_order (k : ℕ) (hk : 1 ≤ k) (D : Digraph) (ok : D.valid)
    (rigid : FrameRigidity k) (N : Network) (valid : Valid N (support (direct k D)).card k) :
    let r := recovered N (direct k D) D
    Set.InjOn r (↑(range D.n) : Set ℕ) ∧
      score N (renumbered (direct k D)) ≤ baseDirect k D + forward D r ∧
      sourceOpt D - forward D r ≤ targetOpt k (direct k D) - score N (renumbered (direct k D)) := by
  have trace := projection k hk rigid _ _ valid
  have active := pattern_active k hk
  obtain ⟨inj,bound⟩ := direct_repair k hk D ok active N valid trace
  exact ⟨inj,bound,direct_loss k hk D ok active (expansion_exists k hk) N valid trace⟩

end AllLevelsAPX
