module
public import GeodesicSharing.Hierarchy
@[expose] public noncomputable section
namespace GeodesicSharing
open scoped NNReal ENNReal Classical
open Finset

variable {D : SplitData} {x y : V} {E : Finset Pair}

theorem root_paths {G : Network} (h : realizes (hamming D.w) E G)
    (s : star x E) (m : y ∈ targets x E) :
    distIn G x y = ↑(hamming D.w x y) := by
  obtain ⟨n,b⟩ := mem_erase.mp m
  rcases mem_union.mp b with i|i
  · obtain ⟨p,j,rfl⟩ := mem_image.mp i
    have r := (s p j).resolve_left n
    rw [← r]
    refine le_antisymm ?_ (h.2.1 _ (term2 j) _ (term1 j))
    rw [ham_symm]
    exact (realized_walk h j).rev.bound
  obtain ⟨p,j,rfl⟩ := mem_image.mp i
  have r := (s p j).resolve_right n
  rw [← r]
  exact h.2.2 _ j

theorem hierarchy_witness (hx : x ∈ D.X) (he : E ⊆ pairs D.X)
    (hs : star x E) (hn : E.Nonempty) :
    ∃ t, properHierarchy t ∧ tips t = targets x E ∧
      ↑(depth D x t + below D x t) ≤ opt (hamming D.w) E := by
  obtain ⟨G,g,eq,_⟩ := local_size _ _ D.metric _ he
  obtain ⟨f,sep⟩ := separate G
  have a (y) (i : y ∈ targets x E) := Good.choose f (root_paths g hs i)
  choose! P h q using a
  have sub : targets x E ⊆ terminals E := erase_subset ..
  have r : Branches D G f x x (targets x E) P 0 :=
    ⟨targets_sub x he,h,fun _ i => (zero_add _).trans (q _ i),
      fun _ i _ j => g.2.1 _ (sub i) _ (sub j)⟩
  obtain ⟨t,k,e,b⟩ := hierarchy_extract hx g.1 sep r (targets_nonempty x he hn)
    (fun y i => (h y i).sub)
  refine ⟨t,k,e,?_⟩
  rw [← eq,len_eq,ENNReal.coe_le_coe]
  simpa using b

theorem star_hierarchy (D : SplitData) (x : V) (E : Finset Pair)
    (hx : x ∈ D.X) (he : E ⊆ pairs D.X) (hs : star x E) (hn : E.Nonempty) :
    opt (hamming D.w) E = sInf {s : ℝ≥0∞ | ∃ t : Hierarchy,
      properHierarchy t ∧ tips t = (terminals E).erase x ∧
        s = ↑(depth D x t + below D x t)} := by
  obtain ⟨t,h,e,b⟩ := hierarchy_witness hx he hs hn
  refine le_antisymm ?_ (le_trans ?_ b)
  rotate_left
  · exact sInf_le ⟨t,h,e,rfl⟩
  apply le_sInf
  rintro _ ⟨u,_,k,rfl⟩
  exact (opt_host _).trans (hierarchy_upper hx he hs k)

theorem host_empty (D : SplitData) : hostOpt (skeleton D) (hamming D.w) ∅ = opt (hamming D.w) ∅ := by
  have h : realizes (hamming D.w) ∅ ∅ := in_host (empty_subset _) (by simp)
  exact le_antisymm ((host_le (empty_subset _) h).trans (by simp [len])) (opt_host _)

theorem rooted_routes (D : SplitData) (x : V) (E : Finset Pair)
    (hx : x ∈ D.X) (he : E ⊆ pairs D.X) (hs : star x E) :
    hostOpt (skeleton D) (hamming D.w) E = opt (hamming D.w) E := by
  rcases eq_empty_or_nonempty E with rfl|hn
  · exact host_empty D
  obtain ⟨t,_,e,b⟩ := hierarchy_witness hx he hs hn
  exact le_antisymm ((hierarchy_upper hx he hs e).trans b) (opt_host _)

theorem small_routes (D : SplitData) (E : Finset Pair) (s : E ⊆ pairs D.X)
    (h : E.card ≤ 2 ∨ ∃ x ∈ D.X, star x E) :
    hostOpt (skeleton D) (hamming D.w) E = opt (hamming D.w) E := by
  rcases h with k|⟨x,i,t⟩
  · by_cases eq : E.card = 2
    · obtain ⟨p,q,n,rfl⟩ := card_eq_two.mp eq
      exact (two_routes D p q (s (by simp)) (s (by simp)) n).1
    rcases eq_empty_or_nonempty E with rfl|⟨p,m⟩
    · exact host_empty D
    apply rooted_routes D p.1 _ (mem_pairs.mp (s m)).1 s
    intro q i
    rw [card_le_one_iff.mp (show E.card ≤ 1 by omega) i m]
    exact .inl rfl
  exact rooted_routes D x _ i s t

theorem skeleton_of_local (D : SplitData)
    (h : ∀ c ∈ blocks (hamming D.w) (underlying D.X (hamming D.w)),
      hostOpt (skeleton D) (hamming D.w) c = opt (hamming D.w) c) :
    ∃ G ⊆ skeleton D, realizes (hamming D.w) (pairs D.X) G ∧
      len G = opt (hamming D.w) (pairs D.X) := by
  obtain ⟨G,i,r,w⟩ := host_exists (skeleton_realizes D)
  refine ⟨G,i,r,?_⟩
  rw [w,decompose _ _ D.metric,host_decompose _ _ D.metric _ (skeleton_realizes D)]
  exact sum_congr rfl h

theorem skeleton_optimum (D : SplitData)
    (h : ∀ c ∈ blocks (hamming D.w) (underlying D.X (hamming D.w)),
      c.card ≤ 2 ∨ ∃ x ∈ D.X, star x c) :
    ∃ G ⊆ skeleton D, realizes (hamming D.w) (pairs D.X) G ∧
      len G = opt (hamming D.w) (pairs D.X) := by
  exact skeleton_of_local D fun c i =>
    small_routes D c ((block_sub i).trans underlying_sub) (h c i)

end GeodesicSharing
