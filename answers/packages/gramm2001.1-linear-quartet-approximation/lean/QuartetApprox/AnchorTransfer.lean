module
public import QuartetApprox.AnchoredDistance
@[expose] public section
namespace QuartetApprox

def normalizedAnchorData (a : Nat) (data : Profile) (tri : List Nat) : Fin 3 :=
  rootedAnchorData a data (tri.map (expandAnchor a))

def anchorCandidate (a : Nat) (R : Tree Nat) : Tree Nat :=
  .fork (.tip a) (substitute (fun x => .tip (expandAnchor a x)) R)

theorem anchor_call_score (n a : Nat) (ha : a<n) (data : Profile) (R : Tree Nat)
    (valid : onLabels (n-1) R) :
    score 3 (n-1) (normalizedAnchorData a data) R=anchorErrors n data (anchorCandidate a R) a := by
  have hs := scoreOn_relabel 3 (List.range (n-1)) (expandAnchor a)
    (expandAnchor_strictMono a).injective (rootedAnchorData a data) R
  rw [expand_range n a ha,anchor_errors_eq_scoreOn n a ha data _ (expanded_tree_valid n a ha R valid)] at hs
  exact hs.symm

theorem anchor_comparator_score (n a : Nat) (ha : a<n) (data : Profile) (U : Tree Nat)
    (valid : onLabels n (.fork (.tip a) U)) :
    score 3 (n-1) (normalizedAnchorData a data)
      (substitute (fun x => .tip (compressAnchor a x)) U)=anchorErrors n data (.fork (.tip a) U) a := by
  unfold normalizedAnchorData
  rw [← scoreOn_compress 3 n a ha U valid (rootedAnchorData a data)]
  exact anchor_errors_eq_scoreOn n a ha data U valid

theorem anchor_candidate_rooted_distance (n a : Nat) (ha : a<n) (R U : Tree Nat)
    (hR : onLabels (n-1) R) (hU : onLabels n (.fork (.tip a) U)) :
    score 3 n (tag (.fork (.tip a) U)) (anchorCandidate a R)=
      score 3 (n-1) (tag (substitute (fun x => .tip (compressAnchor a x)) U)) R := by
  unfold anchorCandidate
  rw [anchored_rooted_distance n a _ U (expanded_tree_valid n a ha R hR) hU]
  have hs := scoreOn_relabel 3 (List.range (n-1)) (expandAnchor a)
    (expandAnchor_strictMono a).injective (tag U) R
  have fresh : a∉labels U := (List.nodup_cons.mp (nodup_onLabels n (.fork (.tip a) U) hU)).1
  rw [expand_range n a ha] at hs
  simpa only [scoreOn,score,tag_expand_compress a U fresh] using hs

theorem queryErrors_congr (arity n : Nat) (data : Profile) (t u : Tree Nat)
    (h : ∀ q∈choose arity (List.range n), tag t q=tag u q) :
    queryErrors arity n data t=queryErrors arity n data u := by
  ext q
  rw [mem_queryErrors,mem_queryErrors]
  constructor
  · rintro ⟨hq,hne⟩
    exact ⟨hq,by simpa only [h q hq] using hne⟩
  · rintro ⟨hq,hne⟩
    exact ⟨hq,by simpa only [h q hq] using hne⟩

theorem score_congr_queries (arity n : Nat) (data : Profile) (t u : Tree Nat)
    (h : ∀ q∈choose arity (List.range n), tag t q=tag u q) :
    score arity n data t=score arity n data u := by
  rw [← queryErrors_card,queryErrors_congr arity n data t u h,queryErrors_card]

theorem anchorErrors_congr (n a : Nat) (data : Profile) (t u : Tree Nat)
    (h : ∀ q∈choose 4 (List.range n), tag t q=tag u q) :
    anchorErrors n data t a=anchorErrors n data u a := by
  unfold anchorErrors
  rw [queryErrors_congr 4 n data t u h]

/-- The exact source transfer bound for one actual rooted algorithm output,
compared with an arbitrary unrooted comparator rooted at the same anchor. -/
theorem anchor_candidate_bound (n a : Nat) (hn : 4≤n) (ha : a<n)
    (f : ℚ) (data : Profile) (R : Tree Nat) (hR : onLabels (n-1) R)
    (approx : ∀ U : Tree Nat, onLabels (n-1) U →
      (score 3 (n-1) (normalizedAnchorData a data) R : ℚ)≤
        f*score 3 (n-1) (normalizedAnchorData a data) U)
    (u : Tree Nat) (hu : onLabels n u) :
    (score 4 n data (anchorCandidate a R) : ℚ)≤
      score 4 n data u+((n:ℚ)-3)*(1+f)*anchorErrors n data u a := by
  obtain ⟨U,hU,hqueries⟩ := anchored_comparator n a (by omega) u hu (Finset.mem_range.mpr ha)
  have hvalid := expanded_tree_valid n a ha R hR
  have hscore := score_congr_queries 4 n data (.fork (.tip a) U) u hqueries
  have herrors := anchorErrors_congr n a data (.fork (.tip a) U) u hqueries
  have halg := approx (substitute (fun x => .tip (compressAnchor a x)) U) (compressed_tree_valid n a ha U hU)
  rw [anchor_call_score n a ha data R hR,anchor_comparator_score n a ha data U hU,herrors] at halg
  have hdist := distance_triangle 3 (n-1) (normalizedAnchorData a data) R
    (substitute (fun x => .tip (compressAnchor a x)) U)
  rw [← anchor_candidate_rooted_distance n a ha R U hR hU,
    anchor_call_score n a ha data R hR,anchor_comparator_score n a ha data U hU,herrors] at hdist
  have hdistQ : (score 3 n (tag (.fork (.tip a) U)) (anchorCandidate a R) : ℚ)≤
      (1+f)*anchorErrors n data u a := by
    have hcast : (score 3 n (tag (.fork (.tip a) U)) (anchorCandidate a R) : ℚ)≤
        anchorErrors n data (anchorCandidate a R) a+anchorErrors n data u a := by exact_mod_cast hdist
    nlinarith
  have hlift := (score_triangle 4 n data (anchorCandidate a R) (.fork (.tip a) U)).trans
    (Nat.add_le_add_left (quartet_rooted_distance n (anchorCandidate a R) (.fork (.tip a) U) hvalid hU) _)
  rw [hscore] at hlift
  have hsub : ((n-3:Nat):ℚ)=(n:ℚ)-3 := by rw [Nat.cast_sub (by omega)]; norm_num
  have hliftQ : (score 4 n data (anchorCandidate a R) : ℚ)≤
      score 4 n data u+((n:ℚ)-3)*score 3 n (tag (.fork (.tip a) U)) (anchorCandidate a R) := by
    have hc : (score 4 n data (anchorCandidate a R) : ℚ)≤
        score 4 n data u+((n-3:Nat):ℚ)*score 3 n (tag (.fork (.tip a) U)) (anchorCandidate a R) := by
      exact_mod_cast hlift
    simpa only [hsub] using hc
  have hnQ : (3:ℚ)≤n := by exact_mod_cast (show 3≤n by omega)
  have hscale := mul_le_mul_of_nonneg_left hdistQ (show (0:ℚ)≤(n:ℚ)-3 by linarith)
  nlinarith

/-- Selecting the least-error actual candidate over all anchor calls gives
the manuscript's exact ratio, simultaneously against every comparator. -/
theorem anchor_family_bound (n : Nat) (hn : 4≤n) (f : ℚ) (hf : 1≤f) (data : Profile)
    (R : Nat → Tree Nat) (valid : ∀ a∈Finset.range n, onLabels (n-1) (R a))
    (approx : ∀ a∈Finset.range n, ∀ U : Tree Nat, onLabels (n-1) U →
      (score 3 (n-1) (normalizedAnchorData a data) (R a) : ℚ)≤
        f*score 3 (n-1) (normalizedAnchorData a data) U)
    (best : Nat) (hbest : best∈Finset.range n)
    (minimal : ∀ a∈Finset.range n,
      score 4 n data (anchorCandidate best (R best))≤ score 4 n data (anchorCandidate a (R a))) :
    onLabels n (anchorCandidate best (R best)) ∧
      ∀ u : Tree Nat, onLabels n u →
        (score 4 n data (anchorCandidate best (R best)) : ℚ)≤
          (1+4*((n:ℚ)-3)*(1+f)/n)*score 4 n data u := by
  refine ⟨expanded_tree_valid n best (Finset.mem_range.mp hbest) (R best) (valid best hbest),?_⟩
  intro u hu
  obtain ⟨a,ha,hlow⟩ := low_error_anchor n (by omega) data u
  have hlift := anchor_candidate_bound n a hn (Finset.mem_range.mp ha) f data (R a) (valid a ha)
    (approx a ha) u hu
  have hmin : (score 4 n data (anchorCandidate best (R best)) : ℚ)≤ score 4 n data (anchorCandidate a (R a)) := by
    exact_mod_cast minimal a ha
  have hanchor : (n:ℚ)*anchorErrors n data u a≤4*score 4 n data u := by exact_mod_cast hlow
  have hnQ : (4:ℚ)≤n := by exact_mod_cast hn
  have htransfer := transfer (n:ℚ) (score 4 n data u) (anchorErrors n data u a)
    (score 4 n data (anchorCandidate best (R best))) f hnQ hf hanchor (hmin.trans hlift)
  have hnpos : (0:ℚ)<n := by linarith
  apply le_of_mul_le_mul_left (a := (n:ℚ)) _ hnpos
  calc
    _ ≤ ((n:ℚ)+4*((n:ℚ)-3)*(1+f))*score 4 n data u := htransfer
    _ = _ := by field_simp

end QuartetApprox
