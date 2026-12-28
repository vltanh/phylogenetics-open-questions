module

public import AllLevelsAPX.SourceDefs

@[expose] public section

namespace AllLevelsAPX
open AllLevelsAPX Finset
open scoped Classical BigOperators

theorem frame_marker_count (k : ℕ) (positive : 1 ≤ k) :
    (markerSides k).length = if k = 1 then 4 else 5 * k - 2 := by
  sorry

theorem private_label_injective {g h a b : ℕ}
    (equal : privateTaxon g a = privateTaxon h b) : g = h ∧ a = b := by
  sorry

theorem public_private_disjoint (v g s i : ℕ) :
    vertex v ≠ privateTaxon g s ∧ masterX i ≠ privateTaxon g s ∧
      masterZ i ≠ privateTaxon g s := by
  sorry

theorem affine_optimum_given_transfers (k : ℕ) (D : Digraph) (bounded : Bool)
    (repair : ∀ N : Network, Valid N (support (observations k D bounded)).card k →
      ∃ rank : ℕ → ℕ, Set.InjOn rank (↑(Finset.range D.n) : Set ℕ) ∧
        score N (renumbered (observations k D bounded)) ≤ baseline k D bounded + forward D rank)
    (construct : ∀ rank : ℕ → ℕ, Set.InjOn rank (↑(Finset.range D.n) : Set ℕ) →
      ∃ N : Network, Valid N (support (observations k D bounded)).card k ∧
        score N (renumbered (observations k D bounded)) = baseline k D bounded + forward D rank) :
    targetOpt k (observations k D bounded) = baseline k D bounded + sourceOpt D := by
  sorry

theorem expander_replication_bound :
    2 ≤ (5 : ℝ) * ((8 - 5 * Real.sqrt 2) / 2) := by
  sorry

theorem outer_charge {m kept broken : ℕ}
    (expansion : ((m - kept : ℕ) : ℝ) * ((8 - 5 * Real.sqrt 2) / 2) ≤ 2 * broken) :
    m - kept ≤ 5 * broken := by
  sorry

end AllLevelsAPX

namespace AllLevelsAPXChallenge
open AllLevelsAPX Finset
open scoped Classical BigOperators

theorem frame_shape (k : ℕ) (hk : 1 ≤ k) : FrameShape k := by
  sorry

theorem pattern_active (k : ℕ) (hk : 1 ≤ k) : Active k := by
  sorry

theorem direct_count (k : ℕ) (D : Digraph) (ok : D.valid) :
    (direct k D).card = baseDirect k D + D.A.length := by
  sorry

theorem renumber_count {T : Finset Triple} (ok : WellFormed T) : (renumbered T).card = T.card := by
  sorry

theorem renumber_score {T : Finset Triple} (ok : WellFormed T) (N : Network) :
    score N (renumbered T) = (T.filter (accepts N T)).card := by
  sorry

theorem support_range (T : Finset Triple) :
    support (renumbered T) = range (support T).card := by
  sorry

theorem renamed_occurrence (T : Finset Triple) (ok : WellFormed T) (x : ℕ)
    (hx : x ∈ support T) :
    occurrence (renumbered T) (dense T x) = occurrence T x := by
  sorry

theorem expansion_exists (k : ℕ) (hk : 1 ≤ k) : Expands k := by
  sorry

theorem direct_model (k : ℕ) (hk : 1 ≤ k) (D : Digraph) (ok : D.valid)
    (r : ℕ → ℕ) (hr : Set.InjOn r (↑(range D.n) : Set ℕ)) :
    ∃ N : Network, Valid N (support (direct k D)).card k ∧ oneBlob N ∧
      score N (renumbered (direct k D)) = baseDirect k D + forward D r := by
  sorry

theorem prune {N : Network} {k n : ℕ} {f : ℕ → ℕ} (hk : 1 ≤ k) (valid : Valid N n k) (hf : restrictedInjection k n f) :
    Pruned (trim N (markerSides k).length f) (markerSides k).length k := by
  sorry

theorem prune_frame {N : Network} {k n : ℕ} {f : ℕ → ℕ} (valid : Valid N n k) (hf : restrictedInjection k n f)
    (yes : realizesFrame k N f) : realizesFrame k (trim N (markerSides k).length f) id := by
  sorry

theorem saturated_block {k n : ℕ} {N : Network} {B C : Finset ℕ} (valid : Valid N n k) (hb : block N.toGraph B)
    (hc : C.Nonempty) (sub : C ⊆ B)
    (E : Finset (ℕ × ℕ)) (he : E ⊆ inside N.toGraph C)
    (rank : E.card + 1 = C.card + k) :
    C = B ∧ E = inside N.toGraph B ∧ (inside N.toGraph B).card + 1 = B.card + k := by
  sorry

theorem projection (k : ℕ) (hk : 1 ≤ k) (rigid : FrameRigidity k) :
    Projects k := by
  sorry

theorem lift_frame_of_rigidity (k n : ℕ) (hk : 1 ≤ k) (N : Network) (hN : Valid N n k)
    (f : ℕ → ℕ) (hf : restrictedInjection k n f) (display : realizesFrame k N f)
    (rigid : FrameRigidity k) : jointPlacement k N f := by
  sorry

theorem terminal_fork {N : Network} {k n : ℕ} {f : ℕ → ℕ} (hk : 1 ≤ k) (valid : Valid N n k)
    (trace : Subdivides k N n) (inj : restrictedInjection k n f)
    (hit : realizesFrame k N f) : Nonempty (Fork N (f (slotX k)) (f (slotH k)) (f (slotZ k))) := by
  sorry

theorem comparison_order {N : Network} {x a b h : ℕ} (rt : rooted N.toGraph) (F : Fork N x h a) (G : Fork N x h b)
    (score : displayed N (query x b a)) : Precedes N a b := by
  sorry

theorem order_injective (N : Network) (n : ℕ) (label : ℕ → ℕ) :
    Set.InjOn (orderOf N n label) (↑(range n) : Set ℕ) := by
  sorry

theorem order_respects {N : Network} {i j n : ℕ} {label : ℕ → ℕ} (hi : i < n) (hj : j < n)
    (ab : Precedes N (label i) (label j)) :
    orderOf N n label i < orderOf N n label j := by
  sorry

theorem recover_order (k : ℕ) (hk : 1 ≤ k) (D : Digraph) (ok : D.valid)
    (rigid : FrameRigidity k) (N : Network) (valid : Valid N (support (direct k D)).card k) :
    let r := recovered N (direct k D) D
    Set.InjOn r (↑(range D.n) : Set ℕ) ∧
      score N (renumbered (direct k D)) ≤ baseDirect k D + forward D r ∧
      sourceOpt D - forward D r ≤ targetOpt k (direct k D) - score N (renumbered (direct k D)) := by
  sorry

theorem direct_bound (k : ℕ) (hk : 1 ≤ k) (D : Digraph) (ok : D.valid)
    (rigid : FrameRigidity k) :
    targetOpt k (direct k D) = baseDirect k D + sourceOpt D ∧
      ∃ N, Valid N (support (direct k D)).card k ∧ oneBlob N ∧
        score N (renumbered (direct k D)) = targetOpt k (direct k D) := by
  sorry

theorem direct_scale (k : ℕ) (hk : 1 ≤ k) (D : Digraph) (ok : D.valid)
    (rigid : FrameRigidity k) :
    targetOpt k (direct k D) ≤ (2*packetSize k false+1)*sourceOpt D := by
  sorry

theorem simple_ceiling (k : ℕ) (hk : 1 ≤ k) (D : Digraph) (ok : D.valid)
    (rigid : FrameRigidity k) (N : Network) (valid : Valid N (support (direct k D)).card k)
    (simple : Simple N) :
    score N (renumbered (direct k D)) ≤ baseDirect k D + k := by
  sorry

theorem simple_suboptimal (k : ℕ) (hk : 1 ≤ k) (D : Digraph) (ok : D.valid)
    (rigid : FrameRigidity k) (many : k < sourceOpt D)
    (N : Network) (valid : Valid N (support (direct k D)).card k) (simple : Simple N) :
    score N (renumbered (direct k D)) < targetOpt k (direct k D) := by
  sorry

theorem frequency_bound (k : ℕ) (hk : 1 ≤ k) (D : Digraph) (ok : D.valid)
    (Δ : ℕ) (deg : ∀ v, sourceDegree D v ≤ Δ) (t : ℕ) :
    occurrence (direct k D) t ≤ frequency k Δ := by
  sorry

theorem occurrence_order (k Δ : ℕ) :
    frequency k Δ ≤ max Δ 2 * (3*(markerSides k).length^2 + 1) := by
  sorry

theorem distinct_target (k : ℕ) (hk : 1 ≤ k) (D : Digraph) (ok : D.valid)
    (Δ : ℕ) (deg : ∀ v, sourceDegree D v ≤ Δ) :
    let T := direct k D
    WellFormed T ∧ (renumbered T).card = baseDirect k D + D.A.length ∧
      ∀ i, occurrence (renumbered T) i ≤ frequency k Δ := by
  sorry

theorem cover_instance (k : ℕ) (hk : 1 ≤ k) (G : Instance) :
    G.source.valid ∧ (∀ v, sourceDegree G.source v ≤ 3) ∧
    (∀ t, occurrence (direct k G.source) t ≤ frequency k 3) ∧
    sourceOpt G.source + G.cost = G.source.A.length ∧ G.source.A.length ≤ 26*G.cost ∧
    G.source.A.length = 5*G.n + G.A.card ∧
    ∀ r, G.Covers (G.extract r) ∧
      (G.extract r).card - G.cost ≤ sourceOpt G.source - forward G.source r := by
  sorry

theorem cover_transfer (k : ℕ) (hk : 1 ≤ k) (G : Instance) (rigid : FrameRigidity k) :
    let D := G.source
    let T := direct k D
    targetOpt k T + G.cost = (packetSize k false+1)*D.A.length ∧
    targetOpt k T ≤ (26*packetSize k false+25)*G.cost ∧
    ∀ N, Valid N (support T).card k →
      let C := G.extract (recovered N T D)
      G.Covers C ∧ C.card - G.cost ≤ targetOpt k T - score N (renumbered T) := by
  sorry

theorem hardness_threshold (B m A S z ε : ℝ) (b : 0 ≤ B) (a : 0 < A)
    (pos : 0 ≤ ε) (threshold : ε*(252+375*B) < 2)
    (approx : (1-ε)*(B*m+A) ≤ z) (repair : z ≤ B*m+S) (base : 2*m ≤ 3*S) :
    125*A < 126*S := by
  sorry

theorem threshold_transfer (k : ℕ) (hk : 1 ≤ k) (D : Digraph) (ok : D.valid)
    (rigid : FrameRigidity k) (N : Network) (valid : Valid N (support (direct k D)).card k)
    (ε : ℝ) (nonneg : 0 ≤ ε) (threshold : ε*(252+375*(packetSize k false : ℝ)) < 2)
    (approx : (1-ε)*targetOpt k (direct k D) ≤ score N (renumbered (direct k D)))
    (S : ℕ) (better : forward D (recovered N (direct k D) D) ≤ S)
    (base : 2*D.A.length ≤ 3*S) : 125*sourceOpt D < 126*S := by
  sorry

theorem local_count (k : ℕ) (_hk : 1 ≤ k) (D : Digraph) (ok : D.valid) (b : Bool) :
    (observations k D b).card = baseline k D b + D.A.length := by
  sorry

theorem link_degree (m t : ℕ) : incident (links m) t ≤ 8 := by
  sorry

theorem links_bound (m : ℕ) (pos : 0 < m) : (links m).length ≤ 16 * m := by
  sorry

theorem bounded_occurrence (k : ℕ) (_hk : 1 ≤ k) (D : Digraph) (ok : D.valid)
    (Δ : ℕ) (deg : ∀ v, sourceDegree D v ≤ Δ) (t : ℕ) :
    occurrence (observations k D true) t ≤ max (Δ*(localSize k+1))
      (localSize k+1+40*linkSize k) := by
  sorry

theorem canonical (k : ℕ) (hk : 1 ≤ k) (D : Digraph) (ok : D.valid) (b : Bool)
    (rank : ℕ → ℕ) (hr : Set.InjOn rank (↑(range D.n) : Set ℕ)) :
    ∃ N : Network, Valid N (support (observations k D b)).card k ∧ oneBlob N ∧
      score N (renumbered (observations k D b)) = baseline k D b + forward D rank := by
  sorry

theorem repair_of_rigidity (k : ℕ) (hk : 1 ≤ k) (D : Digraph) (ok : D.valid) (b : Bool)
    (N : Network) (hN : Valid N (support (observations k D b)).card k) (rigid : FrameRigidity k) :
    ∃ rank : ℕ → ℕ, Set.InjOn rank (↑(range D.n) : Set ℕ) ∧
      score N (renumbered (observations k D b)) ≤ baseline k D b + forward D rank := by
  sorry

theorem affine_optimum_of_rigidity (k : ℕ) (hk : 1 ≤ k) (D : Digraph) (ok : D.valid)
    (b : Bool) (rigid : FrameRigidity k) :
    targetOpt k (observations k D b) = baseline k D b + sourceOpt D := by
  sorry

theorem l_constants_of_rigidity (k : ℕ) (hk : 1 ≤ k) (D : Digraph) (ok : D.valid)
    (rigid : FrameRigidity k) :
    targetOpt k (observations k D false) ≤ (2*localSize k+1)*sourceOpt D ∧
    targetOpt k (observations k D true) ≤ (2*(localSize k+80*linkSize k)+1)*sourceOpt D := by
  sorry

theorem component_bound (m : ℕ) (expand : CutEstimate m)
    (P : Finset (Finset ℕ)) (dis : (↑P : Set (Finset ℕ)).PairwiseDisjoint id)
    (whole : P.biUnion id = range (sideLength m ^ 2))
    (U : Finset ℕ) (mem : U ∈ P) (largest : ∀ C ∈ P, C.card ≤ U.card)
    (broken : Finset ℕ) (charged : ∀ C ∈ P, crossing m C ⊆ broken) :
    sideLength m ^ 2 - U.card ≤ 5 * broken.card := by
  sorry

end AllLevelsAPXChallenge
