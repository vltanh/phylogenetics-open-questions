module

public import GallConsensus.Main

open scoped Classical

public section

namespace GallConsensusChallenge
open GallConsensus Finset

variable {α : Type*} [DecidableEq α]

theorem port_deletion_commutes {α : Type*} (word : List α) (keep₁ keep₂ : α → Bool) :
    (word.filter keep₁).filter keep₂ = word.filter (fun x => keep₁ x && keep₂ x) := by
  exact GallConsensus.port_deletion_commutes word keep₁ keep₂

theorem cycle_word_pruning (word : List (Fin 3))
    (h : word ∈ (List.finRange 3).permutations) :
    cycleCode (rankOrder (fun i => word.idxOf i)) = normalizedCycleWord word := by
  exact GallConsensus.cycle_word_pruning word h

theorem path_word_pruning (word : List (Fin 4))
    (h : word ∈ (List.finRange 4).permutations) :
    treeCode (rankOrder (fun i => word.idxOf i)) = normalizedPathWord word := by
  exact GallConsensus.path_word_pruning word h

theorem quartet_types (h o v : ℕ) (total : h + o + v = 4) :
    2 ≤ h ∨ 2 ≤ o ∨
    (h = 1 ∧ o = 1 ∧ v = 2) ∨
    (h = 1 ∧ o = 0 ∧ v = 3) ∨
    (h = 0 ∧ o = 1 ∧ v = 3) ∨
    (h = 0 ∧ o = 0 ∧ v = 4) := by
  exact GallConsensus.quartet_types h o v total

theorem four_port_multiplicity (a b c d : ℕ) :
    Fintype.card (Fin a × Fin b × Fin c × Fin d) = a * b * c * d := by
  exact GallConsensus.four_port_multiplicity a b c d

theorem cycle_charged_once (o : OrderTable 3) (target : Fin 3) (h : StrictTotal o) :
    (∑ i : Fin 3, cycleCharge (predSet o i) i target) = loss (cycleCode o) {target} := by
  exact GallConsensus.cycle_charged_once o target h

theorem tree_charged_once (o : OrderTable 4) (target : Finset (Fin 4))
    (h : StrictTotal o) (ht : target.card = 2) :
    (∑ i : Fin 4, treeCharge (predSet o i) i target) =
      loss (treeCode o) (pairPartition target) := by
  exact GallConsensus.tree_charged_once o target h ht

theorem gall_route_eq (rows : List (Row α)) (xs : List α) (hn : xs.Nodup)
    (h : ∀ r ∈ rows, r.In xs.toFinset) :
    routeCost (gallStep rows) ∅ xs = gallCost rows xs := by
  exact GallConsensus.gall_route_eq rows xs hn h

theorem exact_gall_consensus (rows : List (Row α)) (U : Finset α)
    (h : ∀ r ∈ rows, r.In U) :
    ∃ xs : List α, xs.Nodup ∧ xs.toFinset = U ∧
      gallCost rows xs = best (gallStep rows) U.card ∅ U ∧
      ∀ ys : List α, ys.Nodup → ys.toFinset = U → gallCost rows xs ≤ gallCost rows ys := by
  exact GallConsensus.exact_gall_consensus rows U h

theorem state_count {α : Type*} [DecidableEq α] (U : Finset α) : U.powerset.card = 2 ^ U.card := by
  exact GallConsensus.state_count U

theorem repairRank_lt (m o a : ℕ) (ho : o ≤ m) (ha : a ≤ m) (hne : a ≠ o) :
    repairRank m o a < m := by
  exact GallConsensus.repairRank_lt m o a ho ha hne

theorem repairRank_injective (m o a b : ℕ) (ho : o ≤ m) (ha : a ≤ m) (hb : b ≤ m)
    (hao : a ≠ o) (hbo : b ≠ o)
    (h : repairRank m o a = repairRank m o b) : a = b := by
  exact GallConsensus.repairRank_injective m o a b ho ha hb hao hbo h

theorem repair_pair_loss (m o a b u v : ℕ) (ho : o ≤ m) (ha : a ≤ m) (hb : b ≤ m)
    (hao : a ≠ o) (hbo : b ≠ o) (hab : a ≠ b) :
    loss (if repairRank m o a < repairRank m o b then (1 : Fin 3) else 2)
      (if u < v then (1 : Fin 3) else 2) ≤
    loss (anchorCode o a b) (if u < v then (1 : Fin 3) else 2) := by
  exact GallConsensus.repair_pair_loss m o a b u v ho ha hb hao hbo hab

theorem rawDistance_eq_fullDistance {m : ℕ} (K : ℕ) (g : Gall m) (r : Ranking m) :
    rawDistance K g r = fullDistance K g r := by
  exact GallConsensus.rawDistance_eq_fullDistance K g r

theorem fullScore_expansion {m : ℕ} (K : ℕ) (g : Gall m) (profile : List (Ranking m)) :
    fullScore K g profile = K * K * anchorScore g profile + remainder K g profile := by
  exact GallConsensus.fullScore_expansion K g profile

theorem remainder_le {m : ℕ} (K : ℕ) (g : Gall m) (profile : List (Ranking m)) :
    remainder K g profile ≤ residualCap m profile.length K := by
  exact GallConsensus.remainder_le K g profile

theorem residualCap_lt_square (m M : ℕ) :
    residualCap m M (cloneSize m M) < cloneSize m M * cloneSize m M := by
  exact GallConsensus.residualCap_lt_square m M

theorem fullScore_threshold_iff {m : ℕ} (g : Gall m) (profile : List (Ranking m)) (B : ℕ) :
    fullScore (cloneSize m profile.length) g profile ≤
      cloneSize m profile.length * cloneSize m profile.length * B +
        residualCap m profile.length (cloneSize m profile.length) ↔
      anchorScore g profile ≤ B := by
  exact GallConsensus.fullScore_threshold_iff g profile B

theorem taxon_quartet_reduction {m : ℕ} (profile : List (Ranking m)) (B : ℕ) :
    (∃ g : Gall m, rawScore (cloneSize m profile.length) g profile ≤
      cloneSize m profile.length * cloneSize m profile.length * B +
        residualCap m profile.length (cloneSize m profile.length)) ↔
    (∃ r : Ranking m, kendallScore r profile ≤ B) := by
  exact GallConsensus.taxon_quartet_reduction profile B

theorem hybrid_owner (Q S H : GroupSet) (hq : Q.card = 4)
    (h : H ∈ moves (.cluster S)) :
    owner Q (.cluster S) H ↔ 3 ≤ (Q ∩ S).card ∧ (Q ∩ H).card = 2 := by
  exact GallConsensus.hybrid_owner Q S H hq h

theorem crossing_owner (Q S H R : GroupSet) (b : Bool) (B : GroupSet) (hq : Q.card = 4)
    (hs : coherent (.chain S H R b)) (h : B ∈ moves (.chain S H R b)) :
    owner Q (.chain S H R b) B ↔
      3 ≤ (Q ∩ S).card ∧ (Q ∩ H).card ≤ 1 ∧ (hits Q S B).card ≤ 2 ∧
      4 - ((Q ∩ H).card + pending Q S R b) < 2 ∧
      2 ≤ 4 - ((Q ∩ H).card + pending Q S R b) + (hits Q S B).card := by
  exact GallConsensus.crossing_owner Q S H R b B hq hs h

theorem ownership (Q : GroupSet) (s : Place) (t : Plan) (hq : Q.card = 4)
    (hs : coherent s) (ht : Permitted s t) :
    (views Q s t).length = if eligible Q s then 1 else 0 := by
  exact GallConsensus.ownership Q s t hq hs ht

theorem unique_view (X : GroupSet) (x : ℕ) (t : Plan) (ht : Permitted (firstPlace X x) t)
    (Q : GroupSet) (h : Q ∈ X.powersetCard 4) :
    ∃ v, views Q (firstPlace X x) t = [v] := by
  exact GallConsensus.unique_view X x t ht Q h

theorem local_shape (Q : GroupSet) (s : Place) (B : GroupSet) (hq : Q.card = 4)
    (hs : coherent s) (h : B ∈ moves s) (ho : owner Q s B) :
    wellFormed Q (call Q s B) := by
  exact GallConsensus.local_shape Q s B hq hs h ho

theorem decoded_quartet (X : GroupSet) (x : ℕ) (t : Plan) (ht : Permitted (firstPlace X x) t)
    (Q : GroupSet) (h : Q ∈ X.powersetCard 4) :
    ∃ v, views Q (firstPlace X x) t = [v] ∧ wellFormed Q v := by
  exact GallConsensus.decoded_quartet X x t ht Q h

theorem move_decreases (s : Place) (B : GroupSet) (h : B ∈ moves s) :
    capacity (.cluster B) < capacity s ∧ capacity (follow s B) < capacity s := by
  exact GallConsensus.move_decreases s B h

theorem score_take (X : GroupSet) (C : Penalty) (s : Place) (B : GroupSet) (f r : Plan) :
    planScore X C s (.take B f r) = nodeScore X C s B +
      planScore X C (.cluster B) f + planScore X C (follow s B) r := by
  exact GallConsensus.score_take X C s B f r

theorem attain_piece (X : GroupSet) (C : Penalty) (n : ℕ) (s : Place)
    (hn : capacity s ≤ n) :
    ∃ t, Permitted s t ∧ planScore X C s t = optimum X C n s ∧
      ∀ u, Permitted s u → planScore X C s t ≤ planScore X C s u := by
  exact GallConsensus.attain_piece X C n s hn

theorem exact_consensus (X : GroupSet) (C : Penalty) (hx : X.Nonempty) :
    ∃ x ∈ X, ∃ t, Permitted (firstPlace X x) t ∧
      planScore X C (firstPlace X x) t = consensusValue X C hx ∧
      ∀ y ∈ X, ∀ u, Permitted (firstPlace X y) u →
        planScore X C (firstPlace X x) t ≤ planScore X C (firstPlace X y) u := by
  exact GallConsensus.exact_consensus X C hx

theorem joint_consensus (X : GroupSet) (C : Penalty) (hx : X.Nonempty) :
    ∃ (x : ℕ) (t : Plan) (v : GroupSet → View), winner X C x t ∧
      (∀ Q ∈ X.powersetCard 4, views Q (firstPlace X x) t = [v Q] ∧ wellFormed Q (v Q)) ∧
      (∑ Q ∈ X.powersetCard 4, C Q (v Q)) = consensusValue X C hx ∧
      ∀ y ∈ X, ∀ u, Permitted (firstPlace X y) u → ∀ w : GroupSet → View,
        (∀ Q ∈ X.powersetCard 4, views Q (firstPlace X y) u = [w Q]) →
          (∑ Q ∈ X.powersetCard 4, C Q (v Q)) ≤ ∑ Q ∈ X.powersetCard 4, C Q (w Q) := by
  exact GallConsensus.joint_consensus X C hx

theorem plurality_recovery (X : GroupSet) (counts : Penalty) (total : GroupSet → ℕ)
    (x y : ℕ) (t u : Plan) (ht : Permitted (firstPlace X x) t) (hx : x ∈ X)
    (hu : winner X (frequencyLoss counts total) y u)
    (hp : ∀ Q ∈ X.powersetCard 4, ∀ v ∈ views Q (firstPlace X x) t, counts Q v ≤ total Q ∧
      ∀ w, wellFormed Q w → w ≠ v → counts Q w < counts Q v) :
    ∀ Q ∈ X.powersetCard 4, views Q (firstPlace X y) u = views Q (firstPlace X x) t := by
  exact GallConsensus.plurality_recovery X counts total x y t u ht hx hu hp

theorem slice_ranking {m : ℕ} (s : Slice m) :
    ∃ t : Ranking m, ∀ profile : List (Ranking m),
      kendallScore t profile ≤ sliceScore s profile := by
  exact GallConsensus.slice_ranking s

theorem slice_threshold {m : ℕ} (profile : List (Ranking m)) (B : ℕ)
    (s : Fin (cloneSize m profile.length) → Fin (cloneSize m profile.length) → Slice m)
    (h : sliceSum s profile ≤
      cloneSize m profile.length * cloneSize m profile.length * B +
      residualCap m profile.length (cloneSize m profile.length)) :
    ∃ r : Ranking m, kendallScore r profile ≤ B := by
  exact GallConsensus.slice_threshold profile B s h

theorem general_threshold {m : ℕ} (profile : List (Ranking m)) (B : ℕ)
    (D : Set ℕ)
    (upper : ∀ g : Gall m, rawScore (cloneSize m profile.length) g profile ∈ D)
    (lower : ∀ d ∈ D, ∃ s : Fin (cloneSize m profile.length) →
        Fin (cloneSize m profile.length) → Slice m, sliceSum s profile ≤ d) :
    (∃ d ∈ D, d ≤ cloneSize m profile.length * cloneSize m profile.length * B +
      residualCap m profile.length (cloneSize m profile.length)) ↔
    ∃ r : Ranking m, kendallScore r profile ≤ B := by
  exact GallConsensus.general_threshold profile B D upper lower

theorem support_cost (X : GroupSet) (C : Penalty) (Q : GroupSet) (v : View) (m x : ℕ) (t : Plan)
    (hq : Q ∈ X.powersetCard 4) (ht : Permitted (firstPlace X x) t) :
    planScore X (support C Q v m) (firstPlace X x) t = planScore X C (firstPlace X x) t +
      if views Q (firstPlace X x) t = [v] then 0 else m := by
  exact GallConsensus.support_cost X C Q v m x t hq ht

theorem conditional_optimum (X : GroupSet) (C : Penalty) (Q : GroupSet) (v : View)
    (B : ℕ) (hx : X.Nonempty) (hq : Q ∈ X.powersetCard 4)
    (ha : ∃ x ∈ X, ∃ t, Permitted (firstPlace X x) t ∧ views Q (firstPlace X x) t = [v] ∧
      planScore X C (firstPlace X x) t ≤ B) :
    bestFor X C Q v (consensusValue X (support C Q v (B+1)) hx) := by
  exact GallConsensus.conditional_optimum X C Q v B hx hq ha

theorem vote_threshold (X : GroupSet) (C : Penalty) (Q : GroupSet) (v : View)
    (d m : ℕ) (hx : X.Nonempty) (hq : Q ∈ X.powersetCard 4) (hd : bestFor X C Q v d) :
    (∀ D, increase X C D m → ∀ x t, winner X D x t → views Q (firstPlace X x) t = [v] →
        d - consensusValue X C hx ≤ m) ∧
    increase X C (support C Q v m) m ∧
    (d - consensusValue X C hx ≤ m →
      ∃ x t, winner X (support C Q v m) x t ∧ views Q (firstPlace X x) t = [v]) ∧
    (d - consensusValue X C hx < m →
      ∀ x t, winner X (support C Q v m) x t → views Q (firstPlace X x) t = [v]) := by
  exact GallConsensus.vote_threshold X C Q v d m hx hq hd

theorem outside_iff (X : GroupSet) (C : Penalty) (Q : GroupSet) (v : View)
    (k : ℕ) (hq : Q ∈ X.powersetCard 4) :
    viaCharge X C Q v k ↔
      ∃ x ∈ X, ∃ t, Permitted (firstPlace X x) t ∧ views Q (firstPlace X x) t = [v] ∧
        planScore X C (firstPlace X x) t ≤ k := by
  exact GallConsensus.outside_iff X C Q v k hq

end GallConsensusChallenge
