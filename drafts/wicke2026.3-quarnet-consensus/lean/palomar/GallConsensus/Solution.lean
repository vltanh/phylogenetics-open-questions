import GallConsensus.Main

namespace GallConsensusChallenge
open GallConsensus Finset
variable {α : Type*} [DecidableEq α]

/-- Port deletion. -/
theorem port_deletion_commutes {α : Type*} (word : List α) (keep₁ keep₂ : α → Bool) :
    (word.filter keep₁).filter keep₂ = word.filter (fun x => keep₁ x && keep₂ x) := by
  exact GallConsensus.port_deletion_commutes word keep₁ keep₂

/-- Theorem 1, hybrid-port normal form. -/
theorem cycle_word_pruning (word : List (Fin 3))
    (h : word ∈ (List.finRange 3).permutations) :
    cycleCode (rankOrder (fun i => word.idxOf i)) = normalizedCycleWord word := by
  exact GallConsensus.cycle_word_pruning word h

/-- Theorem 1, absent-hybrid normal form. -/
theorem path_word_pruning (word : List (Fin 4))
    (h : word ∈ (List.finRange 4).permutations) :
    treeCode (rankOrder (fun i => word.idxOf i)) = normalizedPathWord word := by
  exact GallConsensus.path_word_pruning word h

/-- Theorem 1, taxon-quartet classification. -/
theorem quartet_types (h o v : ℕ) (total : h + o + v = 4) :
    2 ≤ h ∨ 2 ≤ o ∨
    (h = 1 ∧ o = 1 ∧ v = 2) ∨
    (h = 1 ∧ o = 0 ∧ v = 3) ∨
    (h = 0 ∧ o = 1 ∧ v = 3) ∨
    (h = 0 ∧ o = 0 ∧ v = 4) := by
  exact GallConsensus.quartet_types h o v total

/-- Theorem 1, all attachment sizes. -/
theorem four_port_multiplicity (a b c d : ℕ) :
    Fintype.card (Fin a × Fin b × Fin c × Fin d) = a * b * c * d := by
  exact GallConsensus.four_port_multiplicity a b c d

/-- Theorem 2, three-port charge. -/
theorem cycle_charged_once (o : OrderTable 3) (target : Fin 3) (h : StrictTotal o) :
    (∑ i : Fin 3, cycleCharge (predSet o i) i target) = loss (cycleCode o) {target} := by
  exact GallConsensus.cycle_charged_once o target h

/-- Theorem 2, four-port charge. -/
theorem tree_charged_once (o : OrderTable 4) (target : Finset (Fin 4))
    (h : StrictTotal o) (ht : target.card = 2) :
    (∑ i : Fin 4, treeCharge (predSet o i) i target) =
      loss (treeCode o) (pairPartition target) := by
  exact GallConsensus.tree_charged_once o target h ht

/-- Theorem 2, actual quarnet objective. -/
theorem gall_route_eq (rows : List (Row α)) (xs : List α) (hn : xs.Nodup)
    (h : ∀ r ∈ rows, r.In xs.toFinset) :
    routeCost (gallStep rows) ∅ xs = gallCost rows xs := by
  exact GallConsensus.gall_route_eq rows xs hn h

/-- Theorem 2, exact optimality. -/
theorem exact_gall_consensus (rows : List (Row α)) (U : Finset α)
    (h : ∀ r ∈ rows, r.In U) :
    ∃ xs : List α, xs.Nodup ∧ xs.toFinset = U ∧
      gallCost rows xs = best (gallStep rows) U.card ∅ U ∧
      ∀ ys : List α, ys.Nodup → ys.toFinset = U → gallCost rows xs ≤ gallCost rows ys := by
  exact GallConsensus.exact_gall_consensus rows U h

/-- Theorem 2, subset count. -/
theorem state_count (U : Finset α) : U.powerset.card = 2 ^ U.card := by
  exact GallConsensus.state_count U

/-- Lemma 3, repair rank range. -/
theorem repairRank_lt (m o a : ℕ) (ho : o ≤ m) (ha : a ≤ m) (hne : a ≠ o) :
    repairRank m o a < m := by
  exact GallConsensus.repairRank_lt m o a ho ha hne

/-- Lemma 3, repair injection. -/
theorem repairRank_injective (m o a b : ℕ) (ho : o ≤ m) (ha : a ≤ m) (hb : b ≤ m)
    (hao : a ≠ o) (hbo : b ≠ o)
    (h : repairRank m o a = repairRank m o b) : a = b := by
  exact GallConsensus.repairRank_injective m o a b ho ha hb hao hbo h

/-- Lemma 3, pairwise inequality. -/
theorem repair_pair_loss (m o a b u v : ℕ) (ho : o ≤ m) (ha : a ≤ m) (hb : b ≤ m)
    (hao : a ≠ o) (hbo : b ≠ o) (hab : a ≠ b) :
    loss (if repairRank m o a < repairRank m o b then (1 : Fin 3) else 2)
      (if u < v then (1 : Fin 3) else 2) ≤
    loss (anchorCode o a b) (if u < v then (1 : Fin 3) else 2) := by
  exact GallConsensus.repair_pair_loss m o a b u v ho ha hb hao hbo hab

/-- Lemma 4, actual taxon-count decomposition. -/
theorem rawDistance_eq_fullDistance {m : ℕ} (K : ℕ) (g : Gall m) (r : Ranking m) :
    rawDistance K g r = fullDistance K g r := by
  exact GallConsensus.rawDistance_eq_fullDistance K g r

/-- Lemma 4, full profile decomposition. -/
theorem fullScore_expansion {m : ℕ} (K : ℕ) (g : Gall m) (profile : List (Ranking m)) :
    fullScore K g profile = K * K * anchorScore g profile + remainder K g profile := by
  exact GallConsensus.fullScore_expansion K g profile

/-- Lemma 4, residual cap. -/
theorem remainder_le {m : ℕ} (K : ℕ) (g : Gall m) (profile : List (Ranking m)) :
    remainder K g profile ≤ residualCap m profile.length K := by
  exact GallConsensus.remainder_le K g profile

/-- Lemma 4, exact polynomial scale. -/
theorem residualCap_lt_square (m M : ℕ) :
    residualCap m M (cloneSize m M) < cloneSize m M * cloneSize m M := by
  exact GallConsensus.residualCap_lt_square m M

/-- Lemma 4, integer threshold. -/
theorem fullScore_threshold_iff {m : ℕ} (g : Gall m) (profile : List (Ranking m)) (B : ℕ) :
    fullScore (cloneSize m profile.length) g profile ≤
      cloneSize m profile.length * cloneSize m profile.length * B +
        residualCap m profile.length (cloneSize m profile.length) ↔
      anchorScore g profile ≤ B := by
  exact GallConsensus.fullScore_threshold_iff g profile B

/-- Theorem 5, explicit Kemeny equivalence. -/
theorem taxon_quartet_reduction {m : ℕ} (profile : List (Ranking m)) (B : ℕ) :
    (∃ g : Gall m, rawScore (cloneSize m profile.length) g profile ≤
      cloneSize m profile.length * cloneSize m profile.length * B +
        residualCap m profile.length (cloneSize m profile.length)) ↔
    (∃ r : Ranking m, kendallScore r profile ≤ B) := by
  exact GallConsensus.taxon_quartet_reduction profile B

end GallConsensusChallenge
