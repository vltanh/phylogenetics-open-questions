module

public import VoteWeights.ChainDefs
public import VoteWeights.BridgeVoteDefs

public noncomputable section

namespace VoteWeights

open SimpleGraph Finset
open scoped Classical

theorem chain_adj_iff {N : ℕ} (d : ℕ) (b : Fin N → Bool) (x y : ChainVertex N d) :
    (chainGraph d b).Adj x y ↔ x ≠ y ∧ (x.1 = y.1 ∨
      ∃ i, b i = true ∧ ((x = bridgeStart d i ∧ y = bridgeEnd d i) ∨
        (y = bridgeStart d i ∧ x = bridgeEnd d i))) := by
  rw [chainGraph, fromRel_adj]
  simp only [and_or_left, exists_or, eq_comm (a := y.1) (b := x.1)]
  grind

theorem chain_cell_reachable {N : ℕ} (d : ℕ) (b : Fin N → Bool) (x y : ChainVertex N d)
    (h : x.1 = y.1) : (chainGraph d b).Reachable x y := by
  by_cases hxy : x = y
  · rw [hxy]
  exact ((chain_adj_iff d b x y).mpr ⟨hxy, Or.inl h⟩).reachable

/-- A missing bridge separates the cells up to its left endpoint from
all cells beyond it. -/
theorem chain_prefix {N : ℕ} (d : ℕ) (b : Fin N → Bool) (i : Fin N) (hi : b i = false)
    (x y : ChainVertex N d) (h : (chainGraph d b).Reachable x y) :
    x.1 ≤ i.castSucc ↔ y.1 ≤ i.castSucc := by
  have edge (u v : ChainVertex N d) (huv : (chainGraph d b).Adj u v) :
      u.1 ≤ i.castSucc ↔ v.1 ≤ i.castSucc := by
    rcases ((chain_adj_iff d b u v).mp huv).2 with h | ⟨j, hj, h⟩
    · rw [h]
    have hne : i ≠ j := fun heq => by rw [heq, hj] at hi; contradiction
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp only [bridgeStart, bridgeEnd, Fin.le_def, Fin.val_succ, Fin.val_castSucc] <;> omega
  rw [reachable_iff_reflTransGen] at h
  induction h with
  | refl => rfl
  | tail _ he ih => exact ih.trans (edge _ _ he)

theorem chain_bridge_reachable {N : ℕ} (d : ℕ) (b : Fin N → Bool) (i : Fin N) :
    (chainGraph d b).Reachable (bridgeStart d i) (bridgeEnd d i) ↔ b i = true := by
  constructor
  · intro h
    by_contra! hi
    have bad := (chain_prefix d b i (by simpa using hi) _ _ h).mp le_rfl
    exact (not_le.mpr Fin.castSucc_lt_succ) bad
  · intro hi
    apply Adj.reachable
    exact (chain_adj_iff d b _ _).mpr ⟨by simp [bridgeStart, bridgeEnd],
      Or.inr ⟨i, hi, Or.inl ⟨rfl, rfl⟩⟩⟩

theorem chain_partition_iff {N : ℕ} (d : ℕ) (b c : Fin N → Bool) :
    (chainGraph d b).Reachable = (chainGraph d c).Reachable ↔ b = c := by
  constructor
  · intro h
    funext i
    rw [Bool.eq_iff_iff, ← chain_bridge_reachable d b i, ← chain_bridge_reachable d c i, h]
  · rintro rfl
    rfl

theorem chain_partition_iff_pointwise {N : ℕ} (d : ℕ) (b c : Fin N → Bool) :
    (∀ x y, (chainGraph d b).Reachable x y ↔ (chainGraph d c).Reachable x y) ↔ b = c := by
  rw [← chain_partition_iff d b c]
  exact ⟨fun h => funext (fun x => funext (fun y => propext (h x y))), fun h x y => by rw [h]⟩

theorem chain_component_iff {N : ℕ} (d : ℕ) (b c : Fin N → Bool) :
    (∀ x y, (chainGraph d b).connectedComponentMk x = (chainGraph d b).connectedComponentMk y ↔
      (chainGraph d c).connectedComponentMk x = (chainGraph d c).connectedComponentMk y) ↔
    b = c := by
  simp only [ConnectedComponent.eq, chain_partition_iff_pointwise]

theorem chain_detached_start {N : ℕ} (d : ℕ) (v : Fin N → Vote) (i : Fin N) :
    chainDetached d v (bridgeStart d i) ↔ v i = .abstain := by
  simp [chainDetached, bridgeStart, bridgeEnd]

theorem chain_detached_end {N : ℕ} (d : ℕ) (v : Fin N → Vote) (i : Fin N) :
    chainDetached d v (bridgeEnd d i) ↔ v i = .abstain := by
  simp [chainDetached, bridgeStart, bridgeEnd]

theorem chain_core_not_detached {N : ℕ} (d : ℕ) (v : Fin N → Vote)
    (i : Fin (N+1)) (j : Fin d) : ¬ chainDetached d v (i, .core j) := by
  simp [chainDetached, bridgeStart, bridgeEnd]

theorem chain_voter_rel {N : ℕ} (d : ℕ) (v : Fin N → Vote) (x y : ChainVertex N d)
    (hx : ¬chainDetached d v x) (hy : ¬chainDetached d v y) :
    chainVoter d v x y ↔ (chainGraph d (fun i => decide (v i = .yes))).Reachable x y := by
  unfold chainVoter
  rw [Setoid.ker_def]
  simp [hx, hy, ConnectedComponent.eq]

/-- A nondetached vertex shares its class with a different core vertex
of the same cell. -/
theorem chain_singleton_iff {N : ℕ} (d : ℕ) (hd : 2 ≤ d) (v : Fin N → Vote)
    (x : ChainVertex N d) : singletonClass (chainVoter d v) x ↔ chainDetached d v x := by
  constructor
  · intro hs
    by_contra h
    have hcore (j : Fin d) : (x.1, ChainSite.core j) = x := by
      apply hs
      rw [chain_voter_rel d v x _ h (chain_core_not_detached d v x.1 j)]
      exact chain_cell_reachable d _ _ _ rfl
    have h01 := (hcore ⟨0, by omega⟩).trans (hcore ⟨1, by omega⟩).symm
    simp at h01
  · intro h y hy
    unfold chainVoter at hy
    rw [Setoid.ker_def] at hy
    by_cases h' : chainDetached d v y
    · simpa [h, h'] using hy.symm
    · simp [h, h'] at hy

theorem chain_vote_bridge {N : ℕ} (d : ℕ) (hd : 2 ≤ d) (v : Fin N → Vote) (i : Fin N) :
    chainVote d v (bridgeStart d i) (bridgeEnd d i) = v i := by
  unfold chainVote clusterVote
  rw [chain_singleton_iff d hd, chain_singleton_iff d hd, chain_detached_start,
    chain_detached_end]
  by_cases h : v i = .abstain
  · simp [h]
  have hs := (chain_detached_start d v i).not.mpr h
  have he := (chain_detached_end d v i).not.mpr h
  simp only [h, or_self, ite_false, chain_voter_rel d v _ _ hs he, chain_bridge_reachable,
    decide_eq_true_eq]
  cases hv : v i <;> simp_all

theorem chain_vote_internal {N : ℕ} (d : ℕ) (hd : 2 ≤ d) (v : Fin N → Vote)
    (x y : ChainVertex N d) (h : x.1 = y.1) : chainVote d v x y ≠ .no := by
  unfold chainVote clusterVote
  rw [chain_singleton_iff d hd, chain_singleton_iff d hd]
  split
  · simp
  · next hnot =>
    obtain ⟨hx, hy⟩ := not_or.mp hnot
    rw [chain_voter_rel d v x y hx hy, ite_eq_left (chain_cell_reachable d _ x y h)]
    simp

theorem chain_vote_full_internal {N : ℕ} (d : ℕ) (hd : 2 ≤ d) (v : Fin N → Vote)
    (full : ∀ i, v i ≠ .abstain) (x y : ChainVertex N d) (h : x.1 = y.1) :
    chainVote d v x y = .yes := by
  have nd (z : ChainVertex N d) : ¬chainDetached d v z := by
    rintro ⟨i, hi, _⟩
    exact full i hi
  unfold chainVote clusterVote
  rw [chain_singleton_iff d hd, chain_singleton_iff d hd,
    ite_eq_right (not_or.mpr ⟨nd x, nd y⟩), chain_voter_rel d v x y (nd x) (nd y)]
  exact ite_eq_left (chain_cell_reachable d _ x y h)

theorem cluster_vote_symm {X : Type*} (P : Setoid X) (x y : X) :
    clusterVote P x y = clusterVote P y x := by
  have h : P x y ↔ P y x := ⟨P.symm', P.symm'⟩
  simp only [clusterVote, or_comm, h]

theorem weighted_graph_adj {k : ℕ} {X : Type*} (G : SimpleGraph X) (w : Fin k → ℕ)
    (P : Fin k → Setoid X) (x y : X) : (weightedGraph G w P).Adj x y ↔
      G.Adj x y ∧ weightedSupport w (fun j => clusterVote (P j) x y) = true := by
  have he : (fun j => clusterVote (P j) y x) = (fun j => clusterVote (P j) x y) :=
    funext fun j => cluster_vote_symm (P j) y x
  rw [weightedGraph, fromRel_adj, he]
  constructor
  · rintro ⟨_, h | h⟩
    · exact h
    · exact ⟨h.1.symm, h.2⟩
  · exact fun h => ⟨h.1.ne, Or.inl h⟩

theorem weighted_support_unopposed {k : ℕ} (w : Fin k → ℕ) (v : Fin k → Vote)
    (unopposed : ∀ j, v j ≠ .no) (yes : ∃ j, 0 < w j ∧ v j = .yes) :
    weightedSupport w v = true := by
  have he : (∑ j, if v j ≠ .abstain then w j else 0) =
      ∑ j, if v j = .yes then w j else 0 := by
    apply sum_congr rfl
    intro j _
    cases h : v j <;> simp
    exact (unopposed j h).elim
  have hp : 0 < ∑ j, if v j = .yes then w j else 0 := by
    obtain ⟨j, hw, hj⟩ := yes
    have h := single_le_sum (s := univ) (f := fun j => if v j = .yes then w j else 0)
      (fun _ _ => Nat.zero_le _) (mem_univ j)
    rw [ite_eq_left hj] at h
    exact hw.trans_le h
  unfold weightedSupport
  simp only [he, decide_eq_true_eq]
  omega

theorem chain_weighted_graph {N k : ℕ} (d : ℕ) (hd : 2 ≤ d)
    (w : Fin k → ℕ) (v : Fin k → Fin N → Vote)
    (full : ∃ j, 0 < w j ∧ ∀ i, v j i ≠ .abstain) :
    weightedGraph (chainGraph d (fun _ : Fin N => true)) w (fun j => chainVoter d (v j)) =
      chainGraph d (fun i => weightedSupport w (fun j => v j i)) := by
  have hi (x y : ChainVertex N d) (h : x.1 = y.1) :
      weightedSupport w (fun j => clusterVote (chainVoter d (v j)) x y) = true := by
    apply weighted_support_unopposed
    · exact fun j => chain_vote_internal d hd (v j) x y h
    · obtain ⟨j,hw,hj⟩ := full
      exact ⟨j, hw, chain_vote_full_internal d hd (v j) hj x y h⟩
  have he (x y : ChainVertex N d) (i : Fin N)
      (h : (x = bridgeStart d i ∧ y = bridgeEnd d i) ∨
          (y = bridgeStart d i ∧ x = bridgeEnd d i)) :
      (fun j => clusterVote (chainVoter d (v j)) x y) = (fun j => v j i) := by
    funext j
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact chain_vote_bridge d hd (v j) i
    · rw [cluster_vote_symm]
      exact chain_vote_bridge d hd (v j) i
  apply SimpleGraph.ext
  funext x y
  apply propext
  rw [weighted_graph_adj, chain_adj_iff, chain_adj_iff]
  constructor
  · rintro ⟨⟨hne, hs | ⟨i, _, h⟩⟩, hp⟩
    · exact ⟨hne, Or.inl hs⟩
    · rw [he x y i h] at hp
      exact ⟨hne, Or.inr ⟨i, hp, h⟩⟩
  · rintro ⟨hne, hs | ⟨i, hp, h⟩⟩
    · exact ⟨⟨hne, Or.inl hs⟩, hi x y hs⟩
    · rw [he x y i h]
      exact ⟨⟨hne, Or.inr ⟨i, rfl, h⟩⟩, hp⟩

theorem chain_voted_graph {N : ℕ} (d : ℕ) (hd : 2 ≤ d) (w : Fin 3 → ℕ)
    (hw : 0 < w 0) (f : Fin N → Trial) :
    weightedGraph (chainGraph d (fun _ : Fin N => true)) w
      (fun j => chainVoter d (fun i => trialVotes (f i) j)) =
      chainGraph d (fun i => weightedCVC w (f i)) := by
  refine chain_weighted_graph d hd w (fun j i => trialVotes (f i) j) ⟨0, hw, ?_⟩
  intro i
  cases h : (f i).2.1 <;> simp [trialVotes, binaryVote, h]

end VoteWeights
