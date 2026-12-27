module

public import SubnetworkRepair.GallDefs

@[expose] public section

namespace SubnetworkRepairDraft

theorem binary_size (leaves tree reticulation edges : ℕ)
    (outgoing : edges = 2 * tree + reticulation)
    (incoming : edges + 1 = tree + 2 * reticulation + leaves) :
    (tree + reticulation + leaves) + 1 = 2 * (leaves + reticulation) := by
  sorry

theorem binary_bound {V R : Type*} [Fintype V] [DecidableEq V]
    (children : V → Finset V) (root : V) (fork retic : Finset V)
    (disjoint : Disjoint fork retic)
    (outgoing : ∀ v, (children v).card =
      (if v ∈ fork then 2 else 0) + (if v ∈ retic then 1 else 0))
    (incoming : ∀ v, (Finset.univ.filter (fun u => v ∈ children u)).card +
      (if v ∈ ({root} : Finset V) then 1 else 0) = 1 + (if v ∈ retic then 1 else 0))
    (pool : Finset R) (event : (↥retic) ↪ (↥pool)) :
    Fintype.card V + 1 = 2 * ((Finset.univ \ (fork ∪ retic)).card + retic.card) ∧
      Fintype.card V + 1 ≤ 2 * ((Finset.univ \ (fork ∪ retic)).card + pool.card) := by
  sorry

theorem finite_winner {I A N G R : Type*} [DecidableEq I] [DecidableEq A] [Fintype N]
    (p : Merger I A N G R) (active : Finset I) (w : I → ℝ) (score : N → ℝ)
    (observed : I → A) (g : G) (available : ∃ n C, p.feasible active observed g n C) :
    ∃ n, p.winner active w score observed g n := by
  sorry

theorem retained_optimal {I A N G R : Type*} [DecidableEq I] [DecidableEq A]
    (p : Merger I A N G R) (active : Finset I) (w : I → ℝ) (score : N → ℝ)
    (observed : I → A) (g : G) (n : N) (nonnegative : ∀ i, 0 ≤ w i) :
    p.winner active w score observed g n ↔
      p.feasible active observed g n (kept active (p.record n) observed) ∧
      ∀ m C, p.feasible active observed g m C →
        weightOn w C ≤ weightOn w (kept active (p.record n) observed) ∧
          (weightOn w C = weightOn w (kept active (p.record n) observed) →
            score m ≤ score n) := by
  sorry

theorem reserve_criterion {I A N G R : Type*} [DecidableEq I] [DecidableEq A]
    (p : Merger I A N G R) (active : Finset I) (w : I → ℝ) (B : ℝ)
    (nonnegative : ∀ i, 0 ≤ w i) :
    p.reserves active w B ↔
      ∀ n observed, (∀ i, p.legal i (observed i)) →
        errorCost active w (p.record n) observed ≤ B →
          p.eligible active observed (p.guide n) n := by
  sorry

theorem uniform_repair {I A N G R : Type*} [DecidableEq I] [DecidableEq A]
    (p : Merger I A N G R) (active : Finset I) (w : I → ℝ)
    (score : N → ℝ) (B : ℝ) (nonnegative : ∀ i, 0 ≤ w i) :
    p.uniform active w score B ↔ p.reserves active w B ∧ p.separated active w B := by
  sorry

theorem joint_provenance {I A N G : Type*} [Fintype I] [DecidableEq I] [DecidableEq A]
    (record : N → I → A) (guide : N → G)
    (legal : I → A → Prop) (valid : ∀ n i, legal i (record n i))
    (ok : N → Finset I → Prop) (monotone : ∀ n C D, C ⊆ D → ok n C → ok n D)
    (active : Finset I) (observed : I → A) (g : G) (n : N) (selected : Finset I) :
    (jointMerger record guide legal valid ok).feasible active observed g n selected ↔
      guide n = g ∧ selected ⊆ kept active (record n) observed ∧ ok n selected := by
  sorry

theorem joint_margin {I A N G : Type*} [Fintype I] [DecidableEq I] [DecidableEq A]
    (record : N → I → A) (guide : N → G)
    (legal : I → A → Prop) (valid : ∀ n i, legal i (record n i))
    (ok : N → Finset I → Prop) (active : Finset I)
    (w : I → ℝ) (score : N → ℝ) (B : ℝ) (nonnegative : ∀ i, 0 ≤ w i) :
    (jointMerger record guide legal valid ok).uniform active w score B ↔
      (∀ n C, ¬ok n C → B < weightOn w (active \ C) ∨
        ∃ i ∈ active \ C, ∀ a, legal i a → a = record n i) ∧
      (jointMerger record guide legal valid ok).separated active w B := by
  sorry

theorem unit_budget_partition_criterion {I : Type*} [DecidableEq I]
    (covered : Finset I) (t : ℕ) :
    (∃ left ⊆ covered, left.card ≤ t ∧ (covered \ left).card ≤ t) ↔ covered.card ≤ 2*t := by
  sorry

theorem unit_robustness {I A N G R : Type*} [DecidableEq I] [DecidableEq A]
    (p : Merger I A N G R) (active : Finset I) (score : N → ℝ)
    (t e : ℕ) (mutable : p.mutableEvents) :
    (∀ E ⊆ active, E.card ≤ e → p.uniform (active \ E) (fun _ => 1) score t) ↔
      (∀ n r, p.event n r → t + e < (p.support n r ∩ active).card) ∧
      (∀ a b, a ≠ b → p.guide a = p.guide b →
        2*t + e < (differing active (p.record a) (p.record b)).card) := by
  sorry

theorem trinet_disagreement_propagates
    {I T A B N : Type*} [DecidableEq I] [DecidableEq A]
    (active : Finset I) (coverage : T → Finset I)
    (record : N → I → A) (trinet : N → T → B) (project : I → A → T → B)
    (compatible : ∀ n i t, i ∈ coverage t → project i (record n i) t = trinet n t)
    (left right : N) (t : T) (different : trinet left t ≠ trinet right t) :
    coverage t ∩ active ⊆ differing active (record left) (record right) := by
  sorry

theorem exact_minimum_hamming
    {I T A G N : Type*} [DecidableEq I] [DecidableEq A]
    (active : Finset I) (coverage : T → Finset I) (record : N → I → A) (guide : N → G)
    (d : ℕ) (lower : ∀ t, d ≤ (coverage t ∩ active).card)
    (attains : ∃ t, (coverage t ∩ active).card = d)
    (separation : ∀ a b, a ≠ b → guide a = guide b →
      ∃ t, coverage t ∩ active ⊆ differing active (record a) (record b))
    (witness : ∀ t, ∃ a b, a ≠ b ∧ guide a = guide b ∧
      differing active (record a) (record b) = coverage t ∩ active) :
    (∀ a b, a ≠ b → guide a = guide b →
      d ≤ (differing active (record a) (record b)).card) ∧
      ∃ a b, a ≠ b ∧ guide a = guide b ∧
        (differing active (record a) (record b)).card = d := by
  sorry

theorem exact_unit_ambiguity
    {I T A G N : Type*} [DecidableEq I] [DecidableEq A]
    (active : Finset I) (coverage : T → Finset I) (record : N → I → A) (guide : N → G)
    (d t e : ℕ) (lower : ∀ q, d ≤ (coverage q ∩ active).card)
    (attains : ∃ q, (coverage q ∩ active).card = d)
    (separation : ∀ a b, a ≠ b → guide a = guide b →
      ∃ q, coverage q ∩ active ⊆ differing active (record a) (record b))
    (witness : ∀ q, ∃ a b, a ≠ b ∧ guide a = guide b ∧
      differing active (record a) (record b) = coverage q ∩ active) :
    (∃ E ⊆ active, E.card ≤ e ∧ ∃ a b observed, a ≠ b ∧ guide a = guide b ∧
      (differing (active \ E) (record a) observed).card ≤ t ∧
      (differing (active \ E) (record b) observed).card ≤ t) ↔ d ≤ 2*t + e := by
  sorry

theorem weighted_ambiguity_criterion
    {I T A G N : Type*} [DecidableEq I] [DecidableEq A]
    (active : Finset I) (coverage : T → Finset I) (record : N → I → A) (guide : N → G)
    (w : I → ℝ) (B : ℝ) (nonnegative : ∀ i, 0 ≤ w i)
    (separation : ∀ a b, a ≠ b → guide a = guide b →
      ∃ t, coverage t ∩ active ⊆ differing active (record a) (record b))
    (witness : ∀ t, ∃ a b, a ≠ b ∧ guide a = guide b ∧
      differing active (record a) (record b) = coverage t ∩ active) :
    (∃ a b received, a ≠ b ∧ guide a = guide b ∧
      errorCost active w (record a) received ≤ B ∧ errorCost active w (record b) received ≤ B) ↔
    ∃ t, ∃ side ⊆ coverage t ∩ active,
      weightOn w side ≤ B ∧ weightOn w ((coverage t ∩ active) \ side) ≤ B := by
  sorry

theorem weighted_threshold
    {I T A G N : Type*} [DecidableEq I] [DecidableEq A] [Fintype T] [Nonempty T]
    (active : Finset I) (coverage : T → Finset I) (record : N → I → A) (guide : N → G)
    (w : I → ℝ) (nonnegative : ∀ i, 0 ≤ w i)
    (separation : ∀ a b, a ≠ b → guide a = guide b →
      ∃ t, coverage t ∩ active ⊆ differing active (record a) (record b))
    (witness : ∀ t, ∃ a b, a ≠ b ∧ guide a = guide b ∧
      differing active (record a) (record b) = coverage t ∩ active) :
    ∃ t, ∃ J ⊆ coverage t ∩ active, ∀ B : ℝ,
      (∃ a b observed, a ≠ b ∧ guide a = guide b ∧
        errorCost active w (record a) observed ≤ B ∧
        errorCost active w (record b) observed ≤ B) ↔
      max (weightOn w J) (weightOn w ((coverage t ∩ active) \ J)) ≤ B := by
  sorry

theorem subset_sum_formula {I : Type*} [DecidableEq I] (S : Finset I)
    (w : I → ℝ) (nonnegative : ∀ i, 0 ≤ w i) :
    ∃ side ⊆ S, 2 * weightOn w side ≤ weightOn w S ∧
      (∀ J ⊆ S, 2 * weightOn w J ≤ weightOn w S → weightOn w J ≤ weightOn w side) ∧
      ∀ B : ℝ, (∃ J ⊆ S, weightOn w J ≤ B ∧ weightOn w (S \ J) ≤ B) ↔
        weightOn w S - weightOn w side ≤ B := by
  sorry

theorem unit_majority_after_erasures {I A : Type*} [DecidableEq I] [DecidableEq A]
    (covered erased : Finset I) (received : I → A) (correct : A) (d t e : ℕ)
    (enough : d ≤ covered.card) (erasedCount : erased.card ≤ e)
    (errors : ((covered \ erased).filter (fun i => received i ≠ correct)).card ≤ t)
    (gap : 2*t+e < d) :
    (covered \ erased).card < 2 * ((covered \ erased).filter (fun i => received i = correct)).card := by
  sorry

theorem weighted_majority_without_ambiguous_partition
    {I A : Type*} [DecidableEq I] [DecidableEq A]
    (covered : Finset I) (w : I → ℝ) (received : I → A) (correct : A) (B : ℝ)
    (errors : weightOn w (covered.filter (fun i => received i ≠ correct)) ≤ B)
    (noSplit : ¬ ∃ left ⊆ covered, weightOn w left ≤ B ∧ weightOn w (covered \ left) ≤ B) :
    weightOn w (covered.filter (fun i => received i ≠ correct)) <
      weightOn w (covered.filter (fun i => received i = correct)) := by
  sorry

theorem weighted_majority_identifies_each_trinet
    {I T A B N : Type*} [DecidableEq I] [DecidableEq A] [DecidableEq B]
    (active : Finset I) (coverage : T → Finset I)
    (record : N → I → A) (trinet : N → T → B) (project : I → A → T → B)
    (compatible : ∀ n i t, i ∈ coverage t → project i (record n i) t = trinet n t)
    (truth : N) (observed : I → A) (w : I → ℝ) (budget : ℝ)
    (nonnegative : ∀ i, 0 ≤ w i)
    (errors : errorCost active w (record truth) observed ≤ budget)
    (noSplit : ∀ t, ¬ ∃ left ⊆ coverage t ∩ active,
      weightOn w left ≤ budget ∧ weightOn w ((coverage t ∩ active) \ left) ≤ budget) :
    ∀ t, weightOn w (coverage t ∩ active) <
      2 * voteMass active coverage (fun i t => project i (observed i) t) w t (trinet truth t) := by
  sorry

theorem local_repair
    {I T A B N G : Type*} [DecidableEq I] [DecidableEq A] [DecidableEq B]
    (active : Finset I) (coverage : T → Finset I)
    (record : N → I → A) (trinet : N → T → B) (project : I → A → T → B) (guide : N → G)
    (compatible : ∀ n i t, i ∈ coverage t → project i (record n i) t = trinet n t)
    (encode : ∀ n m, guide n = guide m → (∀ t, trinet n t = trinet m t) → n = m)
    (truth : N) (observed : I → A) (w : I → ℝ) (nonnegative : ∀ i, 0 ≤ w i)
    (good : ∀ t, weightOn w (coverage t ∩ active) <
      2 * weightOn w (kept (coverage t ∩ active) (record truth) observed)) :
    ∀ m, (guide m = guide truth ∧ ∀ t, weightOn w (coverage t ∩ active) <
      2 * voteMass active coverage (fun i t => project i (observed i) t) w t (trinet m t)) ↔
        m = truth ∧ ∀ i, record m i = record truth i := by
  sorry

theorem weighted_repair
    {I T A B N G : Type*} [DecidableEq I] [DecidableEq A] [DecidableEq B]
    (active : Finset I) (coverage : T → Finset I)
    (record : N → I → A) (trinet : N → T → B) (project : I → A → T → B) (guide : N → G)
    (compatible : ∀ n i t, i ∈ coverage t → project i (record n i) t = trinet n t)
    (encode : ∀ n m, guide n = guide m → (∀ t, trinet n t = trinet m t) → n = m)
    (truth : N) (observed : I → A) (w : I → ℝ) (budget : ℝ)
    (nonnegative : ∀ i, 0 ≤ w i)
    (errors : errorCost active w (record truth) observed ≤ budget)
    (noSplit : ∀ t, ¬ ∃ left ⊆ coverage t ∩ active,
      weightOn w left ≤ budget ∧ weightOn w ((coverage t ∩ active) \ left) ≤ budget) :
    ∀ m, (guide m = guide truth ∧ ∀ t, weightOn w (coverage t ∩ active) <
      2 * voteMass active coverage (fun i t => project i (observed i) t) w t (trinet m t)) ↔
        m = truth ∧ ∀ i, record m i = record truth i := by
  sorry

theorem gall_projection {L : Type*} [DecidableEq L] (g : Gall L) (S T : Finset L)
    (sub : T ⊆ S) : (g.view S).project T = g.view T := by
  sorry

theorem gall_encoding {L : Type*} [DecidableEq L] [Nonempty (Triple L)]
    (allowed : L → Prop) (a b : Candidates L allowed)
    (eq : ∀ q, gallTrinet a q = gallTrinet b q) : a = b := by
  sorry

theorem gall_swap {L : Type*} [LinearOrder L] (q : Triple L) :
    ∃ a b : Gall L, a ≠ b ∧ a.hybrid = q.h ∧ b.hybrid = q.h ∧
      ∀ S : Finset L, a.view S ≠ b.view S ↔ q.labels ⊆ S := by
  sorry

theorem gall_distance {I L : Type*} [Fintype I] [DecidableEq I] [LinearOrder L]
    [Nonempty (Triple L)] (schedule : I → Finset L) (allowed : L → Prop)
    (active : Finset I) (d : ℕ)
    (lower : ∀ q : Required L allowed, d ≤ (gallCoverage schedule q ∩ active).card)
    (attains : ∃ q : Required L allowed, (gallCoverage schedule q ∩ active).card = d) :
    (∀ a b : Candidates L allowed, a ≠ b →
      d ≤ (differing active ((gallMerger schedule allowed).record a)
        ((gallMerger schedule allowed).record b)).card) ∧
      ∃ a b : Candidates L allowed, a ≠ b ∧
        (differing active ((gallMerger schedule allowed).record a)
          ((gallMerger schedule allowed).record b)).card = d := by
  sorry

theorem gall_uniform {I L : Type*} [Fintype I] [DecidableEq I] [LinearOrder L]
    [Nonempty (Triple L)] (schedule : I → Finset L) (allowed : L → Prop)
    (active : Finset I) (w : I → ℝ) (score : Candidates L allowed → ℝ)
    (B : ℝ) (nonnegative : ∀ i, 0 ≤ w i) :
    (gallMerger schedule allowed).uniform active w score B ↔
      ∀ q : Required L allowed, ¬ ∃ side ⊆ gallCoverage schedule q ∩ active,
        weightOn w side ≤ B ∧ weightOn w ((gallCoverage schedule q ∩ active) \ side) ≤ B := by
  sorry

theorem gall_repair {I L : Type*} [Fintype I] [DecidableEq I] [LinearOrder L]
    [Nonempty (Triple L)] (schedule : I → Finset L) (allowed : L → Prop)
    (active : Finset I) (w : I → ℝ) (score : Candidates L allowed → ℝ)
    (B : ℝ) (nonnegative : ∀ i, 0 ≤ w i)
    (noSplit : ∀ q : Required L allowed, ¬ ∃ side ⊆ gallCoverage schedule q ∩ active,
      weightOn w side ≤ B ∧ weightOn w ((gallCoverage schedule q ∩ active) \ side) ≤ B)
    (truth : Candidates L allowed) (observed : I → GallRecord L)
    (errors : errorCost active w ((gallMerger schedule allowed).record truth) observed ≤ B) :
    ∀ m : Candidates L allowed,
      ((gallMerger schedule allowed).winner active w score observed () m ↔ m = truth) ∧
      ((∀ q, weightOn w (gallCoverage schedule q ∩ active) <
        2 * voteMass active (gallCoverage schedule) (fun i t => gallProject i (observed i) t)
          w q (gallTrinet m q)) ↔ m = truth ∧ ∀ i, m.val.view (schedule i) =
            truth.val.view (schedule i)) := by
  sorry

end SubnetworkRepairDraft
