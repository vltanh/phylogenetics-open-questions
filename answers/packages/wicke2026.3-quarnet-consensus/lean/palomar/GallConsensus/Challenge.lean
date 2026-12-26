import Mathlib

-- Independent copied definitions; no proof-library import.
namespace GallConsensus
open Finset

def loss {α : Type*} [DecidableEq α] (a b : α) : ℕ := if a = b then 0 else 1

def between (a x b : ℕ) : Prop := (a < x ∧ x < b) ∨ (b < x ∧ x < a)

instance betweenDecidable (a x b : ℕ) : Decidable (between a x b) := by
  unfold between
  infer_instance

def anchorCode (o a b : ℕ) : Fin 3 :=
  if between a o b then 0 else if between o a b then 1 else 2

def repairRank (m o a : ℕ) : ℕ :=
  if o < a then a - o - 1 else m - 1 - a

structure Gall (m : ℕ) where
  rank : Fin (m + 1) → Fin (m + 1)
  injective : Function.Injective rank

def Gall.anchor {m : ℕ} (g : Gall m) : ℕ := (g.rank 0).val

def Gall.variable {m : ℕ} (g : Gall m) (x : Fin m) : ℕ := (g.rank x.succ).val

structure Ranking (m : ℕ) where
  rank : Fin m → Fin m
  injective : Function.Injective rank

def pairCode {m : ℕ} (r : Ranking m) (a b : Fin m) : Fin 3 :=
  if r.rank a < r.rank b then 1 else 2

def pairs (m : ℕ) : Finset (Fin m × Fin m) := univ.filter (fun p => p.1 < p.2)

def subsets (m k : ℕ) : Finset (Finset (Fin m)) := univ.powersetCard k

def middleSet {α : Type*} [DecidableEq α] (r : α → ℕ) (q : Finset α) : Finset α :=
  q.filter (fun x => (q.filter (fun y => r y < r x)).card = 1)

def splitSet {α : Type*} [DecidableEq α] (r : α → ℕ) (q : Finset α) :
    Finset (Finset α) :=
  let early := q.filter (fun x => (q.filter (fun y => r y < r x)).card < 2)
  {early, q \ early}

def variableSet {m : ℕ} (q : Finset (Fin m)) : Finset (Fin (m + 1)) :=
  q.map ⟨Fin.succ, Fin.succ_injective m⟩

def inputRank {m : ℕ} (r : Ranking m) (x : Fin (m + 1)) : ℕ :=
  Fin.cases 0 (fun y => (r.rank y).val + 1) x

def anchorLoss {m : ℕ} (g : Gall m) (r : Ranking m) : ℕ :=
  ∑ p ∈ pairs m, loss (anchorCode g.anchor (g.variable p.1) (g.variable p.2))
    (pairCode r p.1 p.2)

def kendallLoss {m : ℕ} (r s : Ranking m) : ℕ :=
  ∑ p ∈ pairs m, loss (pairCode r p.1 p.2) (pairCode s p.1 p.2)

def hybridResidual {m : ℕ} (g : Gall m) (r : Ranking m) : ℕ :=
  ∑ q ∈ subsets m 3,
    loss (middleSet g.variable q) (middleSet (fun x => (r.rank x).val) q)

def anchorResidual {m : ℕ} (g : Gall m) (r : Ranking m) : ℕ :=
  ∑ q ∈ subsets m 3,
    loss (splitSet (fun x => (g.rank x).val) (insert 0 (variableSet q)))
      (splitSet (inputRank r) (insert 0 (variableSet q)))

def ordinaryResidual {m : ℕ} (g : Gall m) (r : Ranking m) : ℕ :=
  ∑ q ∈ subsets m 4,
    loss (splitSet g.variable q) (splitSet (fun x => (r.rank x).val) q)

def fullDistance {m : ℕ} (K : ℕ) (g : Gall m) (r : Ranking m) : ℕ :=
  K * K * anchorLoss g r +
    K * hybridResidual g r + K * anchorResidual g r + ordinaryResidual g r

def fullScore {m : ℕ} (K : ℕ) (g : Gall m) (profile : List (Ranking m)) : ℕ :=
  (profile.map (fullDistance K g)).sum

def anchorScore {m : ℕ} (g : Gall m) (profile : List (Ranking m)) : ℕ :=
  (profile.map (anchorLoss g)).sum

def kendallScore {m : ℕ} (r : Ranking m) (profile : List (Ranking m)) : ℕ :=
  (profile.map (kendallLoss r)).sum

def remainder {m : ℕ} (K : ℕ) (g : Gall m) (profile : List (Ranking m)) : ℕ :=
  (profile.map (fun r => K * hybridResidual g r + K * anchorResidual g r +
    ordinaryResidual g r)).sum

def residualCap (m M K : ℕ) : ℕ := M * (2 * K * m.choose 3 + m.choose 4)

def cloneSize (m M : ℕ) : ℕ := 2 * M * m.choose 3 + M * m.choose 4 + 1

inductive Completion {α : Type*} [DecidableEq α] : Finset α → List α → Prop
  | nil : Completion ∅ []
  | cons {R : Finset α} {x : α} {xs : List α} :
      x ∈ R → Completion (R.erase x) xs → Completion R (x :: xs)

def routeCost {α : Type*} [DecidableEq α] (step : Finset α → α → ℕ) :
    Finset α → List α → ℕ
  | _, [] => 0
  | S, x :: xs => step S x + routeCost step (insert x S) xs

noncomputable def best {α : Type*} [DecidableEq α]
    (step : Finset α → α → ℕ) : ℕ → Finset α → Finset α → ℕ
  | 0, _, _ => 0
  | k + 1, S, R => if h : R.Nonempty then
      R.inf' h (fun x => step S x + best step k (insert x S) (R.erase x)) else 0

abbrev OrderTable (k : ℕ) := Fin k → Fin k → Bool

def StrictTotal {k : ℕ} (o : OrderTable k) : Prop :=
  (∀ i, o i i = false) ∧
  (∀ i j k, o i j = true → o j k = true → o i k = true) ∧
  (∀ i j, i ≠ j → o i j = true ∨ o j i = true)

instance strictTotalDecidable {k : ℕ} (o : OrderTable k) : Decidable (StrictTotal o) := by
  unfold StrictTotal
  infer_instance

def predSet {k : ℕ} (o : OrderTable k) (i : Fin k) : Finset (Fin k) :=
  univ.filter (fun j => o j i = true)

def cycleCode (o : OrderTable 3) : Finset (Fin 3) :=
  univ.filter (fun i => (predSet o i).card = 1)

def pairPartition (A : Finset (Fin 4)) : Finset (Finset (Fin 4)) := {A, univ \ A}

def treeCode (o : OrderTable 4) : Finset (Finset (Fin 4)) :=
  pairPartition (univ.filter (fun i => (predSet o i).card < 2))

def cycleCharge (S : Finset (Fin 3)) (i target : Fin 3) : ℕ :=
  if S.card = 1 then loss ({i} : Finset (Fin 3)) {target} else 0

def treeCharge (S : Finset (Fin 4)) (i : Fin 4) (target : Finset (Fin 4)) : ℕ :=
  if S.card = 1 then loss (pairPartition (insert i S)) (pairPartition target) else 0

def rankOrder {k : ℕ} (r : Fin k → ℕ) : OrderTable k := fun i j => decide (r i < r j)

def normalizedCycleWord (word : List (Fin 3)) : Finset (Fin 3) :=
  (word.drop 1 |>.take 1).toFinset

def normalizedPathWord (word : List (Fin 4)) : Finset (Finset (Fin 4)) :=
  {(word.take 2).toFinset, (word.drop 2).toFinset}

inductive ReducedQuarnet (Fixed : Type*)
  | fixed (q : Fixed)
  | cycle (opposite : Finset (Fin 3))
  | tree (split : Finset (Finset (Fin 4)))
  deriving DecidableEq

inductive PrunedGall (Fixed : Type*)
  | repeatedPort (q : Fixed)
  | hybridFourPorts (o : OrderTable 3)
  | ordinaryFourPorts (o : OrderTable 4)

def tfReduce {Fixed : Type*} : PrunedGall Fixed → ReducedQuarnet Fixed
  | .repeatedPort q => .fixed q
  | .hybridFourPorts o => .cycle (cycleCode o)
  | .ordinaryFourPorts o => .tree (treeCode o)

variable {α : Type*} [DecidableEq α]

inductive Row (α : Type*)
  | cycle (ports : Fin 3 ↪ α) (target : Fin 3) (weight : ℕ)
  | tree (ports : Fin 4 ↪ α) (target : Finset (Fin 4))
      (targetCard : target.card = 2) (weight : ℕ)

def rowMask {k : ℕ} (ports : Fin k ↪ α) (S : Finset α) : Finset (Fin k) :=
  univ.filter (fun i => ports i ∈ S)

def rowOrder {k : ℕ} (ports : Fin k ↪ α) (xs : List α) : OrderTable k :=
  rankOrder (fun i => xs.idxOf (ports i))

def rowStep : Row α → Finset α → α → ℕ
  | .cycle p t w, S, x => w * ∑ i : Fin 3, if x = p i then cycleCharge (rowMask p S) i t else 0
  | .tree p t _ w, S, x => w * ∑ i : Fin 4, if x = p i then treeCharge (rowMask p S) i t else 0

def rowCost : Row α → List α → ℕ
  | .cycle p t w, xs => w * loss (cycleCode (rowOrder p xs)) {t}
  | .tree p t _ w, xs => w * loss (treeCode (rowOrder p xs)) (pairPartition t)

def Row.In (r : Row α) (U : Finset α) : Prop :=
  match r with
  | .cycle p _ _ => ∀ i, p i ∈ U
  | .tree p _ _ _ => ∀ i, p i ∈ U

def gallStep (rows : List (Row α)) (S : Finset α) (x : α) : ℕ :=
  (rows.map (fun r => rowStep r S x)).sum

def gallCost (rows : List (Row α)) (xs : List α) : ℕ :=
  (rows.map (fun r => rowCost r xs)).sum

structure TaxonQuartet (m K : ℕ) where
  hybrid : Finset (Fin K)
  anchor : Finset (Fin K)
  ordinary : Finset (Fin m)
  four : hybrid.card + anchor.card + ordinary.card = 4

def pairLossSet {m : ℕ} (g : Gall m) (r : Ranking m) (V : Finset (Fin m)) : ℕ :=
  ∑ p ∈ pairs m, if ({p.1, p.2} : Finset (Fin m)) = V then
    loss (anchorCode g.anchor (g.variable p.1) (g.variable p.2)) (pairCode r p.1 p.2)
  else 0

def quartetLoss {m K : ℕ} (g : Gall m) (r : Ranking m)
    (H O : Finset (Fin K)) (V : Finset (Fin m)) : ℕ :=
  (if H.card = 1 then if O.card = 1 then if V.card = 2 then pairLossSet g r V else 0 else 0 else 0) +
  (if H.card = 1 then if O.card = 0 then if V.card = 3 then
    loss (middleSet g.variable V) (middleSet (fun x => (r.rank x).val) V) else 0 else 0 else 0) +
  (if H.card = 0 then if O.card = 1 then if V.card = 3 then
    loss (splitSet (fun x => (g.rank x).val) (insert (⟨0, Nat.zero_lt_succ m⟩ : Fin (m + 1)) (variableSet V)))
      (splitSet (inputRank r) (insert (⟨0, Nat.zero_lt_succ m⟩ : Fin (m + 1)) (variableSet V))) else 0 else 0 else 0) +
  (if H.card = 0 then if O.card = 0 then if V.card = 4 then
    loss (splitSet g.variable V) (splitSet (fun x => (r.rank x).val) V) else 0 else 0 else 0)

def rawDistance {m : ℕ} (K : ℕ) (g : Gall m) (r : Ranking m) : ℕ :=
  ∑ H ∈ (univ : Finset (Fin K)).powerset,
    ∑ O ∈ (univ : Finset (Fin K)).powerset,
      ∑ V ∈ (univ : Finset (Fin m)).powerset, quartetLoss g r H O V

def rawScore {m : ℕ} (K : ℕ) (g : Gall m) (profile : List (Ranking m)) : ℕ :=
  (profile.map (rawDistance K g)).sum

end GallConsensus

namespace GallConsensusChallenge
open GallConsensus Finset
variable {α : Type*} [DecidableEq α]

/-- Port deletion. -/
theorem port_deletion_commutes {α : Type*} (word : List α) (keep₁ keep₂ : α → Bool) :
    (word.filter keep₁).filter keep₂ = word.filter (fun x => keep₁ x && keep₂ x) := by
  sorry

/-- Theorem 1, hybrid-port normal form. -/
theorem cycle_word_pruning (word : List (Fin 3))
    (h : word ∈ (List.finRange 3).permutations) :
    cycleCode (rankOrder (fun i => word.idxOf i)) = normalizedCycleWord word := by
  sorry

/-- Theorem 1, absent-hybrid normal form. -/
theorem path_word_pruning (word : List (Fin 4))
    (h : word ∈ (List.finRange 4).permutations) :
    treeCode (rankOrder (fun i => word.idxOf i)) = normalizedPathWord word := by
  sorry

/-- Theorem 1, taxon-quartet classification. -/
theorem quartet_types (h o v : ℕ) (total : h + o + v = 4) :
    2 ≤ h ∨ 2 ≤ o ∨
    (h = 1 ∧ o = 1 ∧ v = 2) ∨
    (h = 1 ∧ o = 0 ∧ v = 3) ∨
    (h = 0 ∧ o = 1 ∧ v = 3) ∨
    (h = 0 ∧ o = 0 ∧ v = 4) := by
  sorry

/-- Theorem 1, all attachment sizes. -/
theorem four_port_multiplicity (a b c d : ℕ) :
    Fintype.card (Fin a × Fin b × Fin c × Fin d) = a * b * c * d := by
  sorry

/-- Theorem 2, three-port charge. -/
theorem cycle_charged_once (o : OrderTable 3) (target : Fin 3) (h : StrictTotal o) :
    (∑ i : Fin 3, cycleCharge (predSet o i) i target) = loss (cycleCode o) {target} := by
  sorry

/-- Theorem 2, four-port charge. -/
theorem tree_charged_once (o : OrderTable 4) (target : Finset (Fin 4))
    (h : StrictTotal o) (ht : target.card = 2) :
    (∑ i : Fin 4, treeCharge (predSet o i) i target) =
      loss (treeCode o) (pairPartition target) := by
  sorry

/-- Theorem 2, actual quarnet objective. -/
theorem gall_route_eq (rows : List (Row α)) (xs : List α) (hn : xs.Nodup)
    (h : ∀ r ∈ rows, r.In xs.toFinset) :
    routeCost (gallStep rows) ∅ xs = gallCost rows xs := by
  sorry

/-- Theorem 2, exact optimality. -/
theorem exact_gall_consensus (rows : List (Row α)) (U : Finset α)
    (h : ∀ r ∈ rows, r.In U) :
    ∃ xs : List α, xs.Nodup ∧ xs.toFinset = U ∧
      gallCost rows xs = best (gallStep rows) U.card ∅ U ∧
      ∀ ys : List α, ys.Nodup → ys.toFinset = U → gallCost rows xs ≤ gallCost rows ys := by
  sorry

/-- Theorem 2, subset count. -/
theorem state_count (U : Finset α) : U.powerset.card = 2 ^ U.card := by
  sorry

/-- Lemma 3, repair rank range. -/
theorem repairRank_lt (m o a : ℕ) (ho : o ≤ m) (ha : a ≤ m) (hne : a ≠ o) :
    repairRank m o a < m := by
  sorry

/-- Lemma 3, repair injection. -/
theorem repairRank_injective (m o a b : ℕ) (ho : o ≤ m) (ha : a ≤ m) (hb : b ≤ m)
    (hao : a ≠ o) (hbo : b ≠ o)
    (h : repairRank m o a = repairRank m o b) : a = b := by
  sorry

/-- Lemma 3, pairwise inequality. -/
theorem repair_pair_loss (m o a b u v : ℕ) (ho : o ≤ m) (ha : a ≤ m) (hb : b ≤ m)
    (hao : a ≠ o) (hbo : b ≠ o) (hab : a ≠ b) :
    loss (if repairRank m o a < repairRank m o b then (1 : Fin 3) else 2)
      (if u < v then (1 : Fin 3) else 2) ≤
    loss (anchorCode o a b) (if u < v then (1 : Fin 3) else 2) := by
  sorry

/-- Lemma 4, actual taxon-count decomposition. -/
theorem rawDistance_eq_fullDistance {m : ℕ} (K : ℕ) (g : Gall m) (r : Ranking m) :
    rawDistance K g r = fullDistance K g r := by
  sorry

/-- Lemma 4, full profile decomposition. -/
theorem fullScore_expansion {m : ℕ} (K : ℕ) (g : Gall m) (profile : List (Ranking m)) :
    fullScore K g profile = K * K * anchorScore g profile + remainder K g profile := by
  sorry

/-- Lemma 4, residual cap. -/
theorem remainder_le {m : ℕ} (K : ℕ) (g : Gall m) (profile : List (Ranking m)) :
    remainder K g profile ≤ residualCap m profile.length K := by
  sorry

/-- Lemma 4, exact polynomial scale. -/
theorem residualCap_lt_square (m M : ℕ) :
    residualCap m M (cloneSize m M) < cloneSize m M * cloneSize m M := by
  sorry

/-- Lemma 4, integer threshold. -/
theorem fullScore_threshold_iff {m : ℕ} (g : Gall m) (profile : List (Ranking m)) (B : ℕ) :
    fullScore (cloneSize m profile.length) g profile ≤
      cloneSize m profile.length * cloneSize m profile.length * B +
        residualCap m profile.length (cloneSize m profile.length) ↔
      anchorScore g profile ≤ B := by
  sorry

/-- Theorem 5, explicit Kemeny equivalence. -/
theorem taxon_quartet_reduction {m : ℕ} (profile : List (Ranking m)) (B : ℕ) :
    (∃ g : Gall m, rawScore (cloneSize m profile.length) g profile ≤
      cloneSize m profile.length * cloneSize m profile.length * B +
        residualCap m profile.length (cloneSize m profile.length)) ↔
    (∃ r : Ranking m, kendallScore r profile ≤ B) := by
  sorry

end GallConsensusChallenge
