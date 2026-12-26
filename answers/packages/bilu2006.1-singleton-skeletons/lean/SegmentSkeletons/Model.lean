import Mathlib

namespace SegmentSkeletons

open scoped BigOperators

abbrev Segment (n : ℕ) := Fin n
abbrev Column (n : ℕ) := Finset (Segment n)
abbrev Alignment (n : ℕ) := List (Column n)
abbrev Pair (n : ℕ) := Segment n × Segment n
abbrev Value := WithBot ℤ

structure Instance (n k : ℕ) where
  row : Fin k → List (Segment n)
  length : Segment n → ℕ
  allowedPairs : Finset (Pair n)
  reward : Column n → ℤ

def orderedPair {n : ℕ} (u v : Segment n) : Pair n := (min u v, max u v)

def Instance.valid {n k : ℕ} (I : Instance n k) : Prop :=
  (∀ i, (I.row i).Nodup) ∧
  (∀ u, ∃! i, u ∈ I.row i) ∧ (∀ u, 0 < I.length u) ∧
  (∀ e ∈ I.allowedPairs, e.1 < e.2 ∧ I.length e.1 = I.length e.2 ∧
    ∀ i, e.1 ∈ I.row i → e.2 ∉ I.row i)

def legalColumn {n k : ℕ} (I : Instance n k) (F : Finset (Pair n)) (C : Column n) :
    Prop :=
  C.Nonempty ∧ ∀ u ∈ C, ∀ v ∈ C, u ≠ v → orderedPair u v ∈ I.allowedPairs \ F

def earlier {α : Type} (x y : α) (l : List α) : Prop :=
  ∃ pre mid post : List α, l = pre ++ x :: mid ++ y :: post

def rowOrder {n k : ℕ} (I : Instance n k) (u v : Segment n) : Prop :=
  ∃ i, earlier u v (I.row i)

def project {n : ℕ} (S : Column n) (A : Alignment n) : Alignment n :=
  (A.map (fun C => C ∩ S)).filter (fun C => decide C.Nonempty)

def usedPairs {n : ℕ} (A : Alignment n) : Finset (Pair n) :=
  Finset.univ.filter fun e => e.1 < e.2 ∧ A.any (fun C => decide (e.1 ∈ C ∧ e.2 ∈ C)) = true

def feasible {n k : ℕ} (I : Instance n k) (S : Column n) (F : Finset (Pair n))
    (A : Alignment n) : Prop :=
  (∀ C ∈ A, C ⊆ S ∧ legalColumn I F C) ∧
    ∀ i, A.flatMap (fun C => C.toList.filter (fun u => decide (u ∈ I.row i))) =
      (I.row i).filter (fun u => decide (u ∈ S))

def score {n k : ℕ} (I : Instance n k) (A : Alignment n) : ℤ :=
  (A.map I.reward).sum

def long {n k : ℕ} (I : Instance n k) : Column n :=
  Finset.univ.filter fun u => 1 < I.length u

def short {n k : ℕ} (I : Instance n k) : Column n :=
  Finset.univ.filter fun u => I.length u = 1

def words {n : ℕ} : ℕ → Finset (Alignment n)
  | 0 => {[]}
  | m + 1 => insert [] (Finset.univ.biUnion fun C : Column n =>
      (words m).image (List.cons C))

noncomputable def optimum {n k : ℕ} (I : Instance n k) (S : Column n)
    (F : Finset (Pair n)) : Value := by
  classical
  exact ((words n).filter (feasible I S F)).sup (fun A => (score I A : Value))

def respects {n k : ℕ} (I : Instance n k) (A K : Alignment n) (ordered : Bool) : Prop :=
  if ordered then project (long I) A = K else (project (long I) A).Perm K

noncomputable def completionValue {n k : ℕ} (I : Instance n k) (S : Column n)
    (K : Alignment n) (ordered : Bool) : Value := by
  classical
  exact ((words n).filter fun A => feasible I S ∅ A ∧ respects I A K ordered).sup
    (fun A => (score I A : Value))

noncomputable def classBound {n k : ℕ} (I : Instance n k) (F : Finset (Pair n)) : Value :=
  optimum I (long I) F + optimum I (short I) F

def bothPresent {n : ℕ} (u v : Segment n) (C : Column n) : Prop :=
  u ∈ C ∧ v ∈ C

def baseBlock {n k : ℕ} (I : Instance n k) (K : Alignment n)
    (u : Segment n) : Column n :=
  if I.length u = 1 then {u} else
    (K.find? (fun C => decide (u ∈ C))).getD ∅

def baseArc {n k : ℕ} (I : Instance n k) (K : Alignment n)
    (ordered : Bool) (X Y : Column n) : Prop :=
  (∃ u ∈ X, ∃ v ∈ Y, rowOrder I u v) ∨ (ordered = true ∧ earlier X Y K)

def individuallyFeasible {n k : ℕ} (I : Instance n k) (K : Alignment n)
    (ordered : Bool) (u v : Segment n) : Prop :=
  ∃ A, feasible I Finset.univ ∅ A ∧ respects I A K ordered ∧
    orderedPair u v ∈ usedPairs A

def couplingArc {n k : ℕ} (I : Instance n k) (K : Alignment n)
    (ordered : Bool) (X Y : Column n) : Prop :=
  baseArc I K ordered X Y ∨
    ∃ u v, I.length u = 1 ∧ I.length v = 1 ∧ X = {u} ∧ Y = {v} ∧
      individuallyFeasible I K ordered u v

def transitiveMatches {n k : ℕ} (I : Instance n k) : Prop :=
  ∀ u v w, u ≠ w → orderedPair u v ∈ I.allowedPairs → orderedPair v w ∈ I.allowedPairs →
    orderedPair u w ∈ I.allowedPairs

structure RegionPartition {n k : ℕ} (I : Instance n k) (K : Alignment n)
    (ordered : Bool) (r : ℕ) where
  part : Segment n → Fin r
  anchorInternal : ∀ C ∈ K, ∀ x y, bothPresent x y C → part x = part y
  matchInternal : ∀ u v,
    I.length u = 1 → I.length v = 1 → individuallyFeasible I K ordered u v →
    part u = part v
  respectsRows : ∀ x y, rowOrder I x y → part x ≤ part y
  respectsAnchors : ordered = true → ∀ C D, earlier C D K →
    ∀ x ∈ C, ∀ y ∈ D, part x ≤ part y

def regionVertices {n r : ℕ} (part : Segment n → Fin r) (i : Fin r) : Column n :=
  Finset.univ.filter fun u => part u = i

def cyclicNext {m : ℕ} (i : Fin m) : Fin m :=
  ⟨(i.val + 1) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

def cyclePairs {n m : ℕ} (arrival departure : Fin m → Segment n) : Finset (Pair n) :=
  (Finset.univ.filter fun i => arrival i ≠ departure i).image
    fun i => orderedPair (arrival i) (departure i)

def cover {n : ℕ} (E : Finset (Pair n)) (C : Column n) : Prop :=
  ∀ e ∈ E, e.1 ∈ C ∨ e.2 ∈ C

def supersequence {n : ℕ} (E : Finset (Pair n)) (w : List (Segment n)) : Prop :=
  (∀ u, u ∈ w) ∧ ∀ e ∈ E, [e.1, e.2].Sublist w ∧ [e.2, e.1].Sublist w

noncomputable def uniformReward {n k : ℕ} (I : Instance n k) (C : Column n) : ℤ :=
  match C.toList.head? with
  | none => 0
  | some u => (I.length u : ℤ) * (C.card - 1 : ℕ)

end SegmentSkeletons
