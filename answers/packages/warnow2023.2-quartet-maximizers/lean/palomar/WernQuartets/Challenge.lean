module

public import Mathlib

@[expose] public section

open scoped BigOperators

namespace WernQuartets

abbrev Quartet (n : ℕ) := Fin 4 ↪ Fin n

abbrev Profile (n : ℕ) := Set (Quartet n)

noncomputable def canonical {n : ℕ} (q : Quartet n) : Prop :=
  q 0 < q 1 ∧ q 2 < q 3 ∧ q 0 < q 2

noncomputable def degree {s : ℕ} (G : SimpleGraph (Fin s)) (v : Fin s) : ℕ :=
  Set.ncard {w | G.Adj v w}

structure TaxonTree (n s : ℕ) where
  graph : SimpleGraph (Fin s)
  isTree : graph.IsTree
  leaf : Fin n ↪ Fin s
  leaf_iff (v : Fin s) : v ∈ Set.range leaf ↔ degree graph v = 1
  reduced (v : Fin s) : v ∉ Set.range leaf → 3 ≤ degree graph v

noncomputable def onPath {n s : ℕ} (T : TaxonTree n s) (a b v : Fin s) : Prop :=
  ∃ path : T.graph.Walk a b, path.IsPath ∧ v ∈ path.support

noncomputable def displays {n s : ℕ} (T : TaxonTree n s) (q : Quartet n) : Prop :=
  ∀ v, ¬ (onPath T (T.leaf (q 0)) (T.leaf (q 1)) v ∧
    onPath T (T.leaf (q 2)) (T.leaf (q 3)) v)

noncomputable def displayed {n s : ℕ} (T : TaxonTree n s) : Profile n := {q | displays T q}

noncomputable def binaryProfiles (n : ℕ) : Set (Profile n) :=
  {Q | ∃ T : TaxonTree n (2*n-2),
    (∀ v, v ∉ Set.range T.leaf → degree T.graph v = 3) ∧ Q = displayed T}

noncomputable def quartetSupport {n : ℕ} (Q T : Profile n) : ℕ :=
  Set.ncard {q | canonical q ∧ q ∈ Q ∧ q ∈ T}

noncomputable def fits (n : ℕ) (Q : Profile n) : Set (Profile n) :=
  {T | T ∈ binaryProfiles n ∧ T ⊆ Q}

noncomputable def maximizers (n : ℕ) (Q : Profile n) : Set (Profile n) :=
  {T | T ∈ binaryProfiles n ∧ ∀ U ∈ binaryProfiles n, quartetSupport Q U ≤ quartetSupport Q T}

noncomputable def caterpillar {n : ℕ} (rank : Fin n → ℕ) : Profile n :=
  {q | max (rank (q 0)) (rank (q 1)) < min (rank (q 2)) (rank (q 3)) ∨
    max (rank (q 2)) (rank (q 3)) < min (rank (q 0)) (rank (q 1))}

-- Local port labels are a=0, b=1 and c_i=i+1 for i=1,...,ell-2.
noncomputable def geneticRank {n : ℕ} (x : Fin n) : ℕ :=
  if x.val = 0 then 0 else if x.val = 1 then n-1 else x.val-1

noncomputable def leftRank {n : ℕ} (x : Fin n) : ℕ := x.val

noncomputable def rightRank {n : ℕ} (x : Fin n) : ℕ :=
  if x.val < 2 then n-2+x.val else x.val-2

noncomputable def cycleSupport (n : ℕ) : Profile n :=
  caterpillar geneticRank ∪ caterpillar leftRank ∪ caterpillar rightRank

noncomputable def SameLeaves {n : ℕ} (q : Quartet n) (a b c d : Fin n) : Prop :=
  Set.range q = ({a,b,c,d} : Set (Fin n))

noncomputable def SamePair {n : ℕ} (x y a b : Fin n) : Prop :=
  (x = a ∧ y = b) ∨ (x = b ∧ y = a)

noncomputable def Split {n : ℕ} (q : Quartet n) (a b c d : Fin n) : Prop :=
  (SamePair (q 0) (q 1) a b ∧ SamePair (q 2) (q 3) c d) ∨
    (SamePair (q 2) (q 3) a b ∧ SamePair (q 0) (q 1) c d)

structure Placement (ell : ℕ) where
  leftGap : ℕ
  rightGap : ℕ
  cherry : Bool
  left_pos : 1 ≤ leftGap
  left_le_right : leftGap ≤ rightGap
  right_lt : rightGap < ell-2
  cherry_same : cherry = true → leftGap = rightGap

noncomputable def placementRank {ell : ℕ} (p : Placement ell) (x : Fin ell) : ℕ :=
  if x.val = 0 then 3*p.leftGap+1 else if x.val = 1 then 3*p.rightGap+2
  else 3*(x.val-1)

noncomputable def bothBottom {n : ℕ} (q : Quartet n) : Prop :=
  (∃ i, (q i).val = 0) ∧ (∃ i, (q i).val = 1)

noncomputable def bottomPair {n : ℕ} (q : Quartet n) : Prop :=
  ((q 0).val < 2 ∧ (q 1).val < 2) ∨ ((q 2).val < 2 ∧ (q 3).val < 2)

noncomputable def placementProfile {ell : ℕ} (p : Placement ell) : Profile ell := by
  classical
  exact {q | if p.cherry = true ∧ bothBottom q then bottomPair q
    else q ∈ caterpillar (placementRank p)}

noncomputable def mostSeparated {ell : ℕ} (p : Placement ell) : Prop :=
  p.leftGap = 1 ∧ p.rightGap = ell-3

noncomputable def edgeDeletedCycleProfile {n : ℕ} (cut : Fin n) : Profile n :=
  caterpillar (fun x => (geneticRank x + n - cut.val) % n)

/-- A cut-edge tree with an ordered cycle template at each nonbinary vertex. -/
structure Scaffold (n s : ℕ) where
  tree : TaxonTree n s
  count : ℕ
  center : Fin count ↪ Fin s
  size : Fin count → ℕ
  large (c : Fin count) : 6 ≤ size c
  port (c : Fin count) : Fin (size c) ↪ Fin s
  port_iff (c : Fin count) (v : Fin s) :
    v ∈ Set.range (port c) ↔ tree.graph.Adj (center c) v
  center_degree (c : Fin count) : degree tree.graph (center c) = size c
  other_degree (v : Fin s) :
    v ∉ Set.range tree.leaf → v ∉ Set.range center → degree tree.graph v = 3

noncomputable def lifts {n s : ℕ} (S : Scaffold n s) (c : Fin S.count)
    (p : Quartet (S.size c)) (q : Quartet n) : Prop :=
  ∀ i, onPath S.tree (S.center c) (S.tree.leaf (q i)) (S.port c (p i))

noncomputable def spliced {n s : ℕ} (S : Scaffold n s) (profiles : (c : Fin S.count) → Profile (S.size c)) :
    Profile n :=
  {q | displays S.tree q ∨ ∃ c p, lifts S c p q ∧ p ∈ profiles c}

noncomputable def networkSupport {n s : ℕ} (S : Scaffold n s) : Profile n :=
  spliced S (fun c => cycleSupport (S.size c))

noncomputable def geneticProfile {n s : ℕ} (S : Scaffold n s) : Profile n :=
  spliced S (fun _ => caterpillar geneticRank)

noncomputable def planProfile {n s : ℕ} (S : Scaffold n s) (plan : (c : Fin S.count) → Placement (S.size c)) :
    Profile n :=
  spliced S (fun c => placementProfile (plan c))

/-- The exact rational success probability of uniform choice at a completed input support. -/
noncomputable def uniformSuccess {n : ℕ} (Q target : Profile n) : ℚ := by
  classical
  exact if target ∈ maximizers n Q then 1 / (Set.ncard (maximizers n Q) : ℚ) else 0

end WernQuartets

namespace WernQuartets

abbrev FmTaxon := Fin 8
abbrev FmQuartet := Fin 4 → FmTaxon

noncomputable def flip (A : Finset FmTaxon) (x : FmTaxon) : Finset FmTaxon :=
  if x ∈ A then A.erase x else insert x A

noncomputable def twoTwo (A : Finset FmTaxon) (q : FmQuartet) : Prop :=
  (Finset.univ.filter (fun i : Fin 4 => q i ∈ A)).card = 2

noncomputable def satisfied (A : Finset FmTaxon) (q : FmQuartet) : Prop :=
  twoTwo A q ∧ (q 0 ∈ A ↔ q 1 ∈ A)

noncomputable def violated (A : Finset FmTaxon) (q : FmQuartet) : Prop :=
  twoTwo A q ∧ ¬ (q 0 ∈ A ↔ q 1 ∈ A)

noncomputable def scores (Q : List FmQuartet) (A : Finset FmTaxon) : ℤ × ℕ := by
  classical
  let s := (Q.filter (fun q => decide (satisfied A q))).length
  let v := (Q.filter (fun q => decide (violated A q))).length
  exact ((s : ℤ) - (v : ℤ), s)

noncomputable def scoreLe (x y : ℤ × ℕ) : Prop :=
  x.1 < y.1 ∨ (x.1 = y.1 ∧ x.2 ≤ y.2)

noncomputable def eligible (X A locked : Finset FmTaxon) (x : FmTaxon) : Prop :=
  x ∈ X ∧ x ∉ locked ∧ 2 ≤ (flip A x).card ∧ 2 ≤ (X \ flip A x).card

noncomputable def validPass (X : Finset FmTaxon) (Q : List FmQuartet) :
    Finset FmTaxon → Finset FmTaxon → List FmTaxon → Prop
  | A, locked, [] => ∀ x, ¬ eligible X A locked x
  | A, locked, x :: xs =>
    eligible X A locked x ∧
    (∀ y, eligible X A locked y → scoreLe (scores Q (flip A y)) (scores Q (flip A x))) ∧
    validPass X Q (flip A x) (insert x locked) xs

noncomputable def prefixSide (A : Finset FmTaxon) (moves : List FmTaxon) (k : ℕ) : Finset FmTaxon :=
  (moves.take k).foldl flip A

noncomputable def improvingPrefix (Q : List FmQuartet) (A : Finset FmTaxon)
    (moves : List FmTaxon) (k : ℕ) : Prop :=
  1 ≤ k ∧ k ≤ moves.length ∧
  (scores Q A).1 < (scores Q (prefixSide A moves k)).1 ∧
  (∀ j ≤ moves.length, (scores Q (prefixSide A moves j)).1 ≤
    (scores Q (prefixSide A moves k)).1) ∧
  (∀ j < k, (scores Q (prefixSide A moves j)).1 <
    (scores Q (prefixSide A moves k)).1)

noncomputable def stationaryPass (Q : List FmQuartet) (A : Finset FmTaxon) (moves : List FmTaxon) : Prop :=
  ∀ j ≤ moves.length, (scores Q (prefixSide A moves j)).1 ≤ (scores Q A).1

noncomputable def qfmInputSix : List FmQuartet := by
  classical
  exact ((Finset.univ.filter
    (fun q : Quartet 6 => canonical q ∧ q ∈ cycleSupport 6)).toList).map
    (fun q i => ⟨(q i).val, by omega⟩)

noncomputable def qfmChild (Q : List FmQuartet) (A : Finset FmTaxon)
    (dummy : FmTaxon) : List FmQuartet := by
  classical
  exact (Q.filter (fun q => 3 ≤ (Finset.univ.filter (fun i : Fin 4 => q i ∈ A)).card)).map
    (fun q i => if q i ∈ A then q i else dummy)

end WernQuartets

namespace WernQuartetsChallenge

open WernQuartets

/-- Lemma 1, the local support on four leaves distinguished by their bottom ports. -/
theorem support_description {ell : ℕ} (h : 6 ≤ ell) (q : Quartet ell) :
    (∀ x i j k : Fin ell, x.val < 2 → 2 ≤ i.val → i < j → j < k →
      SameLeaves q x i j k →
      (q ∈ cycleSupport ell ↔ Split q x i j k ∨ Split q i j k x)) ∧
    (∀ a b i j : Fin ell, a.val = 0 → b.val = 1 → 2 ≤ i.val → i < j →
      SameLeaves q a b i j →
      (q ∈ cycleSupport ell ↔ Split q a i j b ∨ Split q a b i j)) ∧
    (∀ i j k l : Fin ell, 2 ≤ i.val → i < j → j < k → k < l →
      SameLeaves q i j k l → (q ∈ cycleSupport ell ↔ Split q i j k l)) := by
  sorry

/-- Theorem 2, local choices parameterize maximum-support trees without duplicates. -/
theorem local_maximizers {ell : ℕ} (h : 6 ≤ ell) :
    Function.Injective (placementProfile (ell := ell)) ∧
      Set.range (placementProfile (ell := ell)) = fits ell (cycleSupport ell) ∧
      Set.ncard (fits ell (cycleSupport ell)) = Nat.choose (ell-1) 2 - 1 := by
  sorry

/-- Theorem 3, the maximum-score trees are exactly the independent local resolutions. -/
theorem global_maximizers {n s : ℕ} (hn : 4 ≤ n) (S : Scaffold n s) :
    Function.Injective (planProfile S) ∧
      Set.range (planProfile S) = maximizers n (networkSupport S) ∧
      (∀ T ∈ maximizers n (networkSupport S), quartetSupport (networkSupport S) T =
        Nat.choose n 4) ∧
      Set.ncard (maximizers n (networkSupport S)) =
        ∏ c : Fin S.count, (Nat.choose (S.size c-1) 2 - 1) := by
  sorry

/-- Theorem 4, the central cherry is optimal and cannot be obtained by any cycle-edge deletion. -/
theorem six_cycle_obstruction :
    ∃ p : Placement 6, p.leftGap = 2 ∧ p.rightGap = 2 ∧ p.cherry = true ∧
      placementProfile p ∈ maximizers 6 (cycleSupport 6) ∧
      ∀ cut : Fin 6, placementProfile p ≠ edgeDeletedCycleProfile cut := by
  sorry

/-- Theorem 4, uniform ties on completed six-cycle support select the genetic tree with chance one ninth. -/
theorem six_cycle_uniform :
    uniformSuccess (cycleSupport 6) (caterpillar geneticRank) = (1 : ℚ) / 9 := by
  sorry

/-- Theorem 5, the opposite extreme attachments uniquely recover the genetic profile. -/
theorem select_genetic {n s : ℕ} (hn : 4 ≤ n) (S : Scaffold n s) :
    ∃! plan : (c : Fin S.count) → Placement (S.size c),
      (∀ c, mostSeparated (plan c)) ∧ planProfile S plan = geneticProfile S := by
  sorry

/-- Theorem 6, exact pass witnesses for the published QFM run on six-cycle support.
The initialization, terminal three-taxon cases and gluing are specified in the manuscript. -/
theorem qfm_pass_witness :
    let X : Finset FmTaxon := {0,1,2,3,4,5}
    let Y : Finset FmTaxon := {0,1,2,3,6}
    let Q := qfmInputSix
    let R := qfmChild Q {0,1,2,3} 6
    let U := qfmChild R {0,1,6} 7
    validPass X Q {1,2} ∅ [0,3,1,4,2,5] ∧
    improvingPrefix Q {1,2} [0,3,1,4,2,5] 2 ∧
    validPass X Q {0,1,2,3} ∅ [1,0,4,5,2,3] ∧
    stationaryPass Q {0,1,2,3} [1,0,4,5,2,3] ∧
    validPass Y R {0,6} ∅ [1,0,3,6,2] ∧
    improvingPrefix R {0,6} [1,0,3,6,2] 1 ∧
    validPass Y R {0,1,6} ∅ [0,3,1,2,6] ∧
    stationaryPass R {0,1,6} [0,3,1,2,6] ∧
    validPass {0,1,6,7} U {0,1} ∅ [] := by
  sorry

/-- An interior cut misses a required ordinary quartet, except possibly the
middle cut of a six-cycle. The cut index is the first surviving genetic rank. -/
theorem interior_cut_excluded {n : ℕ} (hn : 6 ≤ n) (cut : Fin n)
    (hlo : 2 ≤ cut.val) (hhi : cut.val ≤ n - 2) (hne : n ≠ 6 ∨ cut.val ≠ 3) :
    ¬ edgeDeletedCycleProfile cut ⊆ cycleSupport n := by
  sorry

/-- No interior bottom cherry is obtainable by deleting an unmarked cycle edge. -/
theorem interior_cherry_obstruction {n : ℕ} (p : Placement n)
    (hc : p.cherry = true) (hl : 2 ≤ p.leftGap) (hr : p.leftGap ≤ n - 4)
    (cut : Fin n) : placementProfile p ≠ edgeDeletedCycleProfile cut := by
  sorry

end WernQuartetsChallenge
