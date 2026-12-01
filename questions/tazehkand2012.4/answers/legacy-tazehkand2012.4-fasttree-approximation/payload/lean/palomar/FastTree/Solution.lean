import FastTree.Main

/-! Theorem-free definitions. The independent Palomar interface copies this file.
The rooted tree representation is its family of nonempty descendant clusters;
singletons are implicit. A sorted edge rank records every unordered pair once.
-/

namespace FastTreeChallenge

open Finset
open scoped BigOperators

variable {V : Type*} [Fintype V] [LinearOrder V]

abbrev Edge (V : Type*) [LinearOrder V] := {p : V × V // p.1 < p.2}
abbrev Ranking (V : Type*) [Fintype V] [LinearOrder V] :=
  Edge V ≃ Fin (Fintype.card (Edge V))

def pair (x y : V) (h : x ≠ y) : Edge V :=
  if hxy : x < y then ⟨(x, y), hxy⟩ else ⟨(y, x), lt_of_le_of_ne (le_of_not_gt hxy) h.symm⟩

def time (r : Ranking V) (x y : V) : ℕ :=
  if h : x = y then Fintype.card (Edge V) else (r (pair x y h)).val

def Sorted (W : V → V → ℤ) (r : Ranking V) : Prop :=
  ∀ x y u v, x ≠ y → u ≠ v → W u v < W x y → time r x y < time r u v

def Step (r : Ranking V) (t : ℕ) (x y : V) : Prop :=
  x ≠ y ∧ time r x y < t

abbrev Reach (r : Ranking V) (t : ℕ) := Relation.ReflTransGen (Step r t)

noncomputable def component (r : Ranking V) (t : ℕ) (x : V) : Finset V := by
  classical
  exact univ.filter (Reach r t x)

abbrev Hierarchy (V : Type*) := Set (Finset V)

def IsTree (H : Hierarchy V) : Prop :=
  univ ∈ H ∧ (∀ C ∈ H, C.Nonempty) ∧
  ∀ C ∈ H, ∀ D ∈ H, C ⊆ D ∨ D ⊆ C ∨ Disjoint C D

def Displays (H : Hierarchy V) (x y z : V) : Prop :=
  ∃ C ∈ H, x ∈ C ∧ y ∈ C ∧ z ∉ C

def output (r : Ranking V) : Hierarchy V :=
  {C | ∃ t : Fin (Fintype.card (Edge V) + 1), ∃ x, C = component r t.val x}

noncomputable def levels (L : V → ℕ) : Hierarchy V := by
  classical
  exact {C | ∃ t, C = univ.filter (fun x => L x ≤ t) ∧ C.Nonempty}

noncomputable def positive (R : V → V → V → Prop) (x y : V) : ℤ := by
  classical
  exact ∑ z, if R x y z then 1 else 0

noncomputable def closeness (R : V → V → V → Prop) (x y : V) : ℤ :=
  positive R x y - positive (fun a b c => R a c b) x y -
  positive (fun a b c => R b c a) x y

abbrev Taxon (n : ℕ) := Option (Fin n ⊕ Fin (2*n))

noncomputable instance taxonOrder (n : ℕ) : LinearOrder (Taxon n) :=
  LinearOrder.lift' (Fintype.equivFin (Taxon n)) (Fintype.equivFin (Taxon n)).injective

def anchor (n : ℕ) : Taxon n := none
def main {n : ℕ} (i : Fin n) : Taxon n := some (.inl i)
def witness {n : ℕ} (j : Fin (2*n)) : Taxon n := some (.inr j)

def input (n : ℕ) : Taxon n → Taxon n → Taxon n → Prop
  | some (.inl i), some (.inl j), some (.inl k) => k < i ∧ k < j ∧ i ≠ j
  | none, some (.inl i), some (.inr j) => j.val < 2*n-i.val
  | some (.inl i), none, some (.inr j) => j.val < 2*n-i.val
  | _, _, _ => False

def goodLevel {n : ℕ} : Taxon n → ℕ
  | none => n
  | some (.inl i) => n-1-i.val
  | some (.inr j) => n+1+j.val

noncomputable def goodTree (n : ℕ) : Hierarchy (Taxon n) := levels goodLevel

noncomputable def bulkScore {n : ℕ} (H : Hierarchy (Taxon n)) : ℕ := by
  classical
  exact ∑ j : Fin n, ∑ i : Fin n, ∑ k : Fin n,
    if k < i ∧ i < j ∧ Displays H (main i) (main j) (main k) then 1 else 0

noncomputable def boosterScore {n : ℕ} (H : Hierarchy (Taxon n)) : ℕ := by
  classical
  exact ∑ i : Fin n, ∑ j : Fin (2*n),
    if j.val < 2*n-i.val ∧ Displays H (anchor n) (main i) (witness j) then 1 else 0

noncomputable def familyScore {n : ℕ} (H : Hierarchy (Taxon n)) : ℕ :=
  bulkScore H + boosterScore H

def bulkCount (n : ℕ) : ℕ := n.choose 3
def boosterCount (n : ℕ) : ℕ := ∑ i ∈ range n, (2 * n - i)
def inputCount (n : ℕ) : ℕ := bulkCount n + boosterCount n

def Reflective (H : Hierarchy V) : Prop :=
  IsTree H ∧ ∀ x y z, x ≠ y → x ≠ z → y ≠ z →
    Displays H x y z ∨ Displays H x z y ∨ Displays H y z x

def reflected (H : Hierarchy V) (x y z : V) : Prop :=
  x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ Displays H x y z

end FastTreeChallenge


namespace FastTreeChallenge

open Finset
open scoped BigOperators

/-- Section 2: a complete sorted edge order exists. -/
theorem sorted_exists {V : Type*} [Fintype V] [LinearOrder V] (W : V → V → ℤ) (hs : ∀ x y, W x y = W y x) :
    ∃ r : Ranking V, Sorted W r := by
  exact FastTree.sorted_exists W hs

/-- Lemma 1: the unique unordered edge added at a rank. -/
theorem step_succ {V : Type*} [Fintype V] [LinearOrder V] (r : Ranking V) (e : Edge V) (t : ℕ) (he : (r e).val = t)
    (x y : V) : Step r (t+1) x y ↔ Step r t x y ∨
      (x = e.val.1 ∧ y = e.val.2) ∨ (x = e.val.2 ∧ y = e.val.1) := by
  exact FastTree.step_succ r e t he x y

/-- Lemma 1: actual singleton initialization. -/
theorem output_singletons {V : Type*} [Fintype V] [LinearOrder V] (r : Ranking V) (x : V) : {x} ∈ output r := by
  exact FastTree.output_singletons r x

/-- Lemma 1: nonempty rooted output hierarchy. -/
theorem output_isTree {V : Type*} [Fintype V] [LinearOrder V] (r : Ranking V) [Nonempty V] : IsTree (output r) := by
  exact FastTree.output_isTree r

/-- Lemma 1: exact prefix-connectivity display criterion. -/
theorem output_displays_iff {V : Type*} [Fintype V] [LinearOrder V] (r : Ranking V) (x y z : V) :
    Displays (output r) x y z ↔
      ∃ t : Fin (Fintype.card (Edge V) + 1), Reach r t.val x y ∧ ¬Reach r t.val x z := by
  exact FastTree.output_displays_iff r x y z

/-- Theorem 3: anchor-main pair score. -/
theorem anchor_weight {n : ℕ} (i : Fin n) :
    closeness (input n) (anchor n) (main i) = 2*(n : ℤ)-i.val := by
  exact FastTree.anchor_weight i

/-- Theorem 3: main-main pair score. -/
theorem main_weight {n : ℕ} (i j : Fin n) (hij : i < j) :
    closeness (input n) (main i) (main j) = 2*(i.val : ℤ)-(n : ℤ)+2 := by
  exact FastTree.main_weight i j hij

/-- Theorem 3: main-witness pair score. -/
theorem main_witness_weight {n : ℕ} (i : Fin n) (d : Fin (2*n)) :
    closeness (input n) (main i) (witness d) =
      -(if d.val < 2*n-i.val then (1 : ℤ) else 0) := by
  exact FastTree.main_witness_weight i d

/-- Theorem 3: anchor-witness pair score. -/
theorem anchor_witness_weight {n : ℕ} (d : Fin (2*n)) :
    closeness (input n) (anchor n) (witness d) =
      -(∑ i : Fin n, if d.val < 2*n-i.val then (1 : ℤ) else 0) := by
  exact FastTree.anchor_witness_weight d

/-- Theorem 3: witness-witness pair score. -/
theorem witnesses_weight {n : ℕ} (d e : Fin (2*n)) :
    closeness (input n) (witness d) (witness e) = 0 := by
  exact FastTree.witnesses_weight d e

/-- Section 4: unordered input-pair symmetry. -/
theorem input_symm (n : ℕ) (x y z : Taxon n) : input n x y z ↔ input n y x z := by
  exact FastTree.input_symm n x y z

/-- Section 4: all requests have three distinct leaves. -/
theorem input_distinct (n : ℕ) (x y z : Taxon n) (h : input n x y z) :
    x ≠ y ∧ x ≠ z ∧ y ≠ z := by
  exact FastTree.input_distinct n x y z h

/-- Theorem 3: no unused declared taxa. -/
theorem leaf_union (n : ℕ) (hn : 3 ≤ n) (v : Taxon n) :
    ∃ x y z, input n x y z ∧ (v = x ∨ v = y ∨ v = z) := by
  exact FastTree.leaf_union n hn v

/-- Theorem 3: exactly 3n+1 taxa. -/
theorem taxon_count (n : ℕ) : Fintype.card (Taxon n) = 3*n+1 := by
  exact FastTree.taxon_count n

/-- Theorem 3: explicit binary caterpillar leaf order. -/
theorem goodLevel_injective (n : ℕ) : Function.Injective (@goodLevel n) := by
  exact FastTree.goodLevel_injective n

/-- Theorem 3: compatibility of every input triplet. -/
theorem input_compatible (n : ℕ) (x y z : Taxon n) (h : input n x y z) :
    Displays (goodTree n) x y z := by
  exact FastTree.input_compatible n x y z h

/-- Theorem 3: every run rejects every bulk request. -/
theorem bulk_rejected {n : ℕ} {r : Ranking (Taxon n)} (hs : Sorted (closeness (input n)) r)
    (k i j : Fin n) (hki : k < i) (hij : i < j) :
    ¬Displays (output r) (main i) (main j) (main k) := by
  exact FastTree.bulk_rejected hs k i j hki hij

/-- Theorem 3: every run displays every booster. -/
theorem booster_displayed {n : ℕ} {r : Ranking (Taxon n)} (hs : Sorted (closeness (input n)) r)
    (i : Fin n) (d : Fin (2*n)) :
    Displays (output r) (anchor n) (main i) (witness d) := by
  exact FastTree.booster_displayed hs i d

/-- Theorem 3: actual bulk enumeration cardinality. -/
theorem count_bulk (n : ℕ) :
    (∑ j : Fin n, ∑ i : Fin n, ∑ k : Fin n,
      if k < i ∧ i < j then 1 else 0) = bulkCount n := by
  exact FastTree.count_bulk n

/-- Theorem 3: actual booster enumeration cardinality. -/
theorem count_boosters (n : ℕ) :
    (∑ i : Fin n, ∑ d : Fin (2*n), if d.val < 2*n-i.val then 1 else 0) =
      boosterCount n := by
  exact FastTree.count_boosters n

/-- Theorem 3: exact quadratic booster count. -/
theorem booster_twice (n : ℕ) : 2*boosterCount n = n*(3*n+1) := by
  exact FastTree.booster_twice n

/-- Theorem 3: exact cubic bulk count. -/
theorem bulk_six (n : ℕ) (hn : 2 ≤ n) :
    6*bulkCount n = n*(n-1)*(n-2) := by
  exact FastTree.bulk_six n hn

/-- Theorem 3: exact every-run score. -/
theorem fasttree_score {n : ℕ} (r : Ranking (Taxon n))
    (hs : Sorted (closeness (input n)) r) : familyScore (output r) = boosterCount n := by
  exact FastTree.fasttree_score r hs

/-- Theorem 3: explicit optimum against every output hierarchy. -/
theorem compatible_optimum (n : ℕ) :
    IsTree (goodTree n) ∧ familyScore (goodTree n) = inputCount n ∧
      ∀ H : Hierarchy (Taxon n), familyScore H ≤ familyScore (goodTree n) := by
  exact FastTree.compatible_optimum n

/-- Theorem 3: exact retained-fraction formula. -/
theorem retained_fraction (n : ℕ) (hn : 0 < n) :
    (boosterCount n : ℚ) / inputCount n =
      3*(3*(n : ℚ)+1)/((n : ℚ)^2+6*n+5) := by
  exact FastTree.retained_fraction n hn

/-- Corollary 4: all-runs counterexamples to every constant factor. -/
theorem unbounded_approximation (k : ℕ) :
    ∃ n ≥ 3,
      (∃ r : Ranking (Taxon n), Sorted (closeness (input n)) r) ∧
      IsTree (goodTree n) ∧
      ∀ r : Ranking (Taxon n), Sorted (closeness (input n)) r →
        (k+1)*familyScore (output r) < familyScore (goodTree n) := by
  exact FastTree.unbounded_approximation k

/-- Theorem 2: a least containing cluster is constructed. -/
theorem least_cluster {V : Type*} [Fintype V] [LinearOrder V] {H : Hierarchy V} (ht : IsTree H) (x y : V) :
    ∃ C ∈ H, x ∈ C ∧ y ∈ C ∧
      ∀ D ∈ H, x ∈ D → y ∈ D → C ⊆ D := by
  exact FastTree.least_cluster ht x y

/-- Theorem 2: refined score N+2−2|LCA|. -/
theorem reflective_lca_weight {V : Type*} [Fintype V] [LinearOrder V] {H : Hierarchy V} (hH : Reflective H) (x y : V) (hxy : x ≠ y)
    (C : Finset V) (hC : C ∈ H) (hx : x ∈ C) (hy : y ∈ C)
    (hmin : ∀ D ∈ H, x ∈ D → y ∈ D → C ⊆ D) :
    closeness (reflected H) x y = (Fintype.card V : ℤ)+2-2*C.card := by
  exact FastTree.reflective_lca_weight hH x y hxy C hC hx hy hmin

/-- Theorem 2: every crossing pair has strictly lower score. -/
theorem reflective_crossing_lower {V : Type*} [Fintype V] [LinearOrder V] {H : Hierarchy V} (hH : Reflective H)
    (C : Finset V) (hC : C ∈ H) (x y u v : V)
    (hx : x ∈ C) (hy : y ∈ C) (hxy : x ≠ y) (hu : u ∈ C) (hv : v ∉ C) :
    closeness (reflected H) u v < closeness (reflected H) x y := by
  exact FastTree.reflective_crossing_lower hH C hC x y u v hx hy hxy hu hv

/-- Theorem 2: every input triplet survives all tie orders. -/
theorem reflective_preserved {V : Type*} [Fintype V] [LinearOrder V] {H : Hierarchy V} (hH : Reflective H) (r : Ranking V)
    (hs : Sorted (closeness (reflected H)) r)
    (x y z : V) (h : reflected H x y z) : Displays (output r) x y z := by
  exact FastTree.reflective_preserved hH r hs x y z h

/-- Theorem 2: exact equality of full reflected triplet relations. -/
theorem reflective_exact {V : Type*} [Fintype V] [LinearOrder V] {H : Hierarchy V} [Nonempty V] (hH : Reflective H) (r : Ranking V)
    (hs : Sorted (closeness (reflected H)) r) (x y z : V) :
    reflected (output r) x y z ↔ reflected H x y z := by
  exact FastTree.reflective_exact hH r hs x y z

/-- Theorem 2: nonvacuous existence and exactness of all runs. -/
theorem exact_reflective_runs {V : Type*} [Fintype V] [LinearOrder V] [Nonempty V]
    (H : Hierarchy V) (hH : Reflective H) :
    (∃ r : Ranking V, Sorted (closeness (reflected H)) r) ∧
    ∀ r : Ranking V, Sorted (closeness (reflected H)) r →
      ∀ x y z, reflected (output r) x y z ↔ reflected H x y z := by
  exact FastTree.exact_reflective_runs H hH

end FastTreeChallenge
