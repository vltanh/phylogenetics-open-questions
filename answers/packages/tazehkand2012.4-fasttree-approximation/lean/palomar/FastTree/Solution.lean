module

public import FastTree.Main

@[expose] public section

namespace FastTreeChallenge

open FastTree Finset
open scoped BigOperators

theorem sorted_exists {V : Type*} [Fintype V] [LinearOrder V] (W : V → V → ℤ) (hs : ∀ x y, W x y = W y x) :
    ∃ r : Ranking V, Sorted W r := by
  exact FastTree.sorted_exists W hs

theorem step_succ {V : Type*} [Fintype V] [LinearOrder V] (r : Ranking V) (e : Edge V) (t : ℕ) (he : (r e).val = t)
    (x y : V) : Step r (t+1) x y ↔ Step r t x y ∨
      (x = e.val.1 ∧ y = e.val.2) ∨ (x = e.val.2 ∧ y = e.val.1) := by
  exact FastTree.step_succ r e t he x y

theorem output_singletons {V : Type*} [Fintype V] [LinearOrder V] (r : Ranking V) (x : V) : {x} ∈ output r := by
  exact FastTree.output_singletons r x

theorem output_isTree {V : Type*} [Fintype V] [LinearOrder V] (r : Ranking V) [Nonempty V] : IsTree (output r) := by
  exact FastTree.output_isTree r

theorem output_displays_iff {V : Type*} [Fintype V] [LinearOrder V] (r : Ranking V) (x y z : V) :
    Displays (output r) x y z ↔
      ∃ t : Fin (Fintype.card (Edge V) + 1), Reach r t.val x y ∧ ¬Reach r t.val x z := by
  exact FastTree.output_displays_iff r x y z

theorem anchor_weight {n : ℕ} (i : Fin n) :
    closeness (input n) (anchor n) (main i) = 2*(n : ℤ)-i.val := by
  exact FastTree.anchor_weight i

theorem main_weight {n : ℕ} (i j : Fin n) (hij : i < j) :
    closeness (input n) (main i) (main j) = 2*(i.val : ℤ)-(n : ℤ)+2 := by
  exact FastTree.main_weight i j hij

theorem main_witness_weight {n : ℕ} (i : Fin n) (d : Fin (2*n)) :
    closeness (input n) (main i) (witness d) =
      -(if d.val < 2*n-i.val then (1 : ℤ) else 0) := by
  exact FastTree.main_witness_weight i d

theorem anchor_witness_weight {n : ℕ} (d : Fin (2*n)) :
    closeness (input n) (anchor n) (witness d) =
      -(∑ i : Fin n, if d.val < 2*n-i.val then (1 : ℤ) else 0) := by
  exact FastTree.anchor_witness_weight d

theorem witnesses_weight {n : ℕ} (d e : Fin (2*n)) :
    closeness (input n) (witness d) (witness e) = 0 := by
  exact FastTree.witnesses_weight d e

theorem input_symm (n : ℕ) (x y z : Taxon n) : input n x y z ↔ input n y x z := by
  exact FastTree.input_symm n x y z

theorem input_distinct (n : ℕ) (x y z : Taxon n) (h : input n x y z) :
    x ≠ y ∧ x ≠ z ∧ y ≠ z := by
  exact FastTree.input_distinct n x y z h

theorem leaf_union (n : ℕ) (hn : 3 ≤ n) (v : Taxon n) :
    ∃ x y z, input n x y z ∧ (v = x ∨ v = y ∨ v = z) := by
  exact FastTree.leaf_union n hn v

theorem taxon_count (n : ℕ) : Fintype.card (Taxon n) = 3*n+1 := by
  exact FastTree.taxon_count n

theorem goodLevel_injective (n : ℕ) : Function.Injective (@goodLevel n) := by
  exact FastTree.goodLevel_injective n

theorem input_compatible (n : ℕ) (x y z : Taxon n) (h : input n x y z) :
    Displays (goodTree n) x y z := by
  exact FastTree.input_compatible n x y z h

theorem bulk_rejected {n : ℕ} {r : Ranking (Taxon n)} (hs : Sorted (closeness (input n)) r)
    (k i j : Fin n) (hki : k < i) (hij : i < j) :
    ¬Displays (output r) (main i) (main j) (main k) := by
  exact FastTree.bulk_rejected hs k i j hki hij

theorem booster_displayed {n : ℕ} {r : Ranking (Taxon n)} (hs : Sorted (closeness (input n)) r)
    (i : Fin n) (d : Fin (2*n)) :
    Displays (output r) (anchor n) (main i) (witness d) := by
  exact FastTree.booster_displayed hs i d

theorem count_bulk (n : ℕ) :
    (∑ j : Fin n, ∑ i : Fin n, ∑ k : Fin n,
      if k < i ∧ i < j then 1 else 0) = bulkCount n := by
  exact FastTree.count_bulk n

theorem count_boosters (n : ℕ) :
    (∑ i : Fin n, ∑ d : Fin (2*n), if d.val < 2*n-i.val then 1 else 0) =
      boosterCount n := by
  exact FastTree.count_boosters n

theorem booster_twice (n : ℕ) : 2*boosterCount n = n*(3*n+1) := by
  exact FastTree.booster_twice n

theorem bulk_six (n : ℕ) (hn : 2 ≤ n) :
    6*bulkCount n = n*(n-1)*(n-2) := by
  exact FastTree.bulk_six n hn

theorem fasttree_score {n : ℕ} (r : Ranking (Taxon n))
    (hs : Sorted (closeness (input n)) r) : familyScore (output r) = boosterCount n := by
  exact FastTree.fasttree_score r hs

theorem compatible_optimum (n : ℕ) :
    IsTree (goodTree n) ∧ familyScore (goodTree n) = inputCount n ∧
      ∀ H : Hierarchy (Taxon n), familyScore H ≤ familyScore (goodTree n) := by
  exact FastTree.compatible_optimum n

theorem retained_fraction (n : ℕ) (hn : 0 < n) :
    (boosterCount n : ℚ) / inputCount n =
      3*(3*(n : ℚ)+1)/((n : ℚ)^2+6*n+5) := by
  exact FastTree.retained_fraction n hn

theorem unbounded_approximation (k : ℕ) :
    ∃ n ≥ 3,
      (∃ r : Ranking (Taxon n), Sorted (closeness (input n)) r) ∧
      IsTree (goodTree n) ∧
      ∀ r : Ranking (Taxon n), Sorted (closeness (input n)) r →
        (k+1)*familyScore (output r) < familyScore (goodTree n) := by
  exact FastTree.unbounded_approximation k

theorem least_cluster {V : Type*} [Fintype V] [LinearOrder V] {H : Hierarchy V} (ht : IsTree H) (x y : V) :
    ∃ C ∈ H, x ∈ C ∧ y ∈ C ∧
      ∀ D ∈ H, x ∈ D → y ∈ D → C ⊆ D := by
  exact FastTree.least_cluster ht x y

theorem reflective_lca_weight {V : Type*} [Fintype V] [LinearOrder V] {H : Hierarchy V} (hH : Reflective H) (x y : V) (hxy : x ≠ y)
    (C : Finset V) (hC : C ∈ H) (hx : x ∈ C) (hy : y ∈ C)
    (hmin : ∀ D ∈ H, x ∈ D → y ∈ D → C ⊆ D) :
    closeness (reflected H) x y = (Fintype.card V : ℤ)+2-2*C.card := by
  exact FastTree.reflective_lca_weight hH x y hxy C hC hx hy hmin

theorem reflective_crossing_lower {V : Type*} [Fintype V] [LinearOrder V] {H : Hierarchy V} (hH : Reflective H)
    (C : Finset V) (hC : C ∈ H) (x y u v : V)
    (hx : x ∈ C) (hy : y ∈ C) (hxy : x ≠ y) (hu : u ∈ C) (hv : v ∉ C) :
    closeness (reflected H) u v < closeness (reflected H) x y := by
  exact FastTree.reflective_crossing_lower hH C hC x y u v hx hy hxy hu hv

theorem reflective_preserved {V : Type*} [Fintype V] [LinearOrder V] {H : Hierarchy V} (hH : Reflective H) (r : Ranking V)
    (hs : Sorted (closeness (reflected H)) r)
    (x y z : V) (h : reflected H x y z) : Displays (output r) x y z := by
  exact FastTree.reflective_preserved hH r hs x y z h

theorem reflective_exact {V : Type*} [Fintype V] [LinearOrder V] {H : Hierarchy V} [Nonempty V] (hH : Reflective H) (r : Ranking V)
    (hs : Sorted (closeness (reflected H)) r) (x y z : V) :
    reflected (output r) x y z ↔ reflected H x y z := by
  exact FastTree.reflective_exact hH r hs x y z

theorem exact_reflective_runs {V : Type*} [Fintype V] [LinearOrder V] [Nonempty V]
    (H : Hierarchy V) (hH : Reflective H) :
    (∃ r : Ranking V, Sorted (closeness (reflected H)) r) ∧
    ∀ r : Ranking V, Sorted (closeness (reflected H)) r →
      ∀ x y z, reflected (output r) x y z ↔ reflected H x y z := by
  exact FastTree.exact_reflective_runs H hH

theorem orbit_symm (m n : ℕ) [NeZero m] (x y z : Orbit m n) :
    orbitInput m n x y z ↔ orbitInput m n y x z := by
  exact FastTree.orbit_symm m n x y z

theorem orbit_weight {m n : ℕ} [NeZero m] (i : Fin m) (d : Fin n) :
    closeness (orbitInput m n) (.inl i) (.inr d) = 0 := by
  exact FastTree.orbit_weight i d

theorem orbit_inner {m : ℕ} [NeZero m] (n : ℕ) (i j : Fin m) :
    closeness (orbitInput m n) (.inl i) (.inl j) =
      0 - (if i + 2 = j then (n : ℤ) else 0) - (if j + 2 = i then n else 0) := by
  exact FastTree.orbit_inner n i j

theorem orbit_outer {n : ℕ} (m : ℕ) [NeZero m] (d e : Fin n) :
    closeness (orbitInput m n) (.inr d) (.inr e) = 0 := by
  exact FastTree.orbit_outer m d e

theorem zero_run (m n : ℕ) [NeZero m] (hm : m = 4 ∨ m = 5) :
    ∃ r : Ranking (Orbit m n), Sorted (closeness (orbitInput m n)) r ∧
      ∀ x y z, orbitInput m n x y z → ¬ Displays (output r) x y z := by
  exact FastTree.zero_run m n hm

theorem orbit_support (m n : ℕ) [NeZero m] (hm : m = 4 ∨ m = 5) (hn : 0 < n) :
    Fintype.card (Orbit m n) = m+n ∧
    (∀ x y z, orbitInput m n x y z → x ≠ y ∧ x ≠ z ∧ y ≠ z) ∧
    (∀ x, ∃ y z, orbitInput m n x y z) ∧
    (m = 5 → ∀ x y z, orbitInput m n x y z → ¬orbitInput m n x z y ∧ ¬orbitInput m n y z x) := by
  exact FastTree.orbit_support m n hm hn

theorem orbit_injective (m n : ℕ) : Function.Injective (@orbitLevel m n) := by
  exact FastTree.orbit_injective m n

theorem orbit_optimum (m n : ℕ) [NeZero m] (hm : m = 4 ∨ m = 5) :
    IsTree (levels (@orbitLevel m n)) ∧
    orbitScore (levels (@orbitLevel m n)) = n * (if m = 4 then 2 else 4) ∧
    ∀ H : Hierarchy (Orbit m n), IsTree H → orbitScore H ≤ orbitScore (levels (@orbitLevel m n)) := by
  exact FastTree.orbit_optimum m n hm

theorem worst_run (m n : ℕ) [NeZero m] (hm : m = 4 ∨ m = 5) (hn : 0 < n) :
    ∃ r : Ranking (Orbit m n), Sorted (closeness (orbitInput m n)) r ∧
      IsTree (output r) ∧ orbitScore (output r) = 0 ∧ 0 < orbitScore (levels (@orbitLevel m n)) := by
  exact FastTree.worst_run m n hm hn

theorem three_exact (u v w : ℤ) (h : 0 ≤ u ∧ 0 ≤ v ∧ 0 ≤ w ∧ u ≤ 1 ∧ v ≤ 1 ∧ w ≤ 1)
    (used : 0 < u+v+w) (run : u-v-w ≥ v-u-w ∧ u-v-w ≥ w-u-v) : u = 1 := by
  exact FastTree.three_exact u v w h used run

theorem row_transitive {V : Type*} [Fintype V] {H : Hierarchy V} (ht : IsTree H)
    (a b c d : V) (h : Displays H a c b) (g : Displays H a b d) : Displays H a c d := by
  exact FastTree.row_transitive ht a b c d h g

theorem four_bound (u v w x y z p q r s t l : ℤ)
    (nonneg : 0 ≤ u ∧ 0 ≤ v ∧ 0 ≤ w ∧ 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧
      0 ≤ p ∧ 0 ≤ q ∧ 0 ≤ r ∧ 0 ≤ s ∧ 0 ≤ t ∧ 0 ≤ l)
    (binary : u ≤ 1 ∧ v ≤ 1 ∧ w ≤ 1 ∧ x ≤ 1 ∧ y ≤ 1 ∧ z ≤ 1 ∧
      p ≤ 1 ∧ q ≤ 1 ∧ r ≤ 1 ∧ s ≤ 1 ∧ t ≤ 1 ∧ l ≤ 1)
    (used : 0 < u+v+w+x+y+z+p+q+r)
    (ab ac ad bc bd cd : ℤ)
    (scores : ab = u-v-w+x-y-z ∧ ac = v-u-w+p-q-r ∧ ad = y-x-z+q-p-r ∧
      bc = w-u-v+s-t-l ∧ bd = z-x-y+t-s-l ∧ cd = r-p-q+l-s-t)
    (alg : ℤ)
    (run : (ab ≥ ac ∧ ac ≥ ad ∧ ac ≥ bc ∧ ac ≥ bd ∧ ac ≥ cd ∧ alg = u+x+p+s) ∨
      (ab ≥ cd ∧ cd ≥ ac ∧ cd ≥ ad ∧ cd ≥ bc ∧ cd ≥ bd ∧ alg = u+x+r+l))
    (A B C D : ℤ)
    (resolved : A ≤ 1 ∧ B ≤ 1 ∧ C ≤ 1 ∧ D ≤ 1)
    (present : A ≤ u+v+w ∧ B ≤ x+y+z ∧ C ≤ p+q+r ∧ D ≤ s+t+l)
    (nested : A+B+C ≤ 2+u+w+y+z+p) :
    A+B+C+D ≤ 3*alg := by
  exact FastTree.four_bound u v w x y z p q r s t l nonneg binary used ab ac ad bc bd cd scores alg run A B C D resolved present nested

theorem four_approximation {V : Type*} [Fintype V] {H : Hierarchy V} (ht : IsTree H)
    (a b c d : V) (u v w x y z p q r s t l : ℤ)
    (nonneg : 0 ≤ u ∧ 0 ≤ v ∧ 0 ≤ w ∧ 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧
      0 ≤ p ∧ 0 ≤ q ∧ 0 ≤ r ∧ 0 ≤ s ∧ 0 ≤ t ∧ 0 ≤ l)
    (binary : u ≤ 1 ∧ v ≤ 1 ∧ w ≤ 1 ∧ x ≤ 1 ∧ y ≤ 1 ∧ z ≤ 1 ∧
      p ≤ 1 ∧ q ≤ 1 ∧ r ≤ 1 ∧ s ≤ 1 ∧ t ≤ 1 ∧ l ≤ 1)
    (used : 0 < u+v+w+x+y+z+p+q+r)
    (ab ac ad bc bd cd : ℤ)
    (scores : ab = u-v-w+x-y-z ∧ ac = v-u-w+p-q-r ∧ ad = y-x-z+q-p-r ∧
      bc = w-u-v+s-t-l ∧ bd = z-x-y+t-s-l ∧ cd = r-p-q+l-s-t)
    (alg : ℤ)
    (run : (ab ≥ ac ∧ ac ≥ ad ∧ ac ≥ bc ∧ ac ≥ bd ∧ ac ≥ cd ∧ alg = u+x+p+s) ∨
      (ab ≥ cd ∧ cd ≥ ac ∧ cd ≥ ad ∧ cd ≥ bc ∧ cd ≥ bd ∧ alg = u+x+r+l))
    : row H a b c u v w + row H a b d x y z + row H a c d p q r + row H b c d s t l ≤ 3*alg := by
  exact FastTree.four_approximation ht a b c d u v w x y z p q r s t l nonneg binary used ab ac ad bc bd cd scores alg run

theorem four_sharp :
    ∃ H : Hierarchy (Fin 4), IsTree H ∧
      row H 0 1 2 0 1 0 + row H 0 1 3 1 0 0 + row H 0 2 3 0 1 0 + row H 1 2 3 0 1 0 = 3 ∧
      ∀ T : Hierarchy (Fin 4), IsTree T →
      row T 0 1 2 0 1 0 + row T 0 1 3 1 0 0 + row T 0 2 3 0 1 0 + row T 1 2 3 0 1 0 ≤ 3 := by
  exact FastTree.four_sharp

theorem unused_leaf :
    ∃ H : Hierarchy (Fin 4), IsTree H ∧ row H 1 2 3 0 1 1 = 1 ∧
      (∀ T : Hierarchy (Fin 4), IsTree T → row T 1 2 3 0 1 1 ≤ 1) ∧
      row (levels (fun i : Fin 4 => i.val)) 1 2 3 0 1 1 = 0 := by
  exact FastTree.unused_leaf

end FastTreeChallenge
