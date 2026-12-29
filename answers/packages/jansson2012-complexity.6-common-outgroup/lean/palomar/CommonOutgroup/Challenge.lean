module

public import CommonOutgroup.Instances

@[expose] public section
namespace CommonOutgroupChallenge

open Finset Relation
open CommonOutgroup

section

variable {V : Type*}

theorem displays_symm {H : Hierarchy V} {x y z : Taxon V}
    (h : Displays H x y z) : Displays H y x z := by
  sorry

theorem displays_ne_right {H : Hierarchy V} {x y z : Taxon V}
    (h : Displays H x y z) : x ≠ z ∧ y ≠ z := by
  sorry

end

section

open scoped Classical
variable {V C : Type*} {a r : ℕ}

theorem mem_shown [Fintype V] {H : Hierarchy V} {x y z : Taxon V} :
    (x, y, z) ∈ shown H ↔ x ≠ y ∧ Displays H x y z := by
  sorry

end

section

variable {V : Type*} {R : Finset (Triple V)} {S : Finset (Taxon V)}
    {x y z w : Taxon V} {H B : Hierarchy V}

theorem proper_shown [Fintype V] (H : Hierarchy V) : Proper (shown H) := by
  sorry

end

section

variable {V : Type*} [Fintype V] {R : Finset (Triple V)}
    {x y z : Taxon V} {H B : Hierarchy V}

theorem swap_shown (h : (x,y,z) ∈ shown H) : (y,x,z) ∈ shown H := by
  sorry

end

section

open scoped Classical
variable {V C : Type*} {a r : ℕ}

theorem laminar_overlap [Fintype V] {H : Hierarchy V} (hh : IsTree H)
    {U W : Finset (Taxon V)} (hu : U ∈ H) (hw : W ∈ H)
    {x : Taxon V} (hxu : x ∈ U) (hxw : x ∈ W) :
    U ⊆ W ∨ W ⊆ U := by
  sorry

end

section

variable {V : Type*} {R : Finset (Triple V)} {S : Finset (Taxon V)}
    {x y z w : Taxon V} {H B : Hierarchy V}
variable [Fintype V]

theorem minimal_cluster (hb : IsTree B) (x y z : Taxon V) :
    ∃ S ∈ B, x ∈ S ∧ y ∈ S ∧ z ∈ S ∧
      ∀ U ∈ B, x ∈ U → y ∈ U → z ∈ U → S ⊆ U := by
  sorry

theorem different_split (hb : IsTree B) (hd : Displays B x y z) :
    ¬ Displays B z y x := by
  sorry

end

section

variable {V : Type*} [Fintype V] [LinearOrder V]

omit [Fintype V] in
theorem option_lt_or_gt {x y : Option V} (hne : x ≠ y) : x < y ∨ y < x := by
  sorry

omit [Fintype V] in
theorem option_lt_asymm {x y : Option V} (h : x < y) : ¬ y < x := by
  sorry

theorem card_eq_twice_half {A : Type*} [Fintype A] (P : A → Prop)
    [DecidablePred P] (e : {a : A // P a} ≃ {a : A // ¬ P a}) :
    Fintype.card A = 2 * Fintype.card {a : A // P a} := by
  sorry

theorem oriented_score_twice_sorted (H : Hierarchy V) :
    orientedScore H = 2 * sortedScore H := by
  sorry

theorem oriented_input_twice_sorted (G : SimpleGraph V) :
    orientedInputSize G = 2 * sortedInputSize G := by
  sorry

end

section

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {S : Finset (Taxon V)}
    {x y : Taxon V} {H : Hierarchy V}

theorem mem_listed {t : Triple V} : t ∈ listed G ↔ InputDisplay G t := by
  sorry

theorem listed_iff : listed G ⊆ shown H ↔ Fits G H := by
  sorry

theorem listed_card (G : SimpleGraph V) : (listed G).card = orientedInputSize G := by
  sorry

end

section

open scoped Classical
variable {V C : Type*} {a r : ℕ}

theorem shown_card [Fintype V] (H : Hierarchy V) :
    (shown H).card = orientedScore H := by
  sorry

end

section

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {S : Finset (Taxon V)}
    {x y : Taxon V} {H : Hierarchy V}

theorem shown_twice (H : Hierarchy V) : (shown H).card = 2 * score H := by
  sorry

theorem listed_twice (G : SimpleGraph V) : (listed G).card = 2 * inputSize G := by
  sorry

theorem listed_extra [DecidableEq V] (hf : Fits G H) :
    (shown H \ listed G).card = 2 * extraScore G H := by
  sorry

end

section

variable {V : Type*}
variable [Fintype V] [DecidableEq V]

theorem distinctPairs_card :
    Fintype.card (DistinctPairs V) = Fintype.card V * (Fintype.card V - 1) := by
  sorry

end

section

variable {V : Type*} {R : Finset (Triple V)} {A S T : Finset (Taxon V)} {x y : Taxon V}

theorem mem_piece :
    y ∈ piece R S x ↔ y ∈ S ∧ ReflTransGen (Link R S) x y := by
  sorry

theorem path_symm (h : ReflTransGen (Link R S) x y) :
    ReflTransGen (Link R S) y x := by
  sorry

theorem member_center (hx : x ∈ piece R S y) : piece R S x = piece R S y := by
  sorry

theorem child_subset (h : Child R S T) : T ⊆ S := by
  sorry

theorem call_subset (h : Call R S T) : T ⊆ S := by
  sorry

theorem comparable_calls (hs : Call R A S) (ht : Call R A T) (hx : x ∈ S)
    (hy : x ∈ T) : Call R S T ∨ Call R T S := by
  sorry

theorem mem_relatives {H : Hierarchy V} :
    y ∈ relatives H S x ↔
      y ∈ S ∧ (x = y ∨ ∃ U ∈ H, x ∈ U ∧ y ∈ U ∧ ¬ S ⊆ U) := by
  sorry

end

section

variable {V : Type*} {R : Finset (Triple V)} {A S T : Finset (Taxon V)} {x y : Taxon V}
variable [Fintype V] {H : Hierarchy V}

theorem path_cluster (hh : IsTree H) (hf : R ⊆ shown H)
    (hp : ReflTransGen (Link R S) x y) (hne : x ≠ y) :
    ∃ U ∈ H, x ∈ U ∧ y ∈ U ∧ ¬ S ⊆ U := by
  sorry

theorem proper_class (hh : IsTree H)
    (hs : 2 ≤ S.card) (x : Taxon V) : relatives H S x ⊂ S := by
  sorry

theorem proper_piece (hh : IsTree H) (hf : R ⊆ shown H)
    (hs : 2 ≤ S.card) (x : Taxon V) : piece R S x ⊂ S := by
  sorry

theorem mem_run : S ∈ runBUILD R ↔ 2 ≤ S.card ∧ Call R univ S := by
  sorry

theorem run_tree (hh : IsTree H) (R : Finset (Triple V)) : IsTree (runBUILD R) := by
  sorry

theorem run_aho (hh : IsTree H) (hf : R ⊆ shown H) : AhoTree R (runBUILD R) := by
  sorry

end

section

variable {V : Type*} {R : Finset (Triple V)} {S : Finset (Taxon V)}
    {x y z w : Taxon V} {H B : Hierarchy V}
variable [Fintype V]

theorem aho_fits (hb : AhoTree R B) (hr : Proper R) : R ⊆ shown B := by
  sorry

theorem run_fits (hh : IsTree H) (hf : R ⊆ shown H) : R ⊆ shown (runBUILD R) := by
  sorry

theorem loss_witness (hb : AhoTree R B) (hh : IsTree H) (hf : R ⊆ shown H)
    (hxy : (x,y,z) ∈ shown B) (hl : (x,y,z) ∉ shown H) :
    ∃ w, (x,z,w) ∈ shown H ∧ (x,z,w) ∉ shown B ∧ y ≠ w := by
  sorry

end

section

variable {V : Type*} [Fintype V] {R : Finset (Triple V)}
    {x y z : Taxon V} {H B : Hierarchy V}
variable [DecidableEq V]

theorem loss_gain (hb : AhoTree R B) (hh : IsTree H) (hf : R ⊆ shown H) :
    2 * (shown B \ shown H).card ≤
      (Fintype.card (Taxon V) - 3) * (shown H \ shown B).card := by
  sorry

omit [Fintype V] in
theorem compare_sets {A D P : Finset (Triple V)}
    (hA : P ⊆ A) (hD : P ⊆ D) (b : ℕ)
    (h : 2 * (A \ D).card ≤ b * (D \ A).card) :
    2 * (A \ P).card ≤ max 2 b * (D \ P).card := by
  sorry

theorem aho_bound (hb : AhoTree R B) (hh : IsTree H) (hf : R ⊆ shown H)
    {P : Finset (Triple V)} (hp : P ⊆ R) :
    2 * (shown B \ P).card ≤
      max 2 (Fintype.card (Taxon V) - 3) * (shown H \ P).card := by
  sorry

theorem run_bound (hh : IsTree H) (hf : R ⊆ shown H) :
    IsTree (runBUILD R) ∧ R ⊆ shown (runBUILD R) ∧
    2 * (shown (runBUILD R) \ R).card ≤
      max 2 (Fintype.card (Taxon V) - 3) * (shown H \ R).card ∧
    2 * (shown (runBUILD R)).card ≤
      max 2 (Fintype.card (Taxon V) - 3) * (shown H).card := by
  sorry

end

section

variable {V : Type*} {R : Finset (Triple V)}
    {S T : Finset (Taxon V)} {x y z : Taxon V} {H B : Hierarchy V}

theorem in_class (H : Hierarchy V) (hx : x ∈ S) : x ∈ relatives H S x := by
  sorry

theorem class_subset (H : Hierarchy V) (S : Finset (Taxon V)) (x : Taxon V) :
    relatives H S x ⊆ S := by
  sorry

theorem class_symm (hx : x ∈ S) (hy : y ∈ relatives H S x) : x ∈ relatives H S y := by
  sorry

end

section

variable {V : Type*} {R : Finset (Triple V)}
    {S T : Finset (Taxon V)} {x y z : Taxon V} {H B : Hierarchy V}
variable [Fintype V]

theorem class_nested (hh : IsTree H) (hy : y ∈ relatives H S x) :
    relatives H S y ⊆ relatives H S x := by
  sorry

theorem class_equal (hh : IsTree H) (hx : x ∈ S) (hy : y ∈ relatives H S x) :
    relatives H S y = relatives H S x := by
  sorry

theorem class_refinement (hb : AhoTree R B) (hh : IsTree H) (hf : R ⊆ shown H)
    (hs : S ∈ B) (hx : x ∈ S) : relatives B S x ⊆ relatives H S x := by
  sorry

end

section

variable {V : Type*} {R : Finset (Triple V)}
    {S T : Finset (Taxon V)} {x y z : Taxon V} {H B : Hierarchy V}
variable [Fintype V]
variable [DecidableEq V]

omit [Fintype V] in
theorem mem_assigned {t : Triple V} : t ∈ assigned H S x ↔
    t.1 = x ∧ (t.2.1 ≠ x ∧ t.2.1 ∈ relatives H S x) ∧
      t.2.2 ∈ S ∧ t.2.2 ∉ relatives H S x := by
  sorry

omit [Fintype V] in
theorem mem_node {t : Triple V} : t ∈ atNode H S ↔
    t.1 ∈ S ∧ (t.2.1 ≠ t.1 ∧ t.2.1 ∈ relatives H S t.1) ∧
      t.2.2 ∈ S ∧ t.2.2 ∉ relatives H S t.1 := by
  sorry

theorem node_sound (H : Hierarchy V) (S : Finset (Taxon V)) : atNode H S ⊆ shown H := by
  sorry

theorem cover_shown (hb : IsTree B) : B.biUnion (atNode B) = shown B := by
  sorry

theorem node_disjoint (hb : IsTree B)
    (hsub : ∀ S ∈ B, ∀ x ∈ S, relatives B S x ⊆ relatives H S x) :
    (B : Set (Finset (Taxon V))).PairwiseDisjoint (atNode H) := by
  sorry

omit [Fintype V] in
theorem node_card (H : Hierarchy V) (S : Finset (Taxon V)) :
    (atNode H S).card = ∑ x ∈ S, localWeight S.card (relatives H S x).card := by
  sorry

end

section

variable {V : Type*} [Fintype V] [DecidableEq V] {H B : Hierarchy V}
    {S K : Finset (Taxon V)} {n : ℕ} {x : Taxon V} {R : Finset (Triple V)}

theorem sum_classes (hh : IsTree H) (S : Finset (Taxon V)) (f : Taxon V → ℕ) :
    ∑ x ∈ S, f x = ∑ K ∈ S.image (relatives H S), ∑ x ∈ K, f x := by
  sorry

end

section

variable {m t p k s n : ℕ}

theorem push_weight (hp : 1 ≤ p) (ht : p ≤ t) (hs : t + p ≤ s) :
    localWeight s p ≤ localWeight s t := by
  sorry

theorem split_identity (hk : m + t = k) (hs : k < s) :
    m * localWeight s m + t * localWeight s t + m * t * (4 + 2 * (s - k - 1)) =
      k * localWeight s k + m * t * k := by
  sorry

theorem balanced_product (hk : m + t = n - 1) :
    m * t ≤ (n / 2) * ((n - 1) / 2) := by
  sorry

theorem half_product_bound (n : ℕ) :
    baseWeight n ≤ 4 * (n / 2 * ((n - 1) / 2)) := by
  sorry

theorem product_gain (hk : m + t = k) (hn : k < n) :
    baseWeight n * (m * t * (k - 4)) ≤ surplus n * (k * (k - 1)) := by
  sorry

theorem split_bound (hk : m + t = k) (hs : k < s) (hn : s ≤ n) :
    baseWeight n * (m * localWeight s m + t * localWeight s t) ≤
      (baseWeight n + surplus n) * (k * localWeight s k) := by
  sorry

end

section

variable {V : Type*} [Fintype V] [DecidableEq V] {H B : Hierarchy V}
    {S K : Finset (Taxon V)} {n : ℕ} {x : Taxon V} {R : Finset (Triple V)}

theorem largest_class (hb : IsTree B)
    (hK : K ⊆ S) (hk : K.Nonempty) (hB : ∀ x ∈ K, relatives B S x ⊆ K) :
    ∃ m t, m + t = K.card ∧
      ∑ x ∈ K, localWeight S.card (relatives B S x).card ≤
        m * localWeight S.card m + t * localWeight S.card t := by
  sorry

theorem local_comparison (hb : AhoTree R B) (hh : IsTree H) (hf : R ⊆ shown H)
    (hs : S ∈ B) (hn : S.card ≤ n) (hx : x ∈ S) :
    let K := relatives H S x
    baseWeight n * (∑ y ∈ K, localWeight S.card (relatives B S y).card) ≤
      (baseWeight n + surplus n) * (∑ y ∈ K, localWeight S.card (relatives H S y).card) := by
  sorry

theorem node_comparison (hb : AhoTree R B) (hh : IsTree H) (hf : R ⊆ shown H)
    (hs : S ∈ B) (hn : S.card ≤ n) :
    baseWeight n * (atNode B S).card ≤
      (baseWeight n + surplus n) * (atNode H S).card := by
  sorry

theorem total_bound (hb : AhoTree R B) (hh : IsTree H) (hf : R ⊆ shown H) :
    let v := Fintype.card (Taxon V)
    baseWeight v * (shown B).card ≤ (baseWeight v + surplus v) * (shown H).card := by
  sorry

theorem run_total (hh : IsTree H) (hf : R ⊆ shown H) :
    let v := Fintype.card (Taxon V)
    baseWeight v * score (runBUILD R) ≤ (baseWeight v + surplus v) * score H := by
  sorry

end

section

variable {V : Type*}
variable [Fintype V] [DecidableEq V]

theorem ingroup_mem (x : Taxon V) : x ∈ ingroup (V := V) ↔ ∃ v, x = some v := by
  sorry

theorem ingroup_card : (ingroup (V := V)).card = Fintype.card V := by
  sorry

theorem canonical_tree (hV : 2 ≤ Fintype.card V) : IsTree (canonical (V := V)) := by
  sorry

theorem canonical_display (x y z : Taxon V) :
    Displays (canonical (V := V)) x y z ↔
      (∃ u, x = some u) ∧ (∃ v, y = some v) ∧ z = none := by
  sorry

theorem canonical_fits (G : SimpleGraph V) : Fits G (canonical (V := V)) := by
  sorry

theorem canonical_oriented_score :
    orientedScore (canonical (V := V)) =
      Fintype.card V * (Fintype.card V - 1) := by
  sorry

theorem canonical_score : score (canonical (V := V)) = (Fintype.card V).choose 2 := by
  sorry

end

section

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
theorem encodePair_displayed (H : Hierarchy V) (p : V → V)
    (hp : ∀ x, x ≠ p x ∧ Displays H (some x) (some (p x)) none)
    (xy : DistinctPairs V) : OrientedDisplay H (encodePair H p xy) := by
  sorry

theorem common_outgroup_lower_bound (G : SimpleGraph V)
    (hG : Covered G) (H : Hierarchy V) (hH : Fits G H) :
    (Fintype.card V).choose 2 ≤ score H := by
  sorry

end

section

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {S : Finset (Taxon V)}
    {x y : Taxon V} {H : Hierarchy V}

theorem link_edge (h : Link (listed G) S x y) :
    none ∈ S ∧ ∃ u v, x = some u ∧ y = some v ∧ G.Adj u v := by
  sorry

theorem root_path {u : V} (h : ReflTransGen (Link (listed G) univ) (some u) y) :
    ∃ v, y = some v ∧ Reach G u v := by
  sorry

theorem lifted_path {u v : V} (h : Reach G u v) :
    ReflTransGen (Link (listed G) univ) (some u) (some v) := by
  sorry

end

section

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {S : Finset (Taxon V)}
    {x y : Taxon V} {H : Hierarchy V}
variable [DecidableEq V]

theorem root_piece (G : SimpleGraph V) (u : V) :
    piece (listed G) univ (some u) = component G u := by
  sorry

omit [DecidableEq V] in
theorem big_child {T : Finset (Taxon V)} (h : Child (listed G) S T) (ht : 2 ≤ T.card) :
    none ∈ S ∧ none ∉ T ∧ ∃ u, T = piece (listed G) S (some u) := by
  sorry

theorem common_run (hG : Covered G) (hv : 1 ≤ Fintype.card V) : runBUILD (listed G) = buildHierarchy G := by
  sorry

end

section

variable {V : Type*} [DecidableEq V] {M : Finset V}
    {U W Z X : Finset (Taxon V)} {x y z : Taxon V}

theorem mem_batch : (x,y,z) ∈ batch U Z ↔ x ∈ U ∧ y ∈ U ∧ x ≠ y ∧ z ∈ Z := by
  sorry

theorem batch_card (U Z : Finset (Taxon V)) :
    (batch U Z).card = U.card * (U.card - 1) * Z.card := by
  sorry

theorem batch_disjoint (h : Disjoint U W) (Z X : Finset (Taxon V)) :
    Disjoint (batch U Z) (batch W X) := by
  sorry

end

section

variable {V : Type*} [DecidableEq V] {M : Finset V}
    {U W Z X : Finset (Taxon V)} {x y z : Taxon V}
variable [Fintype V]

theorem two_clade_score (U W : Finset (Taxon V)) (h : Disjoint U W) :
    (shown {univ,U,W}).card =
      U.card * localWeight (Fintype.card (Taxon V)) U.card +
      W.card * localWeight (Fintype.card (Taxon V)) W.card := by
  sorry

theorem two_clade_input (M : Finset V) :
    listed (splitGraph M) =
      batch (M.image some) {none} ∪ batch ((univ \ M).image some) {none} := by
  sorry

theorem disjoint_images (M : Finset V) :
    Disjoint (M.image some) ((univ \ M).image some) := by
  sorry

theorem two_clade_count (M : Finset V) :
    (listed (splitGraph M)).card = M.card * (M.card - 1) +
      (univ \ M).card * ((univ \ M).card - 1) := by
  sorry

theorem split_covered (hm : 2 ≤ M.card) (ht : 2 ≤ (univ \ M).card) :
    Covered (splitGraph M) := by
  sorry

omit [Fintype V] [DecidableEq V] in
theorem split_reach (M : Finset V) (u v : V) :
    Reach (splitGraph M) u v ↔ (u ∈ M ↔ v ∈ M) := by
  sorry

theorem split_component (M : Finset V) (u : V) :
    component (splitGraph M) u = if u ∈ M then M.image some else (univ \ M).image some := by
  sorry

theorem split_run (hm : 2 ≤ M.card) (ht : 2 ≤ (univ \ M).card) :
    runBUILD (listed (splitGraph M)) = {univ,M.image some,(univ \ M).image some} := by
  sorry

theorem split_consensus (hm : 2 ≤ M.card) (ht : 2 ≤ (univ \ M).card) :
    shown (canonical (V := V)) ∩ shown (runBUILD (listed (splitGraph M))) =
      listed (splitGraph M) := by
  sorry

theorem split_score (hm : 2 ≤ M.card) (ht : 2 ≤ (univ \ M).card) :
    (shown (runBUILD (listed (splitGraph M)))).card =
      M.card * localWeight (Fintype.card (Taxon V)) M.card +
      (univ \ M).card * localWeight (Fintype.card (Taxon V)) (univ \ M).card := by
  sorry

end

section

theorem exact_counts {n m t : ℕ} (hn : 5 ≤ n)
    (hm : m = n / 2) (ht : t = (n - 1) / 2) :
    let I := m * (m - 1) + t * (t - 1)
    let B := m * localWeight n m + t * localWeight n t
    baseWeight n = I + 2 * (m * t) ∧ B = I + (n - 3) * (m * t) ∧
    B = baseWeight n + surplus n := by
  sorry

theorem sharp_simultaneous (n : ℕ) (hn : 5 ≤ n) :
    ∃ R : Finset (Triple (Fin (n - 1))),
      let H := canonical (V := Fin (n - 1))
      let B := runBUILD R
      Fintype.card (Taxon (Fin (n - 1))) = n ∧
      IsTree H ∧ IsTree B ∧ shown H ∩ shown B = R ∧
      (∀ K, R ⊆ shown K → (shown H).card ≤ (shown K).card) ∧
      0 < (shown H \ R).card ∧
      2 * (shown B \ R).card = (n - 3) * (shown H \ R).card ∧
      (shown H).card = baseWeight n ∧ (shown B).card = baseWeight n + surplus n := by
  sorry

end

section

variable {s : ℕ}

theorem none_not_side (b : Bool) : (none : Taxon (TwoBlocks s)) ∉ side b := by
  sorry

theorem some_mem_side (b c : Bool) (i : Fin s) :
    some (b, i) ∈ side c ↔ b = c := by
  sorry

theorem separated_none_first (y z : Taxon (TwoBlocks s)) :
    ¬ Displays (separated s) none y z := by
  sorry

theorem separated_none_second (x z : Taxon (TwoBlocks s)) :
    ¬ Displays (separated s) x none z := by
  sorry

theorem side_card (b : Bool) : (side (s := s) b).card = s := by
  sorry

theorem side_disjoint {b c : Bool} (hbc : b ≠ c) :
    Disjoint (side (s := s) b) (side c) := by
  sorry

theorem separated_tree (hs : 2 ≤ s) : IsTree (separated s) := by
  sorry

theorem separated_display (x y z : Taxon (TwoBlocks s)) :
    Displays (separated s) x y z ↔
      ∃ b : Bool, x ∈ side b ∧ y ∈ side b ∧ z ∉ side b := by
  sorry

theorem separated_some_none (b c : Bool) (i j : Fin s) :
    OrientedDisplay (separated s) (some (b, i), some (c, j), none) ↔
      b = c ∧ i ≠ j := by
  sorry

theorem separated_some_some (b c d : Bool) (i j k : Fin s) :
    OrientedDisplay (separated s) (some (b, i), some (c, j), some (d, k)) ↔
      b = c ∧ i ≠ j ∧ d ≠ b := by
  sorry

theorem separated_oriented_score :
    orientedScore (separated s) = 2 * (s * (s - 1) * (s + 1)) := by
  sorry

theorem separated_score : score (separated s) = denseTotal s := by
  sorry

theorem two_block_optimum_score :
    score (canonical (V := TwoBlocks s)) = optimumTotal s := by
  sorry

theorem sparse_sub_dense (x y : TwoBlocks s) :
    (sparseGraph s).Adj x y → (denseGraph s).Adj x y := by
  sorry

theorem dense_fits_separated : Fits (denseGraph s) (separated s) := by
  sorry

theorem sparse_fits_separated : Fits (sparseGraph s) (separated s) := by
  sorry

theorem Reach_mono {V : Type*} [Fintype V] [DecidableEq V]
    {G K : SimpleGraph V} (hGK : ∀ x y, G.Adj x y → K.Adj x y)
    {x y : V} (h : Reach G x y) : Reach K x y := by
  sorry

theorem dense_reach_side {x y : TwoBlocks s} (h : Reach (denseGraph s) x y) :
    x.1 = y.1 := by
  sorry

theorem sparse_reach_iff (hs : 1 ≤ s) (x y : TwoBlocks s) :
    Reach (sparseGraph s) x y ↔ x.1 = y.1 := by
  sorry

theorem dense_reach_iff (hs : 1 ≤ s) (x y : TwoBlocks s) :
    Reach (denseGraph s) x y ↔ x.1 = y.1 := by
  sorry

theorem component_eq_side (G : SimpleGraph (TwoBlocks s))
    (hG : ∀ x y, Reach G x y ↔ x.1 = y.1) (x : TwoBlocks s) :
    component G x = side x.1 := by
  sorry

theorem build_eq_separated (hs : 1 ≤ s) (G : SimpleGraph (TwoBlocks s))
    (hG : ∀ x y, Reach G x y ↔ x.1 = y.1) :
    buildHierarchy G = separated s := by
  sorry

theorem nonzero_fin_card (hs : 1 ≤ s) :
    Fintype.card {i : Fin s // i.val ≠ 0} = s - 1 := by
  sorry

theorem dense_extra_ratio (hs : 2 ≤ s) :
    extraScore (denseGraph s) (buildHierarchy (denseGraph s)) =
      (s - 1) * extraScore (denseGraph s) (canonical (V := TwoBlocks s)) := by
  sorry

end

section

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {S : Finset (Taxon V)}
    {x y : Taxon V} {H : Hierarchy V}
variable [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
theorem sharp_build {s : ℕ} (hs : 2 ≤ s) :
    let R := listed (denseGraph s)
    let H := canonical (V := TwoBlocks s)
    let B := runBUILD R
    IsTree H ∧ R ⊆ shown H ∧
    0 < (shown H \ R).card ∧
    (∀ K, R ⊆ shown K → (shown H \ R).card ≤ (shown K \ R).card) ∧
    2 * (shown B \ R).card =
      max 2 (Fintype.card (Taxon (TwoBlocks s)) - 3) * (shown H \ R).card := by
  sorry

end

section

open scoped Classical
variable {V C : Type*} {a r : ℕ}

theorem mem_colors [Fintype C] {G : Graph V C} {S : Finset (Option V)} {j : C} :
    j ∈ colors G S ↔ ∃ u ∈ S, ∃ v ∉ S, G.edge j u v := by
  sorry

end

section

variable {V C : Type*} [Fintype V] [Fintype C] {G : Graph V C}
    {S : Finset (Option V)} {D : Finset C} {j : C}

theorem deletion_iff (G : Graph V C) (D : Finset C) :
    Disconnects G D ↔ ∃ S, Separates G S ∧ colors G S ⊆ D := by
  sorry

theorem budget_iff (G : Graph V C) (k : ℕ) :
    (∃ D, Disconnects G D ∧ D.card ≤ k) ↔ (∃ S, Separates G S ∧ cost G S ≤ k) := by
  sorry

theorem mem_mandatory :
    j ∈ mandatory G ↔ ∀ S, Separates G S → j ∈ colors G S := by
  sorry

theorem mandatory_test [DecidableEq C] (G : Graph V C) (j : C) :
    j ∈ mandatory G ↔ ¬ Disconnects G (univ.erase j) := by
  sorry

theorem residual_colors :
    j ∈ colors (residual G) S ↔ j ∈ colors G S ∧ j ∉ mandatory G := by
  sorry

theorem residual_avoidable (G : Graph V C) : Avoidable (residual G) := by
  sorry

theorem residual_cost (hs : Separates G S) :
    cost (residual G) S + (mandatory G).card = cost G S := by
  sorry

theorem residual_transfer {T : Finset (Option V)} (hs : Separates G S)
    (ht : Separates G T) {m d : ℕ} (hmd : d ≤ m)
    (h : d * cost (residual G) S ≤ m * cost (residual G) T) :
    d * cost G S ≤ m * cost G T := by
  sorry

end

section

open scoped Classical
variable {V C : Type*} {a r : ℕ}

theorem node_inj : Function.Injective (node (V := V) (C := C) (a := a) (r := r)) := by
  sorry

theorem marker_ne_node (j : C) (i : Fin r) (x : Option V) :
    (marker j i : Leaf V C a r) ≠ node x := by
  sorry

theorem node_ne_anchor (x : Option V) (b : Fin a) :
    (node x : Leaf V C a r) ≠ anchor b := by
  sorry

end

section

open scoped Classical
variable {V C : Type*} {a r : ℕ}
variable [Fintype V] [Fintype C] {G : Graph V C} {H : Tree V C a r}

theorem demands_proper (G : Graph V C) (a r : ℕ) : Proper (demands G a r) := by
  sorry

end

section

open scoped Classical
variable {V C : Type*} {a r : ℕ} [Fintype V] [Fintype C]

theorem demands_sparse (G : Graph V C) (a r : ℕ)
    (hs : r * Fintype.card C * (Fintype.card V + 1) ^ 2 ≤ a) :
    (demands G a r).card ≤ 3 * a := by
  sorry

theorem demands_cover (G : Graph V C) (a r : ℕ)
    (hv : ∀ u, ∃ j v, G.edge j u v) (hc : ∀ j, ∃ u v, G.edge j u v)
    (hr : 0 < r) (x : Leaf V C a r) :
    ∃ t ∈ demands G a r, x = t.1 ∨ x = t.2.1 ∨ x = t.2.2 := by
  sorry

end

section

open scoped Classical
variable {V C : Type*} {a r : ℕ}
variable [Fintype V] [Fintype C]

theorem leaf_count (V C : Type*) [Fintype V] [Fintype C] (a r : ℕ) :
    Fintype.card (Leaf V C a r) = a + ordinary V C r := by
  sorry

end

section

open scoped Classical
variable {V C : Type*} {a r : ℕ}
variable [Fintype V] [Fintype C] {G : Graph V C} {H : Tree V C a r}

theorem req_anchor (hf : demands G a r ⊆ shown H) (b : Fin a) :
    Displays H none (anchor b) (node (some G.terminal)) := by
  sorry

theorem req_edge (hf : demands G a r ⊆ shown H)
    {j : C} {u v : Option V} (he : G.edge j u v) (i : Fin r) :
    Displays H (node u) (node v) (marker j i) := by
  sorry

omit [Fintype C] in
theorem mem_extract {x : Option V} :
    x ∈ extract G H ↔ Displays H none (node x) (node (some G.terminal)) := by
  sorry

theorem extract_separates (ha : 0 < a) (hf : demands G a r ⊆ shown H) :
    Separates G (extract G H) := by
  sorry

theorem crossing_display (hh : IsTree H) (hf : demands G a r ⊆ shown H)
    {j : C} (hj : j ∈ colors G (extract G H)) (i : Fin r) (b d : Fin a) :
    Displays H (anchor b) (anchor d) (marker j i) := by
  sorry

theorem anchor_extra (G : Graph V C) (j : C) (i : Fin r) (b d : Fin a) :
    (anchor b, anchor d, marker j i) ∉ demands G a r := by
  sorry

theorem cut_lower [DecidableEq (Triple (Parts V C a r))]
    {P : Finset (Triple (Parts V C a r))} (hP : Excludes P) (hh : IsTree H)
    (hf : demands G a r ⊆ shown H) :
    scale a r * cost G (extract G H) ≤ (shown H \ P).card := by
  sorry

end

section

variable {V C : Type*} {a r q : ℕ}

theorem excludes_empty : Excludes (∅ : Finset (Triple (Parts V C a r))) := by
  sorry

theorem excludes_demands [Fintype V] [Fintype C] (G : Graph V C) (a r : ℕ) :
    Excludes (demands G a r) := by
  sorry

end

section

variable {V C : Type*} {a r : ℕ}

theorem mem_block {x : Option V} {S : Finset (Option V)} :
    (node x : Leaf V C a r) ∈ block S ↔ x ∈ S := by
  sorry

theorem anchor_not_block (b : Fin a) (S : Finset (Option V)) :
    (anchor b : Leaf V C a r) ∉ block S := by
  sorry

theorem marker_not_block (j : C) (i : Fin r) (S : Finset (Option V)) :
    (marker j i : Leaf V C a r) ∉ block S := by
  sorry

theorem mem_core [Fintype C] {x : Option V} {S : Finset (Option V)} {G : Graph V C} :
    node x ∈ core G S a r ↔ x ∈ S := by
  sorry

theorem mem_anchor [Fintype C] (b : Fin a) (G : Graph V C) (S : Finset (Option V)) :
    anchor b ∈ core G S a r := by
  sorry

theorem mem_marker [Fintype C] {j : C} {i : Fin r} {G : Graph V C}
    {S : Finset (Option V)} :
    marker j i ∈ core G S a r ↔ j ∉ colors G S := by
  sorry

open scoped Classical in
theorem core_disjoint [Fintype C] [Fintype V]
    (G : Graph V C) (S : Finset (Option V)) :
    Disjoint (core G S a r) (block (univ \ S)) := by
  sorry

theorem fork_laminar [Fintype V] [DecidableEq V]
    (K P Q : Finset (Taxon V)) (hp : P ⊆ K) (hq : Disjoint K Q) :
    ∀ U ∈ ({univ, K ∪ Q, K, P, Q} : Hierarchy V),
      ∀ W ∈ ({univ, K ∪ Q, K, P, Q} : Hierarchy V),
      U ⊆ W ∨ W ⊆ U ∨ Disjoint U W := by
  sorry

end

section

variable {V C : Type*} {a r : ℕ}
variable [Fintype V] [Fintype C] {G : Graph V C} {S : Finset (Option V)}

theorem realize_tree (G : Graph V C) (S : Finset (Option V)) (a r : ℕ) :
    IsTree (realize G S a r) := by
  sorry

omit [Fintype C] in
theorem display_filter {H : Hierarchy V} {x y z : Taxon V} (hne : x ≠ y)
    {U : Finset (Taxon V)} (hU : U ∈ H) (hx : x ∈ U) (hy : y ∈ U) (hz : z ∉ U) :
    (x,y,z) ∈ shown (H.filter (fun Y => 2 ≤ Y.card)) := by
  sorry

theorem realize_fits (hs : Separates G S) (a r : ℕ) :
    demands G a r ⊆ shown (realize G S a r) := by
  sorry

end

section

variable {V C : Type*} [Fintype V] [Fintype C] {a r q : ℕ}

theorem compatible_demands (G : Graph V C) (a r : ℕ) :
    ∃ H, IsTree H ∧ demands G a r ⊆ shown H := by
  sorry

end

section

variable {V C : Type*} {a r : ℕ}
variable [Fintype V] [Fintype C] {G : Graph V C} {S : Finset (Option V)}

open scoped Classical in
theorem anchor_region {x : Leaf V C a r} {U : Finset (Leaf V C a r)}
    (hU : U ∈ realize G S a r) (hx : x ∈ U) (ha : x ∈ anchors V C a r) :
    core G S a r ⊆ U := by
  sorry

open scoped Classical in
theorem outside_core {z : Leaf V C a r} (hz : z ∉ core G S a r) :
    z ∈ block univ ∪ marks V a r (colors G S) := by
  sorry

end

section

variable {V C : Type*} {a r q : ℕ}
variable [Fintype V] [Fintype C] {G : Graph V C}

theorem excludes_forced (ha : Avoidable G) (a r : ℕ) :
    Excludes (forced (demands G a r)) := by
  sorry

end

section

open scoped Classical
variable {V C : Type*} {a r : ℕ}

theorem count_region [Fintype V] [DecidableEq V] (H : Hierarchy V) (A Z : Finset (Taxon V))
    (hzone : ∀ x y z, (x,y,z) ∈ shown H → (x ∈ A ∨ y ∈ A) → z ∉ A ∧ z ∈ Z) :
    (shown H).card ≤ A.card * (A.card - 1) * Z.card +
      3 * (univ \ A).card ^ 2 * Fintype.card (Taxon V) := by
  sorry

theorem anchor_count (V C : Type*) (a r : ℕ) : (anchors V C a r).card = a := by
  sorry

end

section

open scoped Classical
variable {V C : Type*} {a r : ℕ}
variable [Fintype V] [Fintype C]

theorem outgroup_count (G : Graph V C) (S : Finset (Option V)) (a r : ℕ) :
    ((block univ ∪ marks V a r (colors G S)) : Finset (Leaf V C a r)).card ≤
      Fintype.card V + 1 + r * cost G S := by
  sorry

theorem residual_bound {b : ℕ} (ha : 6 * b ^ 2 + 2 ≤ a) :
    3 * b ^ 2 * (a + b) ≤ a * (a - 1) := by
  sorry

theorem witness_upper (G : Graph V C) (S : Finset (Option V))
    (ha : 6 * (ordinary V C r) ^ 2 + 2 ≤ a) :
    (shown (realize G S a r)).card ≤
      a * (a - 1) * (Fintype.card V + 2) + scale a r * cost G S := by
  sorry

end

section

variable {V C : Type*} {a r q : ℕ}
variable [Fintype V] [Fintype C] {G : Graph V C}

omit [Fintype V] [Fintype C] in
theorem scale_gap (v : ℕ) (hr : r = q * (v + 2)) (hq : 2 ≤ q)
    (ha : 2 ≤ a) : a * (a - 1) * (v + 2) < scale a r := by
  sorry

end

section

variable {V C : Type*} {a r q : ℕ}
variable [Fintype V] [Fintype C] {G : Graph V C}
variable [DecidableEq (Triple (Parts V C a r))] {P : Finset (Triple (Parts V C a r))}

theorem threshold (G : Graph V C) (hP : Excludes P)
    (ha : 6 * (ordinary V C r) ^ 2 + 2 ≤ a)
    (hr : r = q * (Fintype.card V + 2)) (hq : 2 ≤ q) (k : ℕ) :
    (∃ S, Separates G S ∧ cost G S ≤ k) ↔
      ∃ H : Tree V C a r, IsTree H ∧ demands G a r ⊆ shown H ∧
        (shown H \ P).card < scale a r * (k + 1) := by
  sorry

theorem transfer {H : Tree V C a r} {S : Finset (Option V)}
    (hP : Excludes P) (ha : 6 * (ordinary V C r) ^ 2 + 2 ≤ a)
    (hr : r = q * (Fintype.card V + 2)) (hq : 2 ≤ q)
    (hh : IsTree H) (hf : demands G a r ⊆ shown H)
    (hs : Separates G S) (hpos : 0 < cost G S) (m d : ℕ)
    (happrox : ∀ K, IsTree K → demands G a r ⊆ shown K →
      d * (shown H \ P).card ≤ m * (shown K \ P).card) :
    Separates G (extract G H) ∧
      d * q * cost G (extract G H) ≤ m * (q + 1) * cost G S := by
  sorry

end

section

variable {V C : Type*} {a r q : ℕ}

theorem forced_iff [Fintype V] {R : Finset (Triple V)}
    {H : Hierarchy V} (hh : IsTree H) :
    forced R ⊆ shown H ↔ R ⊆ shown H := by
  sorry

end

section

variable {V : Type*} [Fintype V] [DecidableEq V] {H : Hierarchy V}
    {x y z : Taxon V} {S : Finset (Taxon V)} {R : Finset (Triple V)}

theorem group_complement (hh : IsTree H) (hs : S ∈ H)
    (hsize : 2 ≤ (S \ relatives H S x).card) :
    IsTree (insert (S \ relatives H S x) H) := by
  sorry

theorem resolve_other (hh : IsTree H) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (ht : (x,y,z) ∉ shown H) :
    ∃ K, IsTree K ∧ shown H ⊆ shown K ∧
      ((x,z,y) ∈ shown K ∨ (z,y,x) ∈ shown K) := by
  sorry

theorem probe_size (R : Finset (Triple V)) :
    (probes R).card ≤ Fintype.card (Taxon V) ^ 3 + 1 := by
  sorry

theorem probe_sound (hh : IsTree H) (hf : R ⊆ shown H) :
    ∀ U ∈ probes R, IsTree U ∧ R ⊆ shown U := by
  sorry

theorem probe_contains {t : Triple V} (hh : IsTree H) (hf : R ⊆ shown H)
    (ht : t ∈ shown H) :
    ∃ U ∈ probes R, t ∈ shown U := by
  sorry

omit [DecidableEq V] in
theorem mem_shared {F : Finset (Hierarchy V)} {t : Triple V} :
    t ∈ shared F ↔ ∀ U ∈ F, t ∈ shown U := by
  sorry

omit [DecidableEq V] in
theorem mem_forced {t : Triple V} :
    t ∈ forced R ↔ ∀ U, IsTree U → R ⊆ shown U → t ∈ shown U := by
  sorry

theorem probe_intersection (hh : IsTree H) (hf : R ⊆ shown H) :
    shared (probes R) = forced R := by
  sorry

end

section

variable {V C : Type*} [Fintype V] [Fintype C] {a r q : ℕ}
variable [DecidableEq (Parts V C a r)] [DecidableEq (Triple (Parts V C a r))]

theorem consensus_family (G : Graph V C) (a r : ℕ) [DecidableEq (Parts V C a r)] :
    let R := demands (residual G) a r
    let F := probes R
    F.Nonempty ∧ (∀ U ∈ F, IsTree U) ∧
      Excludes (shared F) ∧ (∀ K, IsTree K → (shared F ⊆ shown K ↔ R ⊆ shown K)) := by
  sorry

omit [DecidableEq (Parts V C a r)] [DecidableEq (Triple (Parts V C a r))] in
theorem residual_extract (G : Graph V C) (H : Tree V C a r) :
    extract (residual G) H = extract G H := by
  sorry

theorem consensus_transfer (G : Graph V C) {H : Tree V C a r} {S : Finset (Option V)}
    (ha : 6 * (ordinary V C r) ^ 2 + 2 ≤ a)
    (hr : r = q * (Fintype.card V + 2)) (hq : 2 ≤ q)
    (hh : IsTree H) (hs : Separates G S) (hpos : 0 < cost (residual G) S)
    {m d : ℕ} (hmd : d ≤ m) :
    let P := shared (probes (demands (residual G) a r))
    P ⊆ shown H →
    (∀ K, IsTree K → P ⊆ shown K → d * (shown H \ P).card ≤ m * (shown K \ P).card) →
      Separates G (extract G H) ∧
      d * q * cost G (extract G H) ≤ m * (q + 1) * cost G S := by
  sorry

end

end CommonOutgroupChallenge

namespace CommonOutgroupChallenge

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

abbrev Taxon (V : Type*) := Option V
abbrev Hierarchy (V : Type*) := Finset (Finset (Taxon V))
abbrev Triple (V : Type*) := Taxon V × Taxon V × Taxon V

def IsTree (H : Hierarchy V) : Prop :=
  (univ : Finset (Taxon V)) ∈ H ∧
  (∀ C ∈ H, 2 ≤ C.card) ∧
  ∀ C ∈ H, ∀ D ∈ H, C ⊆ D ∨ D ⊆ C ∨ Disjoint C D

def Displays (H : Hierarchy V) (x y z : Taxon V) : Prop :=
  ∃ C ∈ H, x ∈ C ∧ y ∈ C ∧ z ∉ C

def OrientedDisplay (H : Hierarchy V) (t : Triple V) : Prop :=
  t.1 ≠ t.2.1 ∧ Displays H t.1 t.2.1 t.2.2

abbrev Displayed (H : Hierarchy V) := {t : Triple V // OrientedDisplay H t}
abbrev DistinctPairs (V : Type*) := {p : V × V // p.1 ≠ p.2}

noncomputable def orientedScore (H : Hierarchy V) : ℕ := by
  classical
  exact Fintype.card (Displayed H)

noncomputable def score (H : Hierarchy V) : ℕ := orientedScore H / 2

noncomputable def sortedScore [LinearOrder V] (H : Hierarchy V) : ℕ := by
  classical
  exact Fintype.card {t : Displayed H // t.1.1 < t.1.2.1}

def Fits (G : SimpleGraph V) (H : Hierarchy V) : Prop :=
  ∀ x y, G.Adj x y → Displays H (some x) (some y) none

def Covered (G : SimpleGraph V) : Prop := ∀ x, ∃ y, G.Adj x y

def InputDisplay (G : SimpleGraph V) (t : Triple V) : Prop :=
  ∃ x y, G.Adj x y ∧ t = (some x, some y, none)

noncomputable def orientedInputSize (G : SimpleGraph V) : ℕ := by
  classical
  exact Fintype.card {p : V × V // G.Adj p.1 p.2}

noncomputable def inputSize (G : SimpleGraph V) : ℕ := orientedInputSize G / 2

noncomputable def sortedInputSize [LinearOrder V] (G : SimpleGraph V) : ℕ := by
  classical
  exact Fintype.card {p : {q : V × V // G.Adj q.1 q.2} // p.1.1 < p.1.2}

noncomputable def extraScore (G : SimpleGraph V) (H : Hierarchy V) : ℕ :=
  score H - inputSize G

def ingroup : Finset (Taxon V) := univ.image some

def canonical : Hierarchy V := {univ, ingroup}

noncomputable def encodePair (H : Hierarchy V) (p : V → V)
    (xy : DistinctPairs V) : Triple V := by
  classical
  exact if Displays H (some xy.1.1) (some xy.1.2) none then
    (some xy.1.1, some xy.1.2, none)
  else (some xy.1.1, some (p xy.1.1), some xy.1.2)

abbrev Reach (G : SimpleGraph V) : V → V → Prop := Relation.ReflTransGen G.Adj

noncomputable def component (G : SimpleGraph V) (v : V) : Finset (Taxon V) := by
  classical
  exact (univ.filter (Reach G v)).image some

noncomputable def buildHierarchy (G : SimpleGraph V) : Hierarchy V :=
  insert univ (univ.image (component G))

abbrev TwoBlocks (s : ℕ) := Bool × Fin s

variable {s : ℕ}

def side (b : Bool) : Finset (Taxon (TwoBlocks s)) :=
  univ.filter (fun x => ∃ i, x = some (b, i))

def separated (s : ℕ) : Hierarchy (TwoBlocks s) :=
  {univ, side false, side true}

def denseGraph (s : ℕ) : SimpleGraph (TwoBlocks s) where
  Adj x y := x.1 = y.1 ∧ x.2 ≠ y.2
  symm := ⟨fun _ _ h => ⟨h.1.symm, Ne.symm h.2⟩⟩
  loopless := ⟨fun _ h => h.2 rfl⟩

def sparseGraph (s : ℕ) : SimpleGraph (TwoBlocks s) where
  Adj x y := x.1 = y.1 ∧ x.2 ≠ y.2 ∧ (x.2.val = 0 ∨ y.2.val = 0)
  symm := ⟨fun _ _ h => ⟨h.1.symm, Ne.symm h.2.1, h.2.2.symm⟩⟩
  loopless := ⟨fun _ h => h.2.1 rfl⟩

def denseTotal (s : ℕ) : ℕ := s * (s - 1) * (s + 1)
def optimumTotal (s : ℕ) : ℕ := s * (2 * s - 1)
def denseInput (s : ℕ) : ℕ := s * (s - 1)
def sparseInput (s : ℕ) : ℕ := 2 * (s - 1)

end CommonOutgroupChallenge

namespace CommonOutgroupChallenge

open Finset Relation

section

theorem score_eq_sorted {V : Type*} [Fintype V] [LinearOrder V] (H : Hierarchy V) : score H = sortedScore H := by
  sorry

theorem input_size_eq_sorted {V : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V) : inputSize G = sortedInputSize G := by
  sorry

theorem fallback_display {V : Type*} [Fintype V] [DecidableEq V] {H : Hierarchy V} {x p y : V}
    (hxp : Displays H (some x) (some p) none)
    (hxy : ¬ Displays H (some x) (some y) none) :
    Displays H (some x) (some p) (some y) := by
  sorry

theorem encodePair_injective {V : Type*} [Fintype V] [DecidableEq V] (H : Hierarchy V) (p : V → V) :
    Function.Injective (encodePair H p) := by
  sorry

theorem common_outgroup_oriented_lower_bound {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hG : Covered G) (H : Hierarchy V) (hH : Fits G H) :
    Fintype.card V * (Fintype.card V - 1) ≤ orientedScore H := by
  sorry

theorem common_outgroup_optimum {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (hG : Covered G)
    (hV : 2 ≤ Fintype.card V) :
    IsTree (canonical (V := V)) ∧ Fits G (canonical (V := V)) ∧
    score (canonical (V := V)) = (Fintype.card V).choose 2 ∧
    ∀ H : Hierarchy V, Fits G H → score (canonical (V := V)) ≤ score H := by
  sorry

theorem common_outgroup_extra_optimum {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (hG : Covered G)
    (H : Hierarchy V) (hH : Fits G H) :
    extraScore G (canonical (V := V)) = (Fintype.card V).choose 2 - inputSize G ∧
    extraScore G (canonical (V := V)) ≤ extraScore G H := by
  sorry

theorem sparse_covered {s : ℕ} (hs : 2 ≤ s) : Covered (sparseGraph s) := by
  sorry

theorem dense_covered {s : ℕ} (hs : 2 ≤ s) : Covered (denseGraph s) := by
  sorry

theorem dense_build {s : ℕ} (hs : 2 ≤ s) :
    buildHierarchy (denseGraph s) = separated s := by
  sorry

theorem sparse_build {s : ℕ} (hs : 2 ≤ s) :
    buildHierarchy (sparseGraph s) = separated s := by
  sorry

theorem dense_build_score {s : ℕ} (hs : 2 ≤ s) :
    IsTree (buildHierarchy (denseGraph s)) ∧
    Fits (denseGraph s) (buildHierarchy (denseGraph s)) ∧
    score (buildHierarchy (denseGraph s)) = denseTotal s := by
  sorry

theorem sparse_build_score {s : ℕ} (hs : 2 ≤ s) :
    IsTree (buildHierarchy (sparseGraph s)) ∧
    Fits (sparseGraph s) (buildHierarchy (sparseGraph s)) ∧
    score (buildHierarchy (sparseGraph s)) = denseTotal s := by
  sorry

theorem dense_input_size {s : ℕ} : inputSize (denseGraph s) = denseInput s := by
  sorry

theorem sparse_input_size {s : ℕ} (hs : 2 ≤ s) :
    inputSize (sparseGraph s) = sparseInput s := by
  sorry

theorem dense_extra_scores {s : ℕ} (hs : 2 ≤ s) :
    extraScore (denseGraph s) (canonical (V := TwoBlocks s)) = s * s ∧
    extraScore (denseGraph s) (buildHierarchy (denseGraph s)) = s * s * (s - 1) := by
  sorry

theorem total_ratio_identity {s : ℕ} (hs : 2 ≤ s) :
    (denseTotal s : ℚ) / optimumTotal s =
      ((2 * s + 1 : ℕ) : ℚ) / 4 - 3 / (4 * ((2 * s - 1 : ℕ) : ℚ)) := by
  sorry

theorem dense_extra_unbounded (k : ℕ) :
    ∃ s : ℕ, 2 ≤ s ∧
      0 < extraScore (denseGraph s) (canonical (V := TwoBlocks s)) ∧
      k * extraScore (denseGraph s) (canonical (V := TwoBlocks s)) <
        extraScore (denseGraph s) (buildHierarchy (denseGraph s)) := by
  sorry

theorem dense_consensus_input {s : ℕ} (t : Triple (TwoBlocks s)) :
    (OrientedDisplay (canonical (V := TwoBlocks s)) t ∧
      OrientedDisplay (separated s) t) ↔ InputDisplay (denseGraph s) t := by
  sorry

theorem dense_consensus_feasible {s : ℕ} (H : Hierarchy (TwoBlocks s)) :
    (∀ t, OrientedDisplay (canonical (V := TwoBlocks s)) t →
      OrientedDisplay (separated s) t → OrientedDisplay H t) ↔
      Fits (denseGraph s) H := by
  sorry

theorem two_tree_consensus_optimum {s : ℕ} (hs : 2 ≤ s) :
    IsTree (canonical (V := TwoBlocks s)) ∧ IsTree (separated s) ∧
    ∀ H : Hierarchy (TwoBlocks s),
      (∀ t, OrientedDisplay (canonical (V := TwoBlocks s)) t →
        OrientedDisplay (separated s) t → OrientedDisplay H t) →
      score (canonical (V := TwoBlocks s)) ≤ score H := by
  sorry

theorem sparse_total_unbounded (k : ℕ) :
    ∃ s : ℕ, 2 ≤ s ∧ inputSize (sparseGraph s) = 2 * (s - 1) ∧
      k * score (canonical (V := TwoBlocks s)) <
        score (buildHierarchy (sparseGraph s)) := by
  sorry

end

end CommonOutgroupChallenge
