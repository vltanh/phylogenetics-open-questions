module

public import CommonOutgroup.Sharp
public import CommonOutgroup.ConsensusCut

@[expose] public section
namespace CommonOutgroupChallenge

open Finset Relation
open CommonOutgroup

section

variable {V : Type*}

theorem displays_symm {H : Hierarchy V} {x y z : Taxon V}
    (h : Displays H x y z) : Displays H y x z := by
  exact CommonOutgroup.displays_symm h

theorem displays_ne_right {H : Hierarchy V} {x y z : Taxon V}
    (h : Displays H x y z) : x ≠ z ∧ y ≠ z := by
  exact CommonOutgroup.displays_ne_right h

end

section

open scoped Classical
variable {V C : Type*} {a r : ℕ}

theorem mem_shown [Fintype V] {H : Hierarchy V} {x y z : Taxon V} :
    (x, y, z) ∈ shown H ↔ x ≠ y ∧ Displays H x y z := by
  exact CommonOutgroup.mem_shown

end

section

variable {V : Type*} {R : Finset (Triple V)} {S : Finset (Taxon V)}
    {x y z w : Taxon V} {H B : Hierarchy V}

theorem proper_shown [Fintype V] (H : Hierarchy V) : Proper (shown H) := by
  exact CommonOutgroup.proper_shown H

end

section

variable {V : Type*} [Fintype V] {R : Finset (Triple V)}
    {x y z : Taxon V} {H B : Hierarchy V}

theorem swap_shown (h : (x,y,z) ∈ shown H) : (y,x,z) ∈ shown H := by
  exact CommonOutgroup.swap_shown h

end

section

open scoped Classical
variable {V C : Type*} {a r : ℕ}

theorem laminar_overlap [Fintype V] {H : Hierarchy V} (hh : IsTree H)
    {U W : Finset (Taxon V)} (hu : U ∈ H) (hw : W ∈ H)
    {x : Taxon V} (hxu : x ∈ U) (hxw : x ∈ W) :
    U ⊆ W ∨ W ⊆ U := by
  exact CommonOutgroup.laminar_overlap hh hu hw hxu hxw

end

section

variable {V : Type*} {R : Finset (Triple V)} {S : Finset (Taxon V)}
    {x y z w : Taxon V} {H B : Hierarchy V}
variable [Fintype V]

theorem minimal_cluster (hb : IsTree B) (x y z : Taxon V) :
    ∃ S ∈ B, x ∈ S ∧ y ∈ S ∧ z ∈ S ∧
      ∀ U ∈ B, x ∈ U → y ∈ U → z ∈ U → S ⊆ U := by
  exact CommonOutgroup.minimal_cluster hb x y z

theorem different_split (hb : IsTree B) (hd : Displays B x y z) :
    ¬ Displays B z y x := by
  exact CommonOutgroup.different_split hb hd

end

section

variable {V : Type*} [Fintype V] [LinearOrder V]

omit [Fintype V] in
theorem option_lt_or_gt {x y : Option V} (hne : x ≠ y) : x < y ∨ y < x := by
  exact CommonOutgroup.option_lt_or_gt hne

omit [Fintype V] in
theorem option_lt_asymm {x y : Option V} (h : x < y) : ¬ y < x := by
  exact CommonOutgroup.option_lt_asymm h

theorem card_eq_twice_half {A : Type*} [Fintype A] (P : A → Prop)
    [DecidablePred P] (e : {a : A // P a} ≃ {a : A // ¬ P a}) :
    Fintype.card A = 2 * Fintype.card {a : A // P a} := by
  exact CommonOutgroup.card_eq_twice_half P e

theorem oriented_score_twice_sorted (H : Hierarchy V) :
    orientedScore H = 2 * sortedScore H := by
  exact CommonOutgroup.oriented_score_twice_sorted H

theorem oriented_input_twice_sorted (G : SimpleGraph V) :
    orientedInputSize G = 2 * sortedInputSize G := by
  exact CommonOutgroup.oriented_input_twice_sorted G

end

section

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {S : Finset (Taxon V)}
    {x y : Taxon V} {H : Hierarchy V}

theorem mem_listed {t : Triple V} : t ∈ listed G ↔ InputDisplay G t := by
  exact CommonOutgroup.mem_listed

theorem listed_iff : listed G ⊆ shown H ↔ Fits G H := by
  exact CommonOutgroup.listed_iff

theorem listed_card (G : SimpleGraph V) : (listed G).card = orientedInputSize G := by
  exact CommonOutgroup.listed_card G

end

section

open scoped Classical
variable {V C : Type*} {a r : ℕ}

theorem shown_card [Fintype V] (H : Hierarchy V) :
    (shown H).card = orientedScore H := by
  exact CommonOutgroup.shown_card H

end

section

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {S : Finset (Taxon V)}
    {x y : Taxon V} {H : Hierarchy V}

theorem shown_twice (H : Hierarchy V) : (shown H).card = 2 * score H := by
  exact CommonOutgroup.shown_twice H

theorem listed_twice (G : SimpleGraph V) : (listed G).card = 2 * inputSize G := by
  exact CommonOutgroup.listed_twice G

theorem listed_extra [DecidableEq V] (hf : Fits G H) :
    (shown H \ listed G).card = 2 * extraScore G H := by
  exact CommonOutgroup.listed_extra hf

end

section

variable {V : Type*}
variable [Fintype V] [DecidableEq V]

theorem distinctPairs_card :
    Fintype.card (DistinctPairs V) = Fintype.card V * (Fintype.card V - 1) := by
  exact CommonOutgroup.distinctPairs_card

end

section

variable {V : Type*} {R : Finset (Triple V)} {A S T : Finset (Taxon V)} {x y : Taxon V}

theorem mem_piece :
    y ∈ piece R S x ↔ y ∈ S ∧ ReflTransGen (Link R S) x y := by
  exact CommonOutgroup.mem_piece

theorem path_symm (h : ReflTransGen (Link R S) x y) :
    ReflTransGen (Link R S) y x := by
  exact CommonOutgroup.path_symm h

theorem member_center (hx : x ∈ piece R S y) : piece R S x = piece R S y := by
  exact CommonOutgroup.member_center hx

theorem child_subset (h : Child R S T) : T ⊆ S := by
  exact CommonOutgroup.child_subset h

theorem call_subset (h : Call R S T) : T ⊆ S := by
  exact CommonOutgroup.call_subset h

theorem comparable_calls (hs : Call R A S) (ht : Call R A T) (hx : x ∈ S)
    (hy : x ∈ T) : Call R S T ∨ Call R T S := by
  exact CommonOutgroup.comparable_calls hs ht hx hy

theorem mem_relatives {H : Hierarchy V} :
    y ∈ relatives H S x ↔
      y ∈ S ∧ (x = y ∨ ∃ U ∈ H, x ∈ U ∧ y ∈ U ∧ ¬ S ⊆ U) := by
  exact CommonOutgroup.mem_relatives

end

section

variable {V : Type*} {R : Finset (Triple V)} {A S T : Finset (Taxon V)} {x y : Taxon V}
variable [Fintype V] {H : Hierarchy V}

theorem path_cluster (hh : IsTree H) (hf : R ⊆ shown H)
    (hp : ReflTransGen (Link R S) x y) (hne : x ≠ y) :
    ∃ U ∈ H, x ∈ U ∧ y ∈ U ∧ ¬ S ⊆ U := by
  exact CommonOutgroup.path_cluster hh hf hp hne

theorem proper_class (hh : IsTree H)
    (hs : 2 ≤ S.card) (x : Taxon V) : relatives H S x ⊂ S := by
  exact CommonOutgroup.proper_class hh hs x

theorem proper_piece (hh : IsTree H) (hf : R ⊆ shown H)
    (hs : 2 ≤ S.card) (x : Taxon V) : piece R S x ⊂ S := by
  exact CommonOutgroup.proper_piece hh hf hs x

theorem mem_run : S ∈ runBUILD R ↔ 2 ≤ S.card ∧ Call R univ S := by
  exact CommonOutgroup.mem_run

theorem run_tree (hh : IsTree H) (R : Finset (Triple V)) : IsTree (runBUILD R) := by
  exact CommonOutgroup.run_tree hh R

theorem run_aho (hh : IsTree H) (hf : R ⊆ shown H) : AhoTree R (runBUILD R) := by
  exact CommonOutgroup.run_aho hh hf

end

section

variable {V : Type*} {R : Finset (Triple V)} {S : Finset (Taxon V)}
    {x y z w : Taxon V} {H B : Hierarchy V}
variable [Fintype V]

theorem aho_fits (hb : AhoTree R B) (hr : Proper R) : R ⊆ shown B := by
  exact CommonOutgroup.aho_fits hb hr

theorem run_fits (hh : IsTree H) (hf : R ⊆ shown H) : R ⊆ shown (runBUILD R) := by
  exact CommonOutgroup.run_fits hh hf

theorem loss_witness (hb : AhoTree R B) (hh : IsTree H) (hf : R ⊆ shown H)
    (hxy : (x,y,z) ∈ shown B) (hl : (x,y,z) ∉ shown H) :
    ∃ w, (x,z,w) ∈ shown H ∧ (x,z,w) ∉ shown B ∧ y ≠ w := by
  exact CommonOutgroup.loss_witness hb hh hf hxy hl

end

section

variable {V : Type*} [Fintype V] {R : Finset (Triple V)}
    {x y z : Taxon V} {H B : Hierarchy V}
variable [DecidableEq V]

theorem loss_gain (hb : AhoTree R B) (hh : IsTree H) (hf : R ⊆ shown H) :
    2 * (shown B \ shown H).card ≤
      (Fintype.card (Taxon V) - 3) * (shown H \ shown B).card := by
  exact CommonOutgroup.loss_gain hb hh hf

omit [Fintype V] in
theorem compare_sets {A D P : Finset (Triple V)}
    (hA : P ⊆ A) (hD : P ⊆ D) (b : ℕ)
    (h : 2 * (A \ D).card ≤ b * (D \ A).card) :
    2 * (A \ P).card ≤ max 2 b * (D \ P).card := by
  exact CommonOutgroup.compare_sets hA hD b h

theorem aho_bound (hb : AhoTree R B) (hh : IsTree H) (hf : R ⊆ shown H)
    {P : Finset (Triple V)} (hp : P ⊆ R) :
    2 * (shown B \ P).card ≤
      max 2 (Fintype.card (Taxon V) - 3) * (shown H \ P).card := by
  exact CommonOutgroup.aho_bound hb hh hf hp

theorem run_bound (hh : IsTree H) (hf : R ⊆ shown H) :
    IsTree (runBUILD R) ∧ R ⊆ shown (runBUILD R) ∧
    2 * (shown (runBUILD R) \ R).card ≤
      max 2 (Fintype.card (Taxon V) - 3) * (shown H \ R).card ∧
    2 * (shown (runBUILD R)).card ≤
      max 2 (Fintype.card (Taxon V) - 3) * (shown H).card := by
  exact CommonOutgroup.run_bound hh hf

end

section

variable {V : Type*} {R : Finset (Triple V)}
    {S T : Finset (Taxon V)} {x y z : Taxon V} {H B : Hierarchy V}

theorem in_class (H : Hierarchy V) (hx : x ∈ S) : x ∈ relatives H S x := by
  exact CommonOutgroup.in_class H hx

theorem class_subset (H : Hierarchy V) (S : Finset (Taxon V)) (x : Taxon V) :
    relatives H S x ⊆ S := by
  exact CommonOutgroup.class_subset H S x

theorem class_symm (hx : x ∈ S) (hy : y ∈ relatives H S x) : x ∈ relatives H S y := by
  exact CommonOutgroup.class_symm hx hy

end

section

variable {V : Type*} {R : Finset (Triple V)}
    {S T : Finset (Taxon V)} {x y z : Taxon V} {H B : Hierarchy V}
variable [Fintype V]

theorem class_nested (hh : IsTree H) (hy : y ∈ relatives H S x) :
    relatives H S y ⊆ relatives H S x := by
  exact CommonOutgroup.class_nested hh hy

theorem class_equal (hh : IsTree H) (hx : x ∈ S) (hy : y ∈ relatives H S x) :
    relatives H S y = relatives H S x := by
  exact CommonOutgroup.class_equal hh hx hy

theorem class_refinement (hb : AhoTree R B) (hh : IsTree H) (hf : R ⊆ shown H)
    (hs : S ∈ B) (hx : x ∈ S) : relatives B S x ⊆ relatives H S x := by
  exact CommonOutgroup.class_refinement hb hh hf hs hx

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
  exact CommonOutgroup.mem_assigned

omit [Fintype V] in
theorem mem_node {t : Triple V} : t ∈ atNode H S ↔
    t.1 ∈ S ∧ (t.2.1 ≠ t.1 ∧ t.2.1 ∈ relatives H S t.1) ∧
      t.2.2 ∈ S ∧ t.2.2 ∉ relatives H S t.1 := by
  exact CommonOutgroup.mem_node

theorem node_sound (H : Hierarchy V) (S : Finset (Taxon V)) : atNode H S ⊆ shown H := by
  exact CommonOutgroup.node_sound H S

theorem cover_shown (hb : IsTree B) : B.biUnion (atNode B) = shown B := by
  exact CommonOutgroup.cover_shown hb

theorem node_disjoint (hb : IsTree B)
    (hsub : ∀ S ∈ B, ∀ x ∈ S, relatives B S x ⊆ relatives H S x) :
    (B : Set (Finset (Taxon V))).PairwiseDisjoint (atNode H) := by
  exact CommonOutgroup.node_disjoint hb hsub

omit [Fintype V] in
theorem node_card (H : Hierarchy V) (S : Finset (Taxon V)) :
    (atNode H S).card = ∑ x ∈ S, localWeight S.card (relatives H S x).card := by
  exact CommonOutgroup.node_card H S

end

section

variable {V : Type*} [Fintype V] [DecidableEq V] {H B : Hierarchy V}
    {S K : Finset (Taxon V)} {n : ℕ} {x : Taxon V} {R : Finset (Triple V)}

theorem sum_classes (hh : IsTree H) (S : Finset (Taxon V)) (f : Taxon V → ℕ) :
    ∑ x ∈ S, f x = ∑ K ∈ S.image (relatives H S), ∑ x ∈ K, f x := by
  exact CommonOutgroup.sum_classes hh S f

end

section

variable {m t p k s n : ℕ}

theorem push_weight (hp : 1 ≤ p) (ht : p ≤ t) (hs : t + p ≤ s) :
    localWeight s p ≤ localWeight s t := by
  exact CommonOutgroup.push_weight hp ht hs

theorem split_identity (hk : m + t = k) (hs : k < s) :
    m * localWeight s m + t * localWeight s t + m * t * (4 + 2 * (s - k - 1)) =
      k * localWeight s k + m * t * k := by
  exact CommonOutgroup.split_identity hk hs

theorem balanced_product (hk : m + t = n - 1) :
    m * t ≤ (n / 2) * ((n - 1) / 2) := by
  exact CommonOutgroup.balanced_product hk

theorem half_product_bound (n : ℕ) :
    baseWeight n ≤ 4 * (n / 2 * ((n - 1) / 2)) := by
  exact CommonOutgroup.half_product_bound n

theorem product_gain (hk : m + t = k) (hn : k < n) :
    baseWeight n * (m * t * (k - 4)) ≤ surplus n * (k * (k - 1)) := by
  exact CommonOutgroup.product_gain hk hn

theorem split_bound (hk : m + t = k) (hs : k < s) (hn : s ≤ n) :
    baseWeight n * (m * localWeight s m + t * localWeight s t) ≤
      (baseWeight n + surplus n) * (k * localWeight s k) := by
  exact CommonOutgroup.split_bound hk hs hn

end

section

variable {V : Type*} [Fintype V] [DecidableEq V] {H B : Hierarchy V}
    {S K : Finset (Taxon V)} {n : ℕ} {x : Taxon V} {R : Finset (Triple V)}

theorem largest_class (hb : IsTree B)
    (hK : K ⊆ S) (hk : K.Nonempty) (hB : ∀ x ∈ K, relatives B S x ⊆ K) :
    ∃ m t, m + t = K.card ∧
      ∑ x ∈ K, localWeight S.card (relatives B S x).card ≤
        m * localWeight S.card m + t * localWeight S.card t := by
  exact CommonOutgroup.largest_class hb hK hk hB

theorem local_comparison (hb : AhoTree R B) (hh : IsTree H) (hf : R ⊆ shown H)
    (hs : S ∈ B) (hn : S.card ≤ n) (hx : x ∈ S) :
    let K := relatives H S x
    baseWeight n * (∑ y ∈ K, localWeight S.card (relatives B S y).card) ≤
      (baseWeight n + surplus n) * (∑ y ∈ K, localWeight S.card (relatives H S y).card) := by
  exact CommonOutgroup.local_comparison hb hh hf hs hn hx

theorem node_comparison (hb : AhoTree R B) (hh : IsTree H) (hf : R ⊆ shown H)
    (hs : S ∈ B) (hn : S.card ≤ n) :
    baseWeight n * (atNode B S).card ≤
      (baseWeight n + surplus n) * (atNode H S).card := by
  exact CommonOutgroup.node_comparison hb hh hf hs hn

theorem total_bound (hb : AhoTree R B) (hh : IsTree H) (hf : R ⊆ shown H) :
    let v := Fintype.card (Taxon V)
    baseWeight v * (shown B).card ≤ (baseWeight v + surplus v) * (shown H).card := by
  exact CommonOutgroup.total_bound hb hh hf

theorem run_total (hh : IsTree H) (hf : R ⊆ shown H) :
    let v := Fintype.card (Taxon V)
    baseWeight v * score (runBUILD R) ≤ (baseWeight v + surplus v) * score H := by
  exact CommonOutgroup.run_total hh hf

end

section

variable {V : Type*}
variable [Fintype V] [DecidableEq V]

theorem ingroup_mem (x : Taxon V) : x ∈ ingroup (V := V) ↔ ∃ v, x = some v := by
  exact CommonOutgroup.ingroup_mem x

theorem ingroup_card : (ingroup (V := V)).card = Fintype.card V := by
  exact CommonOutgroup.ingroup_card

theorem canonical_tree (hV : 2 ≤ Fintype.card V) : IsTree (canonical (V := V)) := by
  exact CommonOutgroup.canonical_tree hV

theorem canonical_display (x y z : Taxon V) :
    Displays (canonical (V := V)) x y z ↔
      (∃ u, x = some u) ∧ (∃ v, y = some v) ∧ z = none := by
  exact CommonOutgroup.canonical_display x y z

theorem canonical_fits (G : SimpleGraph V) : Fits G (canonical (V := V)) := by
  exact CommonOutgroup.canonical_fits G

theorem canonical_oriented_score :
    orientedScore (canonical (V := V)) =
      Fintype.card V * (Fintype.card V - 1) := by
  exact CommonOutgroup.canonical_oriented_score

theorem canonical_score : score (canonical (V := V)) = (Fintype.card V).choose 2 := by
  exact CommonOutgroup.canonical_score

end

section

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
theorem encodePair_displayed (H : Hierarchy V) (p : V → V)
    (hp : ∀ x, x ≠ p x ∧ Displays H (some x) (some (p x)) none)
    (xy : DistinctPairs V) : OrientedDisplay H (encodePair H p xy) := by
  exact CommonOutgroup.encodePair_displayed H p hp xy

theorem common_outgroup_lower_bound (G : SimpleGraph V)
    (hG : Covered G) (H : Hierarchy V) (hH : Fits G H) :
    (Fintype.card V).choose 2 ≤ score H := by
  exact CommonOutgroup.common_outgroup_lower_bound G hG H hH

end

section

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {S : Finset (Taxon V)}
    {x y : Taxon V} {H : Hierarchy V}

theorem link_edge (h : Link (listed G) S x y) :
    none ∈ S ∧ ∃ u v, x = some u ∧ y = some v ∧ G.Adj u v := by
  exact CommonOutgroup.link_edge h

theorem root_path {u : V} (h : ReflTransGen (Link (listed G) univ) (some u) y) :
    ∃ v, y = some v ∧ Reach G u v := by
  exact CommonOutgroup.root_path h

theorem lifted_path {u v : V} (h : Reach G u v) :
    ReflTransGen (Link (listed G) univ) (some u) (some v) := by
  exact CommonOutgroup.lifted_path h

end

section

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {S : Finset (Taxon V)}
    {x y : Taxon V} {H : Hierarchy V}
variable [DecidableEq V]

theorem root_piece (G : SimpleGraph V) (u : V) :
    piece (listed G) univ (some u) = component G u := by
  exact CommonOutgroup.root_piece G u

omit [DecidableEq V] in
theorem big_child {T : Finset (Taxon V)} (h : Child (listed G) S T) (ht : 2 ≤ T.card) :
    none ∈ S ∧ none ∉ T ∧ ∃ u, T = piece (listed G) S (some u) := by
  exact CommonOutgroup.big_child h ht

theorem common_run (hG : Covered G) (hv : 1 ≤ Fintype.card V) : runBUILD (listed G) = buildHierarchy G := by
  exact CommonOutgroup.common_run hG hv

end

section

variable {V : Type*} [DecidableEq V] {M : Finset V}
    {U W Z X : Finset (Taxon V)} {x y z : Taxon V}

theorem mem_batch : (x,y,z) ∈ batch U Z ↔ x ∈ U ∧ y ∈ U ∧ x ≠ y ∧ z ∈ Z := by
  exact CommonOutgroup.mem_batch

theorem batch_card (U Z : Finset (Taxon V)) :
    (batch U Z).card = U.card * (U.card - 1) * Z.card := by
  exact CommonOutgroup.batch_card U Z

theorem batch_disjoint (h : Disjoint U W) (Z X : Finset (Taxon V)) :
    Disjoint (batch U Z) (batch W X) := by
  exact CommonOutgroup.batch_disjoint h Z X

end

section

variable {V : Type*} [DecidableEq V] {M : Finset V}
    {U W Z X : Finset (Taxon V)} {x y z : Taxon V}
variable [Fintype V]

theorem two_clade_score (U W : Finset (Taxon V)) (h : Disjoint U W) :
    (shown {univ,U,W}).card =
      U.card * localWeight (Fintype.card (Taxon V)) U.card +
      W.card * localWeight (Fintype.card (Taxon V)) W.card := by
  exact CommonOutgroup.two_clade_score U W h

theorem two_clade_input (M : Finset V) :
    listed (splitGraph M) =
      batch (M.image some) {none} ∪ batch ((univ \ M).image some) {none} := by
  exact CommonOutgroup.two_clade_input M

theorem disjoint_images (M : Finset V) :
    Disjoint (M.image some) ((univ \ M).image some) := by
  exact CommonOutgroup.disjoint_images M

theorem two_clade_count (M : Finset V) :
    (listed (splitGraph M)).card = M.card * (M.card - 1) +
      (univ \ M).card * ((univ \ M).card - 1) := by
  exact CommonOutgroup.two_clade_count M

theorem split_covered (hm : 2 ≤ M.card) (ht : 2 ≤ (univ \ M).card) :
    Covered (splitGraph M) := by
  exact CommonOutgroup.split_covered hm ht

omit [Fintype V] [DecidableEq V] in
theorem split_reach (M : Finset V) (u v : V) :
    Reach (splitGraph M) u v ↔ (u ∈ M ↔ v ∈ M) := by
  exact CommonOutgroup.split_reach M u v

theorem split_component (M : Finset V) (u : V) :
    component (splitGraph M) u = if u ∈ M then M.image some else (univ \ M).image some := by
  exact CommonOutgroup.split_component M u

theorem split_run (hm : 2 ≤ M.card) (ht : 2 ≤ (univ \ M).card) :
    runBUILD (listed (splitGraph M)) = {univ,M.image some,(univ \ M).image some} := by
  exact CommonOutgroup.split_run hm ht

theorem split_consensus (hm : 2 ≤ M.card) (ht : 2 ≤ (univ \ M).card) :
    shown (canonical (V := V)) ∩ shown (runBUILD (listed (splitGraph M))) =
      listed (splitGraph M) := by
  exact CommonOutgroup.split_consensus hm ht

theorem split_score (hm : 2 ≤ M.card) (ht : 2 ≤ (univ \ M).card) :
    (shown (runBUILD (listed (splitGraph M)))).card =
      M.card * localWeight (Fintype.card (Taxon V)) M.card +
      (univ \ M).card * localWeight (Fintype.card (Taxon V)) (univ \ M).card := by
  exact CommonOutgroup.split_score hm ht

end

section

theorem exact_counts {n m t : ℕ} (hn : 5 ≤ n)
    (hm : m = n / 2) (ht : t = (n - 1) / 2) :
    let I := m * (m - 1) + t * (t - 1)
    let B := m * localWeight n m + t * localWeight n t
    baseWeight n = I + 2 * (m * t) ∧ B = I + (n - 3) * (m * t) ∧
    B = baseWeight n + surplus n := by
  exact CommonOutgroup.exact_counts hn hm ht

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
  exact CommonOutgroup.sharp_simultaneous n hn

end

section

variable {s : ℕ}

theorem none_not_side (b : Bool) : (none : Taxon (TwoBlocks s)) ∉ side b := by
  exact CommonOutgroup.none_not_side b

theorem some_mem_side (b c : Bool) (i : Fin s) :
    some (b, i) ∈ side c ↔ b = c := by
  exact CommonOutgroup.some_mem_side b c i

theorem separated_none_first (y z : Taxon (TwoBlocks s)) :
    ¬ Displays (separated s) none y z := by
  exact CommonOutgroup.separated_none_first y z

theorem separated_none_second (x z : Taxon (TwoBlocks s)) :
    ¬ Displays (separated s) x none z := by
  exact CommonOutgroup.separated_none_second x z

theorem side_card (b : Bool) : (side (s := s) b).card = s := by
  exact CommonOutgroup.side_card b

theorem side_disjoint {b c : Bool} (hbc : b ≠ c) :
    Disjoint (side (s := s) b) (side c) := by
  exact CommonOutgroup.side_disjoint hbc

theorem separated_tree (hs : 2 ≤ s) : IsTree (separated s) := by
  exact CommonOutgroup.separated_tree hs

theorem separated_display (x y z : Taxon (TwoBlocks s)) :
    Displays (separated s) x y z ↔
      ∃ b : Bool, x ∈ side b ∧ y ∈ side b ∧ z ∉ side b := by
  exact CommonOutgroup.separated_display x y z

theorem separated_some_none (b c : Bool) (i j : Fin s) :
    OrientedDisplay (separated s) (some (b, i), some (c, j), none) ↔
      b = c ∧ i ≠ j := by
  exact CommonOutgroup.separated_some_none b c i j

theorem separated_some_some (b c d : Bool) (i j k : Fin s) :
    OrientedDisplay (separated s) (some (b, i), some (c, j), some (d, k)) ↔
      b = c ∧ i ≠ j ∧ d ≠ b := by
  exact CommonOutgroup.separated_some_some b c d i j k

theorem separated_oriented_score :
    orientedScore (separated s) = 2 * (s * (s - 1) * (s + 1)) := by
  exact CommonOutgroup.separated_oriented_score

theorem separated_score : score (separated s) = denseTotal s := by
  exact CommonOutgroup.separated_score

theorem two_block_optimum_score :
    score (canonical (V := TwoBlocks s)) = optimumTotal s := by
  exact CommonOutgroup.two_block_optimum_score

theorem sparse_sub_dense (x y : TwoBlocks s) :
    (sparseGraph s).Adj x y → (denseGraph s).Adj x y := by
  exact CommonOutgroup.sparse_sub_dense x y

theorem dense_fits_separated : Fits (denseGraph s) (separated s) := by
  exact CommonOutgroup.dense_fits_separated

theorem sparse_fits_separated : Fits (sparseGraph s) (separated s) := by
  exact CommonOutgroup.sparse_fits_separated

theorem Reach_mono {V : Type*} [Fintype V] [DecidableEq V]
    {G K : SimpleGraph V} (hGK : ∀ x y, G.Adj x y → K.Adj x y)
    {x y : V} (h : Reach G x y) : Reach K x y := by
  exact CommonOutgroup.Reach.mono hGK h

theorem dense_reach_side {x y : TwoBlocks s} (h : Reach (denseGraph s) x y) :
    x.1 = y.1 := by
  exact CommonOutgroup.dense_reach_side h

theorem sparse_reach_iff (hs : 1 ≤ s) (x y : TwoBlocks s) :
    Reach (sparseGraph s) x y ↔ x.1 = y.1 := by
  exact CommonOutgroup.sparse_reach_iff hs x y

theorem dense_reach_iff (hs : 1 ≤ s) (x y : TwoBlocks s) :
    Reach (denseGraph s) x y ↔ x.1 = y.1 := by
  exact CommonOutgroup.dense_reach_iff hs x y

theorem component_eq_side (G : SimpleGraph (TwoBlocks s))
    (hG : ∀ x y, Reach G x y ↔ x.1 = y.1) (x : TwoBlocks s) :
    component G x = side x.1 := by
  exact CommonOutgroup.component_eq_side G hG x

theorem build_eq_separated (hs : 1 ≤ s) (G : SimpleGraph (TwoBlocks s))
    (hG : ∀ x y, Reach G x y ↔ x.1 = y.1) :
    buildHierarchy G = separated s := by
  exact CommonOutgroup.build_eq_separated hs G hG

theorem nonzero_fin_card (hs : 1 ≤ s) :
    Fintype.card {i : Fin s // i.val ≠ 0} = s - 1 := by
  exact CommonOutgroup.nonzero_fin_card hs

theorem dense_extra_ratio (hs : 2 ≤ s) :
    extraScore (denseGraph s) (buildHierarchy (denseGraph s)) =
      (s - 1) * extraScore (denseGraph s) (canonical (V := TwoBlocks s)) := by
  exact CommonOutgroup.dense_extra_ratio hs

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
  exact CommonOutgroup.sharp_build hs

end

section

open scoped Classical
variable {V C : Type*} {a r : ℕ}

theorem mem_colors [Fintype C] {G : Graph V C} {S : Finset (Option V)} {j : C} :
    j ∈ colors G S ↔ ∃ u ∈ S, ∃ v ∉ S, G.edge j u v := by
  exact CommonOutgroup.mem_colors

end

section

variable {V C : Type*} [Fintype V] [Fintype C] {G : Graph V C}
    {S : Finset (Option V)} {D : Finset C} {j : C}

theorem deletion_iff (G : Graph V C) (D : Finset C) :
    Disconnects G D ↔ ∃ S, Separates G S ∧ colors G S ⊆ D := by
  exact CommonOutgroup.deletion_iff G D

theorem budget_iff (G : Graph V C) (k : ℕ) :
    (∃ D, Disconnects G D ∧ D.card ≤ k) ↔ (∃ S, Separates G S ∧ cost G S ≤ k) := by
  exact CommonOutgroup.budget_iff G k

theorem mem_mandatory :
    j ∈ mandatory G ↔ ∀ S, Separates G S → j ∈ colors G S := by
  exact CommonOutgroup.mem_mandatory

theorem mandatory_test [DecidableEq C] (G : Graph V C) (j : C) :
    j ∈ mandatory G ↔ ¬ Disconnects G (univ.erase j) := by
  exact CommonOutgroup.mandatory_test G j

theorem residual_colors :
    j ∈ colors (residual G) S ↔ j ∈ colors G S ∧ j ∉ mandatory G := by
  exact CommonOutgroup.residual_colors

theorem residual_avoidable (G : Graph V C) : Avoidable (residual G) := by
  exact CommonOutgroup.residual_avoidable G

theorem residual_cost (hs : Separates G S) :
    cost (residual G) S + (mandatory G).card = cost G S := by
  exact CommonOutgroup.residual_cost hs

theorem residual_transfer {T : Finset (Option V)} (hs : Separates G S)
    (ht : Separates G T) {m d : ℕ} (hmd : d ≤ m)
    (h : d * cost (residual G) S ≤ m * cost (residual G) T) :
    d * cost G S ≤ m * cost G T := by
  exact CommonOutgroup.residual_transfer hs ht hmd h

end

section

open scoped Classical
variable {V C : Type*} {a r : ℕ}

theorem node_inj : Function.Injective (node (V := V) (C := C) (a := a) (r := r)) := by
  exact CommonOutgroup.node_inj

theorem marker_ne_node (j : C) (i : Fin r) (x : Option V) :
    (marker j i : Leaf V C a r) ≠ node x := by
  exact CommonOutgroup.marker_ne_node j i x

theorem node_ne_anchor (x : Option V) (b : Fin a) :
    (node x : Leaf V C a r) ≠ anchor b := by
  exact CommonOutgroup.node_ne_anchor x b

end

section

open scoped Classical
variable {V C : Type*} {a r : ℕ}
variable [Fintype V] [Fintype C] {G : Graph V C} {H : Tree V C a r}

theorem demands_proper (G : Graph V C) (a r : ℕ) : Proper (demands G a r) := by
  exact CommonOutgroup.demands_proper G a r

end

section

open scoped Classical
variable {V C : Type*} {a r : ℕ} [Fintype V] [Fintype C]

theorem demands_sparse (G : Graph V C) (a r : ℕ)
    (hs : r * Fintype.card C * (Fintype.card V + 1) ^ 2 ≤ a) :
    (demands G a r).card ≤ 3 * a := by
  exact CommonOutgroup.demands_sparse G a r hs

theorem demands_cover (G : Graph V C) (a r : ℕ)
    (hv : ∀ u, ∃ j v, G.edge j u v) (hc : ∀ j, ∃ u v, G.edge j u v)
    (hr : 0 < r) (x : Leaf V C a r) :
    ∃ t ∈ demands G a r, x = t.1 ∨ x = t.2.1 ∨ x = t.2.2 := by
  exact CommonOutgroup.demands_cover G a r hv hc hr x

end

section

open scoped Classical
variable {V C : Type*} {a r : ℕ}
variable [Fintype V] [Fintype C]

theorem leaf_count (V C : Type*) [Fintype V] [Fintype C] (a r : ℕ) :
    Fintype.card (Leaf V C a r) = a + ordinary V C r := by
  exact CommonOutgroup.leaf_count V C a r

end

section

open scoped Classical
variable {V C : Type*} {a r : ℕ}
variable [Fintype V] [Fintype C] {G : Graph V C} {H : Tree V C a r}

theorem req_anchor (hf : demands G a r ⊆ shown H) (b : Fin a) :
    Displays H none (anchor b) (node (some G.terminal)) := by
  exact CommonOutgroup.req_anchor hf b

theorem req_edge (hf : demands G a r ⊆ shown H)
    {j : C} {u v : Option V} (he : G.edge j u v) (i : Fin r) :
    Displays H (node u) (node v) (marker j i) := by
  exact CommonOutgroup.req_edge hf he i

omit [Fintype C] in
theorem mem_extract {x : Option V} :
    x ∈ extract G H ↔ Displays H none (node x) (node (some G.terminal)) := by
  exact CommonOutgroup.mem_extract

theorem extract_separates (ha : 0 < a) (hf : demands G a r ⊆ shown H) :
    Separates G (extract G H) := by
  exact CommonOutgroup.extract_separates ha hf

theorem crossing_display (hh : IsTree H) (hf : demands G a r ⊆ shown H)
    {j : C} (hj : j ∈ colors G (extract G H)) (i : Fin r) (b d : Fin a) :
    Displays H (anchor b) (anchor d) (marker j i) := by
  exact CommonOutgroup.crossing_display hh hf hj i b d

theorem anchor_extra (G : Graph V C) (j : C) (i : Fin r) (b d : Fin a) :
    (anchor b, anchor d, marker j i) ∉ demands G a r := by
  exact CommonOutgroup.anchor_extra G j i b d

theorem cut_lower [DecidableEq (Triple (Parts V C a r))]
    {P : Finset (Triple (Parts V C a r))} (hP : Excludes P) (hh : IsTree H)
    (hf : demands G a r ⊆ shown H) :
    scale a r * cost G (extract G H) ≤ (shown H \ P).card := by
  exact CommonOutgroup.cut_lower hP hh hf

end

section

variable {V C : Type*} {a r q : ℕ}

theorem excludes_empty : Excludes (∅ : Finset (Triple (Parts V C a r))) := by
  exact CommonOutgroup.excludes_empty

theorem excludes_demands [Fintype V] [Fintype C] (G : Graph V C) (a r : ℕ) :
    Excludes (demands G a r) := by
  exact CommonOutgroup.excludes_demands G a r

end

section

variable {V C : Type*} {a r : ℕ}

theorem mem_block {x : Option V} {S : Finset (Option V)} :
    (node x : Leaf V C a r) ∈ block S ↔ x ∈ S := by
  exact CommonOutgroup.mem_block

theorem anchor_not_block (b : Fin a) (S : Finset (Option V)) :
    (anchor b : Leaf V C a r) ∉ block S := by
  exact CommonOutgroup.anchor_not_block b S

theorem marker_not_block (j : C) (i : Fin r) (S : Finset (Option V)) :
    (marker j i : Leaf V C a r) ∉ block S := by
  exact CommonOutgroup.marker_not_block j i S

theorem mem_core [Fintype C] {x : Option V} {S : Finset (Option V)} {G : Graph V C} :
    node x ∈ core G S a r ↔ x ∈ S := by
  exact CommonOutgroup.mem_core

theorem mem_anchor [Fintype C] (b : Fin a) (G : Graph V C) (S : Finset (Option V)) :
    anchor b ∈ core G S a r := by
  exact CommonOutgroup.mem_anchor b G S

theorem mem_marker [Fintype C] {j : C} {i : Fin r} {G : Graph V C}
    {S : Finset (Option V)} :
    marker j i ∈ core G S a r ↔ j ∉ colors G S := by
  exact CommonOutgroup.mem_marker

open scoped Classical in
theorem core_disjoint [Fintype C] [Fintype V]
    (G : Graph V C) (S : Finset (Option V)) :
    Disjoint (core G S a r) (block (univ \ S)) := by
  exact CommonOutgroup.core_disjoint G S

theorem fork_laminar [Fintype V] [DecidableEq V]
    (K P Q : Finset (Taxon V)) (hp : P ⊆ K) (hq : Disjoint K Q) :
    ∀ U ∈ ({univ, K ∪ Q, K, P, Q} : Hierarchy V),
      ∀ W ∈ ({univ, K ∪ Q, K, P, Q} : Hierarchy V),
      U ⊆ W ∨ W ⊆ U ∨ Disjoint U W := by
  exact CommonOutgroup.fork_laminar K P Q hp hq

end

section

variable {V C : Type*} {a r : ℕ}
variable [Fintype V] [Fintype C] {G : Graph V C} {S : Finset (Option V)}

theorem realize_tree (G : Graph V C) (S : Finset (Option V)) (a r : ℕ) :
    IsTree (realize G S a r) := by
  exact CommonOutgroup.realize_tree G S a r

omit [Fintype C] in
theorem display_filter {H : Hierarchy V} {x y z : Taxon V} (hne : x ≠ y)
    {U : Finset (Taxon V)} (hU : U ∈ H) (hx : x ∈ U) (hy : y ∈ U) (hz : z ∉ U) :
    (x,y,z) ∈ shown (H.filter (fun Y => 2 ≤ Y.card)) := by
  exact CommonOutgroup.display_filter hne hU hx hy hz

theorem realize_fits (hs : Separates G S) (a r : ℕ) :
    demands G a r ⊆ shown (realize G S a r) := by
  exact CommonOutgroup.realize_fits hs a r

end

section

variable {V C : Type*} [Fintype V] [Fintype C] {a r q : ℕ}

theorem compatible_demands (G : Graph V C) (a r : ℕ) :
    ∃ H, IsTree H ∧ demands G a r ⊆ shown H := by
  exact CommonOutgroup.compatible_demands G a r

end

section

variable {V C : Type*} {a r : ℕ}
variable [Fintype V] [Fintype C] {G : Graph V C} {S : Finset (Option V)}

open scoped Classical in
theorem anchor_region {x : Leaf V C a r} {U : Finset (Leaf V C a r)}
    (hU : U ∈ realize G S a r) (hx : x ∈ U) (ha : x ∈ anchors V C a r) :
    core G S a r ⊆ U := by
  exact CommonOutgroup.anchor_region hU hx ha

open scoped Classical in
theorem outside_core {z : Leaf V C a r} (hz : z ∉ core G S a r) :
    z ∈ block univ ∪ marks V a r (colors G S) := by
  exact CommonOutgroup.outside_core hz

end

section

variable {V C : Type*} {a r q : ℕ}
variable [Fintype V] [Fintype C] {G : Graph V C}

theorem excludes_forced (ha : Avoidable G) (a r : ℕ) :
    Excludes (forced (demands G a r)) := by
  exact CommonOutgroup.excludes_forced ha a r

end

section

open scoped Classical
variable {V C : Type*} {a r : ℕ}

theorem count_region [Fintype V] [DecidableEq V] (H : Hierarchy V) (A Z : Finset (Taxon V))
    (hzone : ∀ x y z, (x,y,z) ∈ shown H → (x ∈ A ∨ y ∈ A) → z ∉ A ∧ z ∈ Z) :
    (shown H).card ≤ A.card * (A.card - 1) * Z.card +
      3 * (univ \ A).card ^ 2 * Fintype.card (Taxon V) := by
  exact CommonOutgroup.count_region H A Z hzone

theorem anchor_count (V C : Type*) (a r : ℕ) : (anchors V C a r).card = a := by
  exact CommonOutgroup.anchor_count V C a r

end

section

open scoped Classical
variable {V C : Type*} {a r : ℕ}
variable [Fintype V] [Fintype C]

theorem outgroup_count (G : Graph V C) (S : Finset (Option V)) (a r : ℕ) :
    ((block univ ∪ marks V a r (colors G S)) : Finset (Leaf V C a r)).card ≤
      Fintype.card V + 1 + r * cost G S := by
  exact CommonOutgroup.outgroup_count G S a r

theorem residual_bound {b : ℕ} (ha : 6 * b ^ 2 + 2 ≤ a) :
    3 * b ^ 2 * (a + b) ≤ a * (a - 1) := by
  exact CommonOutgroup.residual_bound ha

theorem witness_upper (G : Graph V C) (S : Finset (Option V))
    (ha : 6 * (ordinary V C r) ^ 2 + 2 ≤ a) :
    (shown (realize G S a r)).card ≤
      a * (a - 1) * (Fintype.card V + 2) + scale a r * cost G S := by
  exact CommonOutgroup.witness_upper G S ha

end

section

variable {V C : Type*} {a r q : ℕ}
variable [Fintype V] [Fintype C] {G : Graph V C}

omit [Fintype V] [Fintype C] in
theorem scale_gap (v : ℕ) (hr : r = q * (v + 2)) (hq : 2 ≤ q)
    (ha : 2 ≤ a) : a * (a - 1) * (v + 2) < scale a r := by
  exact CommonOutgroup.scale_gap v hr hq ha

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
  exact CommonOutgroup.threshold G hP ha hr hq k

theorem transfer {H : Tree V C a r} {S : Finset (Option V)}
    (hP : Excludes P) (ha : 6 * (ordinary V C r) ^ 2 + 2 ≤ a)
    (hr : r = q * (Fintype.card V + 2)) (hq : 2 ≤ q)
    (hh : IsTree H) (hf : demands G a r ⊆ shown H)
    (hs : Separates G S) (hpos : 0 < cost G S) (m d : ℕ)
    (happrox : ∀ K, IsTree K → demands G a r ⊆ shown K →
      d * (shown H \ P).card ≤ m * (shown K \ P).card) :
    Separates G (extract G H) ∧
      d * q * cost G (extract G H) ≤ m * (q + 1) * cost G S := by
  exact CommonOutgroup.transfer hP ha hr hq hh hf hs hpos m d happrox

end

section

variable {V C : Type*} {a r q : ℕ}

theorem forced_iff [Fintype V] {R : Finset (Triple V)}
    {H : Hierarchy V} (hh : IsTree H) :
    forced R ⊆ shown H ↔ R ⊆ shown H := by
  exact CommonOutgroup.forced_iff hh

end

section

variable {V : Type*} [Fintype V] [DecidableEq V] {H : Hierarchy V}
    {x y z : Taxon V} {S : Finset (Taxon V)} {R : Finset (Triple V)}

theorem group_complement (hh : IsTree H) (hs : S ∈ H)
    (hsize : 2 ≤ (S \ relatives H S x).card) :
    IsTree (insert (S \ relatives H S x) H) := by
  exact CommonOutgroup.group_complement hh hs hsize

theorem resolve_other (hh : IsTree H) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (ht : (x,y,z) ∉ shown H) :
    ∃ K, IsTree K ∧ shown H ⊆ shown K ∧
      ((x,z,y) ∈ shown K ∨ (z,y,x) ∈ shown K) := by
  exact CommonOutgroup.resolve_other hh hxy hxz hyz ht

theorem probe_size (R : Finset (Triple V)) :
    (probes R).card ≤ Fintype.card (Taxon V) ^ 3 + 1 := by
  exact CommonOutgroup.probe_size R

theorem probe_sound (hh : IsTree H) (hf : R ⊆ shown H) :
    ∀ U ∈ probes R, IsTree U ∧ R ⊆ shown U := by
  exact CommonOutgroup.probe_sound hh hf

theorem probe_contains {t : Triple V} (hh : IsTree H) (hf : R ⊆ shown H)
    (ht : t ∈ shown H) :
    ∃ U ∈ probes R, t ∈ shown U := by
  exact CommonOutgroup.probe_contains hh hf ht

omit [DecidableEq V] in
theorem mem_shared {F : Finset (Hierarchy V)} {t : Triple V} :
    t ∈ shared F ↔ ∀ U ∈ F, t ∈ shown U := by
  exact CommonOutgroup.mem_shared

omit [DecidableEq V] in
theorem mem_forced {t : Triple V} :
    t ∈ forced R ↔ ∀ U, IsTree U → R ⊆ shown U → t ∈ shown U := by
  exact CommonOutgroup.mem_forced

theorem probe_intersection (hh : IsTree H) (hf : R ⊆ shown H) :
    shared (probes R) = forced R := by
  exact CommonOutgroup.probe_intersection hh hf

end

section

variable {V C : Type*} [Fintype V] [Fintype C] {a r q : ℕ}
variable [DecidableEq (Parts V C a r)] [DecidableEq (Triple (Parts V C a r))]

theorem consensus_family (G : Graph V C) (a r : ℕ) [DecidableEq (Parts V C a r)] :
    let R := demands (residual G) a r
    let F := probes R
    F.Nonempty ∧ (∀ U ∈ F, IsTree U) ∧
      Excludes (shared F) ∧ (∀ K, IsTree K → (shared F ⊆ shown K ↔ R ⊆ shown K)) := by
  exact CommonOutgroup.consensus_family G a r

omit [DecidableEq (Parts V C a r)] [DecidableEq (Triple (Parts V C a r))] in
theorem residual_extract (G : Graph V C) (H : Tree V C a r) :
    extract (residual G) H = extract G H := by
  exact CommonOutgroup.residual_extract G H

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
  exact CommonOutgroup.consensus_transfer G ha hr hq hh hs hpos hmd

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
  exact CommonOutgroup.score_eq_sorted H

theorem input_size_eq_sorted {V : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V) : inputSize G = sortedInputSize G := by
  exact CommonOutgroup.input_size_eq_sorted G

theorem fallback_display {V : Type*} [Fintype V] [DecidableEq V] {H : Hierarchy V} {x p y : V}
    (hxp : Displays H (some x) (some p) none)
    (hxy : ¬ Displays H (some x) (some y) none) :
    Displays H (some x) (some p) (some y) := by
  exact CommonOutgroup.fallback_display hxp hxy

theorem encodePair_injective {V : Type*} [Fintype V] [DecidableEq V] (H : Hierarchy V) (p : V → V) :
    Function.Injective (encodePair H p) := by
  exact CommonOutgroup.encodePair_injective H p

theorem common_outgroup_oriented_lower_bound {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hG : Covered G) (H : Hierarchy V) (hH : Fits G H) :
    Fintype.card V * (Fintype.card V - 1) ≤ orientedScore H := by
  exact CommonOutgroup.common_outgroup_oriented_lower_bound G hG H hH

theorem common_outgroup_optimum {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (hG : Covered G)
    (hV : 2 ≤ Fintype.card V) :
    IsTree (canonical (V := V)) ∧ Fits G (canonical (V := V)) ∧
    score (canonical (V := V)) = (Fintype.card V).choose 2 ∧
    ∀ H : Hierarchy V, Fits G H → score (canonical (V := V)) ≤ score H := by
  exact CommonOutgroup.common_outgroup_optimum G hG hV

theorem common_outgroup_extra_optimum {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (hG : Covered G)
    (H : Hierarchy V) (hH : Fits G H) :
    extraScore G (canonical (V := V)) = (Fintype.card V).choose 2 - inputSize G ∧
    extraScore G (canonical (V := V)) ≤ extraScore G H := by
  exact CommonOutgroup.common_outgroup_extra_optimum G hG H hH

theorem sparse_covered {s : ℕ} (hs : 2 ≤ s) : Covered (sparseGraph s) := by
  exact CommonOutgroup.sparse_covered hs

theorem dense_covered {s : ℕ} (hs : 2 ≤ s) : Covered (denseGraph s) := by
  exact CommonOutgroup.dense_covered hs

theorem dense_build {s : ℕ} (hs : 2 ≤ s) :
    buildHierarchy (denseGraph s) = separated s := by
  exact CommonOutgroup.dense_build hs

theorem sparse_build {s : ℕ} (hs : 2 ≤ s) :
    buildHierarchy (sparseGraph s) = separated s := by
  exact CommonOutgroup.sparse_build hs

theorem dense_build_score {s : ℕ} (hs : 2 ≤ s) :
    IsTree (buildHierarchy (denseGraph s)) ∧
    Fits (denseGraph s) (buildHierarchy (denseGraph s)) ∧
    score (buildHierarchy (denseGraph s)) = denseTotal s := by
  exact CommonOutgroup.dense_build_score hs

theorem sparse_build_score {s : ℕ} (hs : 2 ≤ s) :
    IsTree (buildHierarchy (sparseGraph s)) ∧
    Fits (sparseGraph s) (buildHierarchy (sparseGraph s)) ∧
    score (buildHierarchy (sparseGraph s)) = denseTotal s := by
  exact CommonOutgroup.sparse_build_score hs

theorem dense_input_size {s : ℕ} : inputSize (denseGraph s) = denseInput s := by
  exact CommonOutgroup.dense_input_size

theorem sparse_input_size {s : ℕ} (hs : 2 ≤ s) :
    inputSize (sparseGraph s) = sparseInput s := by
  exact CommonOutgroup.sparse_input_size hs

theorem dense_extra_scores {s : ℕ} (hs : 2 ≤ s) :
    extraScore (denseGraph s) (canonical (V := TwoBlocks s)) = s * s ∧
    extraScore (denseGraph s) (buildHierarchy (denseGraph s)) = s * s * (s - 1) := by
  exact CommonOutgroup.dense_extra_scores hs

theorem total_ratio_identity {s : ℕ} (hs : 2 ≤ s) :
    (denseTotal s : ℚ) / optimumTotal s =
      ((2 * s + 1 : ℕ) : ℚ) / 4 - 3 / (4 * ((2 * s - 1 : ℕ) : ℚ)) := by
  exact CommonOutgroup.total_ratio_identity hs

theorem dense_extra_unbounded (k : ℕ) :
    ∃ s : ℕ, 2 ≤ s ∧
      0 < extraScore (denseGraph s) (canonical (V := TwoBlocks s)) ∧
      k * extraScore (denseGraph s) (canonical (V := TwoBlocks s)) <
        extraScore (denseGraph s) (buildHierarchy (denseGraph s)) := by
  exact CommonOutgroup.dense_extra_unbounded k

theorem dense_consensus_input {s : ℕ} (t : Triple (TwoBlocks s)) :
    (OrientedDisplay (canonical (V := TwoBlocks s)) t ∧
      OrientedDisplay (separated s) t) ↔ InputDisplay (denseGraph s) t := by
  exact CommonOutgroup.dense_consensus_input t

theorem dense_consensus_feasible {s : ℕ} (H : Hierarchy (TwoBlocks s)) :
    (∀ t, OrientedDisplay (canonical (V := TwoBlocks s)) t →
      OrientedDisplay (separated s) t → OrientedDisplay H t) ↔
      Fits (denseGraph s) H := by
  exact CommonOutgroup.dense_consensus_feasible H

theorem two_tree_consensus_optimum {s : ℕ} (hs : 2 ≤ s) :
    IsTree (canonical (V := TwoBlocks s)) ∧ IsTree (separated s) ∧
    ∀ H : Hierarchy (TwoBlocks s),
      (∀ t, OrientedDisplay (canonical (V := TwoBlocks s)) t →
        OrientedDisplay (separated s) t → OrientedDisplay H t) →
      score (canonical (V := TwoBlocks s)) ≤ score H := by
  exact CommonOutgroup.two_tree_consensus_optimum hs

theorem sparse_total_unbounded (k : ℕ) :
    ∃ s : ℕ, 2 ≤ s ∧ inputSize (sparseGraph s) = 2 * (s - 1) ∧
      k * score (canonical (V := TwoBlocks s)) <
        score (buildHierarchy (sparseGraph s)) := by
  exact CommonOutgroup.sparse_total_unbounded k

end

end CommonOutgroupChallenge
