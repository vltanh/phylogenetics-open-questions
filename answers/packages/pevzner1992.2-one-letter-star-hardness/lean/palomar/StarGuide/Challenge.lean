module

public import StarGuide.Structures

@[expose] public section
namespace StarGuideChallenge

open Finset StarGuide

section

open scoped Classical
variable {σ : Type} {δ : Option σ → Option σ → ℤ} {t r : ℕ}

theorem weight_outside (b : Fin t) :
    communicationWeight t r =
      ((univ.filter fun v : Vertex t r => v.1 ≠ b).card : ℤ) + 1 := by
  sorry

end

section

theorem sum_offdiag_const {r : ℕ} (i : Fin r) (c : ℤ) :
    (∑ j : Fin r, if i = j then 0 else c) = ((r : ℤ) - 1) * c := by
  sorry

theorem total_offdiag_const (t r : ℕ) (c : ℤ) :
    (∑ _b : Fin t, ∑ i : Fin r, ∑ j : Fin r, if i = j then 0 else c) =
      leafPairCount t r * c := by
  sorry

theorem endpoint_incidence {t r : ℕ} (f : Vertex t r → ℤ) :
    (∑ b : Fin t, ∑ i : Fin r, ∑ j : Fin r,
      if i = j then 0 else f (b, i) + f (b, j)) =
        2 * ((r : ℤ) - 1) * ∑ v : Vertex t r, f v := by
  sorry

theorem guide_distinct {t r : ℕ} (p : Guide t r) (v : Vertex t r) :
    p none ≠ p (some v) := by
  sorry

theorem leaf_distinct {t r : ℕ} (p : Guide t r) (b : Fin t) {i j : Fin r} (hne : i ≠ j) :
    p (some (b, i)) ≠ p (some (b, j)) := by
  sorry

theorem hub_indicator_total {t r : ℕ} (p : Guide t r) :
    hubIndicator (p none) + (∑ v : Vertex t r, hubIndicator (p (some v))) = 1 := by
  sorry

theorem hub_leaf_count {t r : ℕ} (p : Guide t r) (hp : p none ≠ none) :
    (∑ v : Vertex t r, hubIndicator (p (some v))) = 1 := by
  sorry

theorem fixed_hub_some {t r : ℕ} (p : Guide t r) (hp : p none = none) (v : Vertex t r) :
    ∃ w, p (some v) = some w := by
  sorry

theorem fixed_hub_optionCongr {t r : ℕ} (p : Guide t r) (hp : p none = none) :
    p = hubGuide p.removeNone := by
  sorry

theorem parameter_bounds {t r : ℕ} (ht : 2 ≤ t) (hr : 3 ≤ r) :
    0 < leafCount t r ∧ 0 ≤ communicationWeight t r ∧
      leafPairCount t r < 2 * leafCount t r * (leafCount t r - (r : ℤ)) := by
  sorry

end

section

open scoped Classical
variable {t r n : ℕ}

theorem positive_weight (ht : 2 ≤ t) (hr : 3 ≤ r) : 0 < communicationWeight t r := by
  sorry

end

section

theorem guideScore_mono {t r : ℕ} (p : Guide t r) {u v : Node t r → Node t r → ℤ}
    (hweight : 0 ≤ communicationWeight t r) (h : ∀ x y, u x y ≤ v x y) :
    guideScore p u ≤ guideScore p v := by
  sorry

theorem within_nonneg {t r : ℕ} (p : Guide t r) {w : Node t r → Node t r → ℤ}
    (hw : ∀ x y, 0 ≤ w x y) : 0 ≤ withinSum p w := by
  sorry

theorem within_mono {t r : ℕ} (p : Guide t r) {u v : Node t r → Node t r → ℤ}
    (h : ∀ x y, u x y ≤ v x y) : withinSum p u ≤ withinSum p v := by
  sorry

end

section

open scoped Classical
variable {t r n : ℕ}

theorem strict_spoke (p : Guide t r) (hc : 0 < communicationWeight t r)
    {f g : Node t r → Node t r → ℤ} (h : ∀ x y, f x y ≤ g x y)
    (v : Vertex t r) (hv : f (p none) (p (some v)) < g (p none) (p (some v))) :
    guideScore p f < guideScore p g := by
  sorry

end

section

theorem missing_nonneg {t r : ℕ} (G : Graph t r) (x y : Node t r) : 0 ≤ missing G x y := by
  sorry

theorem missing_le_one {t r : ℕ} (G : Graph t r) (x y : Node t r) : missing G x y ≤ 1 := by
  sorry

theorem bad_count_bounds {t r : ℕ} (G : Graph t r) (p : Guide t r) :
    0 ≤ badCount G p ∧ badCount G p ≤ leafPairCount t r := by
  sorry

theorem bad_term_le {t r : ℕ} (G : Graph t r) (p : Guide t r)
    (b : Fin t) (i j : Fin r) :
    (if i = j then 0 else missing G (p (some (b, i))) (p (some (b, j)))) ≤ badCount G p := by
  sorry

theorem zero_bad_iff_clique_partition {t r : ℕ} (G : Graph t r)
    (s : Equiv.Perm (Vertex t r)) :
    badCount G (hubGuide s) = 0 ↔ IsCliquePartition G s := by
  sorry

end

section

open scoped Classical
variable {X J : Type} {r : ℕ}

theorem mem_selected [Fintype X] {f : X → Prop} {x : X} :
    x ∈ selected f ↔ f x := by
  sorry

theorem mem_fiber [Fintype X] {f : X → J} {x : X} {j : J} :
    x ∈ fiber f j ↔ f x = j := by
  sorry

theorem count_eq [Fintype X] (p : X → Prop) :
    (selected p).card = ∑ x, mark (p x) := by
  sorry

theorem count_and (p q : Prop) :
    mark (p ∧ q) = mark p * mark q := by
  sorry

theorem mark_eq [DecidableEq X] (x y : X) :
    mark (x = y) = if x = y then 1 else 0 := by
  sorry

theorem mark_false :
    mark False = 0 := by
  sorry

theorem pad_iff (a : X → J → Prop) (hr : 3 ≤ r) :
    exactCover (pad r a) ↔ exactCover a := by
  sorry

theorem pad_uniform [Fintype X] [Fintype J] {a : X → J → Prop} (ha : regularTriples a)
    (hr : 3 ≤ r) : uniformCover r (pad r a) := by
  sorry

end

section

open scoped Classical
variable {X J : Type} [Fintype X] [Fintype J] {r : ℕ}

theorem regular_size {a : X → J → Prop} (ha : regularTriples a) :
    Fintype.card J = Fintype.card X := by
  sorry

end

section

open scoped Classical
variable {X J : Type} {r : ℕ}

theorem prefix_count {k n : ℕ} (h : k ≤ n) :
    (∑ i : Fin n, mark (i.val < k)) = k := by
  sorry

theorem extended_left [Fintype X] [Fintype J] {a : X → J → Prop}
    (ha : uniformCover r a) (hr : 3 ≤ r) (x : X) :
    (selected (extend r a x)).card = r + 1 := by
  sorry

theorem extended_right [Fintype X] [Fintype J] {a : X → J → Prop}
    (ha : uniformCover r a) (j : J) :
    (selected fun x => extend r a x (.inl j)).card = r := by
  sorry

theorem extended_private [Fintype X] [Fintype J] (a : X → J → Prop)
    (y : X) (i : Fin (r + 1)) :
    (selected fun x => extend r a x (.inr (y,i))).card ≤ 1 := by
  sorry

theorem represent_exists [Fintype X] [Fintype J] {b : X → J → Prop}
    (ha : ∀ x, (selected (b x)).card = r + 1) {t : ℕ}
    (ht : t * r = Fintype.card X * (r + 1)) :
    ∃ P : Board X J t r, represents P b := by
  sorry

end

section

open scoped Classical
variable {X J : Type} {r : ℕ}
variable {t : ℕ}

theorem left_count [Fintype J] {b : X → J → Prop} {P : Board X J t r}
    (hb : represents P b) (x : X) :
    (fiber P.left x).card = (selected (b x)).card := by
  sorry

theorem right_count [Fintype X] {b : X → J → Prop} {P : Board X J t r}
    (hb : represents P b) (j : J) :
    (fiber P.right j).card = (selected fun x => b x j).card := by
  sorry

theorem extended_balanced [Fintype X] [Fintype J] {a : X → J → Prop}
    (ha : uniformCover r a) (hr : 3 ≤ r) {P : Board X (Ends r X J) t r}
    (hb : represents P (extend r a)) : balanced P := by
  sorry

theorem extended_cover_iff [Fintype X] [Fintype J] {a : X → J → Prop}
    (ha : uniformCover r a) (hr : 3 ≤ r) {P : Board X (Ends r X J) t r}
    (hb : represents P (extend r a)) : rightCover P ↔ exactCover a := by
  sorry

end

section

open scoped Classical
variable {X J : Type} {t r : ℕ}

theorem partition_factor [Fintype X] {G : Graph t r} (hr : 0 < r)
    (rows : X → Finset (Vertex t r)) (hsize : ∀ x, (rows x).card = r)
    (hu : ∀ v, ∃! x, v ∈ rows x)
    (hc : ∀ x, ∀ u ∈ rows x, ∀ v ∈ rows x, u ≠ v → G.adj u v = true) :
    HasCliqueFactor G := by
  sorry

theorem owner_count (s : Equiv.Perm (Vertex t r)) (b : Fin t) :
    (fiber (owner s) b).card = r := by
  sorry

theorem factor_touch {P : Board X J t r} {s : Equiv.Perm (Vertex t r)}
    (hc : IsCliquePartition (lineGraph P) s) (b : Fin t)
    {u v : Vertex t r} (hu : u ∈ fiber (owner s) b) (hv : v ∈ fiber (owner s) b) :
    touch P u v := by
  sorry

theorem star_block {P : Board X J t r} {s : Equiv.Perm (Vertex t r)}
    (hc : IsCliquePartition (lineGraph P) s) (v : Vertex t r) :
    fiber (owner s) (owner s v) ⊆ fiber P.left (P.left v) ∨
      fiber (owner s) (owner s v) ⊆ fiber P.right (P.right v) := by
  sorry

theorem left_reservation {P : Board X J t r} {s : Equiv.Perm (Vertex t r)}
    (hb : balanced P) (hr : 3 ≤ r) (hc : IsCliquePartition (lineGraph P) s) (x : X) :
    ∃ b, fiber (owner s) b ⊆ fiber P.left x ∧
      (fiber P.left x \ fiber (owner s) b).card = 1 := by
  sorry

theorem residual_iff {P : Board X J t r} {s : Equiv.Perm (Vertex t r)}
    (hb : balanced P) (hr : 3 ≤ r) (hc : IsCliquePartition (lineGraph P) s)
    {x : X} {b : Fin t} (hl : fiber (owner s) b ⊆ fiber P.left x)
    (hres : (fiber P.left x \ fiber (owner s) b).card = 1)
    {v : Vertex t r} (hv : P.left v = x) :
    wholeRight P s (P.right v) ↔ v ∉ fiber (owner s) b := by
  sorry

theorem right_of_factor {P : Board X J t r} (hb : balanced P)
    (hr : 3 ≤ r) (hf : HasCliqueFactor (lineGraph P)) : rightCover P := by
  sorry

theorem row_count {P : Board X J t r} (hb : balanced P) {take : J → Prop}
    (hs : ∀ j, take j → (fiber P.right j).card = r)
    (hu : ∀ x, ∃! v, P.left v = x ∧ take (P.right v))
    (z : X ⊕ {j // take j}) : (rowsFor P take z).card = r := by
  sorry

theorem row_unique (P : Board X J t r) (take : J → Prop) (v : Vertex t r) :
    ∃! z, v ∈ rowsFor P take z := by
  sorry

theorem line_factor_iff [Fintype X] [Fintype J] {P : Board X J t r}
    (hb : balanced P) (hr : 3 ≤ r) : HasCliqueFactor (lineGraph P) ↔ rightCover P := by
  sorry

theorem many_misses {P : Board X J t r} (hb : balanced P)
    (u : Vertex t r) : t * r ≤ (misses (lineGraph P) u).card + 2 * r := by
  sorry

theorem line_sparse {P : Board X J t r} (hb : balanced P) (ht : 3 ≤ t) :
    sparse (lineGraph P) := by
  sorry

end

section

open scoped Classical
variable {X J : Type} [Fintype X] [Fintype J] {r : ℕ}

theorem total_edges (r : ℕ) (X J : Type) [Fintype X] [Fintype J] :
    blockCount r X J * r = Fintype.card (Layers r X J) * (r + 1) := by
  sorry

theorem bit_width {a : X → J → Prop} (ha : regularTriples a) (hr : 3 ≤ r) :
    2 * slots r X J ≤ 3 * (blockCount r X J * r) := by
  sorry

theorem many_blocks [Nonempty X] (hr : 3 ≤ r) :
    3 ≤ blockCount r X J := by
  sorry

theorem instance_exists {a : X → J → Prop} (ha : regularTriples a) (hr : 3 ≤ r) :
    ∃ P : Instance r X J, represents P (extend r (pad r a)) := by
  sorry

end

section

open scoped Classical
variable {X J : Type} {t r n : ℕ} {P : Board X J t r} {x : X} {j : J}

theorem root_exists [Nonempty X] [Fintype X] [Fintype J] {a : X → J → Prop}
    (ha : regularTriples a) (hr : 3 ≤ r) {Q : Instance r X J}
    (hq : represents Q (extend r (pad r a))) :
    ∃ y k, rootEdge Q y k := by
  sorry

end

section

open scoped Classical
variable {X : Type} {n d : ℕ} (A : Placement X n) (w : Words X n) (x y : X)

theorem occupied_size :
    (occupied A x).card = n := by
  sorry

theorem hits_size :
    (hits A w x).card = (w x).card := by
  sorry

theorem hits_occupied :
    hits A w x ⊆ occupied A x := by
  sorry

theorem bit_one (i : Fin A.width) :
    bit A w x i = some true ↔ i ∈ hits A w x := by
  sorry

theorem bit_gap (i : Fin A.width) :
    bit A w x i = none ↔ i ∉ occupied A x := by
  sorry

theorem unit_eq_sum :
    unitCost A w x y = ∑ i, if bit A w x i = bit A w y i then 0 else 1 := by
  sorry

theorem diff_lower (u v : Finset (Fin A.width))
    (h : ∀ i, bit A w x i = bit A w y i → (i ∈ u ↔ i ∈ v)) :
    (u \ v).card + (v \ u).card ≤ (mismatches A w x y).card := by
  sorry

theorem gap_lower :
    2 * (occupied A x \ occupied A y).card ≤ (mismatches A w x y).card := by
  sorry

theorem hit_lower :
    (hits A w x \ hits A w y).card + (hits A w y \ hits A w x).card ≤
      (mismatches A w x y).card := by
  sorry

theorem before_count (i : Fin n) :
    ((occupied A x).filter (fun j => j < A.col x i)).card = i.val := by
  sorry

theorem shift_count {i j : Fin n} (h : A.col x i = A.col y j) :
    j.val ≤ (occupied A y \ occupied A x).card + i.val := by
  sorry

theorem equal_columns (h : occupied A x = occupied A y) :
    A.col x = A.col y := by
  sorry

theorem small_shift (hw : apart d w) (hg : (occupied A x \ occupied A y).card < d)
    {i j : Fin n} (hi : i ∈ w x) (hj : j ∈ w y) (he : A.col x i = A.col y j) :
    i = j := by
  sorry

theorem hit_inter (hw : apart d w) (hg : (occupied A x \ occupied A y).card < d) :
    (hits A w x ∩ hits A w y).card ≤ (w x ∩ w y).card := by
  sorry

theorem ham_formula :
    ham w x y = (↑(w x).card : ℤ) + (w y).card - 2 * (w x ∩ w y).card := by
  sorry

end

section

open scoped Classical
variable {X J : Type} {t r n : ℕ} {P : Board X J t r} {x : X} {j : J}

theorem ham_symm (w : Words X n) (u v : X) : ham w u v = ham w v u := by
  sorry

end

section

open scoped Classical
variable {X : Type} {n d : ℕ} (A : Placement X n) (w : Words X n) (x y : X)

theorem aligned_lower (hw : apart d w) :
    ham w x y ≤ unitCost A w x y := by
  sorry

theorem ungapped_eq (h : A.col x = A.col y) :
    unitCost A w x y = ham w x y := by
  sorry

theorem packed_eq :
    unitCost (packed X n) w x y = ham w x y := by
  sorry

end

section

open scoped Classical
variable {t r n : ℕ}

theorem bit_lower (ht : 2 ≤ t) (hr : 3 ≤ r) (p : Guide t r)
    (A : Placement (Node t r) n) {w : Words (Node t r) n} {d : ℕ} (hw : apart d w) :
    guideScore p (ham w) ≤ bitScore p A w := by
  sorry

theorem unshifted_score (p : Guide t r) (A : Placement (Node t r) n)
    (w : Words (Node t r) n) (h : ∀ x, A.col x = A.col none) :
    bitScore p A w = guideScore p (ham w) := by
  sorry

end

section

open scoped Classical
variable {X : Type} {t r n d : ℕ}

theorem ordinary_min [Fintype X] {w : Words X n} (hw : apart d w)
    (A : Placement X n) :
    ordinary (packed X n) w ≤ ordinary A w := by
  sorry

end

section

open scoped Classical
variable {X : Type} {n d : ℕ} (A : Placement X n) (w : Words X n) (x y : X)

theorem zero_stem (h : w x = ∅) (hm : unitCost A w x y ≤ ham w x y) :
    A.col x = A.col y := by
  sorry

end

section

open scoped Classical
variable {X : Type} {t r n d : ℕ}

theorem ordinary_rigidity [Fintype X] {w : Words X n} (hw : apart d w)
    (x : X) (hx : w x = ∅) (A : Placement X n) :
    ordinary A w ≤ ordinary (packed X n) w ↔ ∀ y, A.col x = A.col y := by
  sorry

end

section

open scoped Classical
variable {t r n : ℕ}

theorem best_zero_ungapped (ht : 2 ≤ t) (hr : 3 ≤ r) (p : Guide t r)
    (A : Placement (Node t r) n) {w : Words (Node t r) n}
    {d : ℕ} (hw : apart d w) (hz : w (p none) = ∅) (h : bestBits p A w) :
    ∀ x, A.col x = A.col (p none) := by
  sorry

end

section

open scoped Classical
variable {X : Type} {t r n d : ℕ}

theorem light_apart {w : Words X n} (hw : distinctLight w) : apart 1 w := by
  sorry

theorem light_distance {w : Words X n} (hw : distinctLight w) {x y : X} (h : x ≠ y) :
    ham w x y = (↑(w x).card : ℤ) + (w y).card := by
  sorry

theorem light_identity {w : Words (Node t r) n} (hw : distinctLight w) (p : Guide t r) :
    guideScore p (ham w) = lightScore p w := by
  sorry

theorem light_optimal {w : Words (Node t r) n} (hw : distinctLight w)
    (ht : 2 ≤ t) (hr : 3 ≤ r) (p : Guide t r) :
    (∃ A, bestBits p A w) ↔ ∀ x, (w (p none)).card ≤ (w x).card := by
  sorry

end

section

open scoped Classical
variable {X J : Type} {t r n : ℕ}

theorem place_inj (e : X ⊕ J ≃ Fin n) : Function.Injective (place e) := by
  sorry

theorem cross_ne (e : X ⊕ J ≃ Fin n) (x : X) (j : J) :
    place e (.inl x) ≠ place e (.inr j) := by
  sorry

theorem weight_two (P : Board X J t r) (e : X ⊕ J ≃ Fin n) (v : Vertex t r) :
    (encode P e (some v)).card = 2 := by
  sorry

theorem encode_even (P : Board X J t r) (e : X ⊕ J ≃ Fin n) (x : Node t r)
    {i : Fin (2 * n)} (hi : i ∈ encode P e x) : ∃ k, i.val = 2 * k := by
  sorry

theorem encode_apart (P : Board X J t r) (e : X ⊕ J ≃ Fin n) :
    apart 2 (encode P e) := by
  sorry

theorem pair_inter (e : X ⊕ J ≃ Fin n) (x y : X) (i j : J) :
    ({place e (.inl x),place e (.inr i)} ∩
      {place e (.inl y),place e (.inr j)} : Finset _).card =
      mark (x = y) + mark (i = j) := by
  sorry

theorem encode_common (P : Board X J t r) (e : X ⊕ J ≃ Fin n)
    {v w : Vertex t r} (h : v ≠ w) :
    (encode P e (some v) ∩ encode P e (some w)).card =
      if touch P v w then 1 else 0 := by
  sorry

theorem ham_encode (P : Board X J t r) (e : X ⊕ J ≃ Fin n) :
    ham (encode P e) = binaryDistance (lineGraph P) := by
  sorry

theorem encode_distinct (P : Board X J t r) (e : X ⊕ J ≃ Fin n) :
    Function.Injective (encode P e) := by
  sorry

theorem coordinate_bound {P : Board X J t r} (hb : balanced P) (e : X ⊕ J ≃ Fin n)
    (i : Fin (2 * n)) :
    (selected fun x => i ∈ encode P e x).card ≤ r + 1 := by
  sorry

end

section

open scoped Classical
variable {t r n : ℕ}

theorem binary_within (G : Graph t r) (p : Guide t r) :
    withinSum p (binaryDistance G) = 2 * leafPairCount t r + 2 * badCount G p := by
  sorry

theorem binary_spokes (G : Graph t r) (p : Guide t r) :
    spokeSum p (binaryDistance G) =
      2 * leafCount t r + 2 * ∑ x : Node t r, missing G (p none) x := by
  sorry

theorem binary_hub (G : Graph t r) (s : Equiv.Perm (Vertex t r)) :
    guideScore (hubGuide s) (binaryDistance G) =
      binaryBase t r + 2 * badCount G (hubGuide s) := by
  sorry

theorem count_misses (G : Graph t r) (u : Vertex t r) :
    ∑ x : Node t r, missing G (some u) x = ((misses G u).card : ℤ) := by
  sorry

theorem binary_gap (ht : 2 ≤ t) (hr : 3 ≤ r) :
    2 * leafPairCount t r < 4 * communicationWeight t r * r := by
  sorry

theorem binary_center {G : Graph t r} (ht : 2 ≤ t) (hr : 3 ≤ r)
    (hs : sparse G) (s : Equiv.Perm (Vertex t r)) (p : Guide t r) (hp : p none ≠ none) :
    guideScore (hubGuide s) (binaryDistance G) < guideScore p (binaryDistance G) := by
  sorry

end

section

open scoped Classical
variable {t r n : ℕ}
variable {X J : Type}

theorem normalize_binary {P : Board X J t r} (hb : balanced P) (ht : 3 ≤ t) (hr : 3 ≤ r)
    (e : X ⊕ J ≃ Fin n) (p : Guide t r) (A : Placement (Node t r) (2 * n)) :
    ∃ s : Equiv.Perm (Vertex t r), binaryBase t r + 2 * badCount (lineGraph P) (hubGuide s) ≤
      bitScore p A (encode P e) := by
  sorry

theorem binary_threshold {P : Board X J t r} (hb : balanced P) (ht : 3 ≤ t) (hr : 3 ≤ r)
    (e : X ⊕ J ≃ Fin n) (z : ℤ) :
    (∃ p : Guide t r, ∃ A : Placement (Node t r) (2 * n),
      bitScore p A (encode P e) ≤ binaryBase t r + 2 * z) ↔
      ∃ s : Equiv.Perm (Vertex t r), badCount (lineGraph P) (hubGuide s) ≤ z := by
  sorry

theorem best_binary_iff {P : Board X J t r} (hb : balanced P) (ht : 3 ≤ t) (hr : 3 ≤ r)
    (e : X ⊕ J ≃ Fin n) (p : Guide t r) (A : Placement (Node t r) (2 * n)) :
    bestBits p A (encode P e) ↔
      p none = none ∧ (∀ x, A.col x = A.col none) ∧
      ∀ s : Equiv.Perm (Vertex t r),
        badCount (lineGraph P) p ≤ badCount (lineGraph P) (hubGuide s) := by
  sorry

theorem binary_exists {P : Board X J t r} (hb : balanced P) (ht : 3 ≤ t) (hr : 3 ≤ r)
    (e : X ⊕ J ≃ Fin n) :
    ∃ s : Equiv.Perm (Vertex t r), bestBits (hubGuide s) (packed _ _) (encode P e) := by
  sorry

theorem binary_factor {P : Board X J t r} (hb : balanced P) (ht : 3 ≤ t) (hr : 3 ≤ r)
    (e : X ⊕ J ≃ Fin n) :
    (∃ p : Guide t r, ∃ A : Placement (Node t r) (2 * n),
      bitScore p A (encode P e) ≤ binaryBase t r) ↔ HasCliqueFactor (lineGraph P) := by
  sorry

end

section

open scoped Classical
variable {X J : Type} [Fintype X] [Fintype J] {r : ℕ}

theorem exact_binary [Nonempty X] {a : X → J → Prop} (ha : regularTriples a)
    (hr : 3 ≤ r) {P : Instance r X J} (hp : represents P (extend r (pad r a)))
    (e : Layers r X J ⊕ Ends r (Layers r X J) (Sets r J) ≃ Fin (slots r X J)) :
    (∃ p A, bitScore p A (encode P e) ≤ binaryBase (blockCount r X J) r) ↔ exactCover a := by
  sorry

end

section

open scoped Classical
variable {X J : Type} {t r n : ℕ} {P : Board X J t r} {x : X} {j : J}

theorem anchored_weight (P : Board X J t r) (e : X ⊕ J ≃ Fin n) (x : X) (j : J)
    (u : Node t r) : (anchored P e x j u).card = 2 := by
  sorry

theorem anchored_apart (P : Board X J t r) (e : X ⊕ J ≃ Fin n) (x : X) (j : J) :
    apart 2 (anchored P e x j) := by
  sorry

theorem anchored_coordinate (hb : balanced P) (e : X ⊕ J ≃ Fin n) (x : X) (j : J)
    (i : Fin (2 * n)) :
    (selected fun u => i ∈ anchored P e x j u).card ≤ r + 2 := by
  sorry

theorem root_distance (P : Board X J t r) (e : X ⊕ J ≃ Fin n) (x : X) (j : J)
    (v : Vertex t r) :
    ham (anchored P e x j) none (some v) =
      4 - 2 * ((mark (P.left v = x) : ℤ) + mark (P.right v = j)) := by
  sorry

theorem leaf_distance (P : Board X J t r) (e : X ⊕ J ≃ Fin n) (x : X) (j : J)
    (u v : Vertex t r) :
    ham (anchored P e x j) (some u) (some v) = binaryDistance (lineGraph P) (some u) (some v) := by
  sorry

theorem root_bounds (he : rootEdge P x j) (e : X ⊕ J ≃ Fin n) (v : Vertex t r) :
    2 ≤ ham (anchored P e x j) none (some v) ∧ ham (anchored P e x j) none (some v) ≤ 4 := by
  sorry

theorem anchored_bounds (he : rootEdge P x j) (e : X ⊕ J ≃ Fin n)
    {u v : Node t r} (hu : u ≠ v) :
    2 ≤ ham (anchored P e x j) u v ∧ ham (anchored P e x j) u v ≤ 4 := by
  sorry

theorem anchored_distinct (he : rootEdge P x j) (e : X ⊕ J ≃ Fin n) :
    Function.Injective (anchored P e x j) := by
  sorry

theorem root_spokes (hb : balanced P) (he : rootEdge P x j) (e : X ⊕ J ≃ Fin n)
    (s : Equiv.Perm (Vertex t r)) :
    spokeSum (hubGuide s) (ham (anchored P e x j)) =
      4 * leafCount t r - 2 * (2 * (r : ℤ) + 1) := by
  sorry

theorem other_spokes (hb : balanced P) (he : rootEdge P x j) (e : X ⊕ J ≃ Fin n)
    (p : Guide t r) (hp : p none ≠ none) :
    4 * leafCount t r - 2 * (2 * (r : ℤ) + 1) + 2 ≤ spokeSum p (ham (anchored P e x j)) := by
  sorry

theorem root_score (hb : balanced P) (he : rootEdge P x j) (e : X ⊕ J ≃ Fin n)
    (s : Equiv.Perm (Vertex t r)) :
    guideScore (hubGuide s) (ham (anchored P e x j)) =
      rootBase t r + 2 * badCount (lineGraph P) (hubGuide s) := by
  sorry

theorem swap_center (p : Guide t r) : (zeroSwap p) none = none := by
  sorry

theorem swap_leaf (p : Guide t r) {u : Vertex t r} (h : p (some u) ≠ none) :
    (zeroSwap p) (some u) = p (some u) := by
  sorry

theorem swap_within {f : Node t r → Node t r → ℤ}
    (hf : ∀ {u v}, u ≠ v → 2 ≤ f u v ∧ f u v ≤ 4)
    (p : Guide t r) (hp : p none ≠ none) :
    withinSum (zeroSwap p) f ≤ withinSum p f + 4 * ((r : ℤ) - 1) := by
  sorry

theorem swap_improves (hb : balanced P) (he : rootEdge P x j) (e : X ⊕ J ≃ Fin n)
    (ht : 2 ≤ t) (hr : 3 ≤ r) (p : Guide t r) (hp : p none ≠ none) :
    guideScore (zeroSwap p) (ham (anchored P e x j)) <
      guideScore p (ham (anchored P e x j)) := by
  sorry

theorem root_normalize (hb : balanced P) (he : rootEdge P x j) (e : X ⊕ J ≃ Fin n)
    (ht : 2 ≤ t) (hr : 3 ≤ r) (p : Guide t r) :
    ∃ s : Equiv.Perm (Vertex t r), rootBase t r + 2 * badCount (lineGraph P) (hubGuide s) ≤
      guideScore p (ham (anchored P e x j)) := by
  sorry

theorem best_root (hb : balanced P) (he : rootEdge P x j) (e : X ⊕ J ≃ Fin n)
    (ht : 2 ≤ t) (hr : 3 ≤ r) {p : Guide t r} {A : Placement (Node t r) (2 * n)}
    (ho : bestBits p A (anchored P e x j)) : p none = none := by
  sorry

theorem root_threshold (hb : balanced P) (he : rootEdge P x j) (e : X ⊕ J ≃ Fin n)
    (ht : 2 ≤ t) (hr : 3 ≤ r) (z : ℤ) :
    (∃ p A, bitScore p A (anchored P e x j) ≤ rootBase t r + 2 * z) ↔
      ∃ s : Equiv.Perm (Vertex t r), badCount (lineGraph P) (hubGuide s) ≤ z := by
  sorry

theorem exact_anchored [Nonempty X] [Fintype X] [Fintype J] {a : X → J → Prop}
    (ha : regularTriples a) (hr : 3 ≤ r) {Q : Instance r X J}
    (hq : represents Q (extend r (pad r a))) {y k} (he : rootEdge Q y k)
    (e : Layers r X J ⊕ Ends r (Layers r X J) (Sets r J) ≃ Fin (slots r X J)) :
    (∃ p A, bitScore p A (anchored Q e y k) ≤ rootBase (blockCount r X J) r) ↔
      exactCover a := by
  sorry

theorem optimal_guide_iff (hb : balanced P) (he : rootEdge P x j) (e : X ⊕ J ≃ Fin n)
    (ht : 2 ≤ t) (hr : 3 ≤ r) (p : Guide t r) :
    (∃ A, bestBits p A (anchored P e x j)) ↔ p none = none ∧
      ∀ s : Equiv.Perm (Vertex t r),
        badCount (lineGraph P) p ≤ badCount (lineGraph P) (hubGuide s) := by
  sorry

end

section

theorem missing_symm {t r : ℕ} (G : Graph t r) (x y : Node t r) :
    missing G x y = missing G y x := by
  sorry

theorem letter_self {t r : ℕ} (D : ℤ) (G : Graph t r) (x : Node t r) :
    letterDistance D G x x = 0 := by
  sorry

theorem letter_symm {t r : ℕ} (D : ℤ) (G : Graph t r) (x y : Node t r) :
    letterDistance D G x y = letterDistance D G y x := by
  sorry

theorem letter_bounds {t r : ℕ} (D : ℤ) (G : Graph t r) {x y : Node t r} (hne : x ≠ y) :
    D ≤ letterDistance D G x y ∧ letterDistance D G x y ≤ D + 2 := by
  sorry

theorem letter_le_twice {t r : ℕ} {D : ℤ} (G : Graph t r) (hD : 2 ≤ D)
    (x y : Node t r) : letterDistance D G x y ≤ 2 * D := by
  sorry

theorem symbol_self {t r : ℕ} (D : ℤ) (G : Graph t r) (x : Symbol t r) :
    symbolDistance D G x x = 0 := by
  sorry

theorem symbol_symm {t r : ℕ} (D : ℤ) (G : Graph t r) (x y : Symbol t r) :
    symbolDistance D G x y = symbolDistance D G y x := by
  sorry

theorem symbol_bounds {t r : ℕ} (D : ℤ) (G : Graph t r) {x y : Symbol t r} (hne : x ≠ y) :
    D ≤ symbolDistance D G x y ∧ symbolDistance D G x y ≤ D + 2 := by
  sorry

theorem scoring_is_metric {t r : ℕ} {D : ℤ} (G : Graph t r) (hD : 2 ≤ D) :
    IsMetricScoring (symbolDistance D G) := by
  sorry

theorem near_uniform {t r : ℕ} (G : Graph t r) (q : ℕ) (hq : 1 ≤ q)
    (x y u v : Symbol t r) (hxy : x ≠ y) (huv : u ≠ v) :
    (q : ℤ) * symbolDistance (2 * (q : ℤ) + 3) G x y ≤
      ((q : ℤ) + 1) * symbolDistance (2 * (q : ℤ) + 3) G u v := by
  sorry

theorem letter_hub {t r : ℕ} (D : ℤ) (G : Graph t r) (x : Vertex t r) :
    letterDistance D G none (some x) = D := by
  sorry

theorem letter_real {t r : ℕ} (D : ℤ) (G : Graph t r) {x y : Vertex t r} (hne : x ≠ y) :
    letterDistance D G (some x) (some y) = D + 1 + missing G (some x) (some y) := by
  sorry

theorem hub_indicator_nonneg {t r : ℕ} (x : Node t r) : 0 ≤ hubIndicator x := by
  sorry

theorem letter_with_hub_correction {t r : ℕ} (D : ℤ) (G : Graph t r)
    {x y : Node t r} (hne : x ≠ y) :
    D + 1 ≤ letterDistance D G x y + hubIndicator x + hubIndicator y := by
  sorry

theorem words_have_length_one {t r : ℕ} (x : Node t r) : (singleWord x).length = 1 := by
  sorry

theorem pairScore_is_column_sum {t r : ℕ} (D : ℤ) (G : Graph t r)
    (a : Alignment t r) (x y : Node t r) :
    pairScore D G a x y = columnPairScore D G a x y := by
  sorry

theorem pairScore_lower {t r : ℕ} {D : ℤ} (G : Graph t r) (hD : 2 ≤ D)
    (a : Alignment t r) (x y : Node t r) :
    letterDistance D G x y ≤ pairScore D G a x y := by
  sorry

theorem canonical_is_minimum {t r : ℕ} {D : ℤ} (G : Graph t r)
    (ht : 2 ≤ t) (hr : 3 ≤ r) (hD : 2 ≤ D) (p : Guide t r) (a : Alignment t r) :
    canonicalScore D G p ≤ alignmentScore D G p a := by
  sorry

theorem one_column_attains {t r : ℕ} (D : ℤ) (G : Graph t r) (p : Guide t r) :
    alignmentScore D G p (oneColumn t r) = canonicalScore D G p := by
  sorry

theorem hub_score_identity {t r : ℕ} (D : ℤ) (G : Graph t r)
    (s : Equiv.Perm (Vertex t r)) :
    canonicalScore D G (hubGuide s) = baseline D t r + badCount G (hubGuide s) := by
  sorry

theorem nonhub_spoke_lower {t r : ℕ} (D : ℤ) (G : Graph t r) (p : Guide t r)
    (hp : p none ≠ none) :
    leafCount t r * (D + 1) - 1 ≤ spokeSum p (letterDistance D G) := by
  sorry

theorem nonhub_within_lower {t r : ℕ} (D : ℤ) (G : Graph t r) (p : Guide t r)
    (hp : p none ≠ none) :
    (D + 1) * leafPairCount t r ≤ withinSum p (letterDistance D G) + 2 * ((r : ℤ) - 1) := by
  sorry

theorem nonhub_score_gap {t r : ℕ} {D : ℤ} (G : Graph t r)
    (ht : 2 ≤ t) (hr : 3 ≤ r) (hD : 2 ≤ D) (p : Guide t r) (hp : p none ≠ none)
    (a : Alignment t r) :
    baseline D t r + 2 * leafCount t r * (leafCount t r - (r : ℤ)) ≤
      alignmentScore D G p a := by
  sorry

theorem every_hub_beats_nonhub {t r : ℕ} {D : ℤ} (G : Graph t r)
    (ht : 2 ≤ t) (hr : 3 ≤ r) (hD : 2 ≤ D)
    (s : Equiv.Perm (Vertex t r)) (p : Guide t r) (hp : p none ≠ none)
    (a : Alignment t r) :
    alignmentScore D G (hubGuide s) (oneColumn t r) < alignmentScore D G p a := by
  sorry

theorem normalize_guide {t r : ℕ} {D : ℤ} (G : Graph t r)
    (ht : 2 ≤ t) (hr : 3 ≤ r) (hD : 2 ≤ D) (p : Guide t r) (a : Alignment t r) :
    ∃ s : Equiv.Perm (Vertex t r),
      alignmentScore D G (hubGuide s) (oneColumn t r) ≤ alignmentScore D G p a := by
  sorry

theorem exact_threshold {t r : ℕ} {D : ℤ} (G : Graph t r)
    (ht : 2 ≤ t) (hr : 3 ≤ r) (hD : 2 ≤ D) (z : ℤ) :
    (∃ p : Guide t r, ∃ a : Alignment t r, alignmentScore D G p a ≤ baseline D t r + z) ↔
      ∃ s : Equiv.Perm (Vertex t r), badCount G (hubGuide s) ≤ z := by
  sorry

theorem factor_threshold {t r : ℕ} {D : ℤ} (G : Graph t r)
    (ht : 2 ≤ t) (hr : 3 ≤ r) (hD : 2 ≤ D) :
    (∃ p : Guide t r, ∃ a : Alignment t r, alignmentScore D G p a ≤ baseline D t r) ↔
      HasCliqueFactor G := by
  sorry

theorem optimal_center {t r : ℕ} {D : ℤ} (G : Graph t r)
    (ht : 2 ≤ t) (hr : 3 ≤ r) (hD : 2 ≤ D) (p : Guide t r) (a : Alignment t r)
    (hopt : Optimal D G p a) : p none = none := by
  sorry

theorem optimal_hub_iff {t r : ℕ} {D : ℤ} (G : Graph t r)
    (ht : 2 ≤ t) (hr : 3 ≤ r) (hD : 2 ≤ D) (s : Equiv.Perm (Vertex t r)) :
    Optimal D G (hubGuide s) (oneColumn t r) ↔
      ∀ u : Equiv.Perm (Vertex t r), badCount G (hubGuide s) ≤ badCount G (hubGuide u) := by
  sorry

theorem optimizer_exists {t r : ℕ} {D : ℤ} (G : Graph t r)
    (ht : 2 ≤ t) (hr : 3 ≤ r) (hD : 2 ≤ D) :
    ∃ s : Equiv.Perm (Vertex t r), Optimal D G (hubGuide s) (oneColumn t r) := by
  sorry

end

section

open scoped Classical
variable {X J σ : Type} {δ : Option σ → Option σ → ℤ}
    {A B : Panel X σ} {c : X} {S : X → Prop}

theorem raw_cons (a : X → Option σ) (A : Panel X σ) (x : X) :
    raw (a :: A) x = (a x).toList ++ raw A x := by
  sorry

theorem cost_cons (δ : Option σ → Option σ → ℤ) (a : X → Option σ)
    (A : Panel X σ) (u v : X) :
    panelCost δ (a :: A) u v = δ (a u) (a v) + panelCost δ A u v := by
  sorry

theorem agrees_cons (h : agrees δ S A B) {a b : X → Option σ}
    (he : ∀ x, S x → a x = b x) : agrees δ S (a :: A) (b :: B) := by
  sorry

theorem agrees_gap (hδ : δ none none = 0) (h : agrees δ S A B)
    {a : X → Option σ} (he : ∀ x, S x → a x = none) : agrees δ S (a :: A) B := by
  sorry

theorem piece_left (S : X → Prop) (a b : X → Option σ) :
    ∀ x, S x → piece S a b x = a x := by
  sorry

theorem piece_right (S : X → Prop) {a b : X → Option σ} (h : a c = b c) :
    ∀ x, side c S x → piece S a b x = b x := by
  sorry

theorem glue_pair (hδ : δ none none = 0) (he : raw A c = raw B c) (S : X → Prop) :
    ∃ C, agrees δ S C A ∧ agrees δ (side c S) C B := by
  sorry

theorem agrees_trans {C : Panel X σ} {T : X → Prop} (h₁ : agrees δ S A B)
    (h₂ : agrees δ T B C) (h : ∀ x, T x → S x) : agrees δ T A C := by
  sorry

theorem glue_family [Fintype J] (hδ : δ none none = 0)
    (c : X) (key : X → J) (F : J → Panel X σ)
    (hc : ∀ i, raw (F i) c = raw (F (key c)) c) :
    ∃ C, ∀ i, agrees δ (fun x => x = c ∨ key x = i) C (F i) := by
  sorry

theorem panel_properties (hδ : metricCost δ) (A : Panel X σ) (x y c : X) :
    0 ≤ panelCost δ A x y ∧
    panelCost δ A x y ≤ panelCost δ A c x + panelCost δ A c y := by
  sorry

end

section

open scoped Classical
variable {σ : Type} {δ : Option σ → Option σ → ℤ} {t r : ℕ}

theorem within_bound (hδ : metricCost δ) (p : Guide t r) (A : Panel (Node t r) σ) :
    withinSum p (panelCost δ A) ≤ 2 * ((r : ℤ) - 1) * spokeSum p (panelCost δ A) := by
  sorry

theorem guide_sandwich (hδ : metricCost δ) (p : Guide t r) (A : Panel (Node t r) σ) :
    2 * communicationWeight t r * spokeSum p (panelCost δ A) ≤ guideScore p (panelCost δ A) ∧
    guideScore p (panelCost δ A) ≤ 2 * leafCount t r * spokeSum p (panelCost δ A) := by
  sorry

theorem spoke_total (p : Guide t r) (d : Node t r → Node t r → ℤ)
    (hd : d (p none) (p none) = 0) :
    spokeSum p d = ∑ u, d (p none) u := by
  sorry

theorem guide_ratio (hδ : metricCost δ) (ht : 2 ≤ t) (hr : 3 ≤ r)
    (p q : Guide t r) (A B : Panel (Node t r) σ)
    (hs : spokeSum p (panelCost δ A) ≤ spokeSum q (panelCost δ B)) :
    communicationWeight t r * guideScore p (panelCost δ A) ≤
      leafCount t r * guideScore q (panelCost δ B) := by
  sorry

theorem median_bound (hδ : metricCost δ) (ht : 2 ≤ t) (hr : 3 ≤ r)
    (words : Node t r → List σ) (d : Node t r → Node t r → ℤ) (hd : ∀ x, d x x = 0)
    (attain : ∀ x y, ∃ A : Panel (Node t r) σ, raw A x = words x ∧ raw A y = words y ∧
      panelCost δ A x y = d x y)
    (lower : ∀ B : Panel (Node t r) σ, raw B = words → ∀ x y, d x y ≤ panelCost δ B x y)
    (p : Guide t r) (hp : ∀ c, ∑ x, d (p none) x ≤ ∑ x, d c x) :
    ∃ A : Panel (Node t r) σ, raw A = words ∧ (∀ x, panelCost δ A (p none) x = d (p none) x) ∧
      ∀ (q : Guide t r) (B : Panel (Node t r) σ), raw B = words →
        communicationWeight t r * guideScore p (panelCost δ A) ≤
          leafCount t r * guideScore q (panelCost δ B) := by
  sorry

end

end StarGuideChallenge
