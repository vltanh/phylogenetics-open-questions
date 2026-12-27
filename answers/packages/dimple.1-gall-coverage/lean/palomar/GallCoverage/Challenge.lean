module

public import GallCoverage.GuideDefs
public import GallCoverage.StarDefs
public import GallCoverage.SeedDefs
public import GallCoverage.ChainDefs

@[expose] public section

namespace GallCoverageDraft

open Finset

theorem last_pair_swap_invisible {X : Type*} [DecidableEq X]
    (initial other : List X) (h x y : X) (selected : Finset X)
    (missing : ¬ (h ∈ selected ∧ x ∈ selected ∧ y ∈ selected)) :
    observeGall ⟨h, initial ++ [x,y], other⟩ selected =
      observeGall ⟨h, initial ++ [y,x], other⟩ selected := by
  sorry

theorem fixed_hybrid_uniform_coverage {X : Type*} [DecidableEq X]
    (taxa : Finset X) (h : X) (hTaxon : h ∈ taxa) (large : 3 ≤ taxa.card)
    (family : Finset (Finset X)) (inside : ∀ Y ∈ family, Y ⊆ taxa) :
    tripleCovers taxa family (fun a b c => h = a ∨ h = b ∨ h = c) ↔
      ∀ a b : Gall X, validGall taxa a → validGall taxa b →
        a.hybrid = h → b.hybrid = h →
        (∀ Y ∈ family, observeGall a Y = observeGall b Y) → sameGall a b := by
  sorry

theorem unknown_hybrid_uniform_coverage {X : Type*} [DecidableEq X]
    (taxa : Finset X) (large : 3 ≤ taxa.card)
    (family : Finset (Finset X)) (inside : ∀ Y ∈ family, Y ⊆ taxa) :
    tripleCovers taxa family (fun _ _ _ => True) ↔
      ∀ a b : Gall X, validGall taxa a → validGall taxa b →
        (∀ Y ∈ family, observeGall a Y = observeGall b Y) → sameGall a b := by
  sorry

theorem trinet_encoding_transfers_to_selected_subnetworks
    {X N : Type*} [DecidableEq X]
    (taxa : Finset X) (observe : N → Finset X → N)
    (composes : ∀ g A Y, A ⊆ Y → Y ⊆ taxa → observe (observe g Y) A = observe g A)
    (encodes : ∀ g h, (∀ A ⊆ taxa, A.card = 3 → observe g A = observe h A) → g = h)
    (family : Finset (Finset X)) (inside : ∀ Y ∈ family, Y ⊆ taxa)
    (cover : tripleCovers taxa family (fun _ _ _ => True)) :
    ∀ g h, (∀ Y ∈ family, observe g Y = observe h Y) → g = h := by
  sorry

theorem triple_color_matching {F : Type*} [Field F]
    (a b c x y : F) (sameSum : a+b+c = a+x+y)
    (samePairs : a*b+a*c+b*c = a*x+a*y+x*y) :
    (b = x ∧ c = y) ∨ (b = y ∧ c = x) := by
  sorry

theorem partition_triple_bound {X : Type*} [DecidableEq X]
    (taxa : Finset X) (s : ℕ) (capacity : 3 ≤ s) (groups : List (Finset X))
    (partition : partitionsTaxa taxa s groups) :
    (groups.map (fun b => b.card.choose 3)).sum ≤
      (taxa.card / s) * s.choose 3 + (taxa.card % s).choose 3 := by
  sorry

theorem quadratic_capacity_schedule {X : Type*} [DecidableEq X]
    (taxa : Finset X) (s : ℕ) (capacity : 3 ≤ s) (within : s ≤ taxa.card) :
    ∃ runs : List (List (Finset X)),
      runs.length ≤ 16 * ((taxa.card + (s/3) - 1)/(s/3))^2 ∧
      (∀ run ∈ runs, partitionsTaxa taxa s run ∧
        fullBinsThenRemainder s (taxa.card % s) run) ∧
      tripleCovers taxa (runs.flatten.toFinset) (fun _ _ _ => True) := by
  sorry

theorem prescribed_prefix_pack (capacity x y z : ℕ)
    (hy : 0 < y) (hz : 0 < z) (total : x+y+z ≤ capacity) :
    x ≤ capacity ∧ y ≤ capacity-x ∧ z ≤ capacity-x-y := by
  sorry

theorem align_wings {X S G : Type*} [Group G] [MulAction G S]
    (M : Finset X) (f t : X → S) (test : wingTest G M f t)
    (singles : ∀ x ∈ M, ∃ g : G, g • f x = t x) :
    ∃ g : G, aligns f t M g := by
  sorry

theorem side_alignment {X S R G V : Type*} [DecidableEq X] [Group G] [Fintype G]
    [MulAction G S] (D : BinaryAction G V)
    (taxa A M : Finset X) (inside : A ⊆ taxa) (ord : M ⊆ taxa)
    (k : ℕ) (o : OrbitData D k A.card) (bound : A.card ≤ k)
    (left right : Finset X → R) (equal : ∀ Y ⊆ taxa, Y.card ≤ k+1 → left Y = right Y)
    (f t : X → S)
    (expose : ∀ B ⊆ M, B.Nonempty → left (A ∪ B) = right (A ∪ B) → ∃ g : G, aligns f t B g)
    (wings : A.card = k → mass o.splits Fan.sources = 1 → wingTest G M f t) :
    ∃ g : G, aligns f t M g := by
  sorry

theorem ordered_sides {X S G : Type*} [DecidableEq X] [Group G] [MulAction G S]
    (M : Finset X) (left right : SideWords M S)
    (g : G) (aligned : aligns left.position right.position M g)
    (orders : ∀ i j, ∀ x ∈ left.word i, ∀ y ∈ left.word i,
      x ∈ right.word j → y ∈ right.word j → x ≠ y →
        ∃ Y : Finset X, x ∈ Y ∧ y ∈ Y ∧ chosen Y (left.word i) = chosen Y (right.word j)) :
    ∀ i, left.word i = right.word (g • i) := by
  sorry

theorem orientation_bound {G V : Type*} [Fintype G] (D : BinaryAction G V) :
    Fintype.card G ≤ 2^D.folds.card := by
  sorry

theorem forced_orientation {G V : Type*} [Fintype G]
    (D : BinaryAction G V) (merge : forced D) :
    Fintype.card G ≤ 2^(D.folds.card-1) := by
  sorry

theorem partition_bound {X : Type*} [DecidableEq X]
    (taxa : Finset X) (s d : ℕ) (capacity : 0 < s) (hd : 0 < d)
    (groups : List (Finset X)) (partition : partitionsTaxa taxa s groups) :
    (groups.map (fun b => b.card.choose d)).sum ≤
      (taxa.card / s) * s.choose d + (taxa.card % s).choose d := by
  sorry

theorem capacity_coloring {B : Type*} [DecidableEq B]
    (M : Finset B) (d q K : ℕ) (pos : 0 < q)
    (budget : d * (M.card-1).choose (d-1) + M.card.choose d/q < K)
    (E : Finset (Finset B)) (sub : E ⊆ powersetCard d M) :
    ∃ p : Finset B → Fin K, (∀ i, (E.filter (fun a => p a = i)).card ≤ q) ∧
      ∀ a ∈ E, ∀ b ∈ E, a ≠ b → p a = p b → Disjoint a b := by
  sorry

theorem half_step {X G S : Type*} [Group G] [Fintype G] [MulAction G S]
    (f t : X → S) (A B : Finset X) (ab : A ⊆ B)
    (h : G) (fits : aligns f t A h) (fails : ¬ aligns f t B h) :
    2 * (alignments G f t B).card ≤ (alignments G f t A).card := by
  sorry

theorem align_all {X G S : Type*} [Group G] [Fintype G] [MulAction G S]
    (f t : X → S) (M : Finset X) (q : ℕ) (size : Fintype.card G ≤ 2^q)
    (each : ∀ B ⊆ M, B.card ≤ q+1 → ∃ g : G, aligns f t B g) :
    ∃ g : G, aligns f t M g := by
  sorry

theorem allowed_hybrid_uniform_coverage {X : Type*} [DecidableEq X]
    (taxa : Finset X) (large : 3 ≤ taxa.card) (family : Finset (Finset X))
    (allowed : X → Prop) :
    tripleCovers taxa family (fun h _ _ => allowed h) ↔
      ∀ a b : Gall X, validGall taxa a → validGall taxa b →
        allowed a.hybrid → allowed b.hybrid →
        (∀ Y ∈ family, observeGall a Y = observeGall b Y) → sameGall a b := by
  sorry

theorem critical_orbit {X G S : Type*} [Group G] [Fintype G] [MulAction G S]
    (f t : X → S) (M : Finset X) (q : ℕ) (size : M.card = q+2)
    (bound : Fintype.card G ≤ 2^(q+1)) (fits : properFits G f t M)
    (bad : ¬ ∃ g : G, aligns f t M g) (x : X) (hx : x ∈ M) :
    doubleOrbit G (f x) := by
  sorry

theorem distinct_stabilizers {X G S : Type*} [Group G] [MulAction G S]
    (f t : X → S) (M : Finset X) (large : 3 ≤ M.card)
    (fits : properFits G f t M) (bad : ¬ ∃ g : G, aligns f t M g)
    (x y : X) (hx : x ∈ M) (hy : y ∈ M) (ne : x ≠ y) :
    ¬ sameStabilizer G (f x) (f y) := by
  sorry

theorem small_certificates {X W N G R : Type*}
    (top : W → N) (aux : W → G) (record : W → Finset X → R)
    (family : Finset (Finset X)) (proj : hereditary record) (d : ℕ)
    (localWidth : ∀ a b Y, record a Y ≠ record b Y →
      ∃ A ⊆ Y, A.card ≤ d ∧ record a A ≠ record b A) :
    identifies top aux record family ↔
      ∀ a b, aux a = aux b → top a ≠ top b →
        ∃ A, A.card ≤ d ∧ witness record a b A ∧ ∃ Y ∈ family, A ⊆ Y := by
  sorry

theorem uniform_order {X W N G R : Type*}
    (top : W → N) (aux : W → G) (record : W → Finset X → R)
    (taxa : Finset X) (family : Finset (Finset X)) (inside : ∀ Y ∈ family, Y ⊆ taxa)
    (proj : hereditary record) (d : ℕ) (le : d ≤ taxa.card)
    (full : ∀ a b, aux a = aux b → top a ≠ top b → record a taxa ≠ record b taxa)
    (upper : ∀ a b, aux a = aux b → top a ≠ top b →
      ∀ A ⊆ taxa, witness record a b A → A.card ≤ d)
    (lift : ∀ A ⊆ taxa, A.card = d →
      ∃ a b, aux a = aux b ∧ top a ≠ top b ∧
        ∀ Y ⊆ taxa, ¬ A ⊆ Y → record a Y = record b Y) :
    identifies top aux record family ↔ covers taxa family d := by
  sorry

theorem bounded_word_deck {X S R G V : Type*} [DecidableEq X] [Group G] [Fintype G]
    [MulAction G S] (D : BinaryAction G V)
    (taxa A M : Finset X) (inside : A ⊆ taxa) (ord : M ⊆ taxa)
    (k : ℕ) (o : OrbitData D k A.card) (bound : A.card ≤ k)
    (left right : Finset X → R) (equal : ∀ Y ⊆ taxa, Y.card ≤ k+1 → left Y = right Y)
    (a b : SideWords M S)
    (expose : ∀ B ⊆ M, B.Nonempty → left (A ∪ B) = right (A ∪ B) →
      ∃ g : G, aligns a.position b.position B g)
    (wings : A.card = k → mass o.splits Fan.sources = 1 → wingTest G M a.position b.position)
    (orders : ∀ i j, ∀ x ∈ a.word i, ∀ y ∈ a.word i,
      x ∈ b.word j → y ∈ b.word j → x ≠ y →
        ∃ Y : Finset X, x ∈ Y ∧ y ∈ Y ∧ chosen Y (a.word i) = chosen Y (b.word j)) :
    ∃ g : G, ∀ i, a.word i = b.word (g • i) := by
  sorry

theorem unary_recovery {A P O U R : Type*} (s : Site A P O U R) (a b : A)
    (c d : P → List U) (ctx : Context s a b c d) :
    c = d ∧ s.single a = s.single b := by
  sorry

theorem stem_recovery {A P O U R : Type*} (s : Site A P O U R) (a b : A)
    (eq : s.core a = s.core b) : s.view a = s.view b := by
  sorry

theorem guide_factorization {W I U Z : Type*} {B D E F : I → Type*}
    (t : Assembly W I U Z B D E F) (x y : W) :
    t.record x = t.record y ↔ t.chain x = t.chain y ∧
      ∀ i, (t.site i).core (t.branch x i) = (t.site i).core (t.branch y i) := by
  sorry

theorem guide_criterion {W I U Z : Type*} {B D E F : I → Type*}
    (t : Assembly W I U Z B D E F) (allowed : ∀ i, B i → Prop)
    (freedom : independence t allowed) :
    Function.Injective t.record ↔
      ∀ i a b, allowed i a → allowed i b → (t.site i).core a = (t.site i).core b → a = b := by
  sorry

theorem guide_auxiliary {W I U Z Y : Type*} {B D E F : I → Type*}
    (t : Assembly W I U Z B D E F) (aux : W → Y) :
    Function.Injective (fun x => (aux x,t.record x)) ↔
      ∀ x y, aux x = aux y → t.chain x = t.chain y → x ≠ y →
        ∃ i, (t.site i).core (t.branch x i) ≠ (t.site i).core (t.branch y i) := by
  sorry

theorem swap_pair {X : Type*} [DecidableEq X] (taxa : Finset X) (h x y : X)
    (ht : h ∈ taxa) (xt : x ∈ taxa) (yt : y ∈ taxa)
    (hx : h ≠ x) (hy : h ≠ y) (xy : x ≠ y) :
    ∃ a b : Gall X, validGall taxa a ∧ validGall taxa b ∧
      a.hybrid = h ∧ b.hybrid = h ∧ ¬ sameGall a b ∧
        ∀ Y : Finset X, observeGall a Y ≠ observeGall b Y ↔
          h ∈ Y ∧ x ∈ Y ∧ y ∈ Y := by
  sorry

theorem minimal_witness {X W R : Type*}
    (record : W → Finset X → R) (a b : W) (Y : Finset X)
    (ne : record a Y ≠ record b Y) : ∃ A ⊆ Y, witness record a b A := by
  sorry

theorem ideal_criterion {X W N G R : Type*}
    (top : W → N) (aux : W → G) (record : W → Finset X → R)
    (family : Finset (Finset X)) (proj : hereditary record) :
    identifies top aux record family ↔
      ∀ a b, aux a = aux b → top a ≠ top b →
        ∃ A, witness record a b A ∧ ∃ Y ∈ family, A ⊆ Y := by
  sorry

theorem width_transfer {X W N G R : Type*}
    (top : W → N) (aux : W → G) (record : W → Finset X → R)
    (taxa : Finset X) (family : Finset (Finset X)) (d : ℕ)
    (proj : hereditary record) (width : maxWitness top aux record taxa d)
    (cover : covers taxa family (min d taxa.card)) :
    identifies top aux record family := by
  sorry

theorem auxiliary_fibres {X W N G R Z : Type*}
    (top : W → N) (aux : W → G) (record : W → Finset X → R)
    (family : Finset (Finset X)) (possible : W → Z → Prop)
    (common : ∀ a b, aux a = aux b → ∃ z, possible a z ∧ possible b z) :
    identifies (fun w : {p : W × Z // possible p.1 p.2} => top w.val.1)
      (fun w => (aux w.val.1,w.val.2)) (fun w => record w.val.1) family ↔
    identifies top aux record family := by
  sorry

theorem score_criterion {X W N G R S : Type*} [LinearOrder S]
    (top : W → N) (aux : W → G) (record : W → Finset X → R)
    (family : Finset (Finset X)) (score : G → N → S) (truth : W) :
    (∀ b, aux truth = aux b → (∀ Y ∈ family, record truth Y = record b Y) →
      score (aux truth) (top truth) ≤ score (aux truth) (top b) → top truth = top b) ↔
    ∀ b, aux truth = aux b → top truth ≠ top b →
      score (aux truth) (top truth) ≤ score (aux truth) (top b) →
      ∃ Y ∈ family, record truth Y ≠ record b Y := by
  sorry

theorem schedule_lower {X : Type*} [DecidableEq X]
    (taxa : Finset X) (s d : ℕ) (capacity : 0 < s) (hd : 0 < d)
    (runs : List (List (Finset X))) (parts : ∀ run ∈ runs, partitionsTaxa taxa s run)
    (cover : ∀ T ⊆ taxa, T.card = d → ∃ Y ∈ runs.flatten.toFinset, T ⊆ Y) :
    taxa.card.choose d ≤ runs.length *
      (taxa.card / s * s.choose d + (taxa.card % s).choose d) := by
  sorry

theorem matching_tips (left right : ℕ) (hit : 0 < left ↔ 0 < right)
    (cap : left + right ≤ 2) : left + right = 0 ∨ left = 1 ∧ right = 1 := by
  sorry

theorem marked_tree {X I J : Type*} {tips : Finset X}
    (s : TreeSide tips I) (t : TreeSide tips J) (eq : s.sameTriples t)
    (a : I) (b : J) (position : s.cluster a = t.cluster b) :
    ∃ e : I ≃ J, e a = b ∧ (∀ i, s.cluster i = t.cluster (e i)) ∧
      ∀ i j, s.parent i j ↔ t.parent (e i) (e j) := by
  sorry

theorem motion_budget {G V : Type*} (D : BinaryAction G V) (k a : ℕ)
    (o : OrbitData D k a) (gap : 2 ≤ k-a) :
    mass o.splits Fan.sources + mass o.joins Fan.turn ≤ k-a := by
  sorry

theorem motion_trace {G S : Type*} [Group G] [Fintype G] [MulAction G S]
    (e d : ℕ) (m : Motion G S e d) (x : S) (orbit : doubleOrbit G x) :
    ∃ i, sameStabilizer G x (m.source i) := by
  sorry

theorem extra_alignment {X S G V : Type*} [Group G] [Fintype G] [MulAction G S]
    (D : BinaryAction G V) (k a : ℕ) (o : OrbitData D k a)
    (f t : X → S) (M : Finset X) (size : M.card = k-a+1) (gap : a < k)
    (fits : properFits G f t M)
    (m : Motion G S (mass o.splits Fan.sources) (mass o.joins Fan.turn))
    (wings : k-a = 1 → (∀ x ∈ M, doubleOrbit G (f x)) → wingTest G M f t) :
    ∃ g : G, aligns f t M g := by
  sorry

theorem orbit_balance (splits joins : List Fan) (tips : ℕ)
    (h : balanced splits joins tips) :
    mass splits Fan.bits + mass splits Fan.spare +
      mass joins Fan.units + 2*mass joins Fan.links =
    mass joins Fan.size + mass splits Fan.sources := by
  sorry

theorem channel_count (e b r : ℕ) (c : channels e b r) :
    e ≤ r + 2*b ∨ (e = 1 ∧ b = 0 ∧ r = 0) := by
  sorry

theorem generator_symmetry {G V : Type*} [Fintype G] (D : BinaryAction G V)
    (k a : ℕ) (o : OrbitData D k a) :
    Fintype.card G ≤ 2^(k-a) ∨
      (a = k ∧ mass o.splits Fan.sources = 1 ∧ Fintype.card G ≤ 2) := by
  sorry

theorem pad_disjoint {X : Type*} [DecidableEq X]
    (taxa : Finset X) (s : ℕ) (pos : 0 < s) (gs : List (Finset X))
    (pair : gs.Pairwise Disjoint) (small : ∀ g ∈ gs, g ⊆ taxa ∧ g.card ≤ s)
    (space : gs.length*s ≤ taxa.card) :
    ∃ run, partitionsTaxa taxa s run ∧ fullBinsThenRemainder s (taxa.card%s) run ∧
      run.length = (taxa.card+s-1)/s ∧ ∀ g ∈ gs, ∃ t ∈ run, g ⊆ t := by
  sorry

theorem reduced_word_deck {X S R G V : Type*} [DecidableEq X] [Group G] [Fintype G]
    [MulAction G S] (D : BinaryAction G V)
    (taxa A M : Finset X) (inside : A ⊆ taxa) (ord : M ⊆ taxa)
    (k : ℕ) (o : OrbitData D k A.card) (bound : A.card ≤ k)
    (critical : M.card = k-A.card+1)
    (left right : Finset X → R) (equal : ∀ Y ⊆ taxa, Y.card ≤ k → left Y = right Y)
    (a b : SideWords M S)
    (expose : ∀ B ⊆ M, B.Nonempty → left (A ∪ B) = right (A ∪ B) →
      ∃ g : G, aligns a.position b.position B g)
    (m : Motion G S (mass o.splits Fan.sources) (mass o.joins Fan.turn))
    (wings : k-A.card = 1 → (∀ x ∈ M, doubleOrbit G (a.position x)) →
      wingTest G M a.position b.position)
    (terminal : A.card = k → ∀ x ∈ M, ∃ g : G, g • a.position x = b.position x)
    (orders : ∀ i j, ∀ x ∈ a.word i, ∀ y ∈ a.word i,
      x ∈ b.word j → y ∈ b.word j → x ≠ y →
        ∃ Y : Finset X, x ∈ Y ∧ y ∈ Y ∧ chosen Y (a.word i) = chosen Y (b.word j)) :
    ∃ g : G, ∀ i, a.word i = b.word (g • i) := by
  sorry

theorem sharper_certificates {X W R : Type*}
    (record : W → Finset X → R) (k : ℕ)
    (bounded : ∀ a b Y, record a Y ≠ record b Y →
      ∃ A ⊆ Y, A.card ≤ max 3 (k+1) ∧ record a A ≠ record b A)
    (critical : ∀ a b A, 5 ≤ A.card → A.card = k+1 →
      (∀ B ⊂ A, record a B = record b B) → record a A = record b A) :
    ∀ a b Y, record a Y ≠ record b Y →
      ∃ A ⊆ Y, A.card ≤ max 4 k ∧ record a A ≠ record b A := by
  sorry

theorem anchor_orders {X S G : Type*} [DecidableEq X] [Group G] [MulAction G S]
    (ordinary free : Finset X) (a b : SideWords ordinary S)
    (g : G) (align : aligns a.position b.position free g)
    (fixed : ∀ x ∈ ordinary, x ∉ free → g • a.position x = b.position x)
    (orders : ∀ i j, ∀ x ∈ a.word i, ∀ y ∈ a.word i,
      x ∈ b.word j → y ∈ b.word j → x ≠ y →
        ∃ Y : Finset X, x ∈ Y ∧ y ∈ Y ∧ chosen Y (a.word i) = chosen Y (b.word j)) :
    ∀ i, a.word i = b.word (g • i) := by
  sorry

theorem extend_smaller_deck {X W R : Type*}
    (record : W → Finset X → R) (taxa : Finset X) (family : Finset (Finset X))
    (proj : hereditary record) (d k : ℕ) (le : d ≤ taxa.card) (cover : covers taxa family d)
    (extend : ∀ u v Y, Y ⊆ taxa → Y.card ≤ k →
      (∀ A ⊆ Y, A.card ≤ d → record u A = record v A) → record u Y = record v Y)
    (u v : W) (eq : ∀ Y ∈ family, record u Y = record v Y) :
    ∀ Y ⊆ taxa, Y.card ≤ k → record u Y = record v Y := by
  sorry

theorem schedule {X : Type*} [DecidableEq X]
    (taxa : Finset X) (s d : ℕ) (pos : 0 < d) (capacity : d ≤ s) (within : s ≤ taxa.card) :
    let m := (taxa.card + (s/d) - 1)/(s/d)
    ∃ runs : List (List (Finset X)),
      runs.length ≤ d * (m-1).choose (d-1) + m.choose d / (taxa.card/s) + 1 ∧
      (∀ run ∈ runs, partitionsTaxa taxa s run ∧
        fullBinsThenRemainder s (taxa.card % s) run) ∧
      ∀ T ⊆ taxa, T.card = d → ∃ Y ∈ runs.flatten.toFinset, T ⊆ Y := by
  sorry

theorem seed_swap {X : Type*} [DecidableEq X]
    (initial : List X) (p h : X) (fp : p ∉ initial) (fh : h ∉ initial)
    (Y : Finset X) :
    seedClusters initial p h Y ≠ seedClusters initial h p Y ↔
      (¬ (h ∈ Y ↔ p ∈ Y)) ∧ 2 ≤ (chosen Y initial).length := by
  sorry

theorem seed_ambiguity {X : Type*} [DecidableEq X] (x p h : X)
    (xp : x ≠ p) (xh : x ≠ h) (ph : p ≠ h) :
    validGall {x,p,h} ⟨h,[x,p],[]⟩ ∧ validGall {x,p,h} ⟨p,[x,h],[]⟩ ∧
    ¬ sameGall ⟨h,[x,p],[]⟩ ⟨p,[x,h],[]⟩ ∧
    ∀ Y : Finset X, seedClusters [x] p h Y = seedClusters [x] h p Y := by
  sorry

theorem seed_projection_failure :
    seedClusters [0,1] 2 3 {0,1,2,3} = seedClusters [0,1] 3 2 {0,1,2,3} ∧
    seedClusters [0,1] 2 3 {0,1,3} ≠ seedClusters [0,1] 3 2 {0,1,3} := by
  sorry

theorem read_position {X : Type*} (s : PivotLaw X) (x : X) :
    (s.law x).strict ∧ (s.law x).zone = s.zone x ∧
    (s.law x).signal =
      if s.zone x = .late then s.q*((s.depth x-s.pivot)/(1-s.pivot))
      else (1-s.q)*s.depth x := by
  sorry

theorem read_order {X : Type*} (s : PivotLaw X) (x y : X) (same : s.zone x = s.zone y) :
    s.depth x < s.depth y ↔ (s.law x).signal < (s.law y).signal := by
  sorry

theorem star_identifies {X : Type*} (a b : PivotLaw X) (laws : ∀ x, a.law x = b.law x) :
    a.same b := by
  sorry

theorem tree_ties (a : ℝ) (ha : 0 < a) :
    ¬ (resolution a 0 0).strict ∧ ¬ (resolution 0 a 0).strict ∧
      ¬ (resolution 0 0 a).strict := by
  sorry

theorem possible_marker {X : Type*} [DecidableEq X]
    (taxa : Finset X) (h k : X) (hk : k ∈ taxa) (large : 4 ≤ taxa.card)
    (same : ∀ T ⊆ taxa, T.card = 3 → (h ∈ T ↔ k ∈ T)) : h = k := by
  sorry

theorem ambiguous_triple :
    let p := resolution 0 ((1/2)*((3/4-1/2)/(1-1/2))) ((1-1/2)*(1/2))
    p.hy = p.py ∧ p.hp < p.py := by
  sorry

theorem four_square_schedule {X : Type*} [DecidableEq X]
    (taxa : Finset X) (s : ℕ) (capacity : 3 ≤ s) (within : s ≤ taxa.card) :
    ∃ runs : List (List (Finset X)),
      runs.length ≤ 4 * ((taxa.card + (s/3) - 1)/(s/3))^2 ∧
      (∀ run ∈ runs, partitionsTaxa taxa s run ∧
        fullBinsThenRemainder s (taxa.card % s) run) ∧
      tripleCovers taxa (runs.flatten.toFinset) (fun _ _ _ => True) := by
  sorry

theorem first_bin_reach {I : Type*} [DecidableEq I]
    (pool : Finset I) (w : I → ℕ) (s : ℕ) (B : Finset I) :
    B ∈ feasible pool w s ↔
      ∃ L : List I, L.Nodup ∧ L.toFinset = pool ∧ B ⊆ (firstBin w s L).toFinset := by
  sorry

theorem weighted_coverage {X W N G R I : Type*} [DecidableEq I] [DecidableEq X]
    (top : W → N) (aux : W → G) (record : W → Finset X → R)
    (proj : hereditary record) (pool : Finset I) (w : I → ℕ)
    (label : I → Finset X) (s : ℕ) :
    (∃ runs : Finset (List I), (∀ L ∈ runs, L.Nodup ∧ L.toFinset = pool) ∧
      identifies top aux record
        (runs.image (fun L => (firstBin w s L).toFinset.biUnion label))) ↔
    ∀ a b, aux a = aux b → top a ≠ top b →
      ∃ A, witness record a b A ∧ ∃ B ∈ feasible pool w s, A ⊆ B.biUnion label := by
  sorry

theorem capacity_barrier {X W N G R I : Type*} [DecidableEq X]
    (top : W → N) (aux : W → G) (record : W → Finset X → R)
    (proj : hereditary record) (pool : Finset I) (w : I → ℕ)
    (label : I → Finset X) (s : ℕ) :
    identifies top aux record (menu pool w label s) ↔
    ∀ a b, aux a = aux b → top a ≠ top b →
      ∃ A, witness record a b A ∧ ∃ B ∈ feasible pool w s, A ⊆ B.biUnion label := by
  sorry

theorem threshold_range (t : SimpleTable) (n k : ℕ) (large : 3 ≤ n) :
    3 ≤ t.threshold n k ∧ t.threshold n k ≤ n ∧
      t.threshold n k ≤ min (max 3 (k+1)) (max 4 k) ∧
      (t.threshold n k = 3 ∨ t.collision (t.threshold n k)) := by
  sorry

theorem low_levels (t : SimpleTable) (n k : ℕ) (large : 3 ≤ n)
    (quartet : 3 ≤ k → t.collision 4) :
    (k ≤ 2 → t.threshold n k = 3) ∧
    (3 ≤ k → 4 ≤ n → 4 ≤ t.threshold n k) ∧
    (3 ≤ k → k ≤ 4 → t.threshold n k = min 4 n) := by
  sorry

theorem catalogue_criterion {X W N G R : Type*}
    (top : W → N) (aux : W → G) (record : W → Finset X → R)
    (taxa : Finset X) (family : Finset (Finset X)) (inside : ∀ Y ∈ family, Y ⊆ taxa)
    (proj : hereditary record) (t : SimpleTable) (k : ℕ) (large : 3 ≤ taxa.card)
    (full : ∀ a b, aux a = aux b → top a ≠ top b → record a taxa ≠ record b taxa)
    (bounded : ∀ a b Y, record a Y ≠ record b Y →
      ∃ A ⊆ Y, A.card ≤ max 3 (k+1) ∧ record a A ≠ record b A)
    (critical : ∀ a b A, 5 ≤ A.card → A.card = k+1 →
      (∀ B ⊂ A, record a B = record b B) → record a A = record b A)
    (reduce : ∀ a b, aux a = aux b → top a ≠ top b →
      ∀ A ⊆ taxa, 4 ≤ A.card → witness record a b A → t.collision A.card)
    (lift : ∀ A ⊆ taxa, (A.card = 3 ∨ 4 ≤ A.card ∧ t.collision A.card) →
      ∃ a b, aux a = aux b ∧ top a ≠ top b ∧
        ∀ Y ⊆ taxa, ¬ A ⊆ Y → record a Y = record b Y) :
    identifies top aux record family ↔ covers taxa family (t.threshold taxa.card k) := by
  sorry

theorem chain_rank (r : ℕ) :
    Fintype.card (Chain.Taxon r) = r+4 ∧ Fintype.card (Chain.Retic r) = 3*r+3 ∧
    ∀ s v, Chain.Multiple r s v ↔ ∃ x, Chain.retic x = v := by
  sorry

theorem chain_distinct (r : ℕ) : ¬ Chain.Same (r:=r) none := by
  sorry

theorem chain_deletion (r : ℕ) (x : Chain.Taxon r) :
    Chain.Same (some x) := by
  sorry

theorem threshold_linear (t : SimpleTable) (n k : ℕ) (large : 3 ≤ n)
    (code : ∀ r, Bool → t.graph (r+4))
    (admit : ∀ r, r+4 ≤ n → Fintype.card (Chain.Retic r) ≤ k →
      ∀ b, code r b ∈ t.catalogue (r+4))
    (faithful : ∀ r, code r false = code r true → Chain.Same (r:=r) none)
    (project : ∀ r, (∀ x : Chain.Taxon r, Chain.Same (some x)) → ∀ i,
      t.deletion (r+4) (code r false) i = t.deletion (r+4) (code r true) i) :
    min n (3 + k/3) ≤ t.threshold n k ∧
    t.threshold n k ≤ min n (min (max 3 (k+1)) (max 4 k)) := by
  sorry

end GallCoverageDraft
