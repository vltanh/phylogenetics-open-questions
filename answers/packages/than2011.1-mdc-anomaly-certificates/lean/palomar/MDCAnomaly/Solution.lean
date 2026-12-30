module

public import MDCAnomaly

@[expose] public section

open scoped BigOperators
open MDCAnomaly
open MDCAnomaly.Tree
noncomputable section
namespace MDCAnomalyChallenge

set_option linter.unusedSectionVars false

section

theorem project_payoff (A : ℕ) (f : Forest) :
    payoff (project A f) = extra A f := by
  exact MDCAnomaly.project_payoff A f

theorem project_pair (A : ℕ) (f : Forest) (F : State → ℝ) :
    pairSum f (fun g => F (project A g)) =
      step (project A f).1 (project A f).2.1 (project A f) F := by
  exact MDCAnomaly.project_pair A f F

theorem project_paths (A : ℕ) (r : ℕ) (f : Forest) (F : State → ℝ) :
    paths r f (fun g => F (project A g)) = compressed r (project A f) F := by
  exact MDCAnomaly.project_paths A r f F

theorem project_branch (A : ℕ) (q : ℝ) (f : Forest) (F : State → ℝ) :
    branch q f (fun g => F (project A g)) = pop q (project A f) F := by
  exact MDCAnomaly.project_branch A q f F

theorem project_walk (A : ℕ) (q : ℕ → ℝ) (s : Tree) (F : State → ℝ) :
    walk q s (fun g => F (project A g)) = flow q A s F := by
  exact MDCAnomaly.project_walk A q s F

theorem one_clade (A : ℕ) (q : ℕ → ℝ) (s : Tree) :
    walk q s (fun f => (extra A f : ℝ)) = cladeWeight q s A := by
  exact MDCAnomaly.one_clade A q s

theorem walk_linear (q : ℕ → ℝ) (s : Tree) (a b : ℝ) (F G : Forest → ℝ) :
    walk q s (fun g => a * F g + b * G g) = a * walk q s F + b * walk q s G := by
  exact MDCAnomaly.walk_linear q s a b F G

theorem singleton_cost (g t : Tree) :
    ((internalMasks t).map fun A => extra A [g]).sum = dcCost g t := by
  exact MDCAnomaly.singleton_cost g t

theorem expected_score (q : ℕ → ℝ) (s t : Tree) :
    expected q s t = score (cladeWeight q s) t := by
  exact MDCAnomaly.expected_score q s t

theorem taxa_nonempty (t : Tree) : (taxa t).Nonempty := by
  exact MDCAnomaly.taxa_nonempty t

theorem code_taxa (t : Tree) (ht : valid t) : code (taxa t) = mask t := by
  exact MDCAnomaly.code_taxa t ht

theorem cut_iff (A B : Cluster) :
    B ∈ cuts A ↔ B ⊂ A ∧ B.Nonempty := by
  exact MDCAnomaly.cut_iff A B

theorem fork_sizes (a b : Tree) (h : valid (fork a b)) :
    (taxa a).card < (taxa (fork a b)).card ∧
    (taxa b).card < (taxa (fork a b)).card := by
  exact MDCAnomaly.fork_sizes a b h

theorem fork_cut (a b : Tree) (h : valid (fork a b)) :
    taxa a ∈ cuts (taxa (fork a b)) ∧ taxa (fork a b) \ taxa a = taxa b := by
  exact MDCAnomaly.fork_cut a b h

theorem best_lower (w : ℕ → ℝ) (t : Tree) (ht : valid t)
    (n : ℕ) (hn : (taxa t).card ≤ n) :
    best w n (taxa t) ≤ score w t := by
  exact MDCAnomaly.best_lower w t ht n hn

theorem best_attained (w : ℕ → ℝ) (n : ℕ) (A : Cluster)
    (ha : A.Nonempty) (hn : A.card ≤ n) :
    ∃ t, valid t ∧ taxa t = A ∧ score w t = best w n A := by
  exact MDCAnomaly.best_attained w n A ha hn

theorem tests_iff (strict : Bool) (w : ℕ → ℝ) (t : Tree) (ht : valid t)
    (n : ℕ) (hn : (taxa t).card ≤ n) :
    tests strict w n t ↔ optimal strict w t := by
  exact MDCAnomaly.tests_iff strict w t ht n hn

theorem anomaly_test (strict : Bool) (q : ℕ → ℝ) (s : Tree) (hs : valid s) :
    survives strict q s ↔ tests strict (cladeWeight q s) (taxa s).card s := by
  exact MDCAnomaly.anomaly_test strict q s hs

theorem anomaly_iff (q : ℕ → ℝ) (s : Tree) :
    (∃ t, valid t ∧ taxa t = taxa s ∧ expected q s t < expected q s s) ↔
    best (cladeWeight q s) (taxa s).card (taxa s) < expected q s s := by
  exact MDCAnomaly.anomaly_iff q s

theorem optimum_at (q : ℕ → ℝ) (s t : Tree) (ht : valid t) :
    (∀ u, valid u → taxa u = taxa t → expected q s t ≤ expected q s u) ↔
    expected q s t = best (cladeWeight q s) (taxa t).card (taxa t) := by
  exact MDCAnomaly.optimum_at q s t ht

theorem mass_polynomial (k r A : ℕ) : polynomialMap (fun q => mass k r (q A)) := by
  exact MDCAnomaly.mass_polynomial k r A

theorem walk_polynomial (s : Tree) (F : (ℕ → ℝ) → Forest → ℝ)
    (h : ∀ g, polynomialMap (fun q => F q g)) :
    polynomialMap (fun q => walk q s (F q)) := by
  exact MDCAnomaly.walk_polynomial s F h

theorem expected_polynomial (s t : Tree) : polynomialMap (fun q => expected q s t) := by
  exact MDCAnomaly.expected_polynomial s t

theorem contrast_polynomial (s t : Tree) : polynomialMap (contrast s t) := by
  exact MDCAnomaly.contrast_polynomial s t

theorem candidate_iff (s t : Tree) : t ∈ pool s ↔ valid t ∧ taxa t = taxa s := by
  exact MDCAnomaly.candidate_iff s t

theorem sign_cells (s : Tree) (hs : valid s) (strict : Bool) :
    (∀ t ∈ pool s, polynomialMap (contrast s t)) ∧
    ∀ q, tests strict (cladeWeight q s) (taxa s).card s ↔
      ∀ t ∈ pool s, 0 ≤ contrast s t q ∧
        (strict = true → contrast s t q = 0 → sameTopology s t) := by
  exact MDCAnomaly.sign_cells s hs strict

theorem leaf_count (t : Tree) (ht : valid t) : leaves t = (taxa t).card := by
  exact MDCAnomaly.leaf_count t ht

theorem variable_branch (m : ℕ) (f : Forest) (F : Forest → ℝ) (h : f.length ≤ m) :
    spectrum m (fun x => branch x f F) := by
  exact MDCAnomaly.variable_branch m f F h

theorem single_edge (m : ℕ) (q : ℝ → ℕ → ℝ) (s : Tree) (hs : varying m q s)
    (F : Forest → ℝ) : spectrum m (fun x => walk (q x) s F) := by
  exact MDCAnomaly.single_edge m q s hs F

theorem score_spectrum (m : ℕ) (q : ℝ → ℕ → ℝ) (s t : Tree) (hs : varying m q s) :
    spectrum m (fun x => expected (q x) s t - expected (q x) s s) := by
  exact MDCAnomaly.score_spectrum m q s t hs

theorem edge_crossings (m : ℕ) (hm : 0 < m) (q : ℝ → ℕ → ℝ) (s t : Tree)
    (hs : varying m q s) :
    (∀ x, expected (q x) s t = expected (q x) s s) ∨
    ∃ Z : Finset ℝ, Z.card ≤ m - 1 ∧
      ∀ x, x ∈ Z ↔ 0 < x ∧ expected (q x) s t = expected (q x) s s := by
  exact MDCAnomaly.edge_crossings m hm q s t hs

theorem critical_values (m : ℕ) (hm : 0 < m) (q : ℝ → ℕ → ℝ)
    (s : Tree) (hs : varying m q s) :
    ∃ Z : Finset ℝ, Z.card ≤ (pool s).card * (m-1) ∧
      ∀ t ∈ pool s, ∀ x, 0 < x → x ∉ Z →
        (contrast s t (q x) = 0 ↔ ∀ y, contrast s t (q y) = 0) := by
  exact MDCAnomaly.critical_values m hm q s hs

theorem axis_cells (m : ℕ) (hm : 0 < m) (q : ℝ → ℕ → ℝ)
    (s : Tree) (hs : varying m q s) :
    ∃ Z : Finset ℝ, Z.card ≤ (pool s).card * (m-1) ∧
      ∀ a b, 0 < a → a ≤ b → (∀ x, a ≤ x → x ≤ b → x ∉ Z) →
        ∀ t ∈ pool s, (contrast s t (q a) < 0 ↔ contrast s t (q b) < 0) ∧
          (contrast s t (q a) = 0 ↔ contrast s t (q b) = 0) := by
  exact MDCAnomaly.axis_cells m hm q s hs

theorem cherry_interpolation (q : ℝ → ℕ → ℝ) (s t : Tree) (hs : varying 2 q s)
    (a b u : ℝ) :
    expected (q ((1-u)*a + u*b)) s t - expected (q ((1-u)*a + u*b)) s s =
      (1-u) * (expected (q a) s t - expected (q a) s s) +
        u * (expected (q b) s t - expected (q b) s s) := by
  exact MDCAnomaly.cherry_interpolation q s t hs a b u

theorem cherry_interval (strict : Bool) (q : ℝ → ℕ → ℝ) (s : Tree) (hs : varying 2 q s)
    (a b u : ℝ) (hu : 0 < u) (hv : u < 1)
    (ha : survives strict (q a) s) (hb : survives strict (q b) s) :
    survives strict (q ((1-u)*a + u*b)) s := by
  exact MDCAnomaly.cherry_interval strict q s hs a b u hu hv ha hb

theorem five_gap_values (x y z : ℝ) :
    gap x y z firstMove = adjacent x y z ∧ gap x y z secondMove = adjacent y x z ∧
    gap x y z rival = remote x y z ∧ gap x y z otherRival = remote y x z := by
  exact MDCAnomaly.five_gap_values x y z

theorem nni_gaps (x y z : ℝ) :
    (nniMoves reference).map (gap x y z) =
      [withinCore x y z, withinCore x y z, withinCore y x z, withinCore y x z,
       adjacent y x z, adjacent x y z] := by
  exact MDCAnomaly.nni_gaps x y z

theorem five_local (x y z : ℝ) (h : interior x y z) :
    locallyStrict x y z ↔ 0 < min (adjacent x y z) (adjacent y x z) := by
  exact MDCAnomaly.five_local x y z h

theorem five_alternatives (x y z : ℝ) (h : interior x y z) (t : Tree)
    (ht : valid t) (he : taxa t = taxa reference) :
    (sameTopology reference t ∧ gap x y z t = 0) ∨
      0 < gap x y z t ∨ closest x y z ≤ gap x y z t := by
  exact MDCAnomaly.five_alternatives x y z h t ht he

theorem five_optimum (x y z : ℝ) (h : interior x y z) :
    survives false (fiveParams x y z) reference ↔ 0 ≤ closest x y z := by
  exact MDCAnomaly.five_optimum x y z h

theorem five_uniqueness (x y z : ℝ) (h : interior x y z) :
    survives true (fiveParams x y z) reference ↔ 0 < closest x y z := by
  exact MDCAnomaly.five_uniqueness x y z h

theorem five_minimum (x y z : ℝ) (h : interior x y z) :
    best (weight x y z) 5 (taxa reference) =
      expected (fiveParams x y z) reference reference + min 0 (closest x y z) := by
  exact MDCAnomaly.five_minimum x y z h

theorem closest_ordered (x y z : ℝ) (h : interior x y z) (hxy : x ≤ y) :
    closest x y z = min (adjacent x y z) (remote x y z) ∧
      min (adjacent x y z) (adjacent y x z) = adjacent x y z := by
  exact MDCAnomaly.closest_ordered x y z h hxy

theorem invisible_region (x y z : ℝ) (h : interior x y z) (hxy : x ≤ y) :
    (locallyStrict x y z ∧
      (∃ t, valid t ∧ taxa t = taxa reference ∧ gap x y z t < 0)) ↔
    0 < adjacent x y z ∧ remote x y z < 0 := by
  exact MDCAnomaly.invisible_region x y z h hxy

theorem stem_thresholds (x y : ℝ) (hx : 0 < x) (hxy : x ≤ y) (hy : y < 1) :
    ∃ a b : ℝ, 0 < a ∧ a ≤ b ∧ b < 1 ∧
      min (adjacent x y a) (remote x y a) = 0 ∧ adjacent x y b = 0 ∧
      (a < b ↔ remote x y b < 0) ∧
      ∀ z, 0 < z → z < 1 →
        (survives false (fiveParams x y z) reference ↔ z ≤ a) ∧
        (survives true (fiveParams x y z) reference ↔ z < a) ∧
        (locallyStrict x y z ↔ z < b) := by
  exact MDCAnomaly.stem_thresholds x y hx hxy hy

theorem inward_cherries (x y z u v : ℝ) (h : interior x y z)
    (hx : x ≤ u) (hu : u ≤ v) (hv : v ≤ y) (hs : x < u ∨ v < y)
    (ho : survives false (fiveParams x y z) reference) :
    survives true (fiveParams u v z) reference := by
  exact MDCAnomaly.inward_cherries x y z u v h hx hu hv hs ho

theorem sharp_slice (y : ℝ) (hy : 7/10 ≤ y) (hy' : y < 1) :
    locallyStrict (7/10) y (9/10) ∧
      (survives false (fiveParams (7/10) y (9/10)) reference ↔
        y ≤ 2930970000/2980320551) ∧
      (survives true (fiveParams (7/10) y (9/10)) reference ↔
        y < 2930970000/2980320551) := by
  exact MDCAnomaly.sharp_slice y hy hy'

theorem rational_nni_gaps :
    (nniMoves reference).map (fun t =>
      meanCost witnessDistribution t - meanCost witnessDistribution reference) =
      [3554088319/4000000000, 3554088319/4000000000,
       4580384957/12000000000, 4580384957/12000000000,
       2917713939/20000000000, 1668441817/60000000000] := by
  exact MDCAnomaly.rational_nni_gaps

theorem witness_scores :
    expected (fiveParams (7/10) (99/100) (9/10)) reference reference =
      (meanCost witnessDistribution reference : ℝ) ∧
    expected (fiveParams (7/10) (99/100) (9/10)) reference rival =
      (meanCost witnessDistribution rival : ℝ) := by
  exact MDCAnomaly.witness_scores

theorem witness_nni_agreement :
    (nniMoves reference).map (gap (7/10) (99/100) (9/10)) =
      ((nniMoves reference).map (fun t =>
        meanCost witnessDistribution t - meanCost witnessDistribution reference)).map
        (fun v => (v : ℝ)) := by
  exact MDCAnomaly.witness_nni_agreement

theorem witness_normalized :
    (witnessDistribution.map Prod.snd).sum = 1 := by
  exact MDCAnomaly.witness_normalized

theorem witness_nonnegative :
    witnessDistribution.all (fun z => decide (0 ≤ z.2)) = true := by
  exact MDCAnomaly.witness_nonnegative

theorem witness_support (z : Tree × ℚ) (hz : z ∈ witnessDistribution) : good z.1 := by
  exact MDCAnomaly.witness_support z hz

theorem reference_cost :
    meanCost witnessDistribution reference = 77934128183 / 30000000000 := by
  exact MDCAnomaly.reference_cost

theorem rival_cost :
    meanCost witnessDistribution rival = 155216678183 / 60000000000 := by
  exact MDCAnomaly.rival_cost

theorem strict_nni_local :
    strictNniLocal witnessDistribution reference := by
  exact MDCAnomaly.strict_nni_local

theorem quantitative_nni_margin :
    (nniMoves reference).all (fun t => decide
      (1668441817 / 60000000000 ≤
        meanCost witnessDistribution t - meanCost witnessDistribution reference)) = true := by
  exact MDCAnomaly.quantitative_nni_margin

theorem minimum_nni_margin_attained :
    (nniMoves reference).any (fun t => decide
      (meanCost witnessDistribution t - meanCost witnessDistribution reference =
        1668441817 / 60000000000)) = true := by
  exact MDCAnomaly.minimum_nni_margin_attained

theorem nonlocal_improvement :
    meanCost witnessDistribution reference - meanCost witnessDistribution rival = gamma := by
  exact MDCAnomaly.nonlocal_improvement

theorem five_taxon_trap :
    strictNniLocal witnessDistribution reference ∧
      meanCost witnessDistribution rival < meanCost witnessDistribution reference := by
  exact MDCAnomaly.five_taxon_trap

theorem gamma_positive : (0 : ℚ) < gamma := by
  exact MDCAnomaly.gamma_positive

theorem gamma_below_local_margin :
    gamma < 1668441817 / 60000000000 ∧ gamma < 1 := by
  exact MDCAnomaly.gamma_below_local_margin

theorem profile_witness :
    closest (7/10) (99/100) (9/10) = -(gamma : ℝ) ∧
    min (adjacent (7/10) (99/100) (9/10)) (adjacent (99/100) (7/10) (9/10)) = (eta : ℝ) ∧
    gap (7/10) (99/100) (9/10) rival = -(gamma : ℝ) := by
  exact MDCAnomaly.profile_witness

theorem global_witness :
    expected (fiveParams (7/10) (99/100) (9/10)) reference rival =
      best (weight (7/10) (99/100) (9/10)) 5 (taxa reference) := by
  exact MDCAnomaly.global_witness

theorem mask_bit (g : Tree) (i : ℕ) : (mask g).testBit i = true ↔ i ∈ taxa g := by
  exact MDCAnomaly.mask_bit g i

theorem fits (g t : Tree) : (mask g &&& mask t == mask g) = true ↔ taxa g ⊆ taxa t := by
  exact MDCAnomaly.fits g t

theorem pieces_full (g t : Tree) (h : taxa g ⊆ taxa t) : purePieces g (mask t) = 1 := by
  exact MDCAnomaly.pieces_full g t h

theorem pieces_split (a b t : Tree) (h : ¬taxa (fork a b) ⊆ taxa t) :
    purePieces (fork a b) (mask t) = purePieces a (mask t) + purePieces b (mask t) := by
  exact MDCAnomaly.pieces_split a b t h

theorem pieces_pos (g t : Tree) (i : ℕ) (hi : i ∈ taxa g) (hj : i ∈ taxa t) :
    0 < purePieces g (mask t) := by
  exact MDCAnomaly.pieces_pos g t i hi hj

theorem pieces_disjoint (g t : Tree) (hd : Disjoint (taxa g) (taxa t)) :
    purePieces g (mask t) = 0 := by
  exact MDCAnomaly.pieces_disjoint g t hd

theorem dc_fork (g a b : Tree) :
    dcCost g (fork a b) =
      (purePieces g (mask (fork a b)) - 1) + (dcCost g a + dcCost g b) := by
  exact MDCAnomaly.dc_fork g a b

theorem part_taxa (s g : Tree) (h : part s g) : taxa s ⊆ taxa g := by
  exact MDCAnomaly.part_taxa s g h

theorem part_pieces (s g : Tree) (h : part s g) (hg : valid g) :
    purePieces g (mask s) = 1 := by
  exact MDCAnomaly.part_pieces s g h hg

theorem part_cost (s g : Tree) (h : part s g) (hg : valid g) : dcCost g s = 0 := by
  exact MDCAnomaly.part_cost s g h hg

theorem crossing_cost (s t g : Tree) (hs : part s g)
    (ht : taxa t ⊆ taxa g) (hc : crosses s t) : 1 ≤ dcCost g t := by
  exact MDCAnomaly.crossing_cost s t g hs ht hc

theorem substitution_membership (i : ℕ) (K g : Tree) :
    i ∈ taxa (substBlock K g) ↔
      (i ≠ 0 ∧ i ∈ taxa g) ∨ (0 ∈ taxa g ∧ i ∈ taxa K) := by
  exact MDCAnomaly.substitution_membership i K g

theorem substitution_valid (K g : Tree) (hk : block K) (hg : valid g)
    (h : taxa g ⊆ taxa reference) : valid (substBlock K g) := by
  exact MDCAnomaly.substitution_valid K g hk hg h

theorem substitution_subset (K a b : Tree) (hk : block K)
    (ha : taxa a ⊆ taxa reference) (hb : taxa b ⊆ taxa reference) :
    taxa (substBlock K a) ⊆ taxa (substBlock K b) ↔ taxa a ⊆ taxa b := by
  exact MDCAnomaly.substitution_subset K a b hk ha hb

theorem block_occurs (K g : Tree) (h : 0 ∈ taxa g) : part K (substBlock K g) := by
  exact MDCAnomaly.block_occurs K g h

theorem substitution_pieces (K g t : Tree) (hk : block K)
    (hg : taxa g ⊆ taxa reference) (ht : taxa t ⊆ taxa reference) :
    purePieces (substBlock K g) (mask (substBlock K t)) = purePieces g (mask t) := by
  exact MDCAnomaly.substitution_pieces K g t hk hg ht

theorem substitution_cost (K g t : Tree) (hk : block K) (hg : good g)
    (ht : taxa t ⊆ taxa reference) :
    dcCost (substBlock K g) (substBlock K t) = dcCost g t := by
  exact MDCAnomaly.substitution_cost K g t hk hg ht

theorem expanded_taxa (K g : Tree) (hg : good g) :
    taxa (substBlock K g) = taxa (fork core K) := by
  exact MDCAnomaly.expanded_taxa K g hg

theorem ideal_score (K t : Tree) (hk : block K) (ht : taxa t ⊆ taxa reference) :
    meanCost (ideal K) (substBlock K t) = meanCost witnessDistribution t := by
  exact MDCAnomaly.ideal_score K t hk ht

theorem rotation_crosses (x y b : Tree) (h : valid (fork (fork x y) b)) :
    crosses (fork x y) (fork x b) ∧ crosses (fork x y) (fork y b) := by
  exact MDCAnomaly.rotation_crosses x y b h

theorem nni_crosses (s t : Tree) (hs : valid s) (he : t ∈ nniMoves s) :
    taxa t = taxa s ∧ ∃ a b, part a s ∧ part b t ∧ crosses a b := by
  exact MDCAnomaly.nni_crosses s t hs he

theorem nni_leaves (s t : Tree) (ht : t ∈ nniMoves s) : leaves t = leaves s := by
  exact MDCAnomaly.nni_leaves s t ht

theorem expanded_move (K u : Tree) (hk : block K) (hu : u ∈ nniMoves (fork core K)) :
    (∃ t ∈ nniMoves reference, u = substBlock K t) ∨
      (∀ g, good g → dcCost (substBlock K g) (fork core K) + 1 ≤ dcCost (substBlock K g) u) := by
  exact MDCAnomaly.expanded_move K u hk hu

theorem ideal_margins (K : Tree) (hk : block K) :
    meanCost (ideal K) (fork core K) - meanCost (ideal K) (substBlock K rival) = gamma ∧
      ∀ u ∈ nniMoves (fork core K),
        eta ≤ meanCost (ideal K) u - meanCost (ideal K) (fork core K) := by
  exact MDCAnomaly.ideal_margins K hk

theorem pieces_bound (g t : Tree) (hg : valid g) :
    purePieces g (mask t) ≤ (taxa g ∩ taxa t).card := by
  exact MDCAnomaly.pieces_bound g t hg

theorem cost_bound (g s : Tree) (hg : valid g) (ht : taxa g ⊆ taxa s) :
    2 * dcCost g s ≤ (leaves s - 1) * (leaves s - 2) := by
  exact MDCAnomaly.cost_bound g s hg ht

theorem bounded_residual (K : Tree) (k n : ℕ) (P : Fin n → ℝ) (G : Fin n → Tree)
    (hp : ∀ i, 0 ≤ P i) (hn : ∑ i, P i = 1)
    (hg : ∀ i, valid (G i) ∧ taxa (G i) = taxa (fork core K)) :
    boundedLaw K k (fun t => ∑ i, P i * dcCost (G i) t) := by
  exact MDCAnomaly.bounded_residual K k n P G hp hn hg

theorem mixture_margin (a b M d g : ℝ)
    (ha : g ≤ a) (haM : a ≤ M) (hb : -M ≤ b)
    (hd : 0 ≤ d) (hmargin : 2 * M * d < g) :
    0 < (1 - d) * a + d * b := by
  exact MDCAnomaly.mixture_margin a b M d g ha haM hb hd hmargin

theorem padding_error_identity (M K g : ℝ)
    (hM : 0 < M) (hK : 0 < K) :
    2 * M * (K * (g / (4 * M * K))) = g / 2 := by
  exact MDCAnomaly.padding_error_identity M K g hM hK

theorem padding_error_budget (M K g : ℝ)
    (hM : 0 < M) (hK : 0 < K) (hg : 0 < g) :
    0 < g / (4 * M * K) ∧
      2 * M * (K * (g / (4 * M * K))) < g := by
  exact MDCAnomaly.padding_error_budget M K g hM hK hg

theorem survival_budget (k : ℕ) (hk : 0 < k) :
    0 < survival k ∧ survival k < 1 ∧ 0 ≤ failure k ∧ failure k ≤ 1 ∧
      failure k ≤ k * survival k ∧ 2 * bound k * failure k ≤ (gamma : ℝ) / 2 := by
  exact MDCAnomaly.survival_budget k hk

theorem comb_block (k : ℕ) : block (comb k) ∧ leaves (comb k) = k + 1 := by
  exact MDCAnomaly.comb_block k

theorem block_persistence (K : Tree) (k : ℕ) (hk : 0 < k) (hv : block K)
    (hn : leaves K = k+1) (bad : Tree → ℝ) (hb : boundedLaw K k bad) :
    let F := mixed K (failure k) bad
    (gamma : ℝ)/2 ≤ F (fork core K) - F (substBlock K rival) ∧
      ∀ t ∈ nniMoves (fork core K), (gamma : ℝ)/2 ≤ F t - F (fork core K) := by
  exact MDCAnomaly.block_persistence K k hk hv hn bad hb

theorem every_size (k : ℕ) (hk : 0 < k) :
    ∃ K, block K ∧ leaves (fork core K) = k+5 ∧
      ∀ bad, boundedLaw K k bad →
        let F := mixed K (failure k) bad
        F (substBlock K rival) < F (fork core K) ∧
          ∀ t ∈ nniMoves (fork core K), F (fork core K) < F t := by
  exact MDCAnomaly.every_size k hk

end

end MDCAnomalyChallenge
