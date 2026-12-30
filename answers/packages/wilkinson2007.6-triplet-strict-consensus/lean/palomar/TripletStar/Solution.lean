module

public import TripletStar

@[expose] public section

namespace TripletStarChallenge
open TripletStar

theorem own_clade (t : Tree) : HasClade t (leaves t) := by
  exact TripletStar.own_clade t

theorem has_union (A B : Mask) (a : Taxon) :
    has (union A B) a = (has A a || has B a) := by
  exact TripletStar.has_union A B a

theorem retained_implies_display (t : Tree) (kept : Mask → Bool)
    (hfull : leaves t = 63) (q : Triple) (h : RetainedDisplays t kept q) : Displays t q := by
  exact TripletStar.retained_implies_display t kept hfull q h

theorem separates_nontrivial (A : Mask) (q : Triple)
    (hq : q ∈ validTriples) (h : Separates A q) : Nontrivial A := by
  exact TripletStar.separates_nontrivial A q hq h

theorem retained_congr (t u : Tree) (kept : Mask → Bool) (h : SameTopology t u)
    (q : Triple) (hq : q ∈ validTriples) :
    RetainedDisplays t kept q ↔ RetainedDisplays u kept q := by
  exact TripletStar.retained_congr t u kept h q hq

theorem event_unique (t : Tree) (ht : Valid t) (q : Triple) :
    hits t q = if Displays t q then 1 else 0 := by
  exact TripletStar.event_unique t ht q

theorem display_iff (t : Tree) (ht : Valid t) (hf : leaves t = 63) (q : Triple) :
    Displays t q ↔ RetainedDisplays t (fun _ => true) q := by
  exact TripletStar.display_iff t ht hf q

theorem binary_value (P : List Tree) (t : Tree) (ht : Valid t) (hf : leaves t = 63) :
    (binary t).value P = profileScore P t := by
  exact TripletStar.binary_value P t ht hf

theorem full_upper (P : List Tree) (u : Candidate) (hf : u.full) :
    u.value P ≤ profileScore P u.tree := by
  exact TripletStar.full_upper P u hf

theorem cluster_value (P : List Tree) (u v : Candidate) (h : sameClusters u v) :
    u.value P = v.value P := by
  exact TripletStar.cluster_value P u v h

theorem binary_optimal (P : List Tree) (t : Tree) (ht : Valid t) (hf : leaves t = 63) :
    (binary t).optimal P ↔
    ∀ v, Valid v → leaves v = 63 → profileScore P v ≤ profileScore P t := by
  exact TripletStar.binary_optimal P t ht hf

theorem allStar_binary (P : List Tree) (q : Triple) (h : allStar P q) : StarDisplays P q := by
  exact TripletStar.allStar_binary P q h

theorem supported_if_voter (P : List Tree) (q : Triple) (t : Tree)
    (ho : (binary t).optimal P) (hs : StarDisplays P q) : Displays t q := by
  exact TripletStar.supported_if_voter P q t ho hs

theorem clades_laminar (t : Tree) (ht : Valid t) (A B : Mask)
    (ha : HasClade t A) (hb : HasClade t B) : Laminar A B := by
  exact TripletStar.clades_laminar t ht A B ha hb

theorem support_append (P Q : List Tree) (q : Triple) :
    supportFor (P ++ Q) q = supportFor P q + supportFor Q q := by
  exact TripletStar.support_append P Q q

theorem profileScore_append (P Q : List Tree) (t : Tree) :
    profileScore (P ++ Q) t = profileScore P t + profileScore Q t := by
  exact TripletStar.profileScore_append P Q t

theorem value_append (u : Candidate) (P Q : List Tree) :
    u.value (P ++ Q) = u.value P + u.value Q := by
  exact TripletStar.value_append u P Q

theorem value_copies (u : Candidate) (a b c : Nat) :
    u.value (copies a b c) =
      a * u.value [treeA] + b * u.value [treeB] + c * u.value [treeC] := by
  exact TripletStar.value_copies u a b c

theorem total_exact (i : Fin 10) (t : Tree) (ht : Valid t) :
    profileScore (selection i) t = total i t := by
  exact TripletStar.total_exact i t ht

theorem gap_radius (P : List Tree) (w v : Tree) (V R : Nat)
    (hfull : (binary v).full) (hv : (binary v).value P = V)
    (hne : ¬ sameClusters (binary v) (binary w))
    (hbound : ∀ u : Candidate, u.full → ¬ sameClusters u (binary w) → u.value P ≤ V) :
    Stable P w R ↔ V + R < (binary w).value P := by
  exact TripletStar.gap_radius P w v V R hfull hv hne hbound

theorem pair_bound (p : List Ballot) :
    pairFit p ≤ pairFit (chooseFirst p) ∧
    (pairFit p = pairFit (chooseFirst p) ↔ ∀ q ∈ p, q.1 = q.2.2 ∨ q.2.1 = q.2.2) := by
  exact TripletStar.pair_bound p

theorem pack_count (f : Triple → Bool) (qs : List Triple) (h : qs.length < 31) :
    pack f qs % 31 = qs.countP f := by
  exact TripletStar.pack_count f qs h

theorem agreement_eq (t u : Tree) : agreement t u = commonDigits (signatureOf t) (signatureOf u) := by
  exact TripletStar.agreement_eq t u

theorem cover_split :
    ∀ A B : Mask, disjoint A B = true → (union A B).val < 32 →
    ∀ x ∈ cover A, ∀ y ∈ cover B, (x ||| y ||| atSplit A B) ∈ cover (union A B) := by
  exact TripletStar.cover_split

theorem cover_read :
    ∀ x ∈ cover 31, commonDigits x x = 10 ∧ commonDigits (x >>> 15) (x >>> 15) = 9 ∧
    (x % 32768 = 1 ∨ x % 32768 = 32 ∨ x % 32768 = 1024) ∧
    ∀ y ∈ cover 31, commonDigits x y = commonDigits (x >>> 15) (y >>> 15) +
      (if x % 32768 = y % 32768 then 1 else 0) := by
  exact TripletStar.cover_read

theorem covered (t : Tree) (ht : Valid t) (ha : (leaves t).val < 32) :
    signatureOf t ∈ cover (leaves t) := by
  exact TripletStar.covered t ht ha

theorem read_resolution (t : Tree) (ht : Valid t) (ha : leaves t ∈ ([7,15,31] : List Mask)) :
    (Displays t (1, 2, 0) ↔ signatureOf t % 32768 = 1) ∧
    (Displays t (0, 2, 1) ↔ signatureOf t % 32768 = 32) ∧
    (Displays t (0, 1, 2) ↔ signatureOf t % 32768 = 1024) := by
  exact TripletStar.read_resolution t ht ha

theorem tail_bound (a b c w : Tree) :
    let x := signatureOf a >>> 15
    let y := signatureOf b >>> 15
    let z := signatureOf c >>> 15
    let t := signatureOf w >>> 15
    commonDigits x t + commonDigits y t + commonDigits z t + (x &&& y &&& z) % 31 ≤
      commonDigits t t + commonDigits x y + commonDigits x z + commonDigits y z := by
  exact TripletStar.tail_bound a b c w

theorem five_check :
    ∀ x ∈ choices 31 1, ∀ y ∈ choices 31 1, x ≤ y →
      (∀ z ∈ choices 31 1, barrier x y z 1) ∧
      (∀ z ∈ choices 31 32, barrier x y z 0) := by
  exact TripletStar.five_check

theorem small_check :
    ∀ A ∈ ([7, 15] : List Mask), ∀ x ∈ cover A, x % 32768 = 1 →
    ∀ y ∈ cover A, y % 32768 = 1 →
    ∀ z ∈ cover A, z % 32768 = 1 ∨ z % 32768 = 32 →
    ∀ w ∈ cover A, w % 32768 = 1024 →
      commonDigits x w + commonDigits y w + commonDigits z w ≤
      max (commonDigits x x + commonDigits y x + commonDigits z x)
        (max (commonDigits x y + commonDigits y y + commonDigits z y)
          (commonDigits x z + commonDigits y z + commonDigits z z)) := by
  exact TripletStar.small_check

theorem five_bound (a b c w : Tree)
    (ha : signatureOf a ∈ cover 31) (hb : signatureOf b ∈ cover 31)
    (hc : signatureOf c ∈ cover 31) (hw : signatureOf w ∈ cover 31)
    (hx : signatureOf a % 32768 = 1) (hy : signatureOf b % 32768 = 1)
    (hz : signatureOf c % 32768 = 1 ∨ signatureOf c % 32768 = 32)
    (ht : signatureOf w % 32768 = 1024) :
    localFit a b c w ≤ max (localFit a b c a) (max (localFit a b c b) (localFit a b c c)) := by
  exact TripletStar.five_bound a b c w ha hb hc hw hx hy hz ht

theorem small_profile (A : Mask) (hA : A ∈ ([7, 15, 31] : List Mask)) (a b c w : Tree)
    (ha : Valid a ∧ leaves a = A) (hb : Valid b ∧ leaves b = A)
    (hc : Valid c ∧ leaves c = A) (hw : Valid w ∧ leaves w = A)
    (hx : Displays a (1, 2, 0)) (hy : Displays b (1, 2, 0))
    (hz : Displays c (1, 2, 0) ∨ Displays c (0, 2, 1)) (ht : Displays w (0, 1, 2)) :
    localFit a b c w ≤ max (localFit a b c a) (max (localFit a b c b) (localFit a b c c)) := by
  exact TripletStar.small_profile A hA a b c w ha hb hc hw hx hy hz ht

theorem small_optimal_input (A : Mask) (hA : A ∈ ([7, 15, 31] : List Mask)) (a b c w : Tree)
    (ha : Valid a ∧ leaves a = A) (hb : Valid b ∧ leaves b = A)
    (hc : Valid c ∧ leaves c = A) (hw : Valid w ∧ leaves w = A)
    (hx : Displays a (1, 2, 0)) (hy : Displays b (1, 2, 0))
    (hz : Displays c (1, 2, 0) ∨ Displays c (0, 2, 1)) (ht : Displays w (0, 1, 2))
    (ho : ∀ t, Valid t → leaves t = A → localFit a b c t ≤ localFit a b c w) :
    ∃ t ∈ ([a,b,c] : List Tree), ¬ Displays t (0, 1, 2) ∧
      ∀ u, Valid u → leaves u = A → localFit a b c u ≤ localFit a b c t := by
  exact TripletStar.small_optimal_input A hA a b c w ha hb hc hw hx hy hz ht ho

theorem tied_example :
    (∀ t ∈ [tieA, tieB, tieC, tieW], Valid t ∧ Proper t ∧ leaves t = 31) ∧
    [tieA, tieB, tieC, tieW].Pairwise (fun t u => ¬ SameTopology t u) ∧
    (∀ t ∈ [tieA, tieB, tieC], ¬ Displays t (1, 3, 2)) ∧ Displays tieW (1, 3, 2) ∧
    ([tieA, tieB, tieC, tieW].map (localFit tieA tieB tieC)) = [15, 15, 14, 15] ∧
    ∀ t, Valid t → leaves t = 31 → localFit tieA tieB tieC t ≤ 15 := by
  exact TripletStar.tied_example

theorem panel_facts :
    DistinctInputs panel ∧ (∀ t ∈ panel, Contradicts t) ∧
    Valid center ∧ Proper center ∧ leaves center = 63 ∧ Displays center (0, 2, 1) ∧
    Separates 53 (0, 2, 1) ∧
    (panel.map fun t => profileScore [t] center) = [11, 10, 11] ∧
    (panel.map fun t => panel.map fun u => profileScore [u] t) =
      [[20, 5, 5], [5, 20, 5], [5, 5, 20]] := by
  exact TripletStar.panel_facts

theorem center_full : (binary center).full := by
  exact TripletStar.center_full

theorem center_value (a b c : Nat) : (binary center).value (copies a b c) = centerScore a b c := by
  exact TripletStar.center_value a b c

theorem input_values (a b c : Nat) :
    (binary treeA).value (copies a b c) = 20 * a + 5 * b + 5 * c ∧
    (binary treeB).value (copies a b c) = 5 * a + 20 * b + 5 * c ∧
    (binary treeC).value (copies a b c) = 5 * a + 5 * b + 20 * c := by
  exact TripletStar.input_values a b c

theorem copies_facts (a b c : Nat) :
    ∀ t ∈ copies a b c, Valid t ∧ Proper t ∧ leaves t = 63 ∧ Contradicts t := by
  exact TripletStar.copies_facts a b c

theorem best_voter (a b c : Nat) :
    ∃ t ∈ panel, (binary t).full ∧ (0 < a + b + c → t ∈ copies a b c) ∧
      (binary t).value (copies a b c) = voterScore a b c := by
  exact TripletStar.best_voter a b c

theorem panel_splits (i : Fin 10) (A B : Mask) (hd : disjoint A B = true) :
    budget i A + budget i B + cut i A B ≤ budget i (union A B) := by
  exact TripletStar.panel_splits i A B hd

theorem panel_budgets :
    budget 1 63 = 20 ∧ budget 2 63 = 20 ∧ budget 4 63 = 20 ∧
    budget 3 63 = 25 ∧ budget 5 63 = 25 ∧ budget 6 63 = 25 ∧ budget 7 63 = 32 := by
  exact TripletStar.panel_budgets

theorem panel_split_gap (i : Fin 10) (hi : i ∈ blocks)
    (A B : Mask) (hd : disjoint A B = true) (hg : centerPart (union A B))
    (hs : budget i (union A B) ≤ budget i A + budget i B + cut i A B + tolerance i) :
    centerPart A ∧ centerPart B ∧
    ∀ F ∈ internal, subset F (union A B) = true →
      F = union A B ∨ subset F A = true ∨ subset F B = true := by
  exact TripletStar.panel_split_gap i hi A B hd hg hs

theorem block_facts :
    budget 8 63 = 40 ∧ budget 9 63 = 44 ∧
    (∀ i ∈ blocks, DistinctInputs (selection i) ∧ (∀ t ∈ selection i, Contradicts t) ∧
      profileScore (selection i) center = budget i 63) := by
  exact TripletStar.block_facts

theorem center_clades (F : Mask) (hf : Nontrivial F) :
    HasClade center F ↔ F ∈ internal := by
  exact TripletStar.center_clades F hf

theorem center_losses :
    (blocks.map fun i => internal.map fun F =>
      retainedProfileScore (selection i) center (fun A => decide (A ≠ F))) =
    [[25, 28, 28, 22], [29, 36, 36, 26], [33, 39, 40, 28]] := by
  exact TripletStar.center_losses

theorem panel_bound (i : Fin 10) (t : Tree) (ht : Valid t) :
    total i t ≤ budget i (leaves t) := by
  exact TripletStar.panel_bound i t ht

theorem panel_value_bound (i : Fin 10) (u : Candidate) (hu : u.full) :
    u.value (selection i) ≤ budget i 63 := by
  exact TripletStar.panel_value_bound i u hu

theorem panel_near (i : Fin 10) (hi : i ∈ blocks) (t : Tree) (ht : Valid t)
    (hfull : leaves t = 63) (hs : budget i 63 ≤ profileScore (selection i) t + tolerance i) :
    SameTopology t center := by
  exact TripletStar.panel_near i hi t ht hfull hs

theorem panel_forced (i : Fin 10) (hi : i ∈ blocks) (u : Candidate) (hu : u.full)
    (hs : budget i 63 ≤ u.value (selection i) + tolerance i) :
    sameClusters u (binary center) := by
  exact TripletStar.panel_forced i hi u hu hs

theorem panel_gap (u : Candidate) (hu : u.full) (hn : ¬ sameClusters u (binary center)) :
    u.value panel ≤ 30 := by
  exact TripletStar.panel_gap u hu hn

theorem coefficient_bound (u : Candidate) (hu : u.full) (hne : ¬ sameClusters u (binary center)) :
    u.value [treeA] - 5 + (u.value [treeB] - 5) + (u.value [treeC] - 5) ≤ 15 := by
  exact TripletStar.coefficient_bound u hu hne

theorem other_bound (a b c : Nat) (u : Candidate) (hu : u.full)
    (hne : ¬ sameClusters u (binary center)) : u.value (copies a b c) ≤ voterScore a b c := by
  exact TripletStar.other_bound a b c u hu hne

theorem weighted_maximum (a b c : Nat) :
    (∀ u : Candidate, u.full → u.value (copies a b c) ≤ max (centerScore a b c) (voterScore a b c)) ∧
    ∃ u : Candidate, u.full ∧ u.value (copies a b c) = max (centerScore a b c) (voterScore a b c) := by
  exact TripletStar.weighted_maximum a b c

theorem voter_optimal (a b c : Nat) (h : centerScore a b c ≤ voterScore a b c) :
    ∃ t ∈ panel, (0 < a + b + c → t ∈ copies a b c) ∧ (binary t).optimal (copies a b c) := by
  exact TripletStar.voter_optimal a b c h

theorem center_optimal (a b c : Nat) (h : voterScore a b c ≤ centerScore a b c) :
    (binary center).optimal (copies a b c) := by
  exact TripletStar.center_optimal a b c h

theorem weighted_unique (a b c : Nat) (h : voterScore a b c < centerScore a b c)
    (u : Candidate) (hu : u.full) : u.optimal (copies a b c) ↔ sameClusters u (binary center) := by
  exact TripletStar.weighted_unique a b c h u hu

theorem weighted_stability (a b c R : Nat) :
    Stable (copies a b c) center R ↔ voterScore a b c + R < centerScore a b c := by
  exact TripletStar.weighted_stability a b c R

theorem weighted_star (a b c : Nat) :
    allStar (copies a b c) (0, 2, 1) ↔ voterScore a b c < centerScore a b c := by
  exact TripletStar.weighted_star a b c

theorem weighted_binary_star (a b c : Nat) :
    StarDisplays (copies a b c) (0, 2, 1) ↔ voterScore a b c < centerScore a b c := by
  exact TripletStar.weighted_binary_star a b c

theorem active_weights (a b c : Nat) (h : voterScore a b c < centerScore a b c) :
    0 < a ∧ 0 < b ∧ 0 < c := by
  exact TripletStar.active_weights a b c h

theorem all_failures (a b c : Nat) (hpos : 0 < a + b + c) (q : Triple) (hq : q ∈ validTriples) :
    ((∀ t ∈ copies a b c, ¬ Displays t q) ∧
      (StarDisplays (copies a b c) q ∨ allStar (copies a b c) q)) ↔
      q = (0, 2, 1) ∧ voterScore a b c < centerScore a b c := by
  exact TripletStar.all_failures a b c hpos q hq

theorem panel_example :
    DistinctInputs panel ∧ (∀ t ∈ panel, Contradicts t) ∧
    (binary center).optimal panel ∧ (binary center).value panel = 32 ∧
    (∀ u : Candidate, u.full → ¬ sameClusters u (binary center) → u.value panel ≤ 30) ∧
    StarDisplays panel (0, 2, 1) ∧ allStar panel (0, 2, 1) ∧
    (∀ R : Nat, Stable panel center R ↔ R < 2) := by
  exact TripletStar.panel_example

theorem triangle (a b c : Nat) :
    voterScore a b c < centerScore a b c ↔
      9*a < 5*b + 6*c ∧ 10*b < 6*a + 6*c ∧ 9*c < 6*a + 5*b := by
  exact TripletStar.triangle a b c

theorem balanced (N : Nat) (hN : 3 ≤ N) :
    let m := (N + 2) / 3
    m + (N - 2*m) + m = N ∧
    centerScore m (N - 2*m) m + 13*m = voterScore m (N - 2*m) m + 5*N ∧
    ∀ a b c, a + b + c = N → centerScore a b c + 13*m ≤ voterScore a b c + 5*N := by
  exact TripletStar.balanced N hN

theorem panel_sizes (N : Nat) (hN : 3 ≤ N) :
    (∃ a b c, a + b + c = N ∧ allStar (copies a b c) (0, 2, 1)) ↔
      N = 3 ∨ N = 6 ∨ N = 8 ∨ N = 9 ∨ N = 11 ∨ N = 12 ∨ 14 ≤ N := by
  exact TripletStar.panel_sizes N hN

theorem block_forces (i : Fin 10) (hi : i ∈ blocks) :
    Forces (selection i) (budget i 63) (tolerance i + 1) := by
  exact TripletStar.block_forces i hi

theorem append_forces (P Q : List Tree) (s d r e : Nat) (hp : Forces P s d) (hq : Forces Q r e) :
    Forces (P ++ Q) (s + r) (d + e) := by
  exact TripletStar.append_forces P Q s d r e hp hq

theorem force_consequences (P : List Tree) (s d : Nat) (hp : Forces P s d) :
    (binary center).optimal P ∧
    (∀ u : Candidate, u.full → (u.optimal P ↔ sameClusters u (binary center))) ∧
    StarDisplays P (0, 2, 1) ∧ allStar P (0, 2, 1) := by
  exact TripletStar.force_consequences P s d hp

theorem every_size (N : Nat) (hN : 3 ≤ N) :
    ∃ P : List Tree, P.length = N ∧
    (∀ t ∈ P, Valid t ∧ Proper t ∧ leaves t = 63 ∧ Contradicts t) ∧
    (binary center).optimal P ∧
    (∀ u : Candidate, u.full → (u.optimal P ↔ sameClusters u (binary center))) ∧
    StarDisplays P (0, 2, 1) ∧ allStar P (0, 2, 1) := by
  exact TripletStar.every_size N hN

theorem profile_facts : DistinctInputs profile ∧ (∀ t ∈ profile, Contradicts t) ∧ Proper witness := by
  exact TripletStar.profile_facts

theorem weights_correct :
    ((validTriples.map fun q => (q, support q)).filter
      (fun qw => decide (qw.2 ≠ 0))) = weights := by
  exact TripletStar.weights_correct

theorem fitScore_eq_score (t : Tree) : fitScore t = score t := by
  exact TripletStar.fitScore_eq_score t

theorem sum_raw (t : Tree) :
    (weights.map fun qw => qw.2 * hits t qw.1).sum = rawScore t := by
  exact TripletStar.sum_raw t

theorem score_le_rawScore (t : Tree) : score t ≤ rawScore t := by
  exact TripletStar.score_le_rawScore t

theorem fitScore_le_rawScore (t : Tree) : fitScore t ≤ rawScore t := by
  exact TripletStar.fitScore_le_rawScore t

theorem inputs_valid : ∀ t ∈ profile, Valid t ∧ leaves t = 63 := by
  exact TripletStar.inputs_valid

theorem witness_valid : Valid witness ∧ leaves witness = 63 := by
  exact TripletStar.witness_valid

theorem attainment : fitScore witness = 40 := by
  exact TripletStar.witness_score

theorem unsupported_triplet : ∀ t ∈ profile, ¬ Displays t (0, 2, 1) := by
  exact TripletStar.unsupported_triplet

theorem witness_displays_unsupported : Displays witness (0, 2, 1) := by
  exact TripletStar.witness_displays_unsupported

theorem input_triple_counts :
    (profile.map fun t => (validTriples.filter fun q => decide (Displays t q)).length) =
      [20, 20, 20, 20] := by
  exact TripletStar.input_triple_counts

theorem input_scores : (profile.map fitScore) = [39, 32, 34, 39] := by
  exact TripletStar.input_scores

theorem retained_inputs_faithful :
    ∀ t ∈ profile, ∀ q : Triple, q ∈ validTriples →
      (RetainedDisplays t (fun _ => true) q ↔ Displays t q) := by
  exact TripletStar.retained_inputs_faithful

theorem retained_profile_identity (t : Tree) (kept : Mask → Bool) :
    retainedProfileScore profile t kept = retainedScore t kept := by
  exact TripletStar.retained_profile_identity t kept

theorem exact_fit (t : Tree) (ht : Valid t) : fitScore t = rawScore t := by
  exact TripletStar.exact_fit t ht

theorem split_certificate (A B : Mask) (hd : disjoint A B = true) :
    upper A + upper B + crossScore A B ≤ upper (union A B) := by
  exact TripletStar.split_certificate A B hd

theorem avoiding_certificate (F A B : Mask) (hf : F ∈ forcedClades)
    (hd : disjoint A B = true) (ha : A ≠ F) (hb : B ≠ F) (hu : union A B ≠ F) :
    avoidingUpper F A + avoidingUpper F B + crossScore A B ≤
      avoidingUpper F (union A B) := by
  exact TripletStar.avoiding_certificate F A B hf hd ha hb hu

theorem upper_full : upper 63 = 40 := by
  exact TripletStar.upper_full

theorem avoiding_full (F : Mask) (hf : F ∈ forcedClades) : avoidingUpper F 63 ≤ 39 := by
  exact TripletStar.avoiding_full F hf

theorem rawScore_le_upper (t : Tree) (ht : Valid t) : rawScore t ≤ upper (leaves t) := by
  exact TripletStar.rawScore_le_upper t ht

theorem rawScore_le_avoiding (F : Mask) (hf : F ∈ forcedClades)
    (t : Tree) (ht : Valid t) (hn : ¬ HasClade t F) :
    rawScore t ≤ avoidingUpper F (leaves t) := by
  exact TripletStar.rawScore_le_avoiding F hf t ht hn

theorem avoiding_score_le_39 (F : Mask) (hf : F ∈ forcedClades)
    (t : Tree) (ht : Valid t) (hfull : leaves t = 63) (hn : ¬ HasClade t F) :
    fitScore t ≤ 39 := by
  exact TripletStar.avoiding_score_le_39 F hf t ht hfull hn

theorem maximum (t : Tree) (ht : Valid t) (hfull : leaves t = 63) : fitScore t ≤ 40 := by
  exact TripletStar.fitScore_le_40 t ht hfull

theorem forced_clades (t : Tree) (ht : Valid t)
    (hfull : leaves t = 63) (hs : fitScore t = 40) :
    ∀ F ∈ forcedClades, HasClade t F := by
  exact TripletStar.optimizer_forced_clades t ht hfull hs

theorem common_optimal_clade : CommonOptimalClade profile 61 := by
  exact TripletStar.common_optimal_clade

theorem strict_failure :
    (∀ t ∈ profile, Valid t ∧ leaves t = 63) ∧
    (∀ t ∈ profile, ¬ Displays t (0, 2, 1)) ∧
    StarDisplays profile (0, 2, 1) := by
  exact TripletStar.strict_consensus_counterexample

theorem witness_clades (A : Mask) (h : Nontrivial A) :
    HasClade witness A ↔ A ∈ forcedClades := by
  exact TripletStar.witness_clades A h

theorem unique_topology (t : Tree) (ht : Valid t)
    (hfull : leaves t = 63) (hs : fitScore t = 40) : SameTopology t witness := by
  exact TripletStar.optimizer_unique_topology t ht hfull hs

theorem contractions :
    contractionScore 15 = 40 ∧ ∀ k : Contraction, k ≠ 15 → contractionScore k ≤ 38 := by
  exact TripletStar.proper_contractions_lose

theorem distinguishing_triples :
    support (0, 5, 4) = 2 ∧ support (0, 4, 3) = 3 ∧
    support (3, 4, 2) = 2 ∧ support (2, 3, 1) = 2 ∧
    (∀ A : Mask, HasClade witness A → Separates A (0, 5, 4) → A = 33) ∧
    (∀ A : Mask, HasClade witness A → Separates A (0, 4, 3) → A = 49) ∧
    (∀ A : Mask, HasClade witness A → Separates A (3, 4, 2) → A = 57) ∧
    (∀ A : Mask, HasClade witness A → Separates A (2, 3, 1) → A = 61) := by
  exact TripletStar.distinguishing_triples

theorem witness_losses : ((List.finRange 16).map contractionScore) =
    [0, 8, 20, 22, 24, 28, 32, 34, 18, 24, 32, 34, 30, 34, 38, 40] := by
  exact TripletStar.witness_losses

theorem retainedScore_le_base (t : Tree) (kept : Mask → Bool) (hfull : leaves t = 63) :
    retainedScore t kept ≤ fitScore t := by
  exact TripletStar.retainedScore_le_base t kept hfull

theorem retained_maximum (t : Tree) (kept : Mask → Bool) (ht : Valid t)
    (hfull : leaves t = 63) : retainedScore t kept ≤ 40 := by
  exact TripletStar.retained_upper t kept ht hfull

theorem retainedScore_congr (t u : Tree) (kept : Mask → Bool) (h : SameTopology t u) :
    retainedScore t kept = retainedScore u kept := by
  exact TripletStar.retainedScore_congr t u kept h

theorem retained_witness_score (kept : Mask → Bool) :
    retainedScore witness kept = contractionScore (retentionCode kept) := by
  exact TripletStar.retained_witness_score kept

theorem retained_attainment : retainedScore witness (fun _ => true) = 40 := by
  exact TripletStar.retained_witness_attainment

theorem retained_forced (t : Tree) (kept : Mask → Bool) (ht : Valid t)
    (hfull : leaves t = 63) (hs : retainedScore t kept = 40) :
    ∀ F ∈ forcedClades, HasClade t F ∧ kept F = true := by
  exact TripletStar.retained_optimizer_forced t kept ht hfull hs

theorem retained_failure :
    (∀ t ∈ profile, Valid t ∧ leaves t = 63) ∧
    (∀ t ∈ profile, ¬ Displays t (0, 2, 1)) ∧ RetainedStarDisplays (0, 2, 1) := by
  exact TripletStar.retained_strict_consensus_counterexample

theorem full_witness (u : Candidate) (hu : u.full) :
    u.value profile = 40 ↔ sameClusters u (binary witness) := by
  exact TripletStar.full_witness u hu

theorem repeatedProfile_succ (k : Nat) :
    repeatedProfile (k + 1) = profile ++ repeatedProfile k := by
  exact TripletStar.repeatedProfile_succ k

theorem replication (k : Nat) (t : Tree) :
    profileScore (repeatedProfile k) t = k * fitScore t := by
  exact TripletStar.repeated_score k t

theorem repeated_max (k : Nat) :
    profileScore (repeatedProfile k) witness = k * 40 ∧
    ∀ t, Valid t → leaves t = 63 → profileScore (repeatedProfile k) t ≤ k * 40 := by
  exact TripletStar.repeated_maximum k

theorem repeated_forced_clade (k : Nat) (hk : 0 < k) :
    CommonOptimalClade (repeatedProfile k) 61 := by
  exact TripletStar.repeated_forced_clade k hk

theorem repeated_failure (k : Nat) (hk : 0 < k) :
    StarDisplays (repeatedProfile k) (0, 2, 1) := by
  exact TripletStar.repeated_strict_failure k hk

theorem robustness (k B : Nat) (hgap : B < k) (bonus : Tree → Nat)
    (hbonus : ∀ t, Valid t → leaves t = 63 → bonus t ≤ B)
    (t : Tree) (ht : Valid t) (hf : leaves t = 63)
    (hopt : profileScore (repeatedProfile k) witness + bonus witness ≤
      profileScore (repeatedProfile k) t + bonus t) :
    ∀ F ∈ forcedClades, HasClade t F := by
  exact TripletStar.perturbation_robustness k B hgap bonus hbonus t ht hf hopt

theorem retained_replication (k : Nat) (t : Tree) (kept : Mask → Bool) :
    retainedProfileScore (repeatedProfile k) t kept = k * retainedScore t kept := by
  exact TripletStar.retained_repeated_score k t kept

theorem retained_repeated_max (k : Nat) :
    retainedProfileScore (repeatedProfile k) witness (fun _ => true) = k * 40 ∧
    ∀ t kept, Valid t → leaves t = 63 →
      retainedProfileScore (repeatedProfile k) t kept ≤ k * 40 := by
  exact TripletStar.retained_repeated_maximum k

theorem retained_repeated_forced (k : Nat) (hk : 0 < k)
    (t : Tree) (kept : Mask → Bool) (ht : Valid t) (hf : leaves t = 63)
    (hs : retainedProfileScore (repeatedProfile k) t kept = k * 40) :
    ∀ F ∈ forcedClades, HasClade t F ∧ kept F = true := by
  exact TripletStar.retained_repeated_forced k hk t kept ht hf hs

theorem retained_robustness (k B : Nat) (hgap : B < k)
    (bonus : Tree → (Mask → Bool) → Nat)
    (hbonus : ∀ t kept, Valid t → leaves t = 63 → bonus t kept ≤ B)
    (t : Tree) (kept : Mask → Bool) (ht : Valid t) (hf : leaves t = 63)
    (hopt : retainedProfileScore (repeatedProfile k) witness (fun _ => true) +
        bonus witness (fun _ => true) ≤
      retainedProfileScore (repeatedProfile k) t kept + bonus t kept) :
    ∀ F ∈ forcedClades, HasClade t F ∧ kept F = true := by
  exact TripletStar.retained_perturbation_robustness k B hgap bonus hbonus t kept ht hf hopt

theorem witness_gap (k : Nat) (u : Candidate) (hu : u.full) (hne : ¬ sameClusters u (binary witness)) :
    u.value (repeatedProfile k) ≤ k * 39 := by
  exact TripletStar.witness_gap k u hu hne

theorem witness_stability (k R : Nat) : Stable (repeatedProfile k) witness R ↔ R < k := by
  exact TripletStar.witness_stability k R

theorem witness_repeated (k : Nat) (hk : 0 < k) :
    (∀ t ∈ repeatedProfile k, Valid t ∧ Proper t ∧ leaves t = 63 ∧ Contradicts t) ∧
    (binary witness).optimal (repeatedProfile k) ∧
    (∀ u : Candidate, u.full → (u.optimal (repeatedProfile k) ↔ sameClusters u (binary witness))) ∧
    allStar (repeatedProfile k) (0, 2, 1) := by
  exact TripletStar.witness_repeated k hk

end TripletStarChallenge
