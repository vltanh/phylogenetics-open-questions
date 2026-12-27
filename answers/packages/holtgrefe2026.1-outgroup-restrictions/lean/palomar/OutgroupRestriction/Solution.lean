module

public import OutgroupRestriction

@[expose] public section

namespace OutgroupRestriction
open Relation

theorem rooted_orientation_unique {V : Type*} (adjacent : V → V → Prop)
    (depth : V → ℕ) (first second : V → V → Prop)
    (hfirst : ∀ u v, first u v ↔ adjacent u v ∧ depth u + 1 = depth v)
    (hsecond : ∀ u v, second u v ↔ adjacent u v ∧ depth u + 1 = depth v) :
    first = second := by
  exact OutgroupRestrictionProof.rooted_orientation_unique adjacent depth first second hfirst hsecond

theorem force_orientation {V : Type*} (root : V) (P Q : V → V → Prop)
    (reach : ∀ v, ReflTransGen P root v)
    (cover : ∀ x y, P x y ∨ P y x ↔ Q x y ∨ Q y x)
    (pa : ∀ x y, P x y → ¬ P y x) (qa : ∀ x y, Q x y → ¬ Q y x)
    (start : ∀ v, ¬ Q v root)
    (unique : ∀ x y z, Q x z → Q y z → x = y) :
    P = Q := by
  exact OutgroupRestrictionProof.force_orientation root P Q reach cover pa qa start unique

theorem marked_inverse {M V : Type*} (attach : V → M) (root : M → V)
    (eligible : M → Prop) (inverse : ∀ N, eligible N → attach (root N) = N)
    (N P : M) (hn : eligible N) (hp : eligible P) :
    root N = root P ↔ N = P := by
  exact OutgroupRestrictionProof.marked_inverse attach root eligible inverse N P hn hp

theorem nested_agreement {L V : Type*} [DecidableEq L] (X : Finset L)
    (q : ℕ) (F G : Finset L → V)
    (nested : ∀ S ⊆ X, ∀ T ⊆ S, 2 ≤ T.card → F S = G S → F T = G T)
    (fixed : ∀ S ⊆ X, S.card = min q X.card → F S = G S) :
    Agree X q F G := by
  exact OutgroupRestrictionProof.nested_agreement X q F G nested fixed

theorem ordinary_to_deletions {L V R : Type*} (X : Finset L) (k : ℕ)
    (F G : Finset L → V) (cut : V → Finset L → Prop) (cards : V → L → Card L V)
    (read : V → Finset L → R) (inside : Card L V → Finset L → R)
    (nested : ∀ S ⊆ X, k + 2 ≤ S.card → ¬ HasSplit S (F S) cut →
      ¬ HasSplit S (G S) cut → ∀ T ⊆ S, T.card = k + 1 → ∀ x ∈ S, x ∉ T →
        read (F S) T = inside (cards (F S) x) T ∧ read (G S) T = inside (cards (G S) x) T)
    (encoding : ∀ S ⊆ X, k + 2 ≤ S.card → ¬ HasSplit S (F S) cut →
      ¬ HasSplit S (G S) cut →
      (∀ T ⊆ S, T.card = k + 1 → read (F S) T = read (G S) T) → F S = G S) :
    OrdinaryEncoding X k F G cut cards := by
  exact OutgroupRestrictionProof.ordinary_to_deletions X k F G cut cards read inside nested encoding

theorem rooted_witness_counts :
    (reticulations withTwoReticulations).card = 2 ∧
    (reticulations afterCollapse).card = 0 := by
  exact OutgroupRestrictionProof.rooted_witness_counts

theorem witness_two_attachment_collapse :
    collapseTwoAttachment retainedBlob 0 10 withTwoReticulations = afterCollapse := by
  exact OutgroupRestrictionProof.witness_two_attachment_collapse

theorem restriction_witness :
    Binary lossInput {1,7,8,9} ∧ Binary treeInput {1,7,8,9} ∧
    reduceAt (removeVertex lossInput 7) 3 = withTwoReticulations ∧
    reduceAt (removeVertex treeInput 7) 3 = afterCollapse := by
  exact OutgroupRestrictionProof.restriction_witness

theorem level_one_leaves {V : Type*} (internal : Finset V) (leaves : ℕ)
    (degree : V → ℕ) (nonempty : 1 ≤ internal.card + leaves)
    (tree : (∑ v ∈ internal, degree v) + leaves = 2 * (internal.card + leaves - 1))
    (bound : ∀ v ∈ internal, 2 ≤ degree v) :
    2 ≤ leaves := by
  exact OutgroupRestrictionProof.level_one_leaves internal leaves degree nonempty tree bound

theorem no_source_examples :
    Increasing pairedBlobs ∧ Binary pairedBlobs {7,8,13,14} ∧
    reticulations pairedBlobs = {5,6,11,12} ∧ PendantRetics pairedBlobs {7,8,13,14} ∧
    Increasing simpleBlob ∧ Binary simpleBlob {8,9,10} ∧
    reticulations simpleBlob = {5,6,7} ∧ PendantRetics simpleBlob {8,9,10} := by
  exact OutgroupRestrictionProof.no_source_examples

theorem padded_witness_bound {L : Type*} [DecidableEq L]
    (taxa crucial : Finset L) (outgroup : L) (level : ℕ)
    (hq : 3 ≤ taxa.card) (hlevel : crucial.card ≤ level)
    (hsub : crucial ⊆ taxa) (hout : outgroup ∈ taxa) :
    max 3 (insert outgroup crucial).card ≤ queryArity taxa.card level := by
  exact OutgroupRestrictionProof.padded_witness_bound taxa crucial outgroup level hq hlevel hsub hout

theorem eligible_iff_padded_checks {L : Type*} [DecidableEq L] (taxa : Finset L)
    (o : L) (q : ℕ) (eligible : Finset L → Prop) (hq : q ≤ taxa.card)
    (hereditary : ∀ small large : Finset L, o ∈ small → small ⊆ large →
      large ⊆ taxa → eligible large → eligible small)
    (witness : ¬ eligible taxa → ∃ small ⊆ taxa,
      o ∈ small ∧ small.card ≤ q ∧ ¬ eligible small) :
    eligible taxa ↔ ∀ sample ⊆ taxa, o ∈ sample → sample.card = q → eligible sample := by
  exact OutgroupRestrictionProof.eligible_iff_padded_checks taxa o q eligible hq hereditary witness

theorem local_from_branches {L : Type*} [DecidableEq L] (X : Finset L) (o : L)
    (level : ℕ) (eligible : Finset L → Prop) (ho : o ∈ X)
    (hereditary : ∀ S T : Finset L, 3 ≤ S.card → o ∈ S → S ⊆ T → T ⊆ X →
      eligible T → eligible S)
    (branches : 3 ≤ X.card → ¬ eligible X →
      ∃ R ⊆ X, 3 ≤ R.card ∧ o ∈ R ∧ ∃ C ⊆ R, C.card ≤ level ∧
        ∀ S ⊆ R, 3 ≤ S.card → o ∈ S → C ⊆ S → ¬ eligible S) :
    eligible X ↔ ∀ S ⊆ X, o ∈ S → S.card = queryArity X.card level → eligible S := by
  exact OutgroupRestrictionProof.local_from_branches X o level eligible ho hereditary branches

theorem common_sources {L M : Type*} [DecidableEq L] (S : Finset L) (k : ℕ)
    (F G : Finset L → M) (o : L) (eligible : M → L → Prop) (ho : o ∈ S)
    (size : 3 ≤ S.card) (level : 2 ≤ k) (obs : Agree S (k + 2) F G)
    (hf : EligibilityLaws S k o eligible F) (hg : EligibilityLaws S k o eligible G) :
    eligible (F S) o ↔ eligible (G S) o := by
  exact OutgroupRestrictionProof.common_sources S k F G o eligible ho size level obs hf hg

theorem common_cuts {L V : Type*} [DecidableEq L] (X S : Finset L)
    (F G : Finset L → V) (cut : V → Finset L → Prop)
    (sx : S ⊆ X) (small : Agree X 3 F G)
    (hf : CutTest S F cut) (hg : CutTest S G cut) :
    ∀ A ⊂ S, 2 ≤ A.card → (cut (F S) A ↔ cut (G S) A) := by
  exact OutgroupRestrictionProof.common_cuts X S F G cut sx small hf hg

theorem loss_budget (before tree hidden outside : ℕ)
    (level : before ≤ 3) (drop : hidden + outside < before)
    (balance : tree + 2 * hidden = 2 * tree + hidden)
    (source : 3 ≤ tree + hidden) :
    before = 3 ∧ hidden = 2 ∧ tree = 2 ∧ outside = 0 := by
  exact OutgroupRestrictionProof.loss_budget before tree hidden outside level drop balance source

theorem diamond_unique (ab ac ad bc bd cd : ℕ)
    (simple : ab ≤ 1 ∧ ac ≤ 1 ∧ ad ≤ 1 ∧ bc ≤ 1 ∧ bd ≤ 1 ∧ cd ≤ 1)
    (a : ab + ac + ad = 2) (b : ab + bc + bd = 3)
    (c : ac + bc + cd = 3) (d : ad + bd + cd = 2) :
    ab = 1 ∧ ac = 1 ∧ ad = 0 ∧ bc = 1 ∧ bd = 1 ∧ cd = 1 := by
  exact OutgroupRestrictionProof.diamond_unique ab ac ad bc bd cd simple a b c d

theorem two_protected {L V : Type*} [DecidableEq L]
    (S : Finset L) (k : ℕ) (count : V → ℕ) (D : L → Card L V)
    (size : k + 2 ≤ S.card) (hp : ProtectedBy S k count D) :
    ∃ y ∈ S, ∃ z ∈ S, y ≠ z ∧ 0 < count (D y).view ∧ 0 < count (D z).view := by
  exact OutgroupRestrictionProof.two_protected S k count D size hp

theorem decode_traces {L : Type*} (S A : Finset L) (y z t : L)
    (hA : A ⊂ S) (yz : y ≠ z) (ht : t ∈ S) (ty : t ≠ y) (tz : t ≠ z) :
    decodeCut S t (traceCut S A y) (traceCut S A z) = A := by
  exact OutgroupRestrictionProof.decode_traces S A y z t hA yz ht ty tz

theorem trace_rigidity {L : Type*} [DecidableEq L] (S A B : Finset L) (y z : L)
    (hs : 3 ≤ S.card) (hA : A ⊂ S) (hB : B ⊂ S) (yz : y ≠ z)
    (hy : traceCut S A y = traceCut S B y) (hz : traceCut S A z = traceCut S B z) :
    A = B := by
  exact OutgroupRestrictionProof.trace_rigidity S A B y z hs hA hB yz hy hz

theorem one_probe_ambiguous :
    traceCut {0,1,2,3} {0} (0 : ℕ) = traceCut {0,1,2,3} ∅ 0 ∧
    ({0} : Finset ℕ) ≠ ∅ := by
  exact OutgroupRestrictionProof.one_probe_ambiguous

theorem trim_trace {L : Type*} [DecidableEq L] (S A : Finset L) (y : L) :
    incidence (S.erase y) (trimCut S A y) = traceCut S A y := by
  exact OutgroupRestrictionProof.trim_trace S A y

theorem lift_cards {L V : Type*} [DecidableEq L] (S : Finset L) (k : ℕ)
    (count : V → ℕ) (probe : Card L V → L → Finset L)
    (D E : L → Card L V) (four : 4 ≤ S.card) (size : k + 2 ≤ S.card)
    (hd : CardLaws S count probe D) (he : CardLaws S count probe E)
    (hp : ProtectedBy S k count D) (eq : ∀ x ∈ S, (D x).view = (E x).view) :
    ∀ x ∈ S, D x = E x := by
  exact OutgroupRestrictionProof.lift_cards S k count probe D E four size hd he hp eq

theorem marked_transfer {L V R : Type*} [DecidableEq L] (X : Finset L) (k : ℕ)
    (F G : Finset L → V) (cut : V → Finset L → Prop)
    (count : V → ℕ) (probe : Card L V → L → Finset L)
    (cards : V → L → Card L V) (read : V → Finset L → R) (inside : Card L V → Finset L → R)
    (level : 2 ≤ k) (n : 2 ≤ X.card)
    (queries : Agree X (k + 1) F G)
    (test : ∀ S ⊆ X, k + 2 ≤ S.card → CutTest S F cut ∧ CutTest S G cut)
    (graft : ∀ S ⊆ X, ∀ A ⊂ S, 2 ≤ A.card → ∀ a ∈ A,
      cut (F S) A → cut (G S) A → F A = G A →
      F (insert a (S \ A)) = G (insert a (S \ A)) → F S = G S)
    (geometry : ∀ S ⊆ X, k + 2 ≤ S.card → ¬ HasSplit S (F S) cut →
      ¬ HasSplit S (G S) cut → SimpleCards S k count probe cards F ∧
        SimpleCards S k count probe cards G)
    (nest : OrdinaryNesting X k F G cut cards read inside)
    (arity : OrdinaryArity X k F G cut read) :
    F X = G X := by
  exact OutgroupRestrictionProof.marked_transfer X k F G cut count probe cards read inside level n queries test graft geometry nest arity

theorem marked_queries {L M V : Type*} [DecidableEq L] (S : Finset L) (k : ℕ)
    (F G : Finset L → M) (o : L) (root : L → M → V) (ho : o ∈ S)
    (obs : Agree S (k + 2) F G) :
    Agree (S.erase o) (k + 1) (anchored o root F) (anchored o root G) := by
  exact OutgroupRestrictionProof.marked_queries S k F G o root ho obs

theorem marked_family {L M V R : Type*} [DecidableEq L] (S : Finset L) (k : ℕ)
    (F G : Finset L → M) (o : L) (root : L → M → V) (attach : L → V → M)
    (cut : V → Finset L → Prop) (count : V → ℕ) (probe : Card L V → L → Finset L)
    (cards : V → L → Card L V) (read : V → Finset L → R) (inside : Card L V → Finset L → R)
    (eligible : M → Prop) (fo : eligible (F S)) (go : eligible (G S))
    (restore : ∀ v, eligible v → attach o (root o v) = v)
    (level : 2 ≤ k) (ho : o ∈ S) (size : 3 ≤ S.card)
    (obs : Agree (S.erase o) (k + 1) (anchored o root F) (anchored o root G))
    (input : RootedInputs (S.erase o) k (anchored o root F) (anchored o root G)
      cut count probe cards)
    (nest : OrdinaryNesting (S.erase o) k (anchored o root F) (anchored o root G)
      cut cards read inside)
    (arity : OrdinaryArity (S.erase o) k (anchored o root F) (anchored o root G) cut read) :
    F S = G S := by
  exact OutgroupRestrictionProof.marked_family S k F G o root attach cut count probe cards read inside eligible fo go restore level ho size obs input nest arity

theorem source_budget (vertices retics ports other : ℕ)
    (source : 2 ≤ vertices) (level : retics ≤ 3)
    (degree : 2 * (vertices - 1) + ports = 3 * vertices)
    (incoming : ports + other = 2 * retics) :
    (retics = 2 ∧ ports = 4 ∧ other = 0) ∨
    (retics = 3 ∧ ports = 6 ∧ other = 0) ∨
    (retics = 3 ∧ ports = 5 ∧ other = 1) ∨
    (retics = 3 ∧ ports = 4 ∧ other = 2) := by
  exact OutgroupRestrictionProof.source_budget vertices retics ports other source level degree incoming

theorem pair_sample {L : Type*} [DecidableEq L] (S C : Finset L) (x y : L)
    (size : 4 ≤ S.card) (sub : C ⊆ S) (bound : C.card ≤ 2) :
    ∃ Y ⊆ S, Y.card = 4 ∧ C ⊆ Y ∧ (x ∈ S → x ∈ Y) ∧ (y ∈ S → y ∈ Y) := by
  exact OutgroupRestrictionProof.pair_sample S C x y size sub bound

theorem directed_order {L : Type*} [DecidableEq L] (a b : List L)
    (pairs : ∀ x y, onPair x y a = onPair x y b) :
    a = b := by
  exact OutgroupRestrictionProof.directed_order a b pairs

theorem exchangeable_arms {L : Type*} [DecidableEq L] (a b c d : List L)
    (ab : ∀ x ∈ a, x ∉ b) (cd : ∀ x ∈ c, x ∉ d)
    (data : ArmData a b c d) : ArmsEq a b c d := by
  exact OutgroupRestrictionProof.exchangeable_arms a b c d ab cd data

theorem terminal_profile {L B I M : Type*} [DecidableEq L] (S : Finset L)
    (F G : Finset L → M) (count : M → ℕ) (profile : M → Profile L B I)
    (size : 5 ≤ S.card) (fl : TerminalLaws S F count profile)
    (gl : TerminalLaws S G count profile)
    (deletions : ∀ x ∈ S, count (F (S.erase x)) = count (G (S.erase x)))
    (quartets : ∀ Y ⊆ S, Y.card = 4 → F Y = G Y) :
    SameProfile (profile (F S)) (profile (G S)) := by
  exact OutgroupRestrictionProof.terminal_profile S F G count profile size fl gl deletions quartets

theorem semi_transfer {L M V R B I : Type*} [DecidableEq L] (X : Finset L) (k : ℕ)
    (F G : Finset L → M) (split : M → Finset L → Prop) (eligible : M → L → Prop)
    (root : L → M → V) (attach : L → V → M) (cut : V → Finset L → Prop)
    (count : V → ℕ) (probe : Card L V → L → Finset L) (cards : V → L → Card L V)
    (read : V → Finset L → R) (inside : Card L V → Finset L → R)
    (retics : M → ℕ) (profile : M → Profile L B I)
    (level : 2 ≤ k) (size : 2 ≤ X.card)
    (nested : ∀ S ⊆ X, ∀ T ⊆ S, 2 ≤ T.card → F S = G S → F T = G T)
    (fixed : ∀ S ⊆ X, S.card = min (k + 2) X.card → F S = G S)
    (tree : ∀ S ⊆ X, k + 3 ≤ S.card → Agree S 4 F G →
      ∀ A ⊆ S, 2 ≤ A.card → 2 ≤ (S \ A).card → (split (F S) A ↔ split (G S) A))
    (splice : ∀ S ⊆ X, ∀ A ⊆ S, 2 ≤ A.card → 2 ≤ (S \ A).card →
      ∀ a ∈ A, ∀ b ∈ S \ A, split (F S) A → split (G S) A →
      F (insert b A) = G (insert b A) → F (insert a (S \ A)) = G (insert a (S \ A)) →
      F S = G S)
    (source : ∀ S ⊆ X, k + 3 ≤ S.card → ∀ o ∈ S,
      EligibilityLaws S k o eligible F ∧ EligibilityLaws S k o eligible G)
    (restore : ∀ o v, eligible v o → attach o (root o v) = v)
    (directed : ∀ S ⊆ X, k + 3 ≤ S.card → ∀ o ∈ S, eligible (F S) o → eligible (G S) o →
      RootedInputs (S.erase o) k (anchored o root F) (anchored o root G) cut count probe cards)
    (restriction : ∀ S ⊆ X, k + 3 ≤ S.card → ∀ o ∈ S, eligible (F S) o → eligible (G S) o →
      OrdinaryNesting (S.erase o) k (anchored o root F) (anchored o root G) cut cards read inside)
    (ordinary : ∀ S ⊆ X, k + 3 ≤ S.card → ∀ o ∈ S, eligible (F S) o → eligible (G S) o →
      OrdinaryArity (S.erase o) k (anchored o root F) (anchored o root G) cut read)
    (terminal : ∀ S ⊆ X, k + 3 ≤ S.card → ¬ InteriorSplit S (F S) split →
      ¬ InteriorSplit S (G S) split → (∀ o ∈ S, ¬ eligible (F S) o) →
      (∀ o ∈ S, ¬ eligible (G S) o) →
      TerminalLaws S F retics profile ∧ TerminalLaws S G retics profile ∧
      (SameProfile (profile (F S)) (profile (G S)) → F S = G S)) :
    F X = G X := by
  exact OutgroupRestrictionProof.semi_transfer X k F G split eligible root attach cut count probe cards read inside retics profile level size nested fixed tree splice source restore directed restriction ordinary terminal

theorem exclude_higher {L M : Type*} (X : Finset L) (k : ℕ)
    (F G : Finset L → M) (lev : M → ℕ)
    (obs : Agree X (k + 2) F G) (bound : ∀ T ⊆ X, 2 ≤ T.card → lev (F T) ≤ k)
    (witness : k < lev (G X) →
      ∃ T ⊆ X, 2 ≤ T.card ∧ T.card ≤ k + 1 ∧ k < lev (G T)) :
    lev (G X) ≤ k := by
  exact OutgroupRestrictionProof.exclude_higher X k F G lev obs bound witness

theorem reversal_binary (b : Bool) :
    Increasing (reversal b) ∧ Binary (reversal b) flipLabels ∧
    reticulations (reversal b) = {7,8,9} := by
  exact OutgroupRestrictionProof.reversal_binary b

theorem reversal_distinct (f : ℕ → ℕ) (hr : f 0 = 0) (hb : f 10 = 10)
    (edges : PreservesAdj (reversal false) (reversal true) f) : False := by
  exact OutgroupRestrictionProof.reversal_distinct f hr hb edges

theorem marked_distinct (f : ℕ → ℕ) (ho : f 13 = 13) (hb : f 10 = 10)
    (edges : PreservesAdj (markedFlip false) (markedFlip true) f) : False := by
  exact OutgroupRestrictionProof.marked_distinct f ho hb edges

theorem reversal_cards (x : ℕ) (hx : x ∈ flipLabels) :
    flipMap x 0 = 0 ∧ (∀ y ∈ flipLabels, flipMap x y = y) ∧
    relabel (flipMap x) (flipCard false x) = flipCard true x := by
  exact OutgroupRestrictionProof.reversal_cards x hx

theorem unmarked_card :
    omitMark false = omitMark true := by
  exact OutgroupRestrictionProof.unmarked_card

theorem words_unique {L B : Type*} (S : Finset L) (cuts : Finset (Finset L))
    (path : L → L → Slots L B) (W Z : Finset L → List B)
    (layout : Layout S cuts path) (hw : Supported cuts W) (hz : Supported cuts Z)
    (read : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → fillSlots W (path u v) = fillSlots Z (path u v)) :
    W = Z := by
  exact OutgroupRestrictionProof.words_unique S cuts path W Z layout hw hz read

theorem charge_bound {L B : Type*} [DecidableEq L] (S : Finset L) (k r : ℕ)
    (visible : L → ℕ) (W : L → Finset L → List B) (law : Charges S k r visible W) :
    ∃ bad ⊆ S, bad.card ≤ k ∧
    (∀ x ∈ S, visible x ≤ r ∧ (visible x = r ↔ x ∉ bad) ∧
       (visible x = r → ∀ C, W x C = [])) ∧
    (∀ x ∈ S, ∀ C, W x C ≠ [] → bad.card < k) := by
  exact OutgroupRestrictionProof.charge_bound S k r visible W law

theorem deck_unique {L V B : Type*} [DecidableEq L]
    (S : Finset L) (k r s : ℕ) (count : V → ℕ)
    (cuts : V → Finset (Finset L)) (path : V → L → L → Slots L B)
    (D E : L → Decorated L V B) (f g : L → L → List B)
    (size : k + 2 ≤ S.card)
    (hd : DeckLaws S k r count cuts path D f) (he : DeckLaws S k s count cuts path E g)
    (eq : ∀ x ∈ S, (D x).view = (E x).view) :
    ∀ x ∈ S, D x = E x := by
  exact OutgroupRestrictionProof.deck_unique S k r s count cuts path D E f g size hd he eq

theorem arbitrary_marked {L V B R : Type*} [DecidableEq L] (X : Finset L) (k : ℕ)
    (F G : Finset L → V) (cut : V → Finset L → Prop)
    (count : V → ℕ) (cuts : V → Finset (Finset L)) (path : V → L → L → Slots L B)
    (cards : V → L → Decorated L V B) (read : V → Finset L → R)
    (inside : Decorated L V B → Finset L → R)
    (level : 2 ≤ k) (n : 2 ≤ X.card)
    (nested : ∀ S ⊆ X, ∀ T ⊆ S, 2 ≤ T.card → F S = G S → F T = G T)
    (fixed : ∀ S ⊆ X, S.card = min (k + 1) X.card → F S = G S)
    (test : ∀ S ⊆ X, k + 2 ≤ S.card → CutTest S F cut ∧ CutTest S G cut)
    (graft : ∀ S ⊆ X, ∀ A ⊂ S, 2 ≤ A.card → ∀ a ∈ A,
      cut (F S) A → cut (G S) A → F A = G A →
      F (insert a (S \ A)) = G (insert a (S \ A)) → F S = G S)
    (geometry : ∀ S ⊆ X, k + 2 ≤ S.card → ¬ HasSplit S (F S) cut →
      ¬ HasSplit S (G S) cut → ∀ H, H = F ∨ H = G →
      (∃ f, DeckLaws S k (count (H S)) count cuts path (cards (H S)) f) ∧
      (∀ x ∈ S, (cards (H S) x).view = H (S.erase x)) ∧
      (∀ T ⊆ S, T.card = k + 1 → ∀ x ∈ S, x ∉ T →
        read (H S) T = inside (cards (H S) x) T))
    (arity : OrdinaryArity X k F G cut read) :
    F X = G X := by
  exact OutgroupRestrictionProof.arbitrary_marked X k F G cut count cuts path cards read inside level n nested fixed test graft geometry arity

theorem frame_pad {L : Type*} [DecidableEq L] (S C T : Finset L) (q : ℕ)
    (cs : C ⊆ S) (ts : T ⊆ S) (ns : 3 ≤ S.card) (nq : 3 ≤ q)
    (budget : C.card + T.card ≤ q) :
    ∃ U ⊆ S, C ⊆ U ∧ T ⊆ U ∧ 3 ≤ U.card ∧ U.card ≤ q := by
  exact OutgroupRestrictionProof.frame_pad S C T q cs ts ns nq budget

theorem pin_orbits {M L : Type*} [DecidableEq L] (P : Finset (M ≃ M))
    (S : Finset L) (ok : (M ≃ M) → L → Prop) (b : ℕ)
    (move : Transports P ok) (size : P.card ≤ 2 ^ b)
    (sample : ∀ T ⊆ S, T.card ≤ b + 1 → ∃ f ∈ P, ∀ x ∈ T, ok f x) :
    ∃ f ∈ P, ∀ x ∈ S, ok f x := by
  exact OutgroupRestrictionProof.pin_orbits P S ok b move size sample

theorem parent_bound (m : ℕ) (P : Finset (ChoiceMap m)) (bit : ChoiceMap m → Fin m → Bool)
    (parents : BinaryParents m P bit) :
    P.card ≤ 2 ^ (m - 1) := by
  exact OutgroupRestrictionProof.parent_bound m P bit parents

theorem align_sides {L J : Type*} [DecidableEq L] (S : Finset L) (m : ℕ)
    (A : Placement L J m) (sameSource sameTarget : L → L → Prop)
    (law : PlacementLaws S A sameSource sameTarget)
    (pairs : ∀ x ∈ S, ∀ y ∈ S, ∀ j, A.region x = some j → A.region y = some j →
      (sameSource x y ↔ sameTarget x y)) :
    Fitted S A := by
  exact OutgroupRestrictionProof.align_sides S m A sameSource sameTarget law pairs

theorem frame_recovery {L : Type*} [DecidableEq L] (S : Finset L) (k q : ℕ)
    (rooted : Prop) (seen : Finset L → Prop) (result : Prop)
    (ns : 3 ≤ S.card) (level : 2 ≤ k) (budget : k + 1 ≤ q)
    (extra : k + 2 ≤ q ∨ rooted)
    (obs : ∀ U ⊆ S, 3 ≤ U.card → U.card ≤ q → seen U)
    (laws : FrameLaws S k rooted seen result) : result := by
  exact OutgroupRestrictionProof.frame_recovery S k q rooted seen result ns level budget extra obs laws

theorem general_transfer {L M V R B : Type*} [DecidableEq L] (X : Finset L) (k : ℕ)
    (F G : Finset L → M) (split : M → Finset L → Prop) (eligible : M → L → Prop)
    (root : L → M → V) (attach : L → V → M) (cut : V → Finset L → Prop)
    (count : V → ℕ) (cuts : V → Finset (Finset L)) (path : V → L → L → Slots L B)
    (cards : V → L → Decorated L V B) (read : V → Finset L → R)
    (inside : Decorated L V B → Finset L → R)
    (level : 2 ≤ k) (size : 2 ≤ X.card)
    (nested : ∀ S ⊆ X, ∀ T ⊆ S, 2 ≤ T.card → F S = G S → F T = G T)
    (fixed : ∀ S ⊆ X, S.card = min (k + 2) X.card → F S = G S)
    (tree : ∀ S ⊆ X, k + 3 ≤ S.card → Agree S 4 F G →
      ∀ A ⊆ S, 2 ≤ A.card → 2 ≤ (S \ A).card → (split (F S) A ↔ split (G S) A))
    (splice : ∀ S ⊆ X, ∀ A ⊆ S, 2 ≤ A.card → 2 ≤ (S \ A).card →
      ∀ a ∈ A, ∀ b ∈ S \ A, split (F S) A → split (G S) A →
      F (insert b A) = G (insert b A) → F (insert a (S \ A)) = G (insert a (S \ A)) →
      F S = G S)
    (source : ∀ S ⊆ X, k + 3 ≤ S.card → ∀ o ∈ S,
      EligibilityLaws S k o eligible F ∧ EligibilityLaws S k o eligible G)
    (restore : ∀ o v, eligible v o → attach o (root o v) = v)
    (directed : ∀ S ⊆ X, k + 3 ≤ S.card → ∀ o ∈ S, eligible (F S) o → eligible (G S) o →
      DeckInput (S.erase o) k (anchored o root F) (anchored o root G)
        cut count cuts path cards read inside)
    (terminal : ∀ S ⊆ X, k + 3 ≤ S.card → ¬ InteriorSplit S (F S) split →
      ¬ InteriorSplit S (G S) split → (∀ o ∈ S, ¬ eligible (F S) o) →
      (∀ o ∈ S, ¬ eligible (G S) o) → Agree S (k + 2) F G →
      FrameLaws S k False (fun T => F T = G T) (F S = G S))
    (ordinary : ∀ S ⊆ X, k + 3 ≤ S.card → ∀ o ∈ S, eligible (F S) o → eligible (G S) o →
      OrdinaryArity (S.erase o) k (anchored o root F) (anchored o root G) cut read) :
    F X = G X := by
  exact OutgroupRestrictionProof.general_transfer X k F G split eligible root attach cut count cuts path cards read inside level size nested fixed tree splice source restore directed terminal ordinary

theorem rooted_arity {L V R : Type*} [DecidableEq L] (X : Finset L) (k : ℕ)
    (F G : Finset L → V) (cut : V → Finset L → Prop) (count : V → ℕ)
    (read : V → Finset L → R) (level : 2 ≤ k) (input : SimpleInput X k F G cut count read) :
    OrdinaryArity X k F G cut read := by
  exact OutgroupRestrictionProof.rooted_arity X k F G cut count read level input

theorem all_levels {L M V R B : Type*} [DecidableEq L] (X : Finset L) (k : ℕ)
    (F G : Finset L → M) (split : M → Finset L → Prop) (eligible : M → L → Prop)
    (root : L → M → V) (attach : L → V → M) (cut : V → Finset L → Prop)
    (count : V → ℕ) (cuts : V → Finset (Finset L)) (path : V → L → L → Slots L B)
    (cards : V → L → Decorated L V B) (read : V → Finset L → R)
    (inside : Decorated L V B → Finset L → R)
    (level : 2 ≤ k) (size : 2 ≤ X.card)
    (nested : ∀ S ⊆ X, ∀ T ⊆ S, 2 ≤ T.card → F S = G S → F T = G T)
    (fixed : ∀ S ⊆ X, S.card = min (k + 2) X.card → F S = G S)
    (tree : ∀ S ⊆ X, k + 3 ≤ S.card → Agree S 4 F G →
      ∀ A ⊆ S, 2 ≤ A.card → 2 ≤ (S \ A).card → (split (F S) A ↔ split (G S) A))
    (splice : ∀ S ⊆ X, ∀ A ⊆ S, 2 ≤ A.card → 2 ≤ (S \ A).card →
      ∀ a ∈ A, ∀ b ∈ S \ A, split (F S) A → split (G S) A →
      F (insert b A) = G (insert b A) → F (insert a (S \ A)) = G (insert a (S \ A)) →
      F S = G S)
    (source : ∀ S ⊆ X, k + 3 ≤ S.card → ∀ o ∈ S,
      EligibilityLaws S k o eligible F ∧ EligibilityLaws S k o eligible G)
    (restore : ∀ o v, eligible v o → attach o (root o v) = v)
    (directed : ∀ S ⊆ X, k + 3 ≤ S.card → ∀ o ∈ S, eligible (F S) o → eligible (G S) o →
      DeckInput (S.erase o) k (anchored o root F) (anchored o root G)
        cut count cuts path cards read inside)
    (terminal : ∀ S ⊆ X, k + 3 ≤ S.card → ¬ InteriorSplit S (F S) split →
      ¬ InteriorSplit S (G S) split → (∀ o ∈ S, ¬ eligible (F S) o) →
      (∀ o ∈ S, ¬ eligible (G S) o) → Agree S (k + 2) F G →
      FrameLaws S k False (fun T => F T = G T) (F S = G S))
    (simple : ∀ S ⊆ X, k + 3 ≤ S.card → ∀ o ∈ S, eligible (F S) o → eligible (G S) o →
      SimpleInput (S.erase o) k (anchored o root F) (anchored o root G) cut count read) :
    F X = G X := by
  exact OutgroupRestrictionProof.all_levels X k F G split eligible root attach cut count cuts path cards read inside level size nested fixed tree splice source restore directed terminal simple

theorem anchored_transfer {L M V R B : Type*} [DecidableEq L] (S : Finset L) (o : L)
    (k : ℕ) (F G : Finset L → M) (eligible : M → L → Prop)
    (root : L → M → V) (attach : L → V → M) (cut : V → Finset L → Prop)
    (count : V → ℕ) (cuts : V → Finset (Finset L)) (path : V → L → L → Slots L B)
    (cards : V → L → Decorated L V B) (read : V → Finset L → R)
    (inside : Decorated L V B → Finset L → R)
    (level : 2 ≤ k) (size : 3 ≤ S.card) (ho : o ∈ S)
    (fo : eligible (F S) o) (go : eligible (G S) o)
    (restore : ∀ v, eligible v o → attach o (root o v) = v)
    (queries : ∀ T ⊆ S.erase o, T.card = min (k + 1) (S.erase o).card →
      F (insert o T) = G (insert o T))
    (directed : DeckInput (S.erase o) k (anchored o root F) (anchored o root G)
        cut count cuts path cards read inside)
    (ordinary : OrdinaryArity (S.erase o) k (anchored o root F) (anchored o root G) cut read) :
    F S = G S := by
  exact OutgroupRestrictionProof.anchored_transfer S o k F G eligible root attach cut count cuts path cards read inside level size ho fo go restore queries directed ordinary

theorem all_reduced {L V R B : Type*} [DecidableEq L] (X : Finset L) (k : ℕ)
    (F G : Finset L → V) (cut : V → Finset L → Prop)
    (count : V → ℕ) (cuts : V → Finset (Finset L)) (path : V → L → L → Slots L B)
    (cards : V → L → Decorated L V B) (read : V → Finset L → R)
    (inside : Decorated L V B → Finset L → R) (level : 2 ≤ k) (size : 2 ≤ X.card)
    (fixed : ∀ S ⊆ X, S.card = min (k + 1) X.card → F S = G S)
    (input : DeckInput X k F G cut count cuts path cards read inside)
    (simple : SimpleInput X k F G cut count read) :
    F X = G X := by
  exact OutgroupRestrictionProof.all_reduced X k F G cut count cuts path cards read inside level size fixed input simple

end OutgroupRestriction
