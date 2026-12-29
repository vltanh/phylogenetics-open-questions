module

public import BlobAmplification.BranchDefs
public import BlobAmplification.LayerDefs
public import BlobAmplification.MatrixDefs
public import BlobAmplification.NoiseDefs
public import BlobAmplification.RootDefs
public import BlobAmplification.TraceDefs

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace BlobAmplificationChallenge
open BlobAmplification
open Finset
open scoped Classical

theorem closure_closed {α : Type*} [DecidableEq α]
    (U : Finset α) (T : Table α)
    (seeds : Finset (Finset α)) : Closed U T (closure U T seeds) := by
  sorry

theorem closure_least {α : Type*} [DecidableEq α]
    {U : Finset α} {T : Table α}
    {seeds B : Finset (Finset α)} (hseed : seeds ⊆ B) (hB : Closed U T B) :
    closure U T seeds ⊆ B := by
  sorry

theorem closure_idempotent {α : Type*} [DecidableEq α]
    {U : Finset α} {T : Table α}
    {seeds : Finset (Finset α)} (hs : seeds ⊆ quartets U) :
    closure U T (closure U T seeds) = closure U T seeds := by
  sorry

theorem stable_envelope_exists {α : Type*} [DecidableEq α]
    (F : Forest α) (hF : Good F) :
    ∃ G : Forest α, Good G ∧ Stable G ∧ Refines F G ∧ mass G ≤ mass F := by
  sorry

theorem stable_shell_closed {α : Type*} [DecidableEq α]
    {F : Forest α} (hF : Stable F)
    (U : Finset α) (T : Table α) : Closed U T (shell F) := by
  sorry

theorem amplification_superadd (s t : ℕ) :
    amplification s + amplification t ≤ amplification (s + t) := by
  sorry

theorem amplification_lt_succ (s : ℕ) :
    amplification s < amplification (s + 1) := by
  sorry

theorem shell_card_bound {α : Type*} [DecidableEq α]
    (F : Forest α) :
    Good F → (shell F).card ≤ amplification (mass F) := by
  sorry

theorem closure_card_bound {α : Type*} [DecidableEq α]
    (U : Finset α) (T : Table α)
    (seeds : Finset (Finset α)) (hs : seeds ⊆ quartets U) :
    (closure U T seeds).card ≤ (seeds.card + 3).choose 4 := by
  sorry

theorem closure_card_universe_bound {α : Type*} [DecidableEq α]
    (U : Finset α) (T : Table α)
    (seeds : Finset (Finset α)) :
    (closure U T seeds).card ≤ U.card.choose 4 := by
  sorry

theorem complete_collapse_requires_seeds {α : Type*} [DecidableEq α]
    (U : Finset α) (T : Table α)
    (seeds : Finset (Finset α)) (hn : 4 ≤ U.card)
    (hs : seeds ⊆ quartets U) (hfull : closure U T seeds = quartets U) :
    U.card - 3 ≤ seeds.card := by
  sorry

theorem support_locality {α : Type*} [DecidableEq α]
    (U : Finset α) (T : Table α)
    (seeds : Finset (Finset α)) (hs : seeds ⊆ quartets U) :
    closure U T seeds ⊆ quartets (activeTaxa seeds) := by
  sorry

theorem activeTaxa_card_bound {α : Type*} [DecidableEq α]
    (seeds : Finset (Finset α))
    (hs : ∀ q ∈ seeds, q.card = 4) : (activeTaxa seeds).card ≤ 4 * seeds.card := by
  sorry

theorem matching_splits {α : Type*} [DecidableEq α]
    {U : Finset α} {T : Table α}
    (ht : ∀ q ∈ quartets U, ∃ A : Finset α, T q ⊆ {A, q \ A}) : Matching U T := by
  sorry

theorem matching_ordered (U : Finset ℕ) : Matching U orderedCherries := by
  sorry

theorem fan_two {α : Type*} [DecidableEq α]
    {U : Finset α} {T : Table α} {B D : Finset (Finset α)}
    {a b c : α} (hd : a ≠ b ∧ a ≠ c ∧ b ≠ c)
    (hAU : ({a, b, c} : Finset α) ⊆ U)
    (hC : Produces U T B D)
    {x y : α} (hxU : x ∈ U) (hyU : y ∈ U)
    (hxA : x ∉ ({a, b, c} : Finset α))
    (hyA : y ∉ ({a, b, c} : Finset α)) (hxy : x ≠ y)
    (hQx : insert x {a,b,c} ∈ B) (hQy : insert y {a,b,c} ∈ B)
    (hsep : ({a, c, x, y} : Finset α) ∈ B ∨ ({x, y} : Finset α) ∉ T {a, c, x, y}) :
    quartets (insert x (insert y {a, b, c})) ⊆ D := by
  sorry

theorem fan_levels {α : Type*} [DecidableEq α]
    {U : Finset α} {T : Table α} {L : ℕ → Finset (Finset α)}
    {a b c : α} (hd : a ≠ b ∧ a ≠ c ∧ b ≠ c)
    (hAU : ({a, b, c} : Finset α) ⊆ U)
    (hC : ∀ m, Produces U T (L m) (L (m+1))) (hseed : fanSeeds U {a, b, c} ⊆ L 0)
    (hsep : ∀ x ∈ U \ ({a, b, c} : Finset α),
      ∀ y ∈ U \ ({a, b, c} : Finset α), x ≠ y →
        ({a, c, x, y} : Finset α) ∈ L 0 ∨ ({x, y} : Finset α) ∉ T {a, c, x, y}) :
    ∀ q ∈ quartets U, q ∈ L ((q \ ({a,b,c} : Finset α)).card - 1) := by
  sorry

theorem fan_forces {α : Type*} [DecidableEq α]
    {U : Finset α} {T : Table α} {B : Finset (Finset α)}
    {a b c : α} (hd : a ≠ b ∧ a ≠ c ∧ b ≠ c)
    (hAU : ({a, b, c} : Finset α) ⊆ U)
    (hC : Closed U T B) (hseed : fanSeeds U {a, b, c} ⊆ B)
    (hsep : ∀ x ∈ U \ ({a, b, c} : Finset α),
      ∀ y ∈ U \ ({a, b, c} : Finset α), x ≠ y →
        ({a, c, x, y} : Finset α) ∈ B ∨ ({x, y} : Finset α) ∉ T {a, c, x, y}) : quartets U ⊆ B := by
  sorry

theorem endpoint_separation (n : ℕ) (hn : 4 ≤ n) :
    ∀ x ∈ Finset.range n \ ({0,1,n-1} : Finset ℕ),
      ∀ y ∈ Finset.range n \ ({0,1,n-1} : Finset ℕ), x ≠ y →
        ({x,y} : Finset ℕ) ∉ orderedCherries {0,n-1,x,y} := by
  sorry

theorem caterpillar_fan_full (n : ℕ) (hn : 4 ≤ n) :
    closure (Finset.range n) orderedCherries
      (fanSeeds (Finset.range n) (endpointAnchors n)) = quartets (Finset.range n) := by
  sorry

theorem caterpillar_minimum (n : ℕ) (hn : 4 ≤ n) :
    IsLeast {s : ℕ | ∃ seeds : Finset (Finset ℕ),
      seeds ⊆ quartets (Finset.range n) ∧ seeds.card = s ∧
      closure (Finset.range n) orderedCherries seeds = quartets (Finset.range n)}
      (n - 3) := by
  sorry

theorem output_bound_attained (s : ℕ) (hs : 0 < s) :
    ∃ U : Finset ℕ, ∃ seeds : Finset (Finset ℕ),
      U.card = s + 3 ∧ seeds ⊆ quartets U ∧ seeds.card = s ∧
      (closure U orderedCherries seeds).card = (s + 3).choose 4 := by
  sorry

theorem champion_mem {α : Type*} [DecidableEq α]
    (T : Table α) (a y : α) (c : α) (l : List α) :
    champion T y a c l = c ∨ champion T y a c l ∈ l := by
  sorry

theorem champion_forces {α : Type*} [DecidableEq α] {T : Table α} {X : Finset α} {y : α} {a : α} {c : α}
    (hT : Matching (insert y X) T) (ha : a ∈ X) (hy : y ∉ X)
    (P : α → Prop)
    (hstep : ∀ b ∈ X.erase a, ∀ v ∈ X.erase a, b ≠ v →
      ({y,v} : Finset α) ∉ T {a,y,b,v} → P b → P v)
    (hc : c ∈ X.erase a) (l : List α) (hl : ∀ b ∈ l, b ∈ X.erase a)
    (hh : P (champion T y a c l)) : P c ∧ ∀ b ∈ l, P b := by
  sorry

theorem one_step {α : Type*} [DecidableEq α] {T : Table α} {X : Finset α} {y : α} {a : α} {c : α} {d : α} {B : Finset (Finset α)}
    (hT : Matching (insert y X) T) (ha : a ∈ X) (hy : y ∉ X)
    (hc : c ∈ X.erase a) (hd : d ∈ X.erase a) (hcd : c ≠ d)
    {old : List α} (ht : ∀ b, b ∈ X.erase a ↔ b = c ∨ b = d ∨ b ∈ old)
    (hC : Closed (insert y X) T B) (hold : quartets X ⊆ B)
    (hseed : seedRow T y a c d old ∈ B) :
    quartets (insert y X) ⊆ B := by
  sorry

theorem basis_size {α : Type*} [DecidableEq α]
    (T : Table α) (a c d : α) (old todo : List α) :
    (basis T a c d old todo).card ≤ todo.length := by
  sorry

theorem basis_spec {α : Type*} [DecidableEq α] {T : Table α} {U : Finset α} {a : α} {c : α} {d : α}
    (hT : Matching U T) (hac : a ≠ c) (had : a ≠ d) (hcd : c ≠ d)
    (old todo : List α) (ha : a ∉ old) (hn : todo.Nodup)
    (hj : ∀ y ∈ todo, y ∉ baseSet a c d old)
    (hu : baseSet a c d old ∪ todo.toFinset ⊆ U) :
    (∀ q ∈ basis T a c d old todo, q ∈ quartets U ∧ a ∈ q ∧ c ∈ q) ∧
    ∀ B, Closed U T B → quartets (baseSet a c d old) ⊆ B →
      basis T a c d old todo ⊆ B → quartets (baseSet a c d old ∪ todo.toFinset) ⊆ B := by
  sorry

theorem extra_bound {α : Type*} [DecidableEq α]
    (U X : Finset α) (T : Table α) (s : Finset (Finset α))
    (hx : 3 ≤ X.card) (hs : s ⊆ quartets U) :
    (closure U T (quartets X ∪ s)).card ≤ (X.card + s.card).choose 4 := by
  sorry

theorem need_extra {α : Type*} [DecidableEq α]
    (U X : Finset α) (T : Table α) (s : Finset (Finset α))
    (hx : 3 ≤ X.card) (hs : s ⊆ quartets U)
    (hfull : closure U T (quartets X ∪ s) = quartets U) :
    U.card - X.card ≤ s.card := by
  sorry

theorem anchored_extension {α : Type*} [DecidableEq α] {T : Table α} {U : Finset α} {X : Finset α} {a : α} {c : α}
    (hT : Matching U T) (hX : X ⊆ U) (hx : 3 ≤ X.card)
    (ha : a ∈ X) (hc : c ∈ X) (hac : a ≠ c) :
    ∃ s ⊆ quartets U \ quartets X, s.card = U.card - X.card ∧
      (∀ q ∈ s, a ∈ q ∧ c ∈ q) ∧ closure U T (quartets X ∪ s) = quartets U := by
  sorry

theorem extension_minimum {α : Type*} [DecidableEq α] {T : Table α} {U : Finset α} {X : Finset α}
    (hT : Matching U T) (hX : X ⊆ U) (hx : 3 ≤ X.card) :
    IsLeast {k : ℕ | ∃ s ⊆ quartets U \ quartets X, s.card = k ∧
      closure U T (quartets X ∪ s) = quartets U} (U.card - X.card) := by
  sorry

theorem minimum_for_table {α : Type*} [DecidableEq α] {T : Table α} {U : Finset α}
    (hT : Matching U T) (hu : 3 ≤ U.card) :
    IsLeast {k : ℕ | ∃ s ⊆ quartets U, s.card = k ∧ closure U T s = quartets U}
      (U.card - 3) := by
  sorry

theorem extension_growth {α : Type*} [DecidableEq α] {T : Table α} {U : Finset α} {X : Finset α}
    (hT : Matching U T) (hX : X ⊆ U) (hx : 3 ≤ X.card)
    (m : ℕ) (hm : m ≤ (quartets U \ quartets X).card) :
    IsGreatest {k : ℕ | ∃ s ⊆ quartets U \ quartets X, s.card = m ∧
      (closure U T (quartets X ∪ s)).card = k}
      ((min U.card (X.card + m)).choose 4) := by
  sorry

theorem exact_growth {α : Type*} [DecidableEq α] {T : Table α} {U : Finset α}
    (hT : Matching U T) (m : ℕ) (hm : m ≤ U.card.choose 4) :
    IsGreatest {k : ℕ | ∃ s ⊆ quartets U, s.card = m ∧
      (closure U T s).card = k}
      ((min U.card (m + 3)).choose 4) := by
  sorry

theorem one_false_seed_collapse {α : Type*} [DecidableEq α]
    {L R : Finset α} (T : Table α)
    (hd : Disjoint L R) {a b d e : α}
    (ha : a ∈ L) (hb : b ∈ L) (hdR : d ∈ R) (heR : e ∈ R)
    (hab : a ≠ b) (hde : d ≠ e) :
    ({a, b, d, e} : Finset α) ∉ polytomySeeds L R ∧
    closure (L ∪ R) T (insert {a, b, d, e} (polytomySeeds L R)) =
      quartets (L ∪ R) := by
  sorry

theorem missing_count {α : Type*} [DecidableEq α] {L : Finset α} {R : Finset α}
    (hd : Disjoint L R) :
    (quartets (L ∪ R) \ polytomySeeds L R).card = L.card.choose 2 * R.card.choose 2 := by
  sorry

theorem false_output {α : Type*} [DecidableEq α] {L : Finset α} {R : Finset α}
    (T : Table α) (hd : Disjoint L R) {a b d e : α}
    (ha : a ∈ L) (hb : b ∈ L) (hdR : d ∈ R) (heR : e ∈ R)
    (hab : a ≠ b) (hde : d ≠ e) :
    let I := insert ({a,b,d,e} : Finset α) (polytomySeeds L R)
    let O := closure (L ∪ R) T I
    (O \ polytomySeeds L R).card = L.card.choose 2 * R.card.choose 2 ∧
    (O \ I).card = L.card.choose 2 * R.card.choose 2 - 1 := by
  sorry

theorem polytomy_closed {α : Type*} [DecidableEq α] {L : Finset α} {R : Finset α} {T : Table α}
    (hd : Disjoint L R) (ht : SplitTable L R T) :
    Closed (L ∪ R) T (polytomySeeds L R) := by
  sorry

theorem collapse_iff {α : Type*} [DecidableEq α] {L : Finset α} {R : Finset α} {T : Table α}
    (hd : Disjoint L R) (ht : SplitTable L R T)
    (hl : 2 ≤ L.card) (hr : 2 ≤ R.card) {S : Finset (Finset α)} (hs : S ⊆ resolved L R) :
    closure (L ∪ R) T (polytomySeeds L R ∪ S) = quartets (L ∪ R) ↔ S ≠ ∅ := by
  sorry

theorem mass_total {α : Type*} [DecidableEq α]
    (E : Finset (Finset α)) (p : Finset α → ℝ) :
    ∑ S ∈ E.powerset, errorMass E p S = 1 := by
  sorry

theorem collapse_probability {α : Type*} [DecidableEq α] {L : Finset α} {R : Finset α} {T : Table α}
    (hd : Disjoint L R) (ht : SplitTable L R T)
    (hl : 2 ≤ L.card) (hr : 2 ≤ R.card) (p : Finset α → ℝ) :
    collapseMass L R T p = 1 - ∏ q ∈ resolved L R, (1 - p q) := by
  sorry

theorem common_error_rate {α : Type*} [DecidableEq α] {L : Finset α} {R : Finset α} {T : Table α}
    (hd : Disjoint L R) (ht : SplitTable L R T)
    (hl : 2 ≤ L.card) (hr : 2 ≤ R.card) (p : ℝ) :
    collapseMass L R T (fun _ => p) =
      1 - (1 - p)^(L.card.choose 2 * R.card.choose 2) := by
  sorry

theorem card_bridgeRows {α : Type*} [DecidableEq α] {β : Type*} [DecidableEq β] {L : Finset α} {R : Finset α}
    (hd : Disjoint L R) (g : α → β) :
    (bridgeRows L R g).card = (branchPairs L g).card * (branchPairs R g).card := by
  sorry

theorem bridge_erasure {α : Type*} [DecidableEq α] {β : Type*} [DecidableEq β] {U : Finset α} {L : Finset α} {R : Finset α} {g : α → β} {T : Table α} {B : Finset (Finset α)}
    (hU : L ∪ R ⊆ U) (hd : Disjoint L R)
    (hC : Closed U T B) (hl : spread L R g B) (hr : spread R L g B)
    (hn : 3 ≤ (L.image g).card) (hm : 3 ≤ (R.image g).card)
    (h : (B ∩ bridgeRows L R g).Nonempty) :
    bridgeRows L R g ⊆ B := by
  sorry

theorem bridge_loss {α : Type*} [DecidableEq α] {β : Type*} [DecidableEq β] {U : Finset α} {L : Finset α} {R : Finset α} {g : α → β}
    {S : Finset (Finset α)} {q : Finset α}
    (hU : L ∪ R ⊆ U) (hd : Disjoint L R) (T : Table α)
    (hl : spread L R g S) (hr : spread R L g S)
    (hn : 3 ≤ (L.image g).card) (hm : 3 ≤ (R.image g).card)
    (hs : S ⊆ quartets U) (hc : Disjoint S (bridgeRows L R g))
    (hq : q ∈ bridgeRows L R g) :
    (branchPairs L g).card * (branchPairs R g).card ≤
      (closure U T (insert q S) \ S).card := by
  sorry

theorem word_iff {α : Type*} [DecidableEq α] {C : Finset α} {q : Finset α} {T : Table α} {B : Finset (Finset α)} {x : α} {y : α}
    {w : ℕ} (i : Fin w) {u v t : α}
    (h : q.erase x = {u,v,t})
    (live : BitVec w) (row cut : α → BitVec w)
    (hlive : live.getLsbD i.val = true ↔ y ∈ C \ q)
    (hrow : ∀ a, (row a).getLsbD i.val = true ↔ swapRow q a y ∈ B)
    (hcut : ∀ a, (cut a).getLsbD i.val = true ↔
      ({x,y} : Finset α) ∉ T (swapRow q a y)) :
    (word live (row x) (row u) (row v) (row t) (cut u) (cut v) (cut t)).getLsbD i.val = true ↔
      y ∈ emit T B C q x u := by
  sorry

theorem fresh_unseen {α : Type*} [DecidableEq α] {q : Finset α} {T : Table α} {blocks : Finset (Finset α)} {B : Finset (Finset α)}
    {p : Finset α} (h : p ∈ fresh T B blocks q) : p ∉ B := by
  sorry

theorem fresh_sound {α : Type*} [DecidableEq α] {U : Finset α} {q : Finset α} {T : Table α} {seeds : Finset (Finset α)} {blocks : Finset (Finset α)} {B : Finset (Finset α)}
    (hc : Closed U T seeds) (hs : B ⊆ seeds)
    (hb : blocks.biUnion id ⊆ U) (hq : q ∈ quartets U) (hk : q ∈ B) :
    fresh T B blocks q ⊆ seeds := by
  sorry

theorem advance_complete {α : Type*} [DecidableEq α] {blocks : Finset (Finset α)} {T : Table α} {x : α} {y : α}
    {F : Finset α} {r : Scan α}
    (hb : r.known ⊆ quartets (blocks.biUnion id)) (hf : F.card = 5)
    (hy : y ∈ F) (hx : x ∈ F) (hne : x ≠ y)
    (hQ : F.erase y ∈ r.known) (hR : F.erase x ∈ r.known)
    (hw : ∃ v ∈ F, v ≠ x ∧ v ≠ y ∧
      (F.erase v ∈ r.known ∨ ({x,y} : Finset α) ∉ T (F.erase v))) :
    quartets F ⊆ (advance T blocks r (F.erase y)).known := by
  sorry

theorem report_bound {α : Type*} [DecidableEq α] {q : Finset α}
    (T : Table α) (blocks : Finset (Finset α)) (r : Scan α)
    (hq : q.card = 4) : reportCost T blocks r.known q + 12 * r.known.card ≤
      12 * (advance T blocks r q).known.card := by
  sorry

theorem trace_spec {α : Type*} [DecidableEq α] {U : Finset α} {T : Table α} {seeds : Finset (Finset α)} {blocks : Finset (Finset α)} {l : List (Finset α)}
    (hs : seeds ⊆ quartets U) (hb : blocks.biUnion id = activeTaxa seeds)
    (hl : Legal T blocks (start seeds) l) :
    let s := finish T blocks (start seeds) l
    s.known = closure U T seeds ∧ s.done = s.known ∧
    s.probes = 4 * blocks.card * s.known.card ∧
    traceCost T blocks (start seeds) l ≤ 12 * (s.known.card - seeds.card) := by
  sorry

theorem solve_spec {α : Type*} [DecidableEq α] {U : Finset α} {seeds : Finset (Finset α)} {blocks : Finset (Finset α)} {order : List (Finset α)}
    (T : Table α) (hs : seeds ⊆ quartets U)
    (hb : blocks.biUnion id = activeTaxa seeds)
    (ho : ∀ q ∈ quartets (activeTaxa seeds), q ∈ order) :
    let r := solve T blocks order seeds
    r.known = closure U T seeds ∧ r.done = r.known ∧
      r.probes = 4 * blocks.card * (closure U T seeds).card := by
  sorry

theorem solve_bounds {α : Type*} [DecidableEq α] {U : Finset α} {seeds : Finset (Finset α)} {blocks : Finset (Finset α)} {order : List (Finset α)}
    (T : Table α) (hs : seeds ⊆ quartets U)
    (hb : blocks.biUnion id = activeTaxa seeds)
    (ho : ∀ q ∈ quartets (activeTaxa seeds), q ∈ order) :
    (solve T blocks order seeds).probes ≤ 4 * blocks.card *
      min (U.card.choose 4) ((seeds.card + 3).choose 4) := by
  sorry

theorem sparse_scan_bound {α : Type*} [DecidableEq α]
    (U : Finset α) (T : Table α)
    (seeds processed : Finset (Finset α))
    (hs : seeds ⊆ quartets U) (hp : processed ⊆ closure U T seeds) :
    scanBound seeds processed ≤ 16 * seeds.card * (seeds.card + 3).choose 4 := by
  sorry

theorem singleton_bound {α : Type*} [DecidableEq α] {U : Finset α} {seeds : Finset (Finset α)} {order : List (Finset α)}
    (T : Table α) (hs : seeds ⊆ quartets U)
    (ho : ∀ q ∈ quartets (activeTaxa seeds), q ∈ order) :
    (solve T ((activeTaxa seeds).image fun y => {y}) order seeds).probes ≤
      16 * seeds.card * (seeds.card + 3).choose 4 := by
  sorry

theorem round_closed {α : Type*} [DecidableEq α]
    (U : Finset α) (T : Table α) (B : Finset (Finset α)) :
    round U T B = B ↔ Closed U T B := by
  sorry

theorem round_sandwich {α : Type*} [DecidableEq α] {U : Finset α} {B : Finset (Finset α)}
    (T : Table α) (hs : B ⊆ quartets U) (m : ℕ) :
    B ⊆ (round U T)^[m] B ∧ (round U T)^[m] B ⊆ closure U T B := by
  sorry

theorem finite_rounds {α : Type*} [DecidableEq α] {U : Finset α} {B : Finset (Finset α)}
    (T : Table α) (hs : B ⊆ quartets U) :
    (round U T)^[(closure U T B).card - B.card] B = closure U T B := by
  sorry

theorem entry_positive {α : Type*} [DecidableEq α]
    (U P : Finset α) (B : Finset (Finset α)) (a b : α) :
    0 < ∑ z ∈ U, pairEntry B P a z * pairEntry B P b z ↔ squareEntry U B P a b := by
  sorry

theorem squareEntry_iff {α : Type*} [DecidableEq α] {q : Finset α} {a : α} {b : α}
    (U : Finset α) (B : Finset (Finset α))
    (ha : a ∈ q) (hb : b ∈ q) (hne : a ≠ b) :
    squareEntry U B ((q.erase a).erase b) a b ↔
      ∃ z ∈ U \ q, swapRow q a z ∈ B ∧ swapRow q b z ∈ B := by
  sorry

theorem square_to_round {α : Type*} [DecidableEq α]
    (U : Finset α) (T : Table α) (B : Finset (Finset α)) :
    square U T B ⊆ round U T B := by
  sorry

theorem round_to_squares {α : Type*} [DecidableEq α] {U : Finset α} {T : Table α}
    (hT : Matching U T) (B : Finset (Finset α)) :
    round U T B ⊆ square U T (square U T B) := by
  sorry

theorem square_closed {α : Type*} [DecidableEq α] {U : Finset α} {T : Table α}
    (hT : Matching U T) (B : Finset (Finset α)) :
    square U T B = B ↔ Closed U T B := by
  sorry

theorem iter_compare {α : Type*} [DecidableEq α] {U : Finset α} {T : Table α}
    (hT : Matching U T) (B : Finset (Finset α)) (m : ℕ) :
    (square U T)^[m] B ⊆ (round U T)^[m] B ∧
    (round U T)^[m] B ⊆ (square U T)^[2*m] B := by
  sorry

theorem square_rounds {α : Type*} [DecidableEq α] {U : Finset α} {T : Table α} {B : Finset (Finset α)}
    (hT : Matching U T) (hs : B ⊆ quartets U) (m : ℕ)
    (hm : (round U T)^[m] B = closure U T B) :
    (square U T)^[2*m] B = closure U T B := by
  sorry

theorem fan_depth {α : Type*} [DecidableEq α] {U : Finset α} {T : Table α}
    {a b c : α} (hd : a ≠ b ∧ a ≠ c ∧ b ≠ c)
    (hA : ({a,b,c} : Finset α) ⊆ U)
    (hsep : ∀ x ∈ U \ ({a,b,c} : Finset α), ∀ y ∈ U \ ({a,b,c} : Finset α),
      x ≠ y → ({x,y} : Finset α) ∉ T {a,c,x,y}) :
    (round U T)^[3] (fanSeeds U {a,b,c}) = quartets U := by
  sorry

theorem caterpillar_depth (n : ℕ) (hn : 4 ≤ n) :
    (round (range n) orderedCherries)^[3]
      (fanSeeds (range n) (endpointAnchors n)) = quartets (range n) := by
  sorry

theorem caterpillar_square_depth (n : ℕ) (hn : 4 ≤ n) :
    (square (range n) orderedCherries)^[6]
      (fanSeeds (range n) (endpointAnchors n)) = quartets (range n) := by
  sorry

end BlobAmplificationChallenge
