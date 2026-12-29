module

public import SparseBirooted.Tabulate
public import SparseBirooted.Orders

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace SparseBirootedChallenge
open SparseBirooted SparseBirooted.Order
open Finset
open scoped Classical

theorem mem_erase {α β : Type}
    (T : SparseBirooted.Tree (α ⊕ β)) (a : α) :
    optMem (erase T) a ↔ T.Mem (.inl a) := by
  exact SparseBirooted.mem_erase T a

theorem clade_erase {α β : Type}
    (T : SparseBirooted.Tree (α ⊕ β)) (a b c d : α) :
    optClade (erase T) a b c d ↔ T.Clade (.inl a) (.inl b) (.inl c) (.inl d) := by
  exact SparseBirooted.clade_erase T a b c d

theorem unique_erase {α β : Type}
    (T : SparseBirooted.Tree (α ⊕ β)) (h : T.Unique) : optUnique (erase T) := by
  exact SparseBirooted.unique_erase T h

theorem displays_erase {α β : Type}
    (T : SparseBirooted.Tree (α ⊕ β)) (q : Quartet α)
    (h : Displays T (q.map Sum.inl)) :
    ∃ S : SparseBirooted.Tree α, erase T = some S ∧ Displays S q := by
  exact SparseBirooted.displays_erase T q h

theorem displays_map_inl {α β : Type}
    (T : SparseBirooted.Tree α) (q : Quartet α) :
    Displays (T.map (Sum.inl : α → α ⊕ β)) (q.map Sum.inl) ↔ Displays T q := by
  exact SparseBirooted.displays_map_inl T q

theorem tag_equivalence {α β : Type}
    (L : List α) (Q : List (Quartet α)) (x : α) (hx : x ∈ L) :
    Consistent (L.map (Sum.inl : α → α ⊕ β)) (Q.map (Quartet.map Sum.inl)) ↔ Consistent L Q := by
  exact SparseBirooted.tag_equivalence L Q x hx

theorem tag_active {α β : Type}
    (L : List α) (Q : List (Quartet α)) (x y : α)
    (g : Active L Q x y) :
    Active (L.map (Sum.inl : α → α ⊕ β)) (Q.map (Quartet.map Sum.inl)) (.inl x) (.inl y) := by
  exact SparseBirooted.tag_active L Q x y g

theorem prune_mem {α : Type} [DecidableEq α]
    (v : α) (T : SparseBirooted.Tree α) (a : α) :
    optMem (prune v T) a ↔ T.Mem a ∧ a ≠ v := by
  exact SparseBirooted.prune_mem v T a

theorem prune_clade {α : Type} [DecidableEq α]
    (v : α) (T : SparseBirooted.Tree α) (a b c d : α)
    (ha : a ≠ v) (hb : b ≠ v) (hc : c ≠ v) (hd : d ≠ v) :
    optClade (prune v T) a b c d ↔ T.Clade a b c d := by
  exact SparseBirooted.prune_clade v T a b c d ha hb hc hd

theorem prune_unique {α : Type} [DecidableEq α]
    (v : α) (T : SparseBirooted.Tree α) (h : T.Unique) :
    optUnique (prune v T) := by
  exact SparseBirooted.prune_unique v T h

theorem prune_display {α : Type} [DecidableEq α]
    (v : α) (T S : SparseBirooted.Tree α) (e : prune v T = some S)
    (q : Quartet α) (h : ¬ q.Uses v) (hd : Displays T q) : Displays S q := by
  exact SparseBirooted.prune_display v T S e q h hd

theorem graft_mem {α : Type} [DecidableEq α]
    (m v : α) (T : SparseBirooted.Tree α) (a : α) :
    (graft m v T).Mem a ↔ T.Mem a ∨ a = v ∧ T.Mem m := by
  exact SparseBirooted.graft_mem m v T a

theorem graft_unique {α : Type} [DecidableEq α]
    (m v : α) (T : SparseBirooted.Tree α) (h : T.Unique) (hv : ¬ T.Mem v) :
    (graft m v T).Unique := by
  exact SparseBirooted.graft_unique m v T h hv

theorem graft_display {α : Type} [DecidableEq α]
    (m v : α) (T : SparseBirooted.Tree α) (q : Quartet α)
    (h : ¬ q.Uses v) (hd : Displays T q) : Displays (graft m v T) q := by
  exact SparseBirooted.graft_display m v T q h hd

theorem graft_pair {α : Type} [DecidableEq α]
    (m v : α) (T : SparseBirooted.Tree α) (c d : α)
    (hm : T.Mem m) (hc : m ≠ c) (hd : m ≠ d) (hvc : v ≠ c) (hvd : v ≠ d) :
    (graft m v T).Clade m v c d ∧ (graft m v T).Clade v m c d := by
  exact SparseBirooted.graft_pair m v T c d hm hc hd hvc hvd

theorem private_quartet {α : Type} [DecidableEq α]
    (L : List α) (Q : List (Quartet α)) (q : Quartet α)
    (hq : q.Valid) (hl : ∀ w, q.Uses w → w ∈ L) (v : α) (hv : q.Uses v)
    (hQ : ∀ t ∈ Q, ¬ t.Uses v) : Consistent L (q :: Q) ↔ Consistent L Q := by
  exact SparseBirooted.private_quartet L Q q hq hl v hv hQ

theorem unused_taxon {α : Type} [DecidableEq α]
    (L : List α) (Q : List (Quartet α)) (v x : α)
    (hx : x ∈ L) (hv : v ∉ L) (hQ : ∀ t ∈ Q, ¬ t.Uses v) :
    Consistent (v :: L) Q ↔ Consistent L Q := by
  exact SparseBirooted.unused_taxon L Q v x hx hv hQ

theorem ignore_unused {α : Type} [DecidableEq α]
    (L : List α) (Q : List (Quartet α)) (p : α → Bool) (x : α)
    (hx : x ∈ L) (hpx : p x = true)
    (hQ : ∀ q ∈ Q, ∀ v, q.Uses v → p v = true) :
    Consistent L Q ↔ Consistent (L.filter p) Q := by
  exact SparseBirooted.ignore_unused L Q p x hx hpx hQ

theorem total_incidence {α : Type} [DecidableEq α]
    (L : List α) (Q : List (Quartet α)) (h : L.Nodup)
    (hv : ∀ q ∈ Q, q.Valid) (hl : ∀ q ∈ Q, ∀ v, q.Uses v → v ∈ L) :
    (L.map (fun v => occurrences v Q)).sum = 4 * Q.length := by
  exact SparseBirooted.total_incidence L Q h hv hl

theorem cover_incidence {α : Type} [DecidableEq α]
    (Q : List (Quartet α)) (x y : α)
    (h : ∀ q ∈ Q, q.Uses x ∨ q.Uses y) :
    occurrences x Q + occurrences y Q = Q.length + overlap Q x y := by
  exact SparseBirooted.cover_incidence Q x y h

theorem ordinary_excess {α : Type} [DecidableEq α]
    (L : List α) (Q : List (Quartet α)) (x y : α) (g : Active L Q x y) :
    4 * Q.length + 2 = L.length + excess L Q x y + occurrences x Q + occurrences y Q := by
  exact SparseBirooted.ordinary_excess L Q x y g

theorem frequency_identity {α : Type} [DecidableEq α]
    (L : List α) (Q : List (Quartet α)) (x y : α)
    (g : Active L Q x y) :
    L.length + excess L Q x y + 4 * overlap Q x y +
      3 * (max (occurrences x Q) (occurrences y Q) - min (occurrences x Q) (occurrences y Q)) =
      6 * max (occurrences x Q) (occurrences y Q) + 2 := by
  exact SparseBirooted.frequency_identity L Q x y g

theorem joint_bound {α : Type} [DecidableEq α]
    (L : List α) (Q : List (Quartet α)) (x y : α)
    (g : Active L Q x y) :
    L.length ≤ 6 * max (occurrences x Q) (occurrences y Q) + 2 ∧
      slack L Q x y ≥ excess L Q x y + 4 * overlap Q x y := by
  exact SparseBirooted.joint_bound L Q x y g

theorem dropped_private {α : Type} [DecidableEq α]
    (Q : List (Quartet α)) (x y : α)
    (q : Quartet α) (hq : q ∈ Q) (h : keep Q x y q ≠ true) :
    ∃ v, q.Uses v ∧ v ≠ x ∧ v ≠ y ∧ occurrences v Q = 1 ∧
      ∀ r ∈ Q, r.Uses v → r = q := by
  exact SparseBirooted.dropped_private Q x y q hq h

theorem core_records {α : Type} [DecidableEq α]
    (L : List α) (Q : List (Quartet α)) (x y : α)
    (g : Active L Q x y) : Consistent L Q ↔ Consistent L (core Q x y) := by
  exact SparseBirooted.core_records L Q x y g

theorem core_listed {α : Type} [DecidableEq α]
    (L : List α) (Q : List (Quartet α)) (x y : α)
    (g : Active L Q x y) :
    ∀ q ∈ core Q x y, ∀ v, q.Uses v → v ∈ coreTaxa L Q x y := by
  exact SparseBirooted.core_listed L Q x y g

theorem kernel_iff {α : Type} [DecidableEq α]
    (L : List α) (Q : List (Quartet α)) (x y : α)
    (g : Active L Q x y) :
    Consistent L Q ↔ Consistent (coreTaxa L Q x y) (core Q x y) := by
  exact SparseBirooted.kernel_iff L Q x y g

theorem kernel_taxa_bound {α : Type} [DecidableEq α]
    (L : List α) (Q : List (Quartet α)) (x y : α)
    (g : Active L Q x y) : (coreTaxa L Q x y).length ≤ excess L Q x y + 2 := by
  exact SparseBirooted.kernel_taxa_bound L Q x y g

theorem kernel_record_bound {α : Type} [DecidableEq α]
    (L : List α) (Q : List (Quartet α)) (x y : α)
    (g : Active L Q x y) :
    3 * (core Q x y).length ≤ 2 * excess L Q x y + overlap Q x y := by
  exact SparseBirooted.kernel_record_bound L Q x y g

theorem kernel_size {α : Type} [DecidableEq α]
    (L : List α) (Q : List (Quartet α)) (x y : α) (g : Active L Q x y) :
    (coreTaxa L Q x y).length ≤ slack L Q x y + 2 ∧
    3 * (core Q x y).length ≤ 2 * slack L Q x y := by
  exact SparseBirooted.kernel_size L Q x y g

theorem partial_fork {α : Type} [DecidableEq α]
    (l r : SparseBirooted.Tree α) (q : Quartet α) (hu : (SparseBirooted.Tree.fork l r).Unique) :
    Partial (.fork l r) q ↔ Partial l q ∧ Partial r q ∧ CompatibleSplit (taxa l) (taxa r) q := by
  exact SparseBirooted.partial_fork l r q hu

theorem partial_display {α : Type}
    (T : SparseBirooted.Tree α) (q : Quartet α) (h : ∀ v, q.Uses v → T.Mem v) :
    Partial T q ↔ Displays T q := by
  exact SparseBirooted.partial_display T q h

theorem split_recurrence {α : Type} [DecidableEq α]
    (Q : List (Quartet α)) (hv : ∀ q ∈ Q, q.Valid) (S : Finset α) :
    Feasible Q S ↔ S.card = 1 ∨ ∃ A ∈ S.powerset, 0 < A.card ∧ 0 < (S \ A).card ∧
      (∀ q ∈ Q, CompatibleSplit A (S \ A) q) ∧ Feasible Q A ∧ Feasible Q (S \ A) := by
  exact SparseBirooted.split_recurrence Q hv S

theorem full_display {α : Type} [DecidableEq α]
    (L : List α) (Q : List (Quartet α))
    (hl : ∀ q ∈ Q, ∀ v, q.Uses v → v ∈ L) :
    Feasible Q L.toFinset ↔ Consistent L Q := by
  exact SparseBirooted.full_display L Q hl

theorem search_correct {α : Type} [DecidableEq α]
    (Q : List (Quartet α)) (hv : ∀ q ∈ Q, q.Valid)
    (depth : Nat) (S : Finset α) (hs : S.card ≤ depth) :
    search Q depth S = true ↔ Feasible Q S := by
  exact SparseBirooted.search_correct Q hv depth S hs

theorem solve_iff {α : Type} [DecidableEq α]
    (L : List α) (Q : List (Quartet α)) (x y : α)
    (g : Active L Q x y) : solve L Q x y = true ↔ Consistent L Q := by
  exact SparseBirooted.solve_iff L Q x y g

theorem table_entry {α : Type} [DecidableEq α]
    (Q : List (Quartet α)) (hv : ∀ q ∈ Q, q.Valid)
    (U S : Finset α) (k : Nat) :
    S ∈ table Q U k ↔ S ⊆ U ∧ S.card ≤ k ∧ Feasible Q S := by
  exact SparseBirooted.table_entry Q hv U S k

theorem table_correct {α : Type} [DecidableEq α]
    (L : List α) (Q : List (Quartet α)) (x y : α)
    (g : Active L Q x y) : decideTable L Q x y = true ↔ Consistent L Q := by
  exact SparseBirooted.table_correct L Q x y g

theorem split_count {α : Type}
    (S : Finset α) : splitCount S = 3 ^ S.card := by
  exact SparseBirooted.split_count S

theorem table_bounds {α : Type} [DecidableEq α]
    (L : List α) (Q : List (Quartet α)) (x y : α) (g : Active L Q x y)
    (k : Nat) :
    let S := (coreTaxa L Q x y).toFinset
    (table (core Q x y) S k).card ≤ 2 ^ (excess L Q x y + 2) ∧
    splitCount S ≤ 3 ^ (excess L Q x y + 2) := by
  exact SparseBirooted.table_bounds L Q x y g k

theorem kernel_work {α : Type}
    [DecidableEq α] (L : List α) (Q : List (Quartet α)) (x y : α)
    (g : Active L Q x y) :
    splitCount (coreTaxa L Q x y).toFinset ≤ 3 ^ (slack L Q x y + 2) := by
  exact SparseBirooted.kernel_work L Q x y g

theorem balanced_active {α : Type}
    (L : List α) (Q : List (Quartet α)) (x y : α)
    (g : Active L Q x y) (p : Nat) :
    Active (balancedTaxa L p) (balancedInput Q x y p) (.inl x) (.inl y) := by
  exact SparseBirooted.balanced_active L Q x y g p

theorem balanced_nodup {α : Type}
    (L : List α) (Q : List (Quartet α)) (x y : α)
    (g : Active L Q x y) (hQ : Q.Nodup) (p : Nat) : (balancedInput Q x y p).Nodup := by
  exact SparseBirooted.balanced_nodup L Q x y g hQ p

theorem balanced_single {α : Type}
    (Q : List (Quartet α)) (x y : α) (hxy : x ≠ y)
    (h : singleCover Q x y) (p : Nat) :
    singleCover (balancedInput Q x y p) (.inl x) (.inl y) := by
  exact SparseBirooted.balanced_single Q x y hxy h p

theorem balanced_equivalence {α : Type}
    [DecidableEq α] (L : List α) (Q : List (Quartet α)) (x y : α)
    (g : Active L Q x y) (p : Nat) :
    Consistent (balancedTaxa L p) (balancedInput Q x y p) ↔ Consistent L Q := by
  exact SparseBirooted.balanced_equivalence L Q x y g p

theorem balance_size {α : Type}
    (L : List α) (Q : List (Quartet α)) (x y : α) (p : Nat) :
    (balancedTaxa L p).length = L.length + 6*p ∧
    (balancedInput Q x y p).length = Q.length + 2*p := by
  exact SparseBirooted.balance_size L Q x y p

theorem balance_frequency {α : Type} [DecidableEq α]
    (Q : List (Quartet α)) (x y : α) (hne : x ≠ y) (p : Nat) :
    occurrences (.inl x) (balancedInput Q x y p) = occurrences x Q + p ∧
    occurrences (.inl y) (balancedInput Q x y p) = occurrences y Q + p := by
  exact SparseBirooted.balance_frequency Q x y hne p

theorem balance_slack {α : Type} [DecidableEq α]
    (L : List α) (Q : List (Quartet α)) (x y : α)
    (hne : x ≠ y) (p : Nat) :
    slack (balancedTaxa L p) (balancedInput Q x y p) (.inl x) (.inl y) = slack L Q x y := by
  exact SparseBirooted.balance_slack L Q x y hne p

theorem balanced_power {α : Type} [DecidableEq α]
    (L : List α) (Q : List (Quartet α)) (x y : α)
    (g : Active L Q x y) (d : Nat) :
    let p := slack L Q x y ^ d
    (Consistent (balancedTaxa L p) (balancedInput Q x y p) ↔ Consistent L Q) ∧
    slack (balancedTaxa L p) (balancedInput Q x y p) (.inl x) (.inl y) ^ d ≤
      (balancedTaxa L p).length ∧
    (balancedTaxa L p).length ≤ L.length + 6 * (6 * Q.length + 2)^d ∧
    (balancedInput Q x y p).length ≤ Q.length + 2 * (6 * Q.length + 2)^d := by
  exact SparseBirooted.balanced_power L Q x y g d

theorem joint_floor {α : Type} [DecidableEq α]
    (L : List α) (Q : List (Quartet α)) (x y : α)
    (g : Active L Q x y) (h : 6 * max (occurrences x Q) (occurrences y Q) ≤ L.length) :
    Consistent L Q := by
  exact SparseBirooted.joint_floor L Q x y g h

theorem incompatible_splits {α : Type}
    (a b c d : α) (T : SparseBirooted.Tree α) (hu : T.Unique)
    (h : Displays T ⟨a,b,c,d⟩) : ¬ Displays T ⟨a,c,b,d⟩ := by
  exact SparseBirooted.incompatible_splits a b c d T hu h

theorem beyond_floor (p : Nat) :
    ∃ (L : List (Expanded Nat)) (Q : List (Quartet (Expanded Nat))) (x y : Expanded Nat),
      Active L Q x y ∧ Q.Nodup ∧ singleCover Q x y ∧
      L.length = 11 + 6*p ∧ 6 * max (occurrences x Q) (occurrences y Q) = L.length + 1 ∧
      ¬ Consistent L Q := by
  exact SparseBirooted.beyond_floor p

theorem unique_padTree {α : Type}
    (T : SparseBirooted.Tree α) (h : T.Unique) (p : Nat) :
    (padTree T p).Unique := by
  exact SparseBirooted.unique_padTree T h p

theorem display_old {α : Type}
    (T : SparseBirooted.Tree α) (q : Quartet α) (h : Displays T q) (p : Nat) :
    Displays (padTree T p) (q.map Sum.inl) := by
  exact SparseBirooted.display_old T q h p

theorem display_new {α : Type}
    (T : SparseBirooted.Tree α) (x a : α) (hx : T.Mem x) (ha : T.Mem a)
    (p i : Nat) (hi : i < p) : Displays (padTree T p) (padQuartet x a i) := by
  exact SparseBirooted.display_new T x a hx ha p i hi

theorem padding_iff {α : Type}
    (L : List α) (Q : List (Quartet α)) (x a : α)
    (hx : x ∈ L) (ha : a ∈ L) (p : Nat) :
    Consistent (padTaxa L p) (padInput Q x a p) ↔ Consistent L Q := by
  exact SparseBirooted.padding_iff L Q x a hx ha p

theorem padInput_length {α : Type}
    (Q : List (Quartet α)) (x a : α) (p : Nat) :
    (padInput Q x a p).length = Q.length + p := by
  exact SparseBirooted.padInput_length Q x a p

theorem padTaxa_length {α : Type}
    (L : List α) (p : Nat) :
    (padTaxa L p).length = L.length + 2*p := by
  exact SparseBirooted.padTaxa_length L p

theorem common_occurrences {α : Type}
    [DecidableEq α] (Q : List (Quartet α))
    (x a : α) (p : Nat) :
    occurrences (.inl x) (padInput Q x a p) = occurrences x Q + p := by
  exact SparseBirooted.common_occurrences Q x a p

theorem rare_occurrences {α : Type}
    [DecidableEq α] (Q : List (Quartet α))
    (x y a : α) (hyx : y ≠ x) (hya : y ≠ a) (p : Nat) :
    occurrences (.inl y) (padInput Q x a p) = occurrences y Q := by
  exact SparseBirooted.rare_occurrences Q x y a hyx hya p

theorem nodup_padTaxa {α : Type}
    (L : List α) (hL : L.Nodup) (p : Nat) :
    (padTaxa L p).Nodup := by
  exact SparseBirooted.nodup_padTaxa L hL p

theorem nodup_padInput {α : Type}
    (Q : List (Quartet α)) (hQ : Q.Nodup) (x a : α) (p : Nat) :
    (padInput Q x a p).Nodup := by
  exact SparseBirooted.nodup_padInput Q hQ x a p

theorem all_valid {α : Type}
    (Q : List (Quartet α)) (x a : α) (hxa : x ≠ a)
    (hQ : ∀ q ∈ Q, q.Valid) (p : Nat) : ∀ q ∈ padInput Q x a p, q.Valid := by
  exact SparseBirooted.all_valid Q x a hxa hQ p

theorem preserves_birooted {α : Type}
    (Q : List (Quartet α)) (x y a : α)
    (hQ : ∀ q ∈ Q, q.Uses x ∨ q.Uses y) (p : Nat) :
    ∀ q ∈ padInput Q x a p, q.Uses (.inl x) ∨ q.Uses (.inl y) := by
  exact SparseBirooted.preserves_birooted Q x y a hQ p

theorem preserves_exactly_one_root {α : Type}
    (Q : List (Quartet α)) (x y a : α)
    (hyx : y ≠ x) (hya : y ≠ a)
    (hQ : ∀ q ∈ Q, (q.Uses x ∨ q.Uses y) ∧ ¬ (q.Uses x ∧ q.Uses y)) (p : Nat) :
    ∀ q ∈ padInput Q x a p,
      (q.Uses (.inl x) ∨ q.Uses (.inl y)) ∧ ¬ (q.Uses (.inl x) ∧ q.Uses (.inl y)) := by
  exact SparseBirooted.preserves_exactly_one_root Q x y a hyx hya hQ p

theorem active_padding {α : Type}
    (L : List α) (Q : List (Quartet α)) (x a : α)
    (hactive : ∀ v ∈ L, ∃ q ∈ Q, q.Uses v) (p : Nat) :
    ∀ v ∈ padTaxa L p, ∃ q ∈ padInput Q x a p, q.Uses v := by
  exact SparseBirooted.active_padding L Q x a hactive p

theorem fresh_adjacent {α : Type}
    (Q : List (Quartet α)) (x y a : α)
    (hax : a ≠ x) (hay : a ≠ y) (p i : Nat) (hi : i < p) (b : Bool) :
    Adjacent (.inl x) (.inl y) (.inl a) (.inr (i,b)) (padInput Q x a p) := by
  exact SparseBirooted.fresh_adjacent Q x y a hax hay p i hi b

theorem connected_padding {α : Type}
    (L : List α) (Q : List (Quartet α)) (x y a : α)
    (hax : a ≠ x) (hay : a ≠ y) (h : ConnectedFrom L Q x y a) (p : Nat) :
    ConnectedFrom (padTaxa L p) (padInput Q x a p) (.inl x) (.inl y) (.inl a) := by
  exact SparseBirooted.connected_padding L Q x y a hax hay h p

theorem polynomial_padding {α : Type}
    [DecidableEq α] (L : List α) (Q : List (Quartet α))
    (x y a : α) (hx : x ∈ L) (ha : a ∈ L) (hyx : y ≠ x) (hya : y ≠ a) (d : Nat) :
    let p := occurrences y Q ^ d
    (Consistent (padTaxa L p) (padInput Q x a p) ↔ Consistent L Q) ∧
    occurrences (.inl y) (padInput Q x a p) = occurrences y Q ∧
    occurrences (.inl y) (padInput Q x a p) ^ d ≤ (padTaxa L p).length ∧
    (padTaxa L p).length = L.length + 2 * occurrences y Q ^ d ∧
    (padInput Q x a p).length = Q.length + occurrences y Q ^ d := by
  exact SparseBirooted.polynomial_padding L Q x y a hx ha hyx hya d

theorem polynomial_size {α : Type}
    [DecidableEq α] (L : List α) (Q : List (Quartet α))
    (x y a : α) (d : Nat) :
    (padTaxa L (occurrences y Q ^ d)).length ≤ L.length + 2 * Q.length ^ d ∧
    (padInput Q x a (occurrences y Q ^ d)).length ≤ Q.length + Q.length ^ d := by
  exact SparseBirooted.polynomial_size L Q x y a d

theorem ordinary_size {α : Type} [DecidableEq α]
    (L : List α) (x y : α) (hn : L.Nodup) (hx : x ∈ L) (hy : y ∈ L)
    (hne : x ≠ y) : (ordinary L x y).length + 2 = L.length := by
  exact SparseBirooted.ordinary_size L x y hn hx hy hne

theorem block_length {α : Type}
    (x z : α) (O : List α) : (block x z O).length = O.length.choose 2 := by
  exact SparseBirooted.block_length x z O

theorem block_member {α : Type}
    (x z : α) (O : List α) (hn : O.Nodup)
    (q : Quartet α) (hq : q ∈ block x z O) :
    q.a = x ∧ q.b = z ∧ q.c ∈ O ∧ q.d ∈ O ∧ q.c ≠ q.d := by
  exact SparseBirooted.block_member x z O hn q hq

theorem block_nodup {α : Type}
    (x z : α) (O : List α) (hn : O.Nodup) : (block x z O).Nodup := by
  exact SparseBirooted.block_nodup x z O hn

theorem block_pair {α : Type}
    (x z : α) (O : List α) (v w : α) (hv : v ∈ O) (hw : w ∈ O)
    (hne : v ≠ w) : ∃ q ∈ block x z O, q.Uses v ∧ q.Uses w := by
  exact SparseBirooted.block_pair x z O v w hv hw hne

theorem block_hits {α : Type} [DecidableEq α]
    (x z : α) (O : List α) (hn : O.Nodup) (v : α)
    (hv : v ∈ O) (hx : v ≠ x) (hz : v ≠ z) :
    occurrences v (block x z O) + 1 = O.length := by
  exact SparseBirooted.block_hits x z O hn v hv hx hz

theorem augment_iff {α : Type} [DecidableEq α] {L : List α} {Q : List (Quartet α)} {x y z : α}
    (g : Active L Q x y) (hz : z ∉ L) :
    Consistent (z :: L) (block x z (ordinary L x y) ++ Q) ↔ Consistent L Q := by
  exact SparseBirooted.augment_iff g hz

theorem augment_complete {α : Type} [DecidableEq α] {L : List α} {Q : List (Quartet α)} {x y z : α}
    (g : Active L Q x y) (hz : z ∉ L) (h : 4 ≤ L.length) :
    completeIncidence (z :: L) (block x z (ordinary L x y) ++ Q) x y := by
  exact SparseBirooted.augment_complete g hz h

theorem augment_many {α : Type} [DecidableEq α] {L : List α} {Q : List (Quartet α)} {x y z : α}
    (g : Active L Q x y) (hz : z ∉ L) (p : Nat) (h : p+4 ≤ L.length)
    (hprev : ∀ v ∈ ordinary L x y, p.choose 2 ≤ occurrences v Q) :
    ∀ v ∈ ordinary (z :: L) x y,
      (p+1).choose 2 ≤ occurrences v (block x z (ordinary L x y) ++ Q) := by
  exact SparseBirooted.augment_many g hz p h hprev

theorem dense_length {α : Type}
    (L : List α) (p : Nat) :
    (denseTaxa L p).length = L.length + p := by
  exact SparseBirooted.dense_length L p

theorem dense_records {α : Type} [DecidableEq α]
    (L : List α) (Q : List (Quartet α)) (x y : α)
    (g : Active L Q x y) (hn : 4 ≤ L.length) (p : Nat) :
    (denseInput L Q x y p).length + (L.length - 2).choose 3 =
      Q.length + (L.length + p - 2).choose 3 := by
  exact SparseBirooted.dense_records L Q x y g hn p

theorem dense_active {α : Type} [DecidableEq α]
    (L : List α) (Q : List (Quartet α)) (x y : α)
    (g : Active L Q x y) (hn : 4 ≤ L.length) (p : Nat) :
    Active (denseTaxa L p) (denseInput L Q x y p) (.inl x) (.inl y) := by
  exact SparseBirooted.dense_active L Q x y g hn p

theorem dense_nodup {α : Type} [DecidableEq α]
    (L : List α) (Q : List (Quartet α)) (x y : α)
    (g : Active L Q x y) (hn : 4 ≤ L.length) (hq : Q.Nodup) (p : Nat) :
    (denseInput L Q x y p).Nodup := by
  exact SparseBirooted.dense_nodup L Q x y g hn hq p

theorem dense_single {α : Type} [DecidableEq α]
    (L : List α) (Q : List (Quartet α)) (x y : α)
    (g : Active L Q x y) (hn : 4 ≤ L.length) (h : singleCover Q x y) (p : Nat) :
    singleCover (denseInput L Q x y p) (.inl x) (.inl y) := by
  exact SparseBirooted.dense_single L Q x y g hn h p

theorem dense_iff {α : Type} [DecidableEq α]
    (L : List α) (Q : List (Quartet α)) (x y : α)
    (g : Active L Q x y) (hn : 4 ≤ L.length) (p : Nat) :
    Consistent (denseTaxa L p) (denseInput L Q x y p) ↔ Consistent L Q := by
  exact SparseBirooted.dense_iff L Q x y g hn p

theorem dense_rare {α : Type} [DecidableEq α]
    (L : List α) (Q : List (Quartet α)) (x y : α)
    (g : Active L Q x y) (hn : 4 ≤ L.length) (p : Nat) :
    occurrences (.inl y) (denseInput L Q x y p) = occurrences y Q := by
  exact SparseBirooted.dense_rare L Q x y g hn p

theorem dense_complete {α : Type} [DecidableEq α]
    (L : List α) (Q : List (Quartet α)) (x y : α)
    (g : Active L Q x y) (hn : 4 ≤ L.length) (p : Nat) (hp : 0 < p) :
    completeIncidence (denseTaxa L p) (denseInput L Q x y p) (.inl x) (.inl y) := by
  exact SparseBirooted.dense_complete L Q x y g hn p hp

theorem dense_many {α : Type} [DecidableEq α]
    (L : List α) (Q : List (Quartet α)) (x y : α)
    (g : Active L Q x y) (hn : 4 ≤ L.length) (p : Nat) :
    ∀ v ∈ ordinary (denseTaxa L p) (.inl x) (.inl y),
      p.choose 2 ≤ occurrences v (denseInput L Q x y p) := by
  exact SparseBirooted.dense_many L Q x y g hn p

theorem dense_quadratic {α : Type} [DecidableEq α]
    (L : List α) (Q : List (Quartet α)) (x y : α)
    (g : Active L Q x y) (hn : 4 ≤ L.length) (p : Nat) (hp : L.length ≤ p) :
    ∀ v ∈ ordinary (denseTaxa L p) (.inl x) (.inl y),
      (denseTaxa L p).length ^ 2 ≤ 16 * occurrences v (denseInput L Q x y p) := by
  exact SparseBirooted.dense_quadratic L Q x y g hn p hp

theorem dense_power {α : Type} [DecidableEq α]
    (L : List α) (Q : List (Quartet α)) (x y : α)
    (g : Active L Q x y) (hn : 4 ≤ L.length) (d : Nat) :
    let p := L.length + occurrences y Q ^ d
    let L' := denseTaxa L p
    let Q' := denseInput L Q x y p
    (Consistent L' Q' ↔ Consistent L Q) ∧ Active L' Q' (.inl x) (.inl y) ∧
    completeIncidence L' Q' (.inl x) (.inl y) ∧
    (∀ v ∈ ordinary L' (.inl x) (.inl y), L'.length^2 ≤ 16 * occurrences v Q') ∧
    occurrences (.inl y) Q' ^ d ≤ L'.length ∧
    L'.length ≤ 2*L.length + Q.length^d ∧ Q'.length ≤ Q.length + L'.length^3 := by
  exact SparseBirooted.dense_power L Q x y g hn d

theorem ambient_iff {α : Type} [DecidableEq α]
    (L : List α) (Q : List (Quartet α)) (x : α)
    (hx : x ∈ L) (p : Nat) : Consistent (padTaxa L p) (ambient Q) ↔ Consistent L Q := by
  exact SparseBirooted.ambient_iff L Q x hx p

theorem ambient_power {α : Type} [DecidableEq α]
    (L : List α) (Q : List (Quartet α)) (x y : α)
    (hx : x ∈ L) (d : Nat) :
    let p := max (occurrences x Q) (occurrences y Q) ^ d
    (Consistent (padTaxa L p) (ambient Q) ↔ Consistent L Q) ∧
    (ambient Q).length = Q.length ∧
    (∀ v, occurrences (.inl v) (ambient Q) = occurrences v Q) ∧
    max (occurrences (.inl x) (ambient Q)) (occurrences (.inl y) (ambient Q)) ^ d ≤
      (padTaxa L p).length ∧
    (padTaxa L p).length ≤ L.length + 2 * Q.length ^ d := by
  exact SparseBirooted.ambient_power L Q x y hx d

theorem encode_size {α : Type} {m : Nat}
    (Q : Fin m → Clause α) :
    (encode Q).length = 14 * m ∧ ∀ t ∈ encode Q, distinct t := by
  exact SparseBirooted.encode_size Q

theorem rank_order {α : Type} {m : Nat}
    [DecidableEq α] (B : List (OrderTriple α m)) (r : Point α m → Int)
    (h : realizes B r) :
    ∃ s, realizes B s ∧ ∀ x ∈ labels B, ∀ y ∈ labels B, s x = s y → x = y := by
  exact SparseBirooted.rank_order B r h

theorem encode_sound {α : Type} {m : Nat}
    (Q : Fin m → Clause α) (r : Point α m → Int)
    (hr : realizes (encode Q) r) : ∃ f, accepts Q f := by
  exact SparseBirooted.encode_sound Q r hr

theorem encode_complete {α : Type} {m : Nat}
    (Q : Fin m → Clause α) (f : α → Bool) (h : accepts Q f) :
    ∃ r, realizes (encode Q) r := by
  exact SparseBirooted.encode_complete Q f h

theorem betweenness_iff {α : Type} {m : Nat}
    [DecidableEq α] (Q : Fin m → Clause α) :
    (∃ f, accepts Q f) ↔ ∃ r, realizes (encode Q) r ∧
      ∀ x ∈ labels (encode Q), ∀ y ∈ labels (encode Q), r x = r y → x = y := by
  exact SparseBirooted.betweenness_iff Q

end SparseBirootedChallenge
