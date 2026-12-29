module
public import ArityThreshold.Results
@[expose] public section

namespace ArityThresholdChallenge
open ArityThreshold Finset Relation
open scoped Classical

theorem vertex_visible {n : ℕ} (M : Net n) (m : Reduced M) (v : Fin M.size)
    (int : ∀ i, M.leaf i ≠ v) :
    ∃ x y : Fin n, ∀ X : Finset (Fin n), x ∈ X → y ∈ X → Seen M X v :=
  ArityThreshold.vertex_visible M m v int

theorem deck_bound {n k : ℕ} (M : Net n) (T : Finset (Fin n) → Net k)
    (m : Reduced M) (d : Deck M T) (hk : 2 ≤ k) (kn : k ≤ n)
    (l : Function.Injective M.leaf)
    (lt : ∀ X ∈ univ.powersetCard k, Function.Injective (T X).leaf) :
    (M.size-n) * (n-2).choose (k-2) ≤ ∑ X ∈ univ.powersetCard k, ((T X).size-k) :=
  ArityThreshold.deck_bound M T m d hk kn l lt

theorem fibre_exact {n k : ℕ} (e : Finset (Fin n) → (Fin k ↪ Fin n))
    (T : Finset (Fin n) → Net k) (hk : 2 ≤ k) (kn : k ≤ n)
    (lt : ∀ X ∈ univ.powersetCard k, Function.Injective (T X).leaf) (M : Net n) :
    M ∈ fibre e T ↔ Realizes M e T :=
  ArityThreshold.fibre_exact e T hk kn lt M

theorem property_range {n k : ℕ} (e : Finset (Fin n) → (Fin k ↪ Fin n))
    (T : Finset (Fin n) → Net k) (hk : 2 ≤ k) (kn : k ≤ n)
    (lt : ∀ X ∈ univ.powersetCard k, Function.Injective (T X).leaf)
    (f : Net n → ℕ) (v : ℕ) :
    v ∈ (fibre e T).image f ↔ ∃ M, Realizes M e T ∧ f M = v :=
  ArityThreshold.property_range e T hk kn lt f v

theorem vertex_cap {n k : ℕ} (M : Net n) (T : Finset (Fin n) → Net k)
    (m : M.Binary) (d : Deck M T) (hk : 2 ≤ k) (kn : k ≤ n)
    (lt : ∀ X ∈ univ.powersetCard k, (T X).Binary) :
    M.size ≤ bound T :=
  ArityThreshold.vertex_cap M T m d hk kn lt

theorem block_bound {n d k : ℕ} (M : Net n) (m : M.Binary) (cap : Capacity M k)
    (R : Fin d → Fin d → Prop) (r : Fin d ↪ Fin M.size)
    (ret : ∀ i, 1 < deg (M.edge · (r i)))
    (witness : ∀ i, ∃ S, Block M S ∧ r i ∈ S)
    (touch : ∀ i j, R i j → ∃ S T, Block M S ∧ Block M T ∧
      r i ∈ S ∧ r j ∈ T ∧ ∃ z ∈ S, z ∈ T) (i : Fin d) :
    (univ.filter (Reach R i)).card ≤ k :=
  ArityThreshold.block_bound M m cap R r ret witness touch i

theorem assembly_optimum {n d k : ℕ} (R : Fin d → Fin d → Prop) (base : ℕ)
    (display : Net n → Prop)
    (floor : ∀ M, M.Binary → display M → ∀ j, Capacity M j → base ≤ j)
    (force : ∀ M, M.Binary → display M → Forced M R)
    (build : ∃ M, M.Binary ∧ display M ∧ Assigned M R base) :
    (∃ M, M.Binary ∧ display M ∧ Capacity M k) ↔ width R base ≤ k :=
  ArityThreshold.assembly_optimum R base display floor force build

theorem no_transfer {n : ℕ} (M : Net n) (m : M.Binary) (a b : Fin M.size)
    (ne : a ≠ b) (ra : 1 < deg (M.edge · a)) (rb : 1 < deg (M.edge · b))
    (S T : Finset (Fin M.size)) (u : Block M S) (v : Block M T)
    (ha : a ∈ S) (hb : b ∈ T) (touch : ∃ z ∈ S, z ∈ T) :
    ¬ M.LevelOne :=
  ArityThreshold.no_transfer M m a b ne ra rb S T u v ha hb touch

theorem local_test {d : ℕ} (R : Fin d → Fin d → Prop) (base : ℕ) (hle : base ≤ 1) :
    width R base ≤ 1 ↔ clear R :=
  ArityThreshold.local_test R base hle

theorem all_linked {d : ℕ} (R : Fin d → Fin d → Prop) (h : linked R)
    (pos : 1 ≤ d) : width R 1 = d :=
  ArityThreshold.all_linked R h pos

theorem extension_counts : histogram 0 = 9 ∧ histogram 1 = 417 ∧ histogram 2 = 6 :=
  ArityThreshold.extension_counts

theorem exceptional_codes (c i j : ℕ) :
    codeLevel c i j = 2 ↔ c = 0 ∧ 9 ≤ i ∧ 9 ≤ j ∧ i ≠ j :=
  ArityThreshold.exceptional_codes c i j

theorem core_maximum {m t f : ℕ} (hm : 2 ≤ m) (ht : t ≤ 2*m-1) (hf : f ≤ m-2) :
    t.choose 2 + 2*f ≤ 2*m^2-m-3 :=
  ArityThreshold.core_maximum hm ht hf

theorem transfer_from_data {n k : ℕ} (e f : Fin k ↪ Fin n) (A B : Net k)
    (cross : Prop) (data : PairData e f A B cross) :
    fits Net.AtMostTwo e f A B ∧ (fits Net.LevelOne e f A B ↔ ¬ cross) :=
  ArityThreshold.transfer_from_data e f A B cross data

theorem obstruction_from_data {k : ℕ} (e f : Fin k ↪ Fin (k+1)) (A B : Net k)
    (diff : Set.range e ≠ Set.range f) (ha : A.Binary ∧ A.LevelOne)
    (hb : B.Binary ∧ B.LevelOne) (data : PairData e f A B True) :
    ∃ (e f : Fin k ↪ Fin (k+1)) (A B : Net k),
      Set.range e ≠ Set.range f ∧ A.Binary ∧ A.LevelOne ∧ B.Binary ∧ B.LevelOne ∧
      fits Net.AtMostTwo e f A B ∧ ¬ fits Net.LevelOne e f A B :=
  ArityThreshold.obstruction_from_data e f A B diff ha hb data

theorem cover_bound {n k L : ℕ} (M : Net n) (T : Finset (Fin n) → Net k)
    (m : Reduced M) (l : Function.Injective M.leaf)
    (B : Finset (Finset (Fin n))) (w : Finset (Fin n) → ℕ)
    (cover : ∀ x y : Fin n, L ≤ ∑ X ∈ B, if x ∈ X ∧ y ∈ X then w X else 0)
    (sub : ∀ X ∈ B, ∃ e : Fin k ↪ Fin n, X = univ.image e ∧ Subnet M e (T X))
    (lt : ∀ X ∈ B, Function.Injective (T X).leaf) :
    (M.size-n) * L ≤ ∑ X ∈ B, ((T X).size-k)*w X :=
  ArityThreshold.cover_bound M T m l B w cover sub lt

theorem determines_iff {n k : ℕ} (e : Finset (Fin n) → (Fin k ↪ Fin n))
    (T : Finset (Fin n) → Net k) (hk : 2 ≤ k) (kn : k ≤ n)
    (lt : ∀ X ∈ univ.powersetCard k, Function.Injective (T X).leaf)
    (f : Net n → ℕ) (v : ℕ) :
    (fibre e T).image f = {v} ↔
    (∃ M, Realizes M e T) ∧ (∀ M, Realizes M e T → f M = v) :=
  ArityThreshold.determines_iff e T hk kn lt f v

theorem information_gain {n j k : ℕ}
    (e : Finset (Fin n) → (Fin k ↪ Fin n)) (T : Finset (Fin n) → Net k)
    (b : Finset (Fin n) → (Fin j ↪ Fin n)) (U : Finset (Fin n) → Net j)
    (hj : 2 ≤ j) (jk : j ≤ k) (kn : k ≤ n)
    (lt : ∀ X ∈ univ.powersetCard k, Function.Injective (T X).leaf)
    (lu : ∀ X ∈ univ.powersetCard j, Function.Injective (U X).leaf)
    (f : Net n → ℕ) (M : Net n) (t : Realizes M e T) (u : Realizes M b U) :
    ((fibre e T).image f = {f M} ∧ (fibre b U).image f ≠ {f M}) ↔
      (∀ N, Realizes N e T → f N = f M) ∧ (∃ N, Realizes N b U ∧ f N ≠ f M) :=
  ArityThreshold.information_gain e T b U hj jk kn lt lu f M t u

theorem marked_bound {n k d : ℕ} (M : Net n) (C : Net k) (E F : Edges M.size)
    (f : Fin C.size ↪ Fin M.size) (sub : ∀ a b, E a b → M.edge a b)
    (h : Reach suppress E F) (keep : ∀ a b, C.edge a b → F (f a) (f b))
    (r : Fin d ↪ Fin M.size) (ret : ∀ i, r i ∈ joins M)
    (apart : ∀ i v, f v ≠ r i) :
    (joins C).card + d ≤ (joins M).card :=
  ArityThreshold.marked_bound M C E F f sub h keep r ret apart

theorem restriction_joins {n k : ℕ} (M : Net n) (C : Net k) (e : Fin k ↪ Fin n)
    (h : Subnet M e C) : (joins C).card ≤ (joins M).card :=
  ArityThreshold.restriction_joins M C e h

end ArityThresholdChallenge
