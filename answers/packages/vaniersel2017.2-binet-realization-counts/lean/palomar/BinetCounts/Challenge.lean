module

public import BinetCounts.TreeDefs
public import BinetCounts.WalkDefs

@[expose] public section
namespace BinetCountsChallenge
open BinetCounts
open Finset

theorem parallel_forward (n : Net) :
    n.topTree.expand = n ∧ n.topTree.All Net.ConnectedTop := by
  sorry

theorem parallel_reverse (t : BTree Net) (ht : t.All Net.ConnectedTop) :
    t.expand.topTree = t := by
  sorry

theorem parallel_forests (xs : List Net) (ys : List (BTree Net))
    (hy : ∀ t ∈ ys, t.All Net.ConnectedTop) :
    expandForest (topForest xs) = xs ∧ topForest (expandForest ys) = ys := by
  sorry

theorem parallel_components {n : Net} (hn : n.labels.Nodup)
    {a b : ℕ} (ha : a ∈ n.taxa) :
    Relation.ReflTransGen (fun u v => n.rel u v ∨ n.rel v u) a b ↔
      ∃ x ∈ n.topTree.frontier, a ∈ x.taxa ∧ b ∈ x.taxa := by
  sorry

theorem serial_forward (n : Net) :
    decodeLow n.encodeSeries = n ∧ LowReduced n.encodeSeries := by
  sorry

theorem serial_reverse (t : SerialTree Side Net) (ht : t.Reduced)
    (n : Net) (hn : n.SeriesAtom) :
    t.decode.encodeSeries = .inr t ∧ n.encodeSeries = .inl n := by
  sorry

theorem serial_valid_equivalence :
    Nonempty ({n : Net // n.Valid} ≃
      {x : {x : Net ⊕ SerialTree Side Net // LowReduced x} //
        (decodeLow x.1).Valid}) := by
  sorry

theorem signature_algebra (s t u : Signature) (h : Side) (b : Net) :
    (s.series t).series u = s.series (t.series u) ∧
    s.series .zero = s ∧ Signature.zero.series s = s ∧
    (h.attach b).signature = h.signature.series b.signature ∧
    (Side.single b).signature = b.signature := by
  sorry

theorem serial_signature (t : SerialTree Side Net) :
    t.decode.signature = seriesSum t.signatures := by
  sorry

theorem ordinary_atom_no_cut (n : Net) (hatom : n.SeriesAtom) (hn : n.labels.Nodup)
    (L R : Finset ℕ) (hL : L.Nonempty) (hR : R.Nonempty) (hcover : L ∪ R = n.taxa) :
    ¬ (∀ u ∈ L, ∀ v ∈ R, n.rel u v) := by
  sorry

theorem side_atom_no_cut (s : Side) (hatom : s.SeriesAtom)
    (hn : (s.head.labels ++ labelsList s.leftTail ++ labelsList s.right).Nodup)
    (L R : Finset ℕ) (hL : L.Nonempty) (hR : R.Nonempty) (hcover : L ∪ R = s.taxa) :
    ¬ (∀ u ∈ L, ∀ v ∈ R,
      s.head.rel u v ∨ relList s.leftTail u v ∨ relList s.right u v) := by
  sorry

theorem tree_slots {α : Type} (t : BTree α) :
    t.slots.Nodup ∧ t.slots.length + 1 = 2 * t.frontier.length := by
  sorry

theorem graft_recovery {α : Type} [DecidableEq α] (x : α) (t : BTree α)
    (hx : x ∉ t.frontier) (p : List Bool) (hp : p ∈ t.slots) :
    (t.insertAt x p).eraseLabel x = some t ∧
    (t.insertAt x p).locations x = [p ++ [true]] ∧
    (t.insertAt x p).frontier.toFinset = insert x t.frontier.toFinset := by
  sorry

theorem graft_injective {α : Type} [DecidableEq α] (x : α) (s t : BTree α)
    (hs : x ∉ s.frontier) (ht : x ∉ t.frontier)
    (p q : List Bool) (hp : p ∈ s.slots) (hq : q ∈ t.slots)
    (h : s.insertAt x p = t.insertAt x q) : s = t ∧ p = q := by
  sorry

theorem graft_ordered (x : ℕ) (t : BTree ℕ) (ht : t.Ordered)
    (hmax : ∀ a ∈ t.frontier, a < x) (p : List Bool) (hp : p ∈ t.slots) :
    (t.insertAt x p).Ordered := by
  sorry

theorem forest_slots {α : Type} (xs ys : List (BTree α)) :
    (xs.map (fun t => t.slots.length)).sum +
      (ys.map (fun t => t.slots.length)).sum +
      (xs.length + 1) + (ys.length + 1) =
    2 * ((xs.map (fun t => t.frontier.length)).sum +
      (ys.map (fun t => t.frontier.length)).sum) + 2 := by
  sorry

theorem bracketing_root (F H : ℕ → Type) (w : List ℕ) :
    Nonempty (TreeFibre F H w ≃ RootChoices F H w) := by
  sorry

theorem bracketing_base (F H : ℕ → Type) (i : ℕ) (w : List ℕ)
    (hw : 2 ≤ w.length) :
    Nonempty (F i ≃ LowFibre F H [i]) ∧
    Nonempty (H i ≃ HighFibre F H [i]) ∧
    Nonempty (TreeFibre F H w ≃ LowFibre F H w) ∧
    Nonempty (TreeFibre F H w ≃ HighFibre F H w) := by
  sorry

theorem bracketing_finite (F H : ℕ → Type)
    [∀ i, Finite (F i)] [∀ i, Finite (H i)] (w : List ℕ) :
    Finite (LowFibre F H w) ∧ Finite (HighFibre F H w) := by
  sorry

theorem bracketing_empty (F H : ℕ → Type) :
    IsEmpty (LowFibre F H []) ∧ IsEmpty (HighFibre F H []) := by
  sorry

theorem bracketing_cardinality (F H : ℕ → Type)
    [∀ i, Finite (F i)] [∀ i, Finite (H i)] (w : List ℕ) (hw : 2 ≤ w.length) :
    Nat.card (LowFibre F H w) =
      ∑ k : Fin (w.length - 1),
        Nat.card (HighFibre F H (w.take (k.1 + 1))) *
        Nat.card (LowFibre F H (w.drop (k.1 + 1))) := by
  sorry

theorem bracketing_cardinality_base (F H : ℕ → Type) (w : List ℕ)
    (hw : 2 ≤ w.length) :
    Nat.card (HighFibre F H w) = Nat.card (LowFibre F H w) ∧
    (∀ i, Nat.card (LowFibre F H [i]) = Nat.card (F i)) ∧
    (∀ i, Nat.card (HighFibre F H [i]) = Nat.card (H i)) := by
  sorry

theorem delete_largest (x : ℕ) (t : BTree ℕ) (ho : t.Ordered) (hn : t.frontier.Nodup)
    (hx : x ∈ t.frontier) (hm : ∀ a ∈ t.frontier, a ≤ x) :
    t = .leaf x ∨ ∃ (s : BTree ℕ) (p : List Bool), p ∈ s.slots ∧ s.Ordered ∧
      s.frontier.Nodup ∧ x ∉ s.frontier ∧ s.insertAt x p = t := by
  sorry

theorem graft_on {n : ℕ} {t : BTree ℕ} (ht : orderedOn n t)
    {p : List Bool} (hp : p ∈ t.slots) : orderedOn (n+1) (t.insertAt n p) := by
  sorry

theorem ungraft_on {n : ℕ} {t : BTree ℕ} (ht : orderedOn (n+2) t) :
    ∃ s p, orderedOn (n+1) s ∧ p ∈ s.slots ∧ s.insertAt (n+1) p = t := by
  sorry

theorem tree_count (n : ℕ) :
    Counted (orderedOn (n+1)) (treeMultiplicity n) := by
  sorry

theorem root_choices (E : Edges) [DecidableRel E] (X : Taxa) (n : Net) :
    networkAt E X n ↔
    (leafAt E X n ∨ Join (cuts E X .fork) (networkAt E) (networkAt E) Net.fork n) ∨
    Join (cuts E X .gall) (sideAt E) (networkAt E) Side.attach n := by
  sorry

theorem forest_choices (E : Edges) [DecidableRel E] (X : Taxa) (l : List Net) :
    forestAt E X l ↔ emptyAt X l ∨
      Join (cuts E X .cons) (networkAt E) (forestAt E) List.cons l := by
  sorry

theorem side_choices (E : Edges) [DecidableRel E] (X : Taxa) (s : Side) :
    sideAt E X s ↔ Join (cuts E X .sides) (forestAt E) (forestAt E) grouped s := by
  sorry

theorem table_correct (E : Edges) [DecidableRel E] (d : ℕ) (X : Taxa) (h : X.card ≤ d) :
    Correct E X (table E d X) := by
  sorry

theorem network_count (E : Edges) [DecidableRel E] (X : Taxa) :
    Finite {n // networkAt E X n} ∧ Nat.card {n // networkAt E X n} = countNetworks E X := by
  sorry

theorem networkAt_iff {E : Edges} {X : Taxa} (n : Net) :
    networkAt E X n ↔ n.Valid ∧ n.taxa = X ∧
      ∀ a ∈ X, ∀ b ∈ X, (n.rel a b ↔ E a b) := by
  sorry

theorem count_iff (E : Edges) [DecidableRel E] (X : Taxa) :
    (0 < countNetworks E X ↔ ∃ n, networkAt E X n) ∧
    (countNetworks E X = 1 ↔ ∃! n, networkAt E X n) := by
  sorry

theorem walk_shift (F H : ℕ → ℕ) (w : List ℕ) (j : ℕ) :
    walk F H w (j+1) =
      convolution (posPart (continuation F H j)) (continuation F H 0) w := by
  sorry

theorem renew_left (F H : ℕ → ℕ) :
    posPart (continuation F H 0) = convolution (lowCount F H) (continuation F H 0) := by
  sorry

theorem renew_right (F H : ℕ → ℕ) :
    posPart (continuation F H 0) = convolution (continuation F H 0) (lowCount F H) := by
  sorry

theorem walk_recurrence (F H : ℕ → ℕ) (w : List ℕ) (hw : 2 ≤ w.length) :
    lowCount F H w = ∑ k : Fin (w.length - 1),
      highCount F H (w.take (k.1+1)) * lowCount F H (w.drop (k.1+1)) := by
  sorry

theorem serial_walk (F H : ℕ → Type) [∀ i, Finite (F i)] [∀ i, Finite (H i)]
    (w : List ℕ) (hw : w ≠ []) :
    Nat.card (LowFibre F H w) =
      lowCount (fun i => Nat.card (F i)) (fun i => Nat.card (H i)) w ∧
    Nat.card (HighFibre F H w) =
      highCount (fun i => Nat.card (F i)) (fun i => Nat.card (H i)) w := by
  sorry

end BinetCountsChallenge
