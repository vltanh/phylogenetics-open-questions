module

public import BinetCounts.Main

@[expose] public section
namespace BinetCountsChallenge
open BinetCounts
open Finset

theorem parallel_forward (n : Net) :
    n.topTree.expand = n ∧ n.topTree.All Net.ConnectedTop := by
  exact BinetCounts.parallel_forward n

theorem parallel_reverse (t : BTree Net) (ht : t.All Net.ConnectedTop) :
    t.expand.topTree = t := by
  exact BinetCounts.parallel_reverse t ht

theorem parallel_forests (xs : List Net) (ys : List (BTree Net))
    (hy : ∀ t ∈ ys, t.All Net.ConnectedTop) :
    expandForest (topForest xs) = xs ∧ topForest (expandForest ys) = ys := by
  exact BinetCounts.parallel_forests xs ys hy

theorem parallel_components {n : Net} (hn : n.labels.Nodup)
    {a b : ℕ} (ha : a ∈ n.taxa) :
    Relation.ReflTransGen (fun u v => n.rel u v ∨ n.rel v u) a b ↔
      ∃ x ∈ n.topTree.frontier, a ∈ x.taxa ∧ b ∈ x.taxa := by
  exact BinetCounts.parallel_components hn ha

theorem serial_forward (n : Net) :
    decodeLow n.encodeSeries = n ∧ LowReduced n.encodeSeries := by
  exact BinetCounts.serial_forward n

theorem serial_reverse (t : SerialTree Side Net) (ht : t.Reduced)
    (n : Net) (hn : n.SeriesAtom) :
    t.decode.encodeSeries = .inr t ∧ n.encodeSeries = .inl n := by
  exact BinetCounts.serial_reverse t ht n hn

theorem serial_valid_equivalence :
    Nonempty ({n : Net // n.Valid} ≃
      {x : {x : Net ⊕ SerialTree Side Net // LowReduced x} //
        (decodeLow x.1).Valid}) := by
  exact BinetCounts.serial_valid_equivalence

theorem signature_algebra (s t u : Signature) (h : Side) (b : Net) :
    (s.series t).series u = s.series (t.series u) ∧
    s.series .zero = s ∧ Signature.zero.series s = s ∧
    (h.attach b).signature = h.signature.series b.signature ∧
    (Side.single b).signature = b.signature := by
  exact BinetCounts.signature_algebra s t u h b

theorem serial_signature (t : SerialTree Side Net) :
    t.decode.signature = seriesSum t.signatures := by
  exact BinetCounts.serial_signature t

theorem ordinary_atom_no_cut (n : Net) (hatom : n.SeriesAtom) (hn : n.labels.Nodup)
    (L R : Finset ℕ) (hL : L.Nonempty) (hR : R.Nonempty) (hcover : L ∪ R = n.taxa) :
    ¬ (∀ u ∈ L, ∀ v ∈ R, n.rel u v) := by
  exact BinetCounts.ordinary_atom_no_cut n hatom hn L R hL hR hcover

theorem side_atom_no_cut (s : Side) (hatom : s.SeriesAtom)
    (hn : (s.head.labels ++ labelsList s.leftTail ++ labelsList s.right).Nodup)
    (L R : Finset ℕ) (hL : L.Nonempty) (hR : R.Nonempty) (hcover : L ∪ R = s.taxa) :
    ¬ (∀ u ∈ L, ∀ v ∈ R,
      s.head.rel u v ∨ relList s.leftTail u v ∨ relList s.right u v) := by
  exact BinetCounts.side_atom_no_cut s hatom hn L R hL hR hcover

theorem tree_slots {α : Type} (t : BTree α) :
    t.slots.Nodup ∧ t.slots.length + 1 = 2 * t.frontier.length := by
  exact BinetCounts.tree_slots t

theorem graft_recovery {α : Type} [DecidableEq α] (x : α) (t : BTree α)
    (hx : x ∉ t.frontier) (p : List Bool) (hp : p ∈ t.slots) :
    (t.insertAt x p).eraseLabel x = some t ∧
    (t.insertAt x p).locations x = [p ++ [true]] ∧
    (t.insertAt x p).frontier.toFinset = insert x t.frontier.toFinset := by
  exact BinetCounts.graft_recovery x t hx p hp

theorem graft_injective {α : Type} [DecidableEq α] (x : α) (s t : BTree α)
    (hs : x ∉ s.frontier) (ht : x ∉ t.frontier)
    (p q : List Bool) (hp : p ∈ s.slots) (hq : q ∈ t.slots)
    (h : s.insertAt x p = t.insertAt x q) : s = t ∧ p = q := by
  exact BinetCounts.graft_injective x s t hs ht p q hp hq h

theorem graft_ordered (x : ℕ) (t : BTree ℕ) (ht : t.Ordered)
    (hmax : ∀ a ∈ t.frontier, a < x) (p : List Bool) (hp : p ∈ t.slots) :
    (t.insertAt x p).Ordered := by
  exact BinetCounts.graft_ordered x t ht hmax p hp

theorem forest_slots {α : Type} (xs ys : List (BTree α)) :
    (xs.map (fun t => t.slots.length)).sum +
      (ys.map (fun t => t.slots.length)).sum +
      (xs.length + 1) + (ys.length + 1) =
    2 * ((xs.map (fun t => t.frontier.length)).sum +
      (ys.map (fun t => t.frontier.length)).sum) + 2 := by
  exact BinetCounts.forest_slots xs ys

theorem bracketing_root (F H : ℕ → Type) (w : List ℕ) :
    Nonempty (TreeFibre F H w ≃ RootChoices F H w) := by
  exact BinetCounts.bracketing_root F H w

theorem bracketing_base (F H : ℕ → Type) (i : ℕ) (w : List ℕ)
    (hw : 2 ≤ w.length) :
    Nonempty (F i ≃ LowFibre F H [i]) ∧
    Nonempty (H i ≃ HighFibre F H [i]) ∧
    Nonempty (TreeFibre F H w ≃ LowFibre F H w) ∧
    Nonempty (TreeFibre F H w ≃ HighFibre F H w) := by
  exact BinetCounts.bracketing_base F H i w hw

theorem bracketing_finite (F H : ℕ → Type)
    [∀ i, Finite (F i)] [∀ i, Finite (H i)] (w : List ℕ) :
    Finite (LowFibre F H w) ∧ Finite (HighFibre F H w) := by
  exact BinetCounts.bracketing_finite F H w

theorem bracketing_empty (F H : ℕ → Type) :
    IsEmpty (LowFibre F H []) ∧ IsEmpty (HighFibre F H []) := by
  exact BinetCounts.bracketing_empty F H

theorem bracketing_cardinality (F H : ℕ → Type)
    [∀ i, Finite (F i)] [∀ i, Finite (H i)] (w : List ℕ) (hw : 2 ≤ w.length) :
    Nat.card (LowFibre F H w) =
      ∑ k : Fin (w.length - 1),
        Nat.card (HighFibre F H (w.take (k.1 + 1))) *
        Nat.card (LowFibre F H (w.drop (k.1 + 1))) := by
  exact BinetCounts.bracketing_cardinality F H w hw

theorem bracketing_cardinality_base (F H : ℕ → Type) (w : List ℕ)
    (hw : 2 ≤ w.length) :
    Nat.card (HighFibre F H w) = Nat.card (LowFibre F H w) ∧
    (∀ i, Nat.card (LowFibre F H [i]) = Nat.card (F i)) ∧
    (∀ i, Nat.card (HighFibre F H [i]) = Nat.card (H i)) := by
  exact BinetCounts.bracketing_cardinality_base F H w hw

theorem delete_largest (x : ℕ) (t : BTree ℕ) (ho : t.Ordered) (hn : t.frontier.Nodup)
    (hx : x ∈ t.frontier) (hm : ∀ a ∈ t.frontier, a ≤ x) :
    t = .leaf x ∨ ∃ (s : BTree ℕ) (p : List Bool), p ∈ s.slots ∧ s.Ordered ∧
      s.frontier.Nodup ∧ x ∉ s.frontier ∧ s.insertAt x p = t := by
  exact BinetCounts.delete_largest x t ho hn hx hm

theorem graft_on {n : ℕ} {t : BTree ℕ} (ht : orderedOn n t)
    {p : List Bool} (hp : p ∈ t.slots) : orderedOn (n+1) (t.insertAt n p) := by
  exact BinetCounts.graft_on ht hp

theorem ungraft_on {n : ℕ} {t : BTree ℕ} (ht : orderedOn (n+2) t) :
    ∃ s p, orderedOn (n+1) s ∧ p ∈ s.slots ∧ s.insertAt (n+1) p = t := by
  exact BinetCounts.ungraft_on ht

theorem tree_count (n : ℕ) :
    Counted (orderedOn (n+1)) (treeMultiplicity n) := by
  exact BinetCounts.tree_count n

theorem root_choices (E : Edges) [DecidableRel E] (X : Taxa) (n : Net) :
    networkAt E X n ↔
    (leafAt E X n ∨ Join (cuts E X .fork) (networkAt E) (networkAt E) Net.fork n) ∨
    Join (cuts E X .gall) (sideAt E) (networkAt E) Side.attach n := by
  exact BinetCounts.root_choices E X n

theorem forest_choices (E : Edges) [DecidableRel E] (X : Taxa) (l : List Net) :
    forestAt E X l ↔ emptyAt X l ∨
      Join (cuts E X .cons) (networkAt E) (forestAt E) List.cons l := by
  exact BinetCounts.forest_choices E X l

theorem side_choices (E : Edges) [DecidableRel E] (X : Taxa) (s : Side) :
    sideAt E X s ↔ Join (cuts E X .sides) (forestAt E) (forestAt E) grouped s := by
  exact BinetCounts.side_choices E X s

theorem table_correct (E : Edges) [DecidableRel E] (d : ℕ) (X : Taxa) (h : X.card ≤ d) :
    Correct E X (table E d X) := by
  exact BinetCounts.table_correct E d X h

theorem network_count (E : Edges) [DecidableRel E] (X : Taxa) :
    Finite {n // networkAt E X n} ∧ Nat.card {n // networkAt E X n} = countNetworks E X := by
  exact BinetCounts.network_count E X

theorem networkAt_iff {E : Edges} {X : Taxa} (n : Net) :
    networkAt E X n ↔ n.Valid ∧ n.taxa = X ∧
      ∀ a ∈ X, ∀ b ∈ X, (n.rel a b ↔ E a b) := by
  exact BinetCounts.networkAt_iff n

theorem count_iff (E : Edges) [DecidableRel E] (X : Taxa) :
    (0 < countNetworks E X ↔ ∃ n, networkAt E X n) ∧
    (countNetworks E X = 1 ↔ ∃! n, networkAt E X n) := by
  exact BinetCounts.count_iff E X

theorem walk_shift (F H : ℕ → ℕ) (w : List ℕ) (j : ℕ) :
    walk F H w (j+1) =
      convolution (posPart (continuation F H j)) (continuation F H 0) w := by
  exact BinetCounts.walk_shift F H w j

theorem renew_left (F H : ℕ → ℕ) :
    posPart (continuation F H 0) = convolution (lowCount F H) (continuation F H 0) := by
  exact BinetCounts.renew_left F H

theorem renew_right (F H : ℕ → ℕ) :
    posPart (continuation F H 0) = convolution (continuation F H 0) (lowCount F H) := by
  exact BinetCounts.renew_right F H

theorem walk_recurrence (F H : ℕ → ℕ) (w : List ℕ) (hw : 2 ≤ w.length) :
    lowCount F H w = ∑ k : Fin (w.length - 1),
      highCount F H (w.take (k.1+1)) * lowCount F H (w.drop (k.1+1)) := by
  exact BinetCounts.walk_recurrence F H w hw

theorem serial_walk (F H : ℕ → Type) [∀ i, Finite (F i)] [∀ i, Finite (H i)]
    (w : List ℕ) (hw : w ≠ []) :
    Nat.card (LowFibre F H w) =
      lowCount (fun i => Nat.card (F i)) (fun i => Nat.card (H i)) w ∧
    Nat.card (HighFibre F H w) =
      highCount (fun i => Nat.card (F i)) (fun i => Nat.card (H i)) w := by
  exact BinetCounts.serial_walk F H w hw

end BinetCountsChallenge
