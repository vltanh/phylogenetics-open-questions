module

public import BinetCounts.Main

/-! Same statements as Challenge, with structural proof-source witnesses.
Uncompiled draft: kernel acceptance has not been asserted. -/

@[expose] public section

namespace BinetCountsChallenge

open BinetCounts

/-- Theorem 2.1: parallel inverse and connected atoms. -/
theorem parallel_forward (n : Net) :
    n.topTree.expand = n ∧ n.topTree.All Net.ConnectedTop := by
  exact ⟨expand_topTree n, topTree_all_connected n⟩

/-- Theorem 2.1: the reverse parallel identity. -/
theorem parallel_reverse (t : BTree Net) (ht : t.All Net.ConnectedTop) :
    t.expand.topTree = t := by
  exact topTree_expand_of_all ht

/-- Theorem 2.1: entrywise forest inverses. -/
theorem parallel_forests (xs : List Net) (ys : List (BTree Net))
    (hy : ∀ t ∈ ys, t.All Net.ConnectedTop) :
    expandForest (topForest xs) = xs ∧ topForest (expandForest ys) = ys := by
  exact ⟨expandForest_topForest xs, topForest_expandForest_of_all hy⟩

/-- Theorem 2.1: actual relation connected components. -/
theorem parallel_components {n : Net} (hn : n.labels.Nodup)
    {a b : ℕ} (ha : a ∈ n.taxa) :
    Relation.ReflTransGen (fun u v => n.rel u v ∨ n.rel v u) a b ↔
      ∃ x ∈ n.topTree.frontier, a ∈ x.taxa ∧ b ∈ x.taxa := by
  exact topTree_components_iff hn ha

/-- Theorem 3.1: serial forward identity and reducedness. -/
theorem serial_forward (n : Net) :
    decodeLow n.encodeSeries = n ∧ LowReduced n.encodeSeries := by
  exact ⟨decode_encodeSeries n, encodeSeries_reduced n⟩

/-- Theorem 3.1: serial reverse identity and atomic fixed points. -/
theorem serial_reverse (t : SerialTree Side Net) (ht : t.Reduced)
    (n : Net) (hn : n.SeriesAtom) :
    t.decode.encodeSeries = .inr t ∧ n.encodeSeries = .inl n := by
  exact ⟨encode_decodeSeries t ht, encodeSeries_of_atom n hn⟩

/-- Theorem 3.1: the validity pullback, not independent factor validity. -/
theorem serial_valid_equivalence :
    Nonempty ({n : Net // n.Valid} ≃
      {x : {x : Net ⊕ SerialTree Side Net // LowReduced x} //
        (decodeLow x.1).Valid}) := by
  exact ⟨validSeriesEquiv⟩

/-- Theorem 3.2: signature algebra and concrete gall identity. -/
theorem signature_algebra (s t u : Signature) (h : Side) (b : Net) :
    (s.series t).series u = s.series (t.series u) ∧
    s.series .zero = s ∧ Signature.zero.series s = s ∧
    (h.attach b).signature = h.signature.series b.signature ∧
    (Side.single b).signature = b.signature := by
  exact ⟨Signature.series_assoc s t u, Signature.series_zero s,
    Signature.zero_series s, attach_signature h b, Side.single_signature b⟩

/-- Theorem 3.2: the complete pair signature of decoded bracketings. -/
theorem serial_signature (t : SerialTree Side Net) :
    t.decode.signature = seriesSum t.signatures := by
  exact decode_series_signature t

/-- Proposition 3.3: ordinary atoms have no complete oriented cut. -/
theorem ordinary_atom_no_cut (n : Net) (hatom : n.SeriesAtom) (hn : n.labels.Nodup)
    (L R : Finset ℕ) (hL : L.Nonempty) (hR : R.Nonempty) (hcover : L ∪ R = n.taxa) :
    ¬ (∀ u ∈ L, ∀ v ∈ R, n.rel u v) := by
  exact series_atom_no_serial_cut n hatom hn L R hL hR hcover

/-- Proposition 3.3: side atoms have no complete oriented cut. -/
theorem side_atom_no_cut (s : Side) (hatom : s.SeriesAtom)
    (hn : (s.head.labels ++ labelsList s.leftTail ++ labelsList s.right).Nodup)
    (L R : Finset ℕ) (hL : L.Nonempty) (hR : R.Nonempty) (hcover : L ∪ R = s.taxa) :
    ¬ (∀ u ∈ L, ∀ v ∈ R,
      s.head.rel u v ∨ relList s.leftTail u v ∨ relList s.right u v) := by
  exact side_atom_no_serial_cut s hatom hn L R hL hR hcover

/-- Theorem 4.1: actual tree slots are distinct and have the stated size. -/
theorem tree_slots {α : Type} (t : BTree α) :
    t.slots.Nodup ∧ t.slots.length + 1 = 2 * t.frontier.length := by
  exact ⟨slots_nodup t, slots_length t⟩

/-- Theorem 4.1: deletion, occurrence recovery and frontier identity. -/
theorem graft_recovery {α : Type} [DecidableEq α] (x : α) (t : BTree α)
    (hx : x ∉ t.frontier) (p : List Bool) (hp : p ∈ t.slots) :
    (t.insertAt x p).eraseLabel x = some t ∧
    (t.insertAt x p).locations x = [p ++ [true]] ∧
    (t.insertAt x p).frontier.toFinset = insert x t.frontier.toFinset := by
  exact ⟨eraseLabel_insertAt x t hx p hp, locations_insertAt x t hx p hp,
    insertAt_frontier x t p hp⟩

/-- Theorem 4.1: joint injectivity of tree and position. -/
theorem graft_injective {α : Type} [DecidableEq α] (x : α) (s t : BTree α)
    (hs : x ∉ s.frontier) (ht : x ∉ t.frontier)
    (p q : List Bool) (hp : p ∈ s.slots) (hq : q ∈ t.slots)
    (h : s.insertAt x p = t.insertAt x q) : s = t ∧ p = q := by
  exact insertAt_injective x s t hs ht p q hp hq h

/-- Theorem 4.1: fresh largest leaf preserves canonical orientation. -/
theorem graft_ordered (x : ℕ) (t : BTree ℕ) (ht : t.Ordered)
    (hmax : ∀ a ∈ t.frontier, a < x) (p : List Bool) (hp : p ∈ t.slots) :
    (t.insertAt x p).Ordered := by
  exact ordered_insertAt x t ht hmax p hp

/-- Proposition 4.2: the forest-pair slot identity only. -/
theorem forest_slots {α : Type} (xs ys : List (BTree α)) :
    (xs.map (fun t => t.slots.length)).sum +
      (ys.map (fun t => t.slots.length)).sum +
      (xs.length + 1) + (ys.length + 1) =
    2 * ((xs.map (fun t => t.frontier.length)).sum +
      (ys.map (fun t => t.frontier.length)).sum) + 2 := by
  exact forest_pair_slots xs ys

/-- Theorem 5.1: concrete root-cut bijection. -/
theorem bracketing_root (F H : ℕ → Type) (w : List ℕ) :
    Nonempty (TreeFibre F H w ≃ RootChoices F H w) := by
  exact ⟨treeRootEquiv F H w⟩

/-- Theorem 5.1: singleton and long-word fibre identifications. -/
theorem bracketing_base (F H : ℕ → Type) (i : ℕ) (w : List ℕ)
    (hw : 2 ≤ w.length) :
    Nonempty (F i ≃ LowFibre F H [i]) ∧
    Nonempty (H i ≃ HighFibre F H [i]) ∧
    Nonempty (TreeFibre F H w ≃ LowFibre F H w) ∧
    Nonempty (TreeFibre F H w ≃ HighFibre F H w) := by
  exact ⟨⟨lowSingletonEquiv F H i⟩, ⟨highSingletonEquiv F H i⟩,
    ⟨treeLowEquiv F H w hw⟩, ⟨treeHighEquiv F H w hw⟩⟩

/-- Theorem 5.1: finiteness of the actual word fibres. -/
theorem bracketing_finite (F H : ℕ → Type)
    [∀ i, Finite (F i)] [∀ i, Finite (H i)] (w : List ℕ) :
    Finite (LowFibre F H w) ∧ Finite (HighFibre F H w) := by
  exact fibre_finite F H w

/-- Theorem 5.1: empty words have no low or high objects. -/
theorem bracketing_empty (F H : ℕ → Type) :
    IsEmpty (LowFibre F H []) ∧ IsEmpty (HighFibre F H []) := by
  constructor
  · refine ⟨?_⟩
    rintro ⟨x, hx⟩
    have hp := lowWord_pos F H x
    rw [hx] at hp
    simp at hp
  · refine ⟨?_⟩
    rintro ⟨x, hx⟩
    have hp := highWord_pos F H x
    rw [hx] at hp
    simp at hp

/-- Theorem 5.1: exact root-cut cardinality recurrence. -/
theorem bracketing_cardinality (F H : ℕ → Type)
    [∀ i, Finite (F i)] [∀ i, Finite (H i)] (w : List ℕ) (hw : 2 ≤ w.length) :
    Nat.card (LowFibre F H w) =
      ∑ k : Fin (w.length - 1),
        Nat.card (HighFibre F H (w.take (k.1 + 1))) *
        Nat.card (LowFibre F H (w.drop (k.1 + 1))) := by
  exact lowFibre_card_recurrence F H w hw

/-- Theorem 5.1: high versus low and singleton cardinalities. -/
theorem bracketing_cardinality_base (F H : ℕ → Type) (w : List ℕ)
    (hw : 2 ≤ w.length) :
    Nat.card (HighFibre F H w) = Nat.card (LowFibre F H w) ∧
    (∀ i, Nat.card (LowFibre F H [i]) = Nat.card (F i)) ∧
    (∀ i, Nat.card (HighFibre F H [i]) = Nat.card (H i)) := by
  exact ⟨highFibre_card_eq_low F H w hw, (singleton_card F H).1,
    (singleton_card F H).2⟩

end BinetCountsChallenge
