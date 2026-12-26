import CompressedDCT.Core

namespace CompressedDCT

/-- Relabelling ranks cannot change a leaf cluster. -/
theorem leaves_mapRanks {α : Type*} [DecidableEq α] (f : ℕ → ℕ) (t : Shape α) :
    leaves (mapRanks f t) = leaves t := by
  induction t with
  | leaf a => rfl
  | fork r x y ihx ihy => simp [mapRanks, leaves, ihx, ihy]

/-- The two-leaf MRCA is equivariant under every rank relabelling. -/
theorem lca_mapRanks {α : Type*} [DecidableEq α] (f : ℕ → ℕ)
    (a b : α) (t : Shape α) :
    lca a b (mapRanks f t) = Option.map f (lca a b t) := by
  induction t with
  | leaf z => rfl
  | fork r x y ihx ihy =>
      simp only [mapRanks, lca, leaves_mapRanks]
      split_ifs <;> simp [ihx, ihy]

/-- A rank exchange with the predecessor lowers the actual MRCA rank by one. -/
theorem rank_crossing_lca {α : Type*} [DecidableEq α]
    {i : ℕ} {a b : α} {t : Shape α} (h : lca a b t = some (i + 1)) :
    lca a b (mapRanks (Equiv.swap i (i + 1)) t) = some i := by
  rw [lca_mapRanks, h]
  simp

/-- Adjacent NNI retains the exact multisets of internal ranks and leaves. -/
theorem nni_bags {α : Type*} (i : ℕ) (x y z : Shape α) :
    rankBag (.fork (i + 1) (.fork i x y) z) =
      rankBag (.fork (i + 1) (.fork i x z) y) ∧
    leafBag (.fork (i + 1) (.fork i x y) z) =
      leafBag (.fork (i + 1) (.fork i x z) y) := by
  constructor <;> simp [rankBag, leafBag, add_assoc, add_comm, add_left_comm]

/-- Uniqueness of both vertex ranks and taxon labels is preserved by NNI. -/
theorem nni_unique {α : Type*} (i : ℕ) (x y z : Shape α)
    (h : Unique (.fork (i + 1) (.fork i x y) z)) :
    Unique (.fork (i + 1) (.fork i x z) y) := by
  rcases nni_bags i x y z with ⟨hr, hl⟩
  unfold Unique at h ⊢
  rw [← hr, ← hl]
  exact h

/-- The adjacent-rank condition makes the swapped subtree young enough. -/
theorem nni_ranked {α : Type*} {N i : ℕ} {x y z : Shape α}
    (h : Ranked N (.fork (i + 1) (.fork i x y) z))
    (notin : i ∉ ranks z) :
    Ranked N (.fork (i + 1) (.fork i x z) y) := by
  rcases h with ⟨hip, hxy, hz, hall⟩
  rcases hxy with ⟨hi, hx, hy, hlow⟩
  refine ⟨hip, ⟨hi, hx, hz, ?_⟩, hy, ?_⟩
  · intro q hq
    rcases Finset.mem_union.mp hq with hqx | hqz
    · exact hlow q (Finset.mem_union_left _ hqx)
    · have hq' := hall q (Finset.mem_union_right _ hqz)
      have hne : q ≠ i := by intro e; subst q; exact notin hqz
      omega
  · intro q hq
    rcases Finset.mem_union.mp hq with hqxz | hqy
    · simp only [ranks, Finset.mem_insert, Finset.mem_union] at hqxz
      rcases hqxz with rfl | hqx | hqz
      · omega
      · have hh := hlow q (Finset.mem_union_left _ hqx)
        omega
      · exact hall q (Finset.mem_union_right _ hqz)
    · have hh := hlow q (Finset.mem_union_right _ hqy)
      omega

/-- The actual local NNI lowers the two-representative MRCA from i+1 to i. -/
theorem nni_crossing_lca {α : Type*} [DecidableEq α]
    (i : ℕ) (x y z : Shape α) {a b : α}
    (ha : a ∈ leaves x) (hb : b ∈ leaves z)
    (hxz : Disjoint (leaves x) (leaves z))
    (hyz : Disjoint (leaves y) (leaves z)) :
    lca a b (.fork (i + 1) (.fork i x y) z) = some (i + 1) ∧
    lca a b (.fork (i + 1) (.fork i x z) y) = some i := by
  have hbx : b ∉ leaves x := fun h => Finset.disjoint_left.mp hxz h hb
  have hby : b ∉ leaves y := fun h => Finset.disjoint_left.mp hyz h hb
  have haz : a ∉ leaves z := fun h => Finset.disjoint_left.mp hxz ha h
  constructor <;> simp [lca, leaves, ha, hb, hbx, hby, haz]

/-- Every already-fixed subtree lies below the crossed rank and survives NNI. -/
theorem nni_preserves_lower_subtree {α : Type*} {i : ℕ}
    {s x y z : Shape α} (small : RootBelow i s)
    (h : Subtree s (.fork (i + 1) (.fork i x y) z)) :
    Subtree s (.fork (i + 1) (.fork i x z) y) := by
  cases h with
  | here => simp [RootBelow] at small
  | left h =>
      cases h with
      | here => simp [RootBelow] at small
      | left h => exact Subtree.left (Subtree.left h)
      | right h => exact Subtree.right h
  | right h => exact Subtree.left (Subtree.right h)

/-- A fixed subtree is carried into the relabelled tree. -/
theorem subtree_mapRanks {α : Type*} (f : ℕ → ℕ) {s t : Shape α}
    (h : Subtree s t) : Subtree (mapRanks f s) (mapRanks f t) := by
  induction h with
  | here => exact Subtree.here
  | left h ih => exact Subtree.left ih
  | right h ih => exact Subtree.right ih

/-- A relabelling that fixes every internal rank fixes the raw subtree. -/
theorem mapRanks_fixed {α : Type*} (f : ℕ → ℕ) (t : Shape α)
    (h : ∀ q ∈ ranks t, f q = q) : mapRanks f t = t := by
  induction t with
  | leaf a => rfl
  | fork r x y ihx ihy =>
      have hr : f r = r := h r (by simp [ranks])
      have hx : mapRanks f x = x := ihx (by
        intro q hq
        apply h q
        simp only [ranks, Finset.mem_insert, Finset.mem_union]
        exact Or.inr (Or.inl hq))
      have hy : mapRanks f y = y := ihy (by
        intro q hq
        apply h q
        simp only [ranks, Finset.mem_insert, Finset.mem_union]
        exact Or.inr (Or.inr hq))
      simp [mapRanks, hr, hx, hy]

/-- A rank crossing preserves every fixed subtree below its predecessor. -/
theorem rank_preserves_lower_subtree {α : Type*} {i : ℕ} {s t : Shape α}
    (small : ∀ q ∈ ranks s, q < i) (h : Subtree s t) :
    Subtree s (mapRanks (Equiv.swap i (i + 1)) t) := by
  have hs : mapRanks (Equiv.swap i (i + 1)) s = s := by
    apply mapRanks_fixed
    intro q hq
    have hlt := small q hq
    have hqi : q ≠ i := by omega
    have hqip : q ≠ i + 1 := by omega
    simp [Equiv.swap_apply_def, hqi, hqip]
  simpa [hs] using subtree_mapRanks (Equiv.swap i (i + 1)) h

theorem leaves_forkWith {α : Type*} [DecidableEq α]
    (forward : Bool) (r : ℕ) (x y : Shape α) :
    leaves (forkWith forward r x y) = leaves x ∪ leaves y := by
  cases forward <;> simp [forkWith, leaves, Finset.union_comm]

theorem ranks_forkWith {α : Type*} (forward : Bool) (r : ℕ) (x y : Shape α) :
    ranks (forkWith forward r x y) = insert r (ranks x ∪ ranks y) := by
  cases forward <;> simp [forkWith, ranks, Finset.union_comm]

theorem rankBag_forkWith {α : Type*} (forward : Bool) (r : ℕ) (x y : Shape α) :
    rankBag (forkWith forward r x y) = {r} + rankBag x + rankBag y := by
  cases forward <;> simp [forkWith, rankBag, add_assoc, add_comm, add_left_comm]

theorem leafBag_forkWith {α : Type*} (forward : Bool) (r : ℕ) (x y : Shape α) :
    leafBag (forkWith forward r x y) = leafBag x + leafBag y := by
  cases forward <;> simp [forkWith, leafBag, add_comm]

theorem lca_comm {α : Type*} [DecidableEq α] (a b : α) (t : Shape α) :
    lca a b t = lca b a t := by
  induction t with
  | leaf z => rfl
  | fork r x y ihx ihy => simp only [lca, and_comm, ihx, ihy]

/-- All four raw outer/inner child orders have the stated local MRCA change. -/
theorem nni_oriented_lca {α : Type*} [DecidableEq α]
    (i : ℕ) (outer inner : Bool) (x y z : Shape α) {a b : α}
    (ha : a ∈ leaves x) (hb : b ∈ leaves z)
    (hxz : Disjoint (leaves x) (leaves z))
    (hyz : Disjoint (leaves y) (leaves z)) :
    lca a b (forkWith outer (i + 1) (forkWith inner i x y) z) = some (i + 1) ∧
    lca a b (forkWith outer (i + 1) (forkWith inner i x z) y) = some i := by
  have hbx : b ∉ leaves x := fun h => Finset.disjoint_left.mp hxz h hb
  have hby : b ∉ leaves y := fun h => Finset.disjoint_left.mp hyz h hb
  have haz : a ∉ leaves z := fun h => Finset.disjoint_left.mp hxz ha h
  cases outer <;> cases inner <;>
    simp [forkWith, lca, leaves, ha, hb, hbx, hby, haz]

/-- Representative direction is independent of either raw child order. -/
theorem nni_oriented_pair_lca {α : Type*} [DecidableEq α]
    (i : ℕ) (outer inner : Bool) (x y z : Shape α) {a b : α}
    (pair : (a ∈ leaves x ∧ b ∈ leaves z) ∨ (b ∈ leaves x ∧ a ∈ leaves z))
    (hxz : Disjoint (leaves x) (leaves z))
    (hyz : Disjoint (leaves y) (leaves z)) :
    lca a b (forkWith outer (i + 1) (forkWith inner i x y) z) = some (i + 1) ∧
    lca a b (forkWith outer (i + 1) (forkWith inner i x z) y) = some i := by
  rcases pair with ⟨ha, hb⟩ | ⟨hb, ha⟩
  · exact nni_oriented_lca i outer inner x y z ha hb hxz hyz
  · rcases nni_oriented_lca i outer inner x y z hb ha hxz hyz with ⟨h0, h1⟩
    exact ⟨(lca_comm a b _).trans h0, (lca_comm a b _).trans h1⟩

end CompressedDCT
