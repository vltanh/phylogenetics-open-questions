import LassoMinors.Defs

namespace LassoMinors
variable {α : Type*} [DecidableEq α] {G : SimpleGraph α}

theorem cross_symm {A B : Finset α} (h : Cross G A B) : Cross G B A := by
  obtain ⟨a, ha, b, hb, hab⟩ := h
  exact ⟨b, hb, a, ha, hab.symm⟩

theorem cross_mono {A B A' B' : Finset α} (hA : A ⊆ A') (hB : B ⊆ B')
    (h : Cross G A B) : Cross G A' B' := by
  obtain ⟨a, ha, b, hb, hab⟩ := h
  exact ⟨a, hA ha, b, hB hb, hab⟩

theorem mem_union {k : ℕ} {B : Fin k → Finset α} {a : α} :
    a ∈ Union B ↔ ∃ i, a ∈ B i := by
  simp [Union]

theorem part_subset_union {k : ℕ} (B : Fin k → Finset α) (i : Fin k) :
    B i ⊆ Union B := by
  intro a ha
  exact mem_union.mpr ⟨i, ha⟩

theorem connected_singleton (a : α) : Connected G {a} := by
  refine ⟨Finset.singleton_nonempty a, ?_⟩
  intro A hA hne hneq
  obtain ⟨x, hx⟩ := hne
  have hxa : x = a := Finset.mem_singleton.mp (hA hx)
  have heq : A = {a} := by
    apply Finset.Subset.antisymm hA
    intro y hy
    have hya : y = a := Finset.mem_singleton.mp hy
    simpa [hxa, hya] using hx
  exact (hneq heq).elim

/-- Connected pieces joined by all pairwise cords have connected union. -/
theorem connected_union {k : ℕ} (hk : 0 < k) (B : Fin k → Finset α)
    (hc : ∀ i, Connected G (B i))
    (he : ∀ i j, i ≠ j → Cross G (B i) (B j)) : Connected G (Union B) := by
  classical
  let z : Fin k := ⟨0, hk⟩
  obtain ⟨x, hx⟩ := (hc z).1
  refine ⟨⟨x, mem_union.mpr ⟨z, hx⟩⟩, ?_⟩
  intro A hA hne hneq
  by_contra hcross
  have noedge : ∀ a ∈ A, ∀ b ∈ Union B, b ∉ A → ¬G.Adj a b := by
    intro a ha b hb hba hab
    exact hcross ⟨a, ha, b, Finset.mem_sdiff.mpr ⟨hb, hba⟩, hab⟩
  have entire : ∀ i, (B i ∩ A).Nonempty → B i ⊆ A := by
    intro i hi
    by_contra hsub
    have hproper : B i ∩ A ≠ B i := by
      intro h
      apply hsub
      intro a ha
      have : a ∈ B i ∩ A := by rw [h]; exact ha
      exact (Finset.mem_inter.mp this).2
    obtain ⟨a, ha, b, hb, hab⟩ :=
      (hc i).2 (B i ∩ A) (Finset.inter_subset_left) hi hproper
    have haA := (Finset.mem_inter.mp ha).2
    have hbB := (Finset.mem_sdiff.mp hb).1
    have hbA : b ∉ A := by
      intro hba
      exact (Finset.mem_sdiff.mp hb).2 (Finset.mem_inter.mpr ⟨hbB, hba⟩)
    exact noedge a haA b (part_subset_union B i hbB) hbA hab
  obtain ⟨a, ha⟩ := hne
  obtain ⟨i, hai⟩ := mem_union.mp (hA ha)
  have hiA : B i ⊆ A := entire i ⟨a, Finset.mem_inter.mpr ⟨hai, ha⟩⟩
  have hnot : ¬Union B ⊆ A := by
    intro h
    exact hneq (Finset.Subset.antisymm hA h)
  obtain ⟨b, hb, hbA⟩ := Finset.not_subset.mp hnot
  obtain ⟨j, hbj⟩ := mem_union.mp hb
  have hij : i ≠ j := by
    intro h
    subst j
    exact hbA (hiA hbj)
  obtain ⟨u, hu, v, hv, huv⟩ := he i j hij
  have hvA : v ∉ A := by
    intro h
    have hjA := entire j ⟨v, Finset.mem_inter.mpr ⟨hv, h⟩⟩
    exact hbA (hjA hbj)
  exact noedge u (hiA hu) v (part_subset_union B j hv) hvA huv

theorem tree_connected {S : Finset α} (t : LassoTree G S) : Connected G S := by
  induction t with
  | leaf a => exact connected_singleton a
  | node hk B child disjoint adjacent ih =>
      exact connected_union (by omega) B ih adjacent

def pairParts (A B : Finset α) (i : Fin 2) : Finset α := if i = 0 then A else B

theorem pair_union (A B : Finset α) : Union (pairParts A B) = A ∪ B := by
  ext a
  simp [Union, pairParts, Fin.exists_fin_two]

noncomputable def binaryJoin {A B : Finset α} (a : LassoTree G A)
    (b : LassoTree G B) (hd : Disjoint A B) (he : Cross G A B) :
    LassoTree G (A ∪ B) := by
  classical
  have children : ∀ i : Fin 2, LassoTree G (pairParts A B i) := by
    intro i
    by_cases hi : i = 0
    · simpa [pairParts, hi] using a
    · simpa [pairParts, hi] using b
  have disj : ∀ i j : Fin 2, i ≠ j →
      Disjoint (pairParts A B i) (pairParts A B j) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [pairParts, Disjoint.symm hd]
  have adj : ∀ i j : Fin 2, i ≠ j → Cross G (pairParts A B i) (pairParts A B j) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [pairParts, cross_symm he]
  exact pair_union A B ▸ LassoTree.node (by omega) (pairParts A B) children disj adj

/-- Grow a concrete binary tree, adjoining one vertex across a cord at a time. -/
theorem extend_tree (n : ℕ) {S : Finset α} (hS : Connected G S) :
    ∀ A : Finset α, A ⊆ S → S.card ≤ A.card + n →
      Nonempty (LassoTree G A) → Nonempty (LassoTree G S) := by
  classical
  induction n with
  | zero =>
      intro A hA hcard ht
      have hAS : A = S := Finset.eq_of_subset_of_card_le hA (by omega)
      simpa [hAS] using ht
  | succ n ih =>
      intro A hA hcard ht
      by_cases hAS : A = S
      · simpa [hAS] using ht
      obtain ⟨t⟩ := ht
      obtain ⟨x, hx, y, hy, hxy⟩ := hS.2 A hA (tree_connected t).1 hAS
      have hyS := (Finset.mem_sdiff.mp hy).1
      have hyA := (Finset.mem_sdiff.mp hy).2
      have hjoin : Nonempty (LassoTree G (insert y A)) := by
        have hd : Disjoint A {y} := Finset.disjoint_singleton_right.mpr hyA
        have he : Cross G A {y} := ⟨x, hx, y, by simp, hxy⟩
        simpa [Finset.union_singleton] using
          (show Nonempty (LassoTree G (A ∪ {y})) from ⟨binaryJoin t (.leaf y) hd he⟩)
      apply ih (insert y A) (Finset.insert_subset_iff.mpr ⟨hyS, hA⟩)
      · rw [Finset.card_insert_of_notMem hyA]
        omega
      · exact hjoin

/-- Connectivity is exactly the existence of a (constructible) lassoed hierarchy. -/
theorem tree_exists_iff_connected (S : Finset α) :
    Nonempty (LassoTree G S) ↔ Connected G S := by
  constructor
  · rintro ⟨t⟩
    exact tree_connected t
  · intro hS
    obtain ⟨a, ha⟩ := hS.1
    exact extend_tree S.card hS {a} (by simpa using ha) (by omega) ⟨.leaf a⟩

theorem connected_insert {S : Finset α} (hS : Connected G S) {x y : α}
    (hx : x ∈ S) (hy : y ∉ S) (hxy : G.Adj x y) : Connected G (insert y S) := by
  obtain ⟨t⟩ := (tree_exists_iff_connected S).mpr hS
  have hd : Disjoint S {y} := Finset.disjoint_singleton_right.mpr hy
  have he : Cross G S {y} := ⟨x, hx, y, by simp, hxy⟩
  simpa [Finset.union_singleton] using tree_connected (binaryJoin t (.leaf y) hd he)

end LassoMinors
