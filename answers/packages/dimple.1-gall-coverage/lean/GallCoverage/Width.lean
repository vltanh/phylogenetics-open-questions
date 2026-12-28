module

public import GallCoverage.TableDefs
public import GallCoverage.Reduced

set_option autoImplicit false

@[expose] public section

namespace GallCoverageProof

open GallCoverageDraft Finset

lemma order_mem (t : SimpleTable) (n k m : ℕ) :
    m ∈ t.orders n k ↔
      m = 3 ∨ (m ≤ n ∧ 4 ≤ m ∧ m ≤ k+1 ∧ m ≤ max 4 k ∧ t.collision m) := by
  classical
  simp [SimpleTable.orders,Nat.lt_succ_iff]

lemma three_mem (t : SimpleTable) (n k : ℕ) : 3 ∈ t.orders n k :=
  (order_mem ..).mpr (.inl rfl)

lemma threshold_mem (t : SimpleTable) (n k : ℕ) :
    t.threshold n k ∈ t.orders n k := by
  obtain ⟨i,hi,e⟩ := exists_mem_eq_sup (t.orders n k) ⟨3,three_mem ..⟩ id
  rw [SimpleTable.threshold,e]
  exact hi

/-- `thm:threshold` -/
theorem threshold_range (t : SimpleTable) (n k : ℕ) (large : 3 ≤ n) :
    3 ≤ t.threshold n k ∧ t.threshold n k ≤ n ∧
      t.threshold n k ≤ min (max 3 (k+1)) (max 4 k) ∧
      (t.threshold n k = 3 ∨ t.collision (t.threshold n k)) := by
  refine ⟨le_sup (f := id) (three_mem ..),?_⟩
  rcases (order_mem ..).mp (threshold_mem t n k) with eq|⟨a,_,b,c,h⟩
  · exact ⟨by omega,by omega,.inl eq⟩
  exact ⟨a,by omega,.inr h⟩

/-- `thm:threshold` -/
theorem low_levels (t : SimpleTable) (n k : ℕ) (large : 3 ≤ n)
    (quartet : 3 ≤ k → t.collision 4) :
    (k ≤ 2 → t.threshold n k = 3) ∧
    (3 ≤ k → 4 ≤ n → 4 ≤ t.threshold n k) ∧
    (3 ≤ k → k ≤ 4 → t.threshold n k = min 4 n) := by
  obtain ⟨a,b,c,_⟩ := threshold_range t n k large
  have floor (hk : 3 ≤ k) (hn : 4 ≤ n) : 4 ≤ t.threshold n k :=
    le_sup (f := id) ((order_mem ..).mpr (.inr ⟨hn,le_rfl,by omega,by omega,quartet hk⟩))
  exact ⟨by omega,floor,by
    intro hk u
    by_cases hn : 4 ≤ n
    · have := floor hk hn
      omega
    omega⟩

/-- `thm:threshold` -/
theorem catalogue_criterion {X W N G R : Type*}
    (top : W → N) (aux : W → G) (record : W → Finset X → R)
    (taxa : Finset X) (family : Finset (Finset X)) (inside : ∀ Y ∈ family, Y ⊆ taxa)
    (proj : hereditary record) (t : SimpleTable) (k : ℕ) (large : 3 ≤ taxa.card)
    (full : ∀ a b, aux a = aux b → top a ≠ top b → record a taxa ≠ record b taxa)
    (bounded : ∀ a b Y, record a Y ≠ record b Y →
      ∃ A ⊆ Y, A.card ≤ max 3 (k+1) ∧ record a A ≠ record b A)
    (critical : ∀ a b A, 5 ≤ A.card → A.card = k+1 →
      (∀ B ⊂ A, record a B = record b B) → record a A = record b A)
    (reduce : ∀ a b, aux a = aux b → top a ≠ top b →
      ∀ A ⊆ taxa, 4 ≤ A.card → witness record a b A → t.collision A.card)
    (lift : ∀ A ⊆ taxa, (A.card = 3 ∨ 4 ≤ A.card ∧ t.collision A.card) →
      ∃ a b, aux a = aux b ∧ top a ≠ top b ∧
        ∀ Y ⊆ taxa, ¬ A ⊆ Y → record a Y = record b Y) :
    identifies top aux record family ↔ covers taxa family (t.threshold taxa.card k) := by
  obtain ⟨three,le,_,hit⟩ := threshold_range t taxa.card k large
  refine uniform_order top aux record taxa family inside proj _ le full ?_
    (fun A sub size => lift A sub (by
      rw [size]
      rcases hit with hit|hit
      · exact .inl hit
      by_cases eq : t.threshold taxa.card k = 3
      · exact .inl eq
      exact .inr ⟨by omega,hit⟩))
  intro a b eq ne A sa w
  by_cases small : A.card ≤ 3
  · exact small.trans three
  have shrink (d : ℕ) (h : ∃ B ⊆ A, B.card ≤ d ∧ record a B ≠ record b B) : A.card ≤ d := by
    obtain ⟨B,s,c,diff⟩ := h
    have e : B = A := by_contradiction fun bad =>
      diff (w.2 _ (Finset.ssubset_iff_subset_ne.mpr ⟨s,bad⟩))
    rwa [←e]
  have coarse := shrink _ (bounded a b A w.1)
  have sharp := shrink _ (sharper_certificates record k bounded critical a b A w.1)
  have big : 4 ≤ A.card := by omega
  have kk : A.card ≤ k+1 := by omega
  have h : A.card ∈ t.orders taxa.card k := (order_mem ..).mpr (.inr
    ⟨card_le_card sa,big,kk,sharp,reduce a b eq ne A sa big w⟩)
  exact le_sup (f := id) h

end GallCoverageProof
