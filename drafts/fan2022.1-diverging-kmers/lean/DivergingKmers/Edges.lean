import DivergingKmers.Defs

noncomputable section
open scoped BigOperators symmDiff
namespace DivergingKmers

theorem edge_card (i r : ℕ) (hr : 0 < r) : (edge i r).card = 2 := by
  simp [edge, show i ≠ i+r by omega]

theorem edge_injective (r : ℕ) (hr : 0 < r) : Function.Injective (fun i => edge i r) := by
  intro i j h
  have hi : i ∈ edge j r := by rw [← h]; simp [edge]
  have hj : j ∈ edge i r := by rw [h]; simp [edge]
  simp only [edge, Finset.mem_insert, Finset.mem_singleton] at hi hj
  omega

theorem edge_disjoint_iff (i r p s : ℕ) :
    Disjoint (edge i r) (edge p s) ↔ ¬ touches i r p s := by
  simp [edge, touches, Finset.disjoint_left]
  omega

/- These two all-size classifications use endpoint membership, not enumeration
of a fixed height or native_decide. Each premise after `simp` is Presburger. -/
theorem edge_match_same (r i p j u : ℕ) (hr : 0 < r) :
    edgeMatch i r p r j u ↔
      (i = p ∧ j = u) ∨ (i = j ∧ p = u) ∨ (i = u ∧ p = j) := by
  constructor
  · intro h
    have h0 := Finset.ext_iff.mp h i
    have h1 := Finset.ext_iff.mp h (i+r)
    have h2 := Finset.ext_iff.mp h p
    have h3 := Finset.ext_iff.mp h (p+r)
    have h4 := Finset.ext_iff.mp h j
    have h5 := Finset.ext_iff.mp h (j+r)
    have h6 := Finset.ext_iff.mp h u
    have h7 := Finset.ext_iff.mp h (u+r)
    simp only [edge, Finset.mem_symmDiff, Finset.mem_insert,
      Finset.mem_singleton] at h0 h1 h2 h3 h4 h5 h6 h7
    omega
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
      simp [edgeMatch, symmDiff_comm]

theorem edge_match_distinct (r s i p j u : ℕ)
    (hr : 0 < r) (hs : 0 < s) (hrs : r ≠ s) :
    edgeMatch i r p s j u ↔
      (i = j ∧ p = u) ∨
      (i = p ∧ j = i+s ∧ u = i+r) ∨
      (p = i+r ∧ j = i+s ∧ u = i) ∨
      (i = p+s ∧ j = p ∧ u = p+r) ∨
      (i+r = p+s ∧ j+s = i ∧ u+r = p ∧ j = u) := by
  constructor
  · intro h
    have h0 := Finset.ext_iff.mp h i
    have h1 := Finset.ext_iff.mp h (i+r)
    have h2 := Finset.ext_iff.mp h p
    have h3 := Finset.ext_iff.mp h (p+s)
    have h4 := Finset.ext_iff.mp h j
    have h5 := Finset.ext_iff.mp h (j+r)
    have h6 := Finset.ext_iff.mp h u
    have h7 := Finset.ext_iff.mp h (u+s)
    simp only [edge, Finset.mem_symmDiff, Finset.mem_insert,
      Finset.mem_singleton] at h0 h1 h2 h3 h4 h5 h6 h7
    omega
  · intro h
    unfold edgeMatch
    ext z
    simp only [edge, Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_singleton]
    omega

theorem distinct_edges (r s i p : ℕ) (hr : 0 < r) (hs : 0 < s) (hrs : r ≠ s) :
    edge i r ≠ edge p s := by
  intro h
  have h0 := Finset.ext_iff.mp h i
  have h1 := Finset.ext_iff.mp h (i+r)
  have h2 := Finset.ext_iff.mp h p
  have h3 := Finset.ext_iff.mp h (p+s)
  simp only [edge, Finset.mem_insert, Finset.mem_singleton] at h0 h1 h2 h3
  omega

theorem disjoint_match_unique (r s i p j u : ℕ)
    (hr : 0 < r) (hs : 0 < s) (hrs : r ≠ s)
    (ht : ¬ touches i r p s) :
    edgeMatch i r p s j u ↔ i = j ∧ p = u := by
  rw [edge_match_distinct r s i p j u hr hs hrs]
  unfold touches at ht
  omega

theorem match_other_unique (r s i p j u j' u' : ℕ)
    (hr : 0 < r) (hs : 0 < s) (hrs : r ≠ s)
    (h : edgeMatch i r p s j u) (h' : edgeMatch i r p s j' u')
    (hn : (j,u) ≠ (i,p)) (hn' : (j',u') ≠ (i,p)) :
    (j,u) = (j',u') := by
  rw [edge_match_distinct r s i p j u hr hs hrs] at h
  rw [edge_match_distinct r s i p j' u' hr hs hrs] at h'
  simp only [Prod.mk.injEq] at hn hn' ⊢
  omega

theorem fiber_card_le_two (L r s i p : ℕ)
    (hr : 0 < r) (hs : 0 < s) (hrs : r ≠ s) :
    (fiber L i r p s).card ≤ 2 := by
  classical
  let f : ℕ × ℕ → Bool := fun z => decide (z = (i,p))
  have hcard : (fiber L i r p s).card ≤ (Finset.univ : Finset Bool).card := by
    apply Finset.card_le_card_of_injOn f
    · intro z hz; exact Finset.mem_univ _
    · intro z hz z' hz' heq
      have hm := (Finset.mem_filter.mp hz).2
      have hm' := (Finset.mem_filter.mp hz').2
      by_cases hzi : z = (i,p)
      · have hz'i : z' = (i,p) := by simpa [f, hzi] using heq.symm
        exact hzi.trans hz'i.symm
      · have hz'i : z' ≠ (i,p) := by simpa [f, hzi] using heq.symm
        exact match_other_unique r s i p z.1 z.2 z'.1 z'.2 hr hs hrs hm hm' hzi hz'i
  simpa using hcard

theorem touch_count_le_four (L i r s : ℕ) :
    ((Finset.range L).filter (fun p => touches i r p s)).card ≤ 4 := by
  have hsub : (Finset.range L).filter (fun p => touches i r p s) ⊆
      {i, i+r, i-s, i+r-s} := by
    intro p hp
    have h := (Finset.mem_filter.mp hp).2
    simp only [Finset.mem_insert, Finset.mem_singleton]
    unfold touches at h
    omega
  calc
    _ ≤ ({i, i+r, i-s, i+r-s} : Finset ℕ).card := Finset.card_le_card hsub
    _ ≤ 4 := by
      apply (Finset.card_insert_le _ _).trans
      apply Nat.succ_le_succ
      exact Finset.card_le_three

theorem symmDiff_card_disjoint (r s i p : ℕ) (hr : 0 < r) (hs : 0 < s)
    (ht : ¬ touches i r p s) : (edge i r ∆ edge p s).card = 4 := by
  have hd := (edge_disjoint_iff i r p s).2 ht
  rw [Finset.symmDiff_eq_union hd, Finset.card_union_of_disjoint hd,
    edge_card i r hr, edge_card p s hs]

theorem symmDiff_card_touch (r s i p : ℕ)
    (hr : 0 < r) (hs : 0 < s) (hrs : r ≠ s) (ht : touches i r p s) :
    (edge i r ∆ edge p s).card = 2 := by
  rcases ht with h | h | h | h
  · have heq : edge i r ∆ edge p s = {i+r,p+s} := by
      ext z; simp only [edge, Finset.mem_symmDiff, Finset.mem_insert,
        Finset.mem_singleton]; omega
    rw [heq]; simp [show i+r ≠ p+s by omega]
  · have heq : edge i r ∆ edge p s = {i+r,p} := by
      ext z; simp only [edge, Finset.mem_symmDiff, Finset.mem_insert,
        Finset.mem_singleton]; omega
    rw [heq]; simp [show i+r ≠ p by omega]
  · have heq : edge i r ∆ edge p s = {i,p+s} := by
      ext z; simp only [edge, Finset.mem_symmDiff, Finset.mem_insert,
        Finset.mem_singleton]; omega
    rw [heq]; simp [show i ≠ p+s by omega]
  · have heq : edge i r ∆ edge p s = {i,p} := by
      ext z; simp only [edge, Finset.mem_symmDiff, Finset.mem_insert,
        Finset.mem_singleton]; omega
    rw [heq]; simp [show i ≠ p by omega]

end DivergingKmers
