import DivergingKmers.Defs

noncomputable section
open scoped BigOperators symmDiff
namespace DivergingKmers

theorem edge_card (i r : ℕ) (hr : 0 < r) : (edge i r).card = 2 := by
  exact Finset.card_pair (show i ≠ i+r by omega)

theorem edge_injective (r : ℕ) (hr : 0 < r) : Function.Injective (fun i => edge i r) := by
  intro i j h
  change edge i r = edge j r at h
  have hi : i ∈ edge j r := by rw [← h]; simp [edge]
  have hj : j ∈ edge i r := by rw [h]; simp [edge]
  simp only [edge, Finset.mem_insert, Finset.mem_singleton] at hi hj
  omega

theorem edge_disjoint_iff (i r p s : ℕ) :
    Disjoint (edge i r) (edge p s) ↔ ¬ touches i r p s := by
  simp [edge, touches, Finset.disjoint_left]
  omega

theorem distinct_edges (r s i p : ℕ) (hr : 0 < r) (hs : 0 < s) (hrs : r ≠ s) :
    edge i r ≠ edge p s := by
  intro h
  have h0 := Finset.ext_iff.mp h i
  have h1 := Finset.ext_iff.mp h (i+r)
  have h2 := Finset.ext_iff.mp h p
  have h3 := Finset.ext_iff.mp h (p+s)
  simp [edge] at h0 h1 h2 h3
  omega

theorem symmDiff_card_disjoint (r s i p : ℕ) (hr : 0 < r) (hs : 0 < s)
    (ht : ¬ touches i r p s) : (edge i r ∆ edge p s).card = 4 := by
  have hd := (edge_disjoint_iff i r p s).2 ht
  rw [Finset.symmDiff_eq_union hd, Finset.card_union_of_disjoint hd,
    edge_card i r hr, edge_card p s hs]

-- The least endpoint is an edge start since both lags are positive.
-- Its parity forces at least two of the four starts to coincide.
private theorem matching_starts (r s i p j u : ℕ) (hr : 0 < r) (hs : 0 < s)
    (h : edgeMatch i r p s j u) :
    i = p ∨ j = u ∨ i = j ∨ p = u ∨ i = u ∨ p = j := by
  let b := min (min i p) (min j u)
  have hi : b ≤ i := le_trans (min_le_left _ _) (min_le_left _ _)
  have hp : b ≤ p := le_trans (min_le_left _ _) (min_le_right _ _)
  have hj : b ≤ j := le_trans (min_le_right _ _) (min_le_left _ _)
  have hu : b ≤ u := le_trans (min_le_right _ _) (min_le_right _ _)
  have hb : b = i ∨ b = p ∨ b = j ∨ b = u := by
    dsimp [b]
    omega
  have hm := Finset.ext_iff.mp h b
  simp only [edge, Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_singleton,
    show b ≠ i+r by omega, show b ≠ p+s by omega,
    show b ≠ j+r by omega, show b ≠ u+s by omega, or_false] at hm
  rcases hb with hbi | hbp | hbj | hbu <;> omega

private theorem edge_start_eq {i j r : ℕ} (hr : 0 < r) (h : edge i r = edge j r) :
    i = j :=
  edge_injective r hr h

theorem edge_match_same (r i p j u : ℕ) (hr : 0 < r) :
    edgeMatch i r p r j u ↔
      (i = p ∧ j = u) ∨ (i = j ∧ p = u) ∨ (i = u ∧ p = j) := by
  constructor
  · intro h
    change edge i r ∆ edge p r = edge j r ∆ edge u r at h
    rcases matching_starts r r i p j u hr hr h with hip | hju | hij | hpu | hiu | hpj
    · subst p
      rw [symmDiff_self] at h
      exact Or.inl ⟨rfl, edge_start_eq hr (Finset.symmDiff_eq_empty.mp h.symm)⟩
    · subst u
      rw [symmDiff_self] at h
      exact Or.inl ⟨edge_start_eq hr (Finset.symmDiff_eq_empty.mp h), rfl⟩
    · subst j
      exact Or.inr (Or.inl ⟨rfl, edge_start_eq hr (symmDiff_right_inj.mp h)⟩)
    · subst u
      exact Or.inr (Or.inl ⟨edge_start_eq hr (symmDiff_left_inj.mp h), rfl⟩)
    · subst u
      rw [symmDiff_comm (edge j r)] at h
      exact Or.inr (Or.inr ⟨rfl, edge_start_eq hr (symmDiff_right_inj.mp h)⟩)
    · subst j
      rw [symmDiff_comm (edge p r)] at h
      exact Or.inr (Or.inr ⟨edge_start_eq hr (symmDiff_left_inj.mp h), rfl⟩)
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
      simp [edgeMatch, symmDiff_comm]

private theorem endpoints_equal {a b c d : ℕ} (hab : a ≠ b)
    (h : ({a,b} : Finset ℕ) = {c,d}) : (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have ha : a ∈ ({c,d} : Finset ℕ) := h ▸ Finset.mem_insert_self _ _
  have hb : b ∈ ({c,d} : Finset ℕ) := h ▸ Finset.mem_insert_of_mem (by simp)
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> omega

-- When two distinct lags start together, only their right endpoints survive.
-- The equal boundary on the other side must come from a shared endpoint.
private theorem shared_start_match (r s a j u : ℕ) (hr : 0 < r) (hs : 0 < s)
    (hrs : r ≠ s) (h : edgeMatch a r a s j u) :
    (j = a ∧ u = a) ∨ (j = a+s ∧ u = a+r) := by
  change edge a r ∆ edge a s = edge j r ∆ edge u s at h
  have hends : edge a r ∆ edge a s = ({a+r,a+s} : Finset ℕ) := by
    ext z
    simp only [edge, Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_singleton]
    omega
  rw [hends] at h
  have hdiff : a+r ≠ a+s := by omega
  have ht : touches j r u s := by
    by_contra hnt
    have hc := congrArg Finset.card h
    rw [symmDiff_card_disjoint r s j u hr hs hnt, Finset.card_pair hdiff] at hc
    omega
  rcases ht with ht | ht | ht | ht
  · have he : edge j r ∆ edge u s = ({j+r,u+s} : Finset ℕ) := by
      ext z
      simp only [edge, Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_singleton]
      omega
    rw [he] at h
    have hpair := endpoints_equal hdiff h
    rcases hpair with hpair | hpair <;> omega
  · have he : edge j r ∆ edge u s = ({j+r,u} : Finset ℕ) := by
      ext z
      simp only [edge, Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_singleton]
      omega
    rw [he] at h
    have hpair := endpoints_equal hdiff h
    rcases hpair with hpair | hpair <;> omega
  · have he : edge j r ∆ edge u s = ({j,u+s} : Finset ℕ) := by
      ext z
      simp only [edge, Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_singleton]
      omega
    rw [he] at h
    have hpair := endpoints_equal hdiff h
    rcases hpair with hpair | hpair <;> omega
  · have he : edge j r ∆ edge u s = ({j,u} : Finset ℕ) := by
      ext z
      simp only [edge, Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_singleton]
      omega
    rw [he] at h
    have hpair := endpoints_equal hdiff h
    rcases hpair with hpair | hpair <;> omega

private theorem cross_boundary {a b c d : Finset ℕ} (h : a ∆ b = c ∆ d) :
    a ∆ d = c ∆ b := by
  calc
    a ∆ d = (a ∆ b) ∆ (b ∆ d) := by simp [symmDiff_assoc]
    _ = (c ∆ d) ∆ (b ∆ d) := by rw [h]
    _ = c ∆ b := by rw [symmDiff_comm b d]; simp [symmDiff_assoc]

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
    change edge i r ∆ edge p s = edge j r ∆ edge u s at h
    rcases matching_starts r s i p j u hr hs h with hip | hju | hij | hpu | hiu | hpj
    · subst p
      rcases shared_start_match r s i j u hr hs hrs h with h | h <;> omega
    · subst u
      rcases shared_start_match r s j i p hr hs hrs h.symm with h | h <;> omega
    · subst j
      exact Or.inl ⟨rfl, edge_start_eq hs (symmDiff_right_inj.mp h)⟩
    · subst u
      exact Or.inl ⟨edge_start_eq hr (symmDiff_left_inj.mp h), rfl⟩
    · subst u
      rcases shared_start_match r s i j p hr hs hrs (cross_boundary h) with h | h <;> omega
    · subst j
      rcases shared_start_match r s p i u hr hs hrs (cross_boundary h).symm with h | h <;> omega
  · intro h
    unfold edgeMatch
    ext z
    simp only [edge, Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_singleton]
    rcases h with h | h | h | h | h <;> omega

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
  rcases h with h | ⟨ha, hja, hua⟩ | ⟨hb, hjb, hub⟩ | ⟨hc, hjc, huc⟩ |
    ⟨hd, hjd, hud, hjud⟩
  · exact (hn (Prod.ext h.1.symm h.2.symm)).elim
  all_goals
    rcases h' with h' | ⟨ha', hja', hua'⟩ | ⟨hb', hjb', hub'⟩ | ⟨hc', hjc', huc'⟩ |
      ⟨hd', hjd', hud', hjud'⟩
    · exact (hn' (Prod.ext h'.1.symm h'.2.symm)).elim
    all_goals exact ⟨by omega, by omega⟩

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

theorem symmDiff_card_touch (r s i p : ℕ)
    (hr : 0 < r) (hs : 0 < s) (hrs : r ≠ s) (ht : touches i r p s) :
    (edge i r ∆ edge p s).card = 2 := by
  rcases ht with h | h | h | h
  · have heq : edge i r ∆ edge p s = {i+r,p+s} := by
      ext z; simp only [edge, Finset.mem_symmDiff, Finset.mem_insert,
        Finset.mem_singleton]; omega
    rw [heq]; exact Finset.card_pair (show i+r ≠ p+s by omega)
  · have heq : edge i r ∆ edge p s = {i+r,p} := by
      ext z; simp only [edge, Finset.mem_symmDiff, Finset.mem_insert,
        Finset.mem_singleton]; omega
    rw [heq]; exact Finset.card_pair (show i+r ≠ p by omega)
  · have heq : edge i r ∆ edge p s = {i,p+s} := by
      ext z; simp only [edge, Finset.mem_symmDiff, Finset.mem_insert,
        Finset.mem_singleton]; omega
    rw [heq]; exact Finset.card_pair (show i ≠ p+s by omega)
  · have heq : edge i r ∆ edge p s = {i,p} := by
      ext z; simp only [edge, Finset.mem_symmDiff, Finset.mem_insert,
        Finset.mem_singleton]; omega
    rw [heq]; exact Finset.card_pair (show i ≠ p by omega)

end DivergingKmers
