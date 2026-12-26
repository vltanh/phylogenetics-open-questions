import ConsistentScan.Source

namespace ConsistentScan

open scoped BigOperators

noncomputable section

/-- A literal one-letter sequence on every row, with no free placement slack. -/
abbrev singletonLayout (n : ℕ) : Layout (Fin n) where
  blocks := fun _ => 1
  length := fun _ _ => 1
  slack := fun _ => 0
  positive := by intros; decide

def singletonSite {n : ℕ} (v : Fin n) : Site (singletonLayout n) := ⟨v, 0, 0⟩

def singletonSites (n : ℕ) : Fin n ≃ Site (singletonLayout n) where
  toFun := singletonSite
  invFun := Sigma.fst
  left_inv := by intro v; rfl
  right_inv := by
    rintro ⟨v, j, k⟩
    have hj : j = 0 := Subsingleton.elim _ _
    subst j
    have hk : k = 0 := Subsingleton.elim _ _
    subst k
    rfl

/-- A graph edge becomes an actual ungapped fragment of positive length one. -/
abbrev singletonFragment {n : ℕ} (e : Fin n × Fin n) (hne : e.1 ≠ e.2) :
    Fragment (singletonLayout n) where
  leftRow := e.1
  rightRow := e.2
  different := hne
  leftBlock := 0
  rightBlock := 0
  leftStart := 0
  rightStart := 0
  size := 1
  positive := by decide
  leftBound := by change 1 ≤ 1; exact le_rfl
  rightBound := by change 1 ≤ 1; exact le_rfl

def singletonFragments {n : ℕ} (E : Finset (Fin n × Fin n))
    (hne : ∀ e ∈ E, e.1 ≠ e.2) : List (Fragment (singletonLayout n)) :=
  E.attach.toList.map (fun e => singletonFragment e.val (hne e.val e.property))

/-- All graph edges, including cycles, have the same literal column witness. -/
def singletonConsistency {n : ℕ} (E : Finset (Fin n × Fin n))
    (hne : ∀ e ∈ E, e.1 ≠ e.2) : Consistency (singletonFragments E hne) where
  columns := 1
  col := fun _ => 0
  rowOrder := by
    intro r s t h
    have hj : s.1 = t.1 := Subsingleton.elim _ _
    have hs : s.2.val = 0 := by have := s.2.is_lt; change s.2.val < 1 at this; omega
    have ht : t.2.val = 0 := by have := t.2.is_lt; change t.2.val < 1 at this; omega
    rcases h with h | ⟨_, h⟩
    · exact False.elim ((ne_of_lt h) hj)
    · omega
  aligned := by intros; rfl

theorem singleton_placement_count (n : ℕ) :
    Fintype.card (Placement (singletonLayout n)) = 1 := by
  simp [Placement, singletonLayout, Fintype.card_pi, rowPlacement_card]

/-- Canonically ordered simple-graph pairs satisfy the only fragment endpoint
restriction. No graph-specific alignment or consistency assumption is needed. -/
theorem ordered_pairs_distinct {n : ℕ} (E : Finset (Fin n × Fin n))
    (horder : ∀ e ∈ E, e.1 < e.2) : ∀ e ∈ E, e.1 ≠ e.2 :=
  fun e he => ne_of_lt (horder e he)

/-- Exact incidence: the source's deduplicated comparison set is precisely the
input graph edge set transported to the literal sequence sites. -/
theorem singleton_fragment_edges {n : ℕ} (E : Finset (Fin n × Fin n))
    (hne : ∀ e ∈ E, e.1 ≠ e.2) :
    fragmentEdges (singletonFragments E hne) =
      E.image (fun e => (singletonSite e.1, singletonSite e.2)) := by
  classical
  ext z
  constructor
  · intro hz
    simp only [fragmentEdges, Finset.mem_biUnion] at hz
    obtain ⟨f, hf, hz⟩ := hz
    have hf' : f ∈ singletonFragments E hne := List.mem_toFinset.mp hf
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hf'
    simp only [Finset.mem_image] at hz
    obtain ⟨t, _, ht⟩ := hz
    have ht0 : t = 0 := Subsingleton.elim _ _
    subst t
    refine Finset.mem_image.mpr ⟨e.val, e.property, ?_⟩
    simpa [singletonFragment, Fragment.leftSite, Fragment.rightSite, singletonSite] using ht
  · intro hz
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hz
    simp only [fragmentEdges, Finset.mem_biUnion]
    refine ⟨singletonFragment e (hne e he), ?_, ?_⟩
    · apply List.mem_toFinset.mpr
      apply List.mem_map.mpr
      refine ⟨⟨e, he⟩, ?_, rfl⟩
      simp
    · simp only [Finset.mem_image, Finset.mem_univ, true_and]
      refine ⟨0, ?_⟩
      rfl

def fourMatch (a b : Fin 4) : ℕ := if a = b then 1 else 0

def monochromatic {n : ℕ} (E : Finset (Fin n × Fin n)) (x : Fin n → Fin 4) : ℕ :=
  ∑ e ∈ E, fourMatch (x e.1) (x e.2)

theorem monochromatic_bound {n : ℕ} (E : Finset (Fin n × Fin n))
    (x : Fin n → Fin 4) : monochromatic E x ≤ E.card := by
  unfold monochromatic
  calc
    _ ≤ ∑ _e ∈ E, (1 : ℕ) := by
      apply Finset.sum_le_sum
      intro e _
      simp only [fourMatch]
      split_ifs <;> omega
    _ = E.card := by simp

def singletonAssignments (n : ℕ) :
    (Fin n → Fin 4) ≃ (Site (singletonLayout n) → Fin 4) where
  toFun x s := x s.1
  invFun y v := y (singletonSite v)
  left_inv := by intro x; rfl
  right_inv := by
    intro y
    funext s
    rcases s with ⟨v, j, k⟩
    have hj : j = 0 := Subsingleton.elim _ _
    subst j
    have hk : k = 0 := Subsingleton.elim _ _
    subst k
    rfl

/-- The actual literal fragment statistic counts monochromatic graph edges. -/
theorem singleton_source_score {n : ℕ} (E : Finset (Fin n × Fin n))
    (hne : ∀ e ∈ E, e.1 ≠ e.2) (x : Fin n → Fin 4) :
    sourceNatScore (singletonFragments E hne) fourMatch (singletonAssignments n x) =
      monochromatic E x := by
  classical
  unfold sourceNatScore
  rw [singleton_fragment_edges]
  rw [Finset.sum_image]
  · rfl
  · intro e he f hf h
    exact Prod.ext (congrArg (fun z => z.1.1) h) (congrArg (fun z => z.2.1) h)

theorem singleton_uniform_mass (n : ℕ) (x : Site (singletonLayout n) → Fin 4) :
    shapeMass (singletonLayout n) (fun _ _ => (1 / 4 : ℚ)) x = (1 / 4 : ℚ) ^ n := by
  have hc : Fintype.card (Site (singletonLayout n)) = n := by
    simpa using (Fintype.card_congr (singletonSites n)).symm
  simp [shapeMass, hc]

/-- The tail in Proposition 7 is defined from the literal source fragments. -/
def singletonTail {n : ℕ} (E : Finset (Fin n × Fin n))
    (hne : ∀ e ∈ E, e.1 ≠ e.2) (t : ℕ) : ℚ :=
  tail (shapeMass (singletonLayout n) (fun _ _ => (1 / 4 : ℚ)))
    (fun x => (sourceNatScore (singletonFragments E hne) fourMatch x : ℤ)) (t : ℤ)

set_option maxHeartbeats 2000000 in
/-- The same tail is the actual whole-sequence null probability at the unique
compatible placement, rather than an abstract graph probability. -/
theorem singleton_full_sequence_tail {n : ℕ} (E : Finset (Fin n × Fin n))
    (hne : ∀ e ∈ E, e.1 ≠ e.2) (g : Placement (singletonLayout n)) (t : ℕ) :
    tail (inputMass (singletonLayout n) (fun _ _ => (1 / 4 : ℚ)))
      (fun x => (sourceNatScore (singletonFragments E hne) fourMatch
        (fun v => x (place (singletonLayout n) g v)) : ℤ)) (t : ℤ) =
      singletonTail E hne t := by
  unfold singletonTail
  have hp (r : Fin n) : (∑ _ : Fin 4, (1 / 4 : ℚ)) = 1 := by norm_num
  have h := source_tail_marginal (singletonLayout n) (fun _ _ => (1 / 4 : ℚ)) hp
    (fun x => (sourceNatScore (singletonFragments E hne) fourMatch x : ℤ)) g (t : ℤ)
  convert h using 2 <;> exact Subsingleton.elim _ _

/-- Multiplication by 4^n converts the actual uniform-DNA source tail into
the exact integer assignment count (represented here in the rationals). -/
theorem singleton_tail_count {n : ℕ} (E : Finset (Fin n × Fin n))
    (hne : ∀ e ∈ E, e.1 ≠ e.2) (t : ℕ) :
    (4 : ℚ) ^ n * singletonTail E hne t =
      ∑ x : Fin n → Fin 4, if t ≤ monochromatic E x then (1 : ℚ) else 0 := by
  classical
  have ht : singletonTail E hne t =
      (1 / 4 : ℚ) ^ n *
        ∑ x : Fin n → Fin 4, if t ≤ monochromatic E x then (1 : ℚ) else 0 := by
    unfold singletonTail tail eventMass
    rw [Finset.mul_sum]
    symm
    refine Fintype.sum_equiv (singletonAssignments n) _ _ ?_
    intro x
    dsimp only
    have hc : ((t : ℤ) ≤ (sourceNatScore (singletonFragments E hne) fourMatch
        (singletonAssignments n x) : ℤ)) ↔ t ≤ monochromatic E x := by
      rw [singleton_source_score]
      omega
    by_cases hx : t ≤ monochromatic E x
    · rw [if_pos hx, mul_one, if_pos (hc.mpr hx)]
      exact (singleton_uniform_mass n (singletonAssignments n x)).symm
    · simp [hx, mt hc.mp hx]
  rw [ht, ← mul_assoc, ← mul_pow]
  norm_num

private theorem bounded_power_identity (m s : ℕ) (hs : s ≤ m) :
    (2 : ℚ) ^ s = 1 + ∑ t ∈ Finset.range m,
      (2 : ℚ) ^ t * if t + 1 ≤ s then 1 else 0 := by
  induction m generalizing s with
  | zero =>
      have : s = 0 := by omega
      subst s
      norm_num
  | succ m ih =>
      rw [Finset.sum_range_succ]
      by_cases h : s ≤ m
      · have hnot : ¬ m + 1 ≤ s := by omega
        simpa [hnot] using ih s h
      · have heq : s = m + 1 := by omega
        subst s
        have he : (∑ t ∈ Finset.range m,
            (2 : ℚ) ^ t * if t + 1 ≤ m + 1 then 1 else 0) =
            ∑ t ∈ Finset.range m,
              (2 : ℚ) ^ t * if t + 1 ≤ m then 1 else 0 := by
          apply Finset.sum_congr rfl
          intro t ht
          have ht' : t < m := Finset.mem_range.mp ht
          have h₁ : t + 1 ≤ m := by omega
          have h₂ : t + 1 ≤ m + 1 := by omega
          simp [h₁, h₂]
        rw [he, if_pos (le_refl (m + 1)), mul_one, pow_succ]
        have hp := ih m (le_refl m)
        linarith

/-- A general finite tail-count identity; no probability independence or
graph-complexity claim is built into this algebraic lemma. -/
theorem powers_from_tail_counts {Ω : Type*} [Fintype Ω]
    (score : Ω → ℕ) (m : ℕ) (hb : ∀ x, score x ≤ m) :
    (∑ x, (2 : ℚ) ^ score x) = (Fintype.card Ω : ℚ) +
      ∑ t ∈ Finset.range m, (2 : ℚ) ^ t *
        ∑ x, if t + 1 ≤ score x then (1 : ℚ) else 0 := by
  classical
  calc
    _ = ∑ x, (1 + ∑ t ∈ Finset.range m,
        (2 : ℚ) ^ t * if t + 1 ≤ score x then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro x _
      exact bounded_power_identity m (score x) (hb x)
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_comm]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      simp_rw [Finset.mul_sum]

/-- Proposition 7: at most |E| nontrivial queries of literal fragment tails
recover the four-state Potts partition function. The index t below represents
the paper's threshold t+1, so its coefficient is 2^t. -/
theorem literal_source_potts {n : ℕ} (E : Finset (Fin n × Fin n))
    (hne : ∀ e ∈ E, e.1 ≠ e.2) :
    (∑ x : Fin n → Fin 4, (2 : ℚ) ^ monochromatic E x) =
      (4 : ℚ) ^ n * (1 + ∑ t ∈ Finset.range E.card,
        (2 : ℚ) ^ t * singletonTail E hne (t + 1)) := by
  classical
  have hp := powers_from_tail_counts (monochromatic E) E.card (monochromatic_bound E)
  have hc : (Fintype.card (Fin n → Fin 4) : ℚ) = (4 : ℚ) ^ n := by
    simp [Fintype.card_fun]
  rw [hc] at hp
  simp_rw [← singleton_tail_count E hne] at hp
  calc
    _ = (4 : ℚ) ^ n + ∑ t ∈ Finset.range E.card,
        (2 : ℚ) ^ t * ((4 : ℚ) ^ n * singletonTail E hne (t + 1)) := hp
    _ = _ := by
      rw [mul_add, mul_one, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro t _
      ring

end

end ConsistentScan
