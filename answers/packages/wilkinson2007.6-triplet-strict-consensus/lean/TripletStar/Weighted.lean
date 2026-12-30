module

public import TripletStar.WeightedBound

public section
namespace TripletStar

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem value_append (u : Candidate) (P Q : List Tree) :
    u.value (P ++ Q) = u.value P + u.value Q := by
  simp only [Candidate.value, retainedProfileScore, support_append, Nat.add_mul, sum_map_add]

private theorem value_scale (u : Candidate) (t : Tree) (k : Nat) :
    u.value (List.replicate k t) = k * u.value [t] := by
  induction k with
  | zero =>
    simp [Candidate.value, retainedProfileScore, supportFor, List.map_const', List.sum_replicate_nat]
  | succ k ih =>
    rw [List.replicate_succ, ← List.singleton_append, value_append, ih, Nat.succ_mul, Nat.add_comm]

theorem value_copies (u : Candidate) (a b c : Nat) :
    u.value (copies a b c) =
      a * u.value [treeA] + b * u.value [treeB] + c * u.value [treeC] := by
  simp only [copies, value_append, value_scale]

theorem coefficient_bound (u : Candidate) (hu : u.full) (hne : ¬ sameClusters u (binary center)) :
    u.value [treeA] - 5 + (u.value [treeB] - 5) + (u.value [treeC] - 5) ≤ 15 := by
  obtain ⟨h1, h2, h4, h3, h5, h6, _⟩ := panel_budgets
  have A := Nat.le_trans (panel_value_bound 1 u hu) (Nat.le_of_eq h1)
  have B := Nat.le_trans (panel_value_bound 2 u hu) (Nat.le_of_eq h2)
  have C := Nat.le_trans (panel_value_bound 4 u hu) (Nat.le_of_eq h4)
  have AB := Nat.le_trans (panel_value_bound 3 u hu) (Nat.le_of_eq h3)
  have AC := Nat.le_trans (panel_value_bound 5 u hu) (Nat.le_of_eq h5)
  have BC := Nat.le_trans (panel_value_bound 6 u hu) (Nat.le_of_eq h6)
  have ABC := panel_gap u hu hne
  change u.value [treeA] ≤ 20 at A
  change u.value [treeB] ≤ 20 at B
  change u.value [treeC] ≤ 20 at C
  change u.value ([treeA] ++ [treeB]) ≤ 25 at AB
  change u.value ([treeA] ++ [treeC]) ≤ 25 at AC
  change u.value ([treeB] ++ [treeC]) ≤ 25 at BC
  change u.value ([treeA] ++ [treeB] ++ [treeC]) ≤ 30 at ABC
  simp only [value_append] at AB AC BC ABC
  omega

private theorem charge (m s d : Nat) (h : m ≤ d) : m * s ≤ 5 * m + d * (s - 5) := by
  have h1 := Nat.mul_le_mul_left m (show s ≤ 5 + (s - 5) by omega)
  rw [Nat.mul_add] at h1
  have h2 := Nat.mul_le_mul_right (s - 5) h
  omega

theorem other_bound (a b c : Nat) (u : Candidate) (hu : u.full)
    (hne : ¬ sameClusters u (binary center)) : u.value (copies a b c) ≤ voterScore a b c := by
  rw [value_copies]
  unfold voterScore
  let d := max a (max b c)
  have A := charge a (u.value [treeA]) d (by unfold d; omega)
  have B := charge b (u.value [treeB]) d (by unfold d; omega)
  have C := charge c (u.value [treeC]) d (by unfold d; omega)
  have h := Nat.mul_le_mul_left d (coefficient_bound u hu hne)
  rw [Nat.mul_add, Nat.mul_add] at h
  omega

theorem center_full : (binary center).full := by
  obtain ⟨_, _, hv, _, hf, _⟩ := panel_facts
  exact ⟨hv, hf⟩

theorem center_value (a b c : Nat) : (binary center).value (copies a b c) = centerScore a b c := by
  obtain ⟨_, _, hv, _, hf, _, _, h, _⟩ := panel_facts
  simp only [panel, List.map_cons, List.map_nil, List.cons.injEq] at h
  rw [value_copies, binary_value _ _ hv hf, binary_value _ _ hv hf, binary_value _ _ hv hf,
    h.1, h.2.1, h.2.2.1]
  unfold centerScore
  omega

theorem input_values (a b c : Nat) :
    (binary treeA).value (copies a b c) = 20 * a + 5 * b + 5 * c ∧
    (binary treeB).value (copies a b c) = 5 * a + 20 * b + 5 * c ∧
    (binary treeC).value (copies a b c) = 5 * a + 5 * b + 20 * c := by
  obtain ⟨hi, _, _, _, _, _, _, _, h⟩ := panel_facts
  simp only [panel, List.map_cons, List.map_nil, List.cons.injEq] at h
  have val : ∀ t ∈ panel, ∀ P, (binary t).value P = profileScore P t := by
    intro t ht P
    obtain ⟨hv, _, hf⟩ := hi.1 _ ht
    exact binary_value _ t hv hf
  simp only [value_copies]
  simp only [val treeA (by decide), val treeB (by decide), val treeC (by decide)]
  obtain ⟨⟨a1,a2,a3,_⟩, ⟨b1,b2,b3,_⟩, ⟨c1,c2,c3,_⟩, _⟩ := h
  rw [a1,a2,a3,b1,b2,b3,c1,c2,c3]
  omega

theorem copies_facts (a b c : Nat) :
    ∀ t ∈ copies a b c, Valid t ∧ Proper t ∧ leaves t = 63 ∧ Contradicts t := by
  intro t h
  obtain ⟨hi, hc, _⟩ := panel_facts
  have ht : t ∈ panel := by
    simp only [copies, List.mem_append, List.mem_replicate] at h
    simp only [panel, List.mem_cons, List.not_mem_nil, or_false]
    grind
  obtain ⟨hv, hp, hf⟩ := hi.1 t ht
  exact ⟨hv, hp, hf, hc t ht⟩

theorem best_voter (a b c : Nat) :
    ∃ t ∈ panel, (binary t).full ∧ (0 < a + b + c → t ∈ copies a b c) ∧
      (binary t).value (copies a b c) = voterScore a b c := by
  obtain ⟨A, B, C⟩ := input_values a b c
  have full : ∀ t ∈ panel, (binary t).full := by
    intro t ht
    obtain ⟨hv, _, hf⟩ := panel_facts.1.1 _ ht
    exact ⟨hv, hf⟩
  have hm : max a (max b c) = a ∨ max a (max b c) = b ∨ max a (max b c) = c := by omega
  unfold voterScore
  rcases hm with hm | hm | hm
  · refine ⟨treeA, by decide, full _ (by decide), ?_, by omega⟩
    intro h
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_replicate.mpr ⟨by omega, rfl⟩))
  · refine ⟨treeB, by decide, full _ (by decide), ?_, by omega⟩
    intro h
    exact List.mem_append_left _ (List.mem_append_right _ (List.mem_replicate.mpr ⟨by omega, rfl⟩))
  · refine ⟨treeC, by decide, full _ (by decide), ?_, by omega⟩
    intro h
    exact List.mem_append_right _ (List.mem_replicate.mpr ⟨by omega, rfl⟩)

theorem weighted_maximum (a b c : Nat) :
    (∀ u : Candidate, u.full → u.value (copies a b c) ≤ max (centerScore a b c) (voterScore a b c)) ∧
    ∃ u : Candidate, u.full ∧ u.value (copies a b c) = max (centerScore a b c) (voterScore a b c) := by
  constructor
  · intro u hu
    by_cases h : sameClusters u (binary center)
    · rw [cluster_value _ _ _ h, center_value]
      omega
    · have hb := other_bound a b c u hu h
      omega
  · by_cases h : voterScore a b c < centerScore a b c
    · exact ⟨binary center, center_full, by rw [center_value]; omega⟩
    · obtain ⟨t, _, hf, _, he⟩ := best_voter a b c
      exact ⟨binary t, hf, by omega⟩

theorem voter_optimal (a b c : Nat) (h : centerScore a b c ≤ voterScore a b c) :
    ∃ t ∈ panel, (0 < a + b + c → t ∈ copies a b c) ∧ (binary t).optimal (copies a b c) := by
  obtain ⟨t, ht, hf, hm, he⟩ := best_voter a b c
  refine ⟨t, ht, hm, hf, ?_⟩
  intro u hu
  have bound := (weighted_maximum a b c).1 u hu
  omega

theorem center_optimal (a b c : Nat) (h : voterScore a b c ≤ centerScore a b c) :
    (binary center).optimal (copies a b c) := by
  refine ⟨center_full, ?_⟩
  intro u hu
  have bound := (weighted_maximum a b c).1 u hu
  rw [center_value]
  omega

theorem weighted_unique (a b c : Nat) (h : voterScore a b c < centerScore a b c)
    (u : Candidate) (hu : u.full) : u.optimal (copies a b c) ↔ sameClusters u (binary center) := by
  constructor
  · intro hopt
    apply Classical.byContradiction
    intro hn
    have bound := other_bound a b c u hu hn
    have low := hopt.2 _ center_full
    rw [center_value] at low
    omega
  · intro hs
    refine ⟨hu, ?_⟩
    intro v hv
    rw [cluster_value _ _ _ hs]
    exact (center_optimal _ _ _ (Nat.le_of_lt h)).2 v hv

end TripletStar
