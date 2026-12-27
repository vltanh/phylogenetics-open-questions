import BridgeOrientation.Defs

open scoped BigOperators

namespace BridgeOrientation

variable {V I E : Type*} {m k : ℕ}

private theorem summed_indegrees [Fintype V] [DecidableEq V]
    (D : RootedOrientation V) (B : Finset V) :
    (∑ v ∈ B, indegree D v) = internalArcCount D B + enteringArcCount D B := by
  classical
  let incoming := (Finset.univ ×ˢ B).filter (fun e : V × V => D.arc e.1 e.2)
  have inside :
      incoming.filter (fun e => e.1 ∈ B) = (B ×ˢ B).filter (fun e => D.arc e.1 e.2) := by
    ext e
    simp [incoming, and_assoc, and_comm]
  have outside : incoming.filter (fun e => e.1 ∉ B) =
      (Finset.univ ×ˢ B).filter (fun e => e.1 ∉ B ∧ D.arc e.1 e.2) := by
    ext e
    simp [incoming, and_comm, and_left_comm]
  have hParts := Finset.card_filter_add_card_filter_not (p := fun e : V × V => e.1 ∈ B)
    (s := incoming)
  rw [inside, outside] at hParts
  change internalArcCount D B + enteringArcCount D B = incoming.card at hParts
  rw [hParts]
  unfold indegree incoming
  simp_rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
  exact Finset.sum_comm

private theorem binary_indegree_count [Fintype V] [DecidableEq V]
    (D : RootedOrientation V) (hbinary : IsBinary D) (v : V) :
    indegree D v + (if v = D.root then 1 else 0) =
      1 + (if v ∈ reticulations D then 1 else 0) := by
  classical
  by_cases root : v = D.root
  · subst v
    simp [hbinary.1, reticulations]
  · rcases hbinary.2 v root with hd | hd <;> simp [reticulations, root, hd]

/-- A bridge component has zero incoming bridges if it contains the root, and one otherwise. -/
theorem local_reticulation_budget [Fintype V] [DecidableEq V]
    (D : RootedOrientation V) (B : Finset V) (hbinary : IsBinary D)
    (hentry : enteringArcCount D B + (if D.root ∈ B then 1 else 0) = 1) :
    internalArcCount D B + 1 = B.card + (reticulations D ∩ B).card := by
  classical
  have degreeCount := Finset.sum_congr (s₁ := B) rfl
    (fun v _ => binary_indegree_count D hbinary v)
  have rootCount :
      (∑ v ∈ B, if v = D.root then (1 : ℕ) else 0) = (if D.root ∈ B then 1 else 0) := by
    simp
  have reticCount :
      (∑ v ∈ B, if v ∈ reticulations D then (1 : ℕ) else 0) =
        (reticulations D ∩ B).card := by
    have hEq : B.filter (fun v => v ∈ reticulations D) = reticulations D ∩ B := by
      ext v
      simp [and_comm]
    rw [← hEq, Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, summed_indegrees, rootCount,
    reticCount] at degreeCount
  simp at degreeCount
  omega

/-- Two DAG orientations with the same underlying edges and prescribed indegrees agree. -/
theorem prescribed_indegrees_unique [Fintype V]
    (D D' : RootedOrientation V) (adjacent : V → V → Prop)
    (hD : IsOrientation D adjacent) (hD' : IsOrientation D' adjacent)
    (hdegree : ∀ v, indegree D v = indegree D' v) :
    D.arc = D'.arc := by
  classical
  have incoming : ∀ v, (Finset.univ.filter fun u => D.arc u v) =
      Finset.univ.filter fun u => D'.arc u v := by
    intro v
    refine (measure D.order).wf.induction (C := fun w =>
      (Finset.univ.filter fun u => D.arc u w) = Finset.univ.filter fun u => D'.arc u w) v ?_
    intro v earlier
    apply Finset.eq_of_subset_of_card_le
    · intro u hmem
      have edge : D.arc u v := (Finset.mem_filter.mp hmem).2
      have strict := D.forwards u v edge
      have reverse : ¬ D.arc v u := fun back =>
        (Nat.lt_asymm strict) (D.forwards v u back)
      have adjacentUV := (hD u v).mpr (.inl ⟨edge, reverse⟩)
      have earlierSame := earlier u strict
      rcases (hD' u v).mp adjacentUV with ⟨forward, _⟩ | ⟨back, _⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, forward⟩
      · have backInD' : v ∈ (Finset.univ.filter fun x => D'.arc x u) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, back⟩
        rw [← earlierSame] at backInD'
        exact False.elim (reverse (Finset.mem_filter.mp backInD').2)
    · change indegree D' v ≤ indegree D v
      rw [hdegree]
  funext u v
  apply propext
  have hu := Finset.ext_iff.mp (incoming v) u
  simpa using hu

/-- The completeness direction of the component-placement search. -/
theorem reticulation_search_complete [Fintype V] [DecidableEq V]
    [Fintype I] [DecidableEq I] (D : RootedOrientation V)
    (parts : I → Finset V) (rank : I → ℕ) (hbinary : IsBinary D)
    (hentry : ∀ i, enteringArcCount D (parts i) +
      (if D.root ∈ parts i then 1 else 0) = 1)
    (hrank : ∀ i, internalArcCount D (parts i) + 1 = (parts i).card + rank i)
    (houtside : ∀ v ∉ Finset.univ.biUnion parts, indegree D v ≤ 1) :
    Allocated parts rank (reticulations D) := by
  classical
  refine ⟨?_, ?_⟩
  · intro v hv
    by_contra outside
    have hi : indegree D v = 2 := by simpa [reticulations] using hv
    have hb := houtside v outside
    omega
  · intro i
    have hb := local_reticulation_budget D (parts i) hbinary (hentry i)
    have hr := hrank i
    omega

/-- A finite collection of length-bounded cycles covers at most rL edges. -/
theorem covered_edge_bound [DecidableEq E] [Fintype I] [DecidableEq I]
    (cycles : I → Finset E) (nonbridges : Finset E) (L : ℕ)
    (covered : nonbridges ⊆ Finset.univ.biUnion cycles)
    (hsize : ∀ i, (cycles i).card ≤ L) :
    nonbridges.card ≤ Fintype.card I * L := by
  calc
    nonbridges.card ≤ (Finset.univ.biUnion cycles).card := Finset.card_le_card covered
    _ ≤ ∑ i, (cycles i).card := Finset.card_biUnion_le
    _ ≤ ∑ _ : I, L := Finset.sum_le_sum (fun i _ => hsize i)
    _ = _ := by simp

private theorem two_component_choose (b c r s : ℕ) :
    b.choose r * c.choose s ≤ (b+c).choose (r+s) := by
  rw [Nat.add_choose_eq]
  exact Finset.single_le_sum (f := fun p : ℕ × ℕ => b.choose p.1 * c.choose p.2)
    (a := (r, s)) (fun _ _ => Nat.zero_le _) (by simp)

/-- Counting all size-r subsets can only increase the number of candidate placements. -/
theorem component_allocation_bound [DecidableEq V] [Fintype I] [DecidableEq I]
    (parts : I → Finset V) (rank : I → ℕ)
    (disjoint : ∀ i j, i ≠ j → Disjoint (parts i) (parts j)) :
    (∏ i, (parts i).card.choose (rank i)) ≤
      (Finset.univ.biUnion parts).card.choose (∑ i, rank i) := by
  have boundOn (s : Finset I) :
      (∏ i ∈ s, (parts i).card.choose (rank i)) ≤
        (∑ i ∈ s, (parts i).card).choose (∑ i ∈ s, rank i) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ind =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi, Finset.sum_insert hi]
      exact (Nat.mul_le_mul_left _ ind).trans (two_component_choose _ _ _ _)
  rw [Finset.card_biUnion (fun i _ j _ ne => disjoint i j ne)]
  exact boundOn Finset.univ

theorem binomial_fpt_bound (b r L : ℕ) (_hr : 0 < r) (hb : b ≤ r * L) :
    (b.choose r : ℝ) ≤ (Real.exp 1 * (L : ℝ)) ^ r := by
  have hcast : (b : ℝ) ≤ (r : ℝ) * L := by exact_mod_cast hb
  have hpower := pow_le_pow_left₀ (Nat.cast_nonneg b) hcast r
  have hfactorial : (0 : ℝ) < (r.factorial : ℝ) := by exact_mod_cast r.factorial_pos
  have hnat : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  have hexp := Real.pow_div_factorial_le_exp (r : ℝ) hnat r
  calc
    (b.choose r : ℝ) ≤ (b : ℝ)^r / r.factorial := Nat.choose_le_pow_div r b
    _ ≤ ((r : ℝ) * L)^r / r.factorial := div_le_div_of_nonneg_right hpower hfactorial.le
    _ = ((r : ℝ)^r / r.factorial) * (L : ℝ)^r := by rw [mul_pow]; ring
    _ ≤ Real.exp (r : ℝ) * (L : ℝ)^r :=
      mul_le_mul_of_nonneg_right hexp (pow_nonneg (Nat.cast_nonneg L) _)
    _ = _ := by
      rw [mul_pow, ← Real.exp_natCast_mul, mul_one]

/-- The two directions of the selector reduction once the arms are oriented as in the paper. -/
theorem selector_orientation_equiv [Fintype V] [DecidableEq V]
    (edge : Fin m → Fin m → Prop) (root : V) (option : Fin k → Fin m → V)
    (realize : ∀ p : Fin k → Fin m, ∃ D : RootedOrientation V,
      D.root = root ∧ ∀ i a, option i a ∈ reticulations D ↔ a = p i) :
    (∃ D : RootedOrientation V, AcceptsSelector edge root option D) ↔
      ∃ p : Fin k → Fin m, IsClique edge p := by
  constructor
  · rintro ⟨D, _, p, _, clique⟩
    exact ⟨p, clique⟩
  · rintro ⟨p, clique⟩
    obtain ⟨D, rootEq, placed⟩ := realize p
    exact ⟨D, rootEq, p, placed, clique⟩

theorem selector_rank (m k : ℕ) :
    selectorEdges m k + 1 = selectorVertices m k + k := by
  unfold selectorEdges selectorVertices
  omega

end BridgeOrientation
