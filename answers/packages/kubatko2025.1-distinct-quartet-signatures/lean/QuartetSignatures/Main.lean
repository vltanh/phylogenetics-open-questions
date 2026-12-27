import QuartetSignatures.Defs

namespace QuartetSignatures

theorem card_sig2 (t : Tree) : Fintype.card (Sig2 t) = internalCount t := by
  induction t with
  | tip => exact Fintype.card_empty
  | fork l r ihl ihr =>
    change Fintype.card (Sig2 l ⊕ (Sig2 r ⊕ Unit)) = internalCount l + internalCount r + 1
    rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_unit, ihl, ihr]
    omega

theorem card_sig3 (t : Tree) : Fintype.card (Sig3 t) = tripleCount t := by
  induction t with
  | tip => exact Fintype.card_empty
  | fork l r ihl ihr =>
    change Fintype.card (Sig3 l ⊕ (Sig3 r ⊕ (Sig2 l ⊕ Sig2 r))) =
      tripleCount l + tripleCount r + internalCount l + internalCount r
    rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_sum, ihl, ihr, card_sig2, card_sig2]
    omega

theorem card_sig4 (t : Tree) : Fintype.card (Sig4 t) = quartetCount t := by
  induction t with
  | tip => exact Fintype.card_empty
  | fork l r ihl ihr =>
    change Fintype.card (Sig4 l ⊕ (Sig4 r ⊕ (Sig3 l ⊕ (Sig3 r ⊕ (Sig2 l × Sig2 r))))) =
      quartetCount l + quartetCount r + tripleCount l + tripleCount r +
        internalCount l * internalCount r
    rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_sum, Fintype.card_sum,
      Fintype.card_prod, ihl, ihr, card_sig3, card_sig3, card_sig2, card_sig2]
    omega

theorem choose_two_succ (n : ℕ) : (n + 1).choose 2 = n.choose 2 + n := by
  simpa [Nat.add_comm] using Nat.choose_succ_succ n 1

theorem choose_two_add (a b : ℕ) :
    (a + b).choose 2 = a.choose 2 + b.choose 2 + a * b := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.add_succ, choose_two_succ, ih, choose_two_succ]
    ring

theorem depthSumAt_succ (t : Tree) (d : ℕ) :
    depthSumAt t (d + 1) = depthSumAt t d + internalCount t := by
  induction t generalizing d with
  | tip => simp [depthSumAt, internalCount]
  | fork l r ihl ihr =>
    simp only [depthSumAt, internalCount]
    rw [ihl (d + 1), ihr (d + 1)]
    omega

theorem depthPairsAt_succ (t : Tree) (d : ℕ) :
    depthPairsAt t (d + 1) = depthPairsAt t d + depthSumAt t d := by
  induction t generalizing d with
  | tip => simp [depthPairsAt, depthSumAt]
  | fork l r ihl ihr =>
    simp only [depthPairsAt, depthSumAt]
    rw [choose_two_succ, ihl (d + 1), ihr (d + 1)]
    omega

theorem depthSum_fork (l r : Tree) :
    depthSum (.fork l r) = depthSum l + depthSum r + internalCount l + internalCount r := by
  simp only [depthSum, depthSumAt, zero_add]
  rw [show 1 = 0 + 1 by omega, depthSumAt_succ, depthSumAt_succ]
  omega

theorem depthPairs_fork (l r : Tree) :
    depthPairs (.fork l r) = depthPairs l + depthPairs r + depthSum l + depthSum r := by
  simp only [depthPairs, depthSum, depthPairsAt, Nat.choose_zero_succ, zero_add]
  rw [show 1 = 0 + 1 by omega, depthPairsAt_succ, depthPairsAt_succ]
  omega

theorem tripleCount_eq_depthSum (t : Tree) : tripleCount t = depthSum t := by
  induction t with
  | tip => rfl
  | fork l r ihl ihr => rw [tripleCount, depthSum_fork, ihl, ihr]

/-- Theorem 2: subtraction-free form of the exact depth formula. -/
theorem quartet_depth_formula (t : Tree) :
    Fintype.card (Sig4 t) + depthSum t = (internalCount t).choose 2 + depthPairs t := by
  rw [card_sig4]
  induction t with
  | tip => simp [quartetCount, internalCount, depthSum, depthPairs, depthSumAt, depthPairsAt]
  | fork l r ihl ihr =>
    rw [quartetCount, internalCount, depthSum_fork, depthPairs_fork,
      choose_two_succ, choose_two_add, tripleCount_eq_depthSum, tripleCount_eq_depthSum]
    omega

@[simp] theorem prune_empty (t : Tree) : prune (emptyChoice t) = .zero := by
  induction t with
  | tip => rfl
  | fork l r ihl ihr => simp [emptyChoice, prune, ihl, ihr, merge]

@[simp] theorem prune_one (t : Tree) : prune (oneChoice t) = .one := by
  induction t with
  | tip => rfl
  | fork l r ihl ihr => simp [oneChoice, prune, ihl, merge]

theorem merge_size {l r : Tree} (a : Profile l) (b : Profile r) :
    profileSize (merge a b) = min (profileSize a + profileSize b) 5 := by
  cases a <;> cases b <;> rfl

theorem prune_size {t : Tree} (c : Choice t) :
    profileSize (prune c) = min (selectedSize c) 5 := by
  induction t with
  | tip => cases c <;> rfl
  | fork l r ihl ihr =>
    rcases c with ⟨a, b⟩
    change profileSize (merge (prune a) (prune b)) = min (selectedSize a + selectedSize b) 5
    rw [merge_size, ihl, ihr]
    omega

theorem sig2_realized (t : Tree) (s : Sig2 t) : ∃ c : Choice t, prune c = .two s := by
  induction t with
  | tip => exact Empty.elim s
  | fork l r ihl ihr =>
    rcases s with s | s
    · obtain ⟨c, hc⟩ := ihl s
      exact ⟨(c, emptyChoice r), by simp [prune, hc, merge]⟩
    · rcases s with s | s
      · obtain ⟨c, hc⟩ := ihr s
        exact ⟨(emptyChoice l, c), by simp [prune, hc, merge]⟩
      · cases s
        exact ⟨(oneChoice l, oneChoice r), by simp [prune, merge]⟩

theorem sig3_realized (t : Tree) (s : Sig3 t) : ∃ c : Choice t, prune c = .three s := by
  induction t with
  | tip => exact Empty.elim s
  | fork l r ihl ihr =>
    rcases s with s | s
    · obtain ⟨c, hc⟩ := ihl s
      exact ⟨(c, emptyChoice r), by simp [prune, hc, merge]⟩
    · rcases s with s | s
      · obtain ⟨c, hc⟩ := ihr s
        exact ⟨(emptyChoice l, c), by simp [prune, hc, merge]⟩
      · rcases s with s | s
        · obtain ⟨c, hc⟩ := sig2_realized l s
          exact ⟨(c, oneChoice r), by simp [prune, hc, merge]⟩
        · obtain ⟨c, hc⟩ := sig2_realized r s
          exact ⟨(oneChoice l, c), by simp [prune, hc, merge]⟩

theorem sig4_realized (t : Tree) (s : Sig4 t) : ∃ c : Choice t, prune c = .four s := by
  induction t with
  | tip => exact Empty.elim s
  | fork l r ihl ihr =>
    rcases s with s | s
    · obtain ⟨c, hc⟩ := ihl s
      exact ⟨(c, emptyChoice r), by simp [prune, hc, merge]⟩
    · rcases s with s | s
      · obtain ⟨c, hc⟩ := ihr s
        exact ⟨(emptyChoice l, c), by simp [prune, hc, merge]⟩
      · rcases s with s | s
        · obtain ⟨c, hc⟩ := sig3_realized l s
          exact ⟨(c, oneChoice r), by simp [prune, hc, merge]⟩
        · rcases s with s | s
          · obtain ⟨c, hc⟩ := sig3_realized r s
            exact ⟨(oneChoice l, c), by simp [prune, hc, merge]⟩
          · obtain ⟨a, ha⟩ := sig2_realized l s.1
            obtain ⟨b, hb⟩ := sig2_realized r s.2
            exact ⟨(a, b), by simp [prune, ha, hb, merge]⟩

/-- Theorem 1(a): every signature has an actual four-leaf selection. -/
theorem quartet_realization (t : Tree) (s : Sig4 t) :
    ∃ c : Choice t, selectedSize c = 4 ∧ prune c = .four s := by
  obtain ⟨c, hc⟩ := sig4_realized t s
  refine ⟨c, ?_, hc⟩
  have h := prune_size c
  rw [hc] at h
  simp only [profileSize] at h
  omega

/-- Theorem 1(b): every four-leaf selection has a signature. -/
theorem quartet_classification {t : Tree} (c : Choice t) (hc : selectedSize c = 4) :
    ∃ s : Sig4 t, prune c = .four s := by
  have h := prune_size c
  rw [hc] at h
  cases hp : prune c with
  | zero => simp [hp, profileSize] at h
  | one => simp [hp, profileSize] at h
  | two s => simp [hp, profileSize] at h
  | three s => simp [hp, profileSize] at h
  | four s => exact ⟨s, rfl⟩
  | many => simp [hp, profileSize] at h

/-- Theorem 3: the root-decomposition count used by the linear-time DP. -/
theorem quartet_recursion (l r : Tree) :
    Fintype.card (Sig4 (.fork l r)) = Fintype.card (Sig4 l) + Fintype.card (Sig4 r) +
      Fintype.card (Sig3 l) + Fintype.card (Sig3 r) +
      Fintype.card (Sig2 l) * Fintype.card (Sig2 r) := by
  simp only [card_sig4, card_sig3, card_sig2, quartetCount]

theorem choose_three_succ (n : ℕ) : (n + 1).choose 3 = n.choose 3 + n.choose 2 := by
  simpa [Nat.add_comm] using Nat.choose_succ_succ n 2

theorem choose_three_add (a b : ℕ) :
    (a + b).choose 3 = a.choose 3 + b.choose 3 + a.choose 2 * b + a * b.choose 2 := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.add_succ, choose_three_succ, ih, choose_two_add,
      choose_three_succ, choose_two_succ]
    ring

theorem triple_bound (t : Tree) : tripleCount t ≤ (internalCount t).choose 2 := by
  induction t with
  | tip => simp [tripleCount, internalCount]
  | fork l r ihl ihr =>
    rw [tripleCount, internalCount, choose_two_succ, choose_two_add]
    omega

/-- Theorem 4(a): the sharp shape-independent upper bound. -/
theorem quartet_upper_bound (t : Tree) :
    Fintype.card (Sig4 t) ≤ (internalCount t).choose 3 := by
  rw [card_sig4]
  induction t with
  | tip => simp [quartetCount, internalCount]
  | fork l r ihl ihr =>
    have hl := triple_bound l
    have hr := triple_bound r
    rw [quartetCount, internalCount, choose_three_succ, choose_three_add, choose_two_add]
    omega

theorem caterpillar_internal (n : ℕ) : internalCount (caterpillar n) = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [caterpillar, internalCount, ih]

theorem caterpillar_triples (n : ℕ) : tripleCount (caterpillar n) = n.choose 2 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [caterpillar, tripleCount, internalCount, caterpillar_internal, ih,
      choose_two_succ]

/-- Theorem 4(b): caterpillars attain the upper bound at every order. -/
theorem caterpillar_quartets (n : ℕ) : Fintype.card (Sig4 (caterpillar n)) = n.choose 3 := by
  rw [card_sig4]
  induction n with
  | zero => rfl
  | succ n ih => simp [caterpillar, quartetCount, tripleCount, internalCount,
      caterpillar_triples, ih, choose_three_succ]

/-- Theorem 5: the finite product identity used for class multiplicities and
per-site canonical pattern aggregation. -/
theorem four_slot_product {α β γ δ : Type*} (A : Finset α) (B : Finset β)
    (C : Finset γ) (D : Finset δ) (f : α → ℕ) (g : β → ℕ)
    (h : γ → ℕ) (k : δ → ℕ) :
    ((∑ a ∈ A, f a) * (∑ b ∈ B, g b)) * ((∑ c ∈ C, h c) * (∑ d ∈ D, k d)) =
      ∑ a ∈ A, ∑ b ∈ B, ∑ c ∈ C, ∑ d ∈ D, (f a * g b) * (h c * k d) := by
  rw [Finset.sum_mul_sum A B f g, Finset.sum_mul_sum C D h k]
  rw [Finset.sum_mul]
  simp_rw [Finset.sum_mul, Finset.mul_sum]

end QuartetSignatures
