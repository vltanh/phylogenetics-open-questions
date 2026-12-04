import ScotlandNoise.Defs

namespace ScotlandNoise

theorem quartet_table :
    ∀ (v : Fin 4 → Bool) (q : Fin 3),
      (localMessage v q).state = (localMessage v 0).state ∧
      (localMessage v q).cost = baseCost v - vote v q := by
  decide

theorem eval_quartet {ι : Type*} (χ : (ι × Fin 4) → Bool)
    (i : ι) (q : Fin 3) :
    eval χ (quartet i q) = localMessage (fun k => χ (i, k)) q := by
  fin_cases q <;> rfl

theorem eval_graft {α β : Type*} (χ : β → Bool) (q : α → Tree β)
    (B : Tree α) :
    eval χ (graft q B) = evalMessages (fun i => eval χ (q i)) B := by
  induction B with
  | leaf i => rfl
  | fork l r hl hr =>
      simpa only [graft, eval, evalMessages] using congrArg₂ mergeMessage hl hr

theorem state_invariant {α : Type*} (B : Tree α) (a b : α → Message)
    (h : ∀ i, (a i).state = (b i).state) :
    (evalMessages a B).state = (evalMessages b B).state := by
  induction B with
  | leaf i => exact h i
  | fork l r hl hr =>
      simp only [evalMessages, mergeMessage, hl, hr]

theorem cost_shift {α : Type*} (B : Tree α) (a b : α → Message)
    (h : ∀ i, (a i).state = (b i).state) :
    (evalMessages a B).cost = (evalMessages b B).cost +
      leafSum (fun i => (a i).cost - (b i).cost) B := by
  induction B with
  | leaf i => simp [evalMessages, leafSum]
  | fork l r hl hr =>
      have hsl := state_invariant l a b h
      have hsr := state_invariant r a b h
      simp only [evalMessages, mergeMessage, leafSum, hsl, hsr, hl, hr]
      ring

theorem leafSum_congr {α : Type*} (B : Tree α) {f g : α → ℤ}
    (h : ∀ i, f i = g i) : leafSum f B = leafSum g B := by
  induction B with
  | leaf i => exact h i
  | fork l r hl hr => simp only [leafSum, hl, hr]

theorem leafSum_zero {α : Type*} (B : Tree α) : leafSum (fun _ => 0) B = 0 := by
  induction B with
  | leaf i => rfl
  | fork l r hl hr => simp only [leafSum, hl, hr, add_zero]

theorem leafSum_single {α : Type*} [DecidableEq α]
    (B : Tree α) (i : α) (d : ℤ) :
    leafSum (fun j => if j = i then d else 0) B = (occurrences i B : ℤ) * d := by
  induction B with
  | leaf j => by_cases h : j = i <;> simp [leafSum, occurrences, h]
  | fork l r hl hr => simp [leafSum, occurrences, hl, hr, add_mul]

theorem sum_leafSum {α κ : Type*} [Fintype κ]
    (B : Tree α) (f : κ → α → ℤ) :
    (∑ k, leafSum (f k) B) = leafSum (fun i => ∑ k, f k i) B := by
  induction B with
  | leaf i => rfl
  | fork l r hl hr => simp only [leafSum, Finset.sum_add_distrib, hl, hr]

theorem leafSum_nonneg {α : Type*} (B : Tree α) (f : α → ℤ)
    (h : ∀ i, 0 ≤ f i) : 0 ≤ leafSum f B := by
  induction B with
  | leaf i => exact h i
  | fork l r hl hr => exact add_nonneg hl hr

theorem leafSum_eq_sum_occurrences {α : Type*} [Fintype α] [DecidableEq α]
    (B : Tree α) (f : α → ℤ) :
    leafSum f B = ∑ i, (occurrences i B : ℤ) * f i := by
  induction B with
  | leaf a => simp [leafSum, occurrences]
  | fork l r hl hr =>
      simp only [leafSum, occurrences, Nat.cast_add, add_mul,
        Finset.sum_add_distrib, hl, hr]

theorem leafSum_mono {α : Type*} (B : Tree α) {f g : α → ℤ}
    (h : ∀ i, f i ≤ g i) : leafSum f B ≤ leafSum g B := by
  induction B with
  | leaf i => exact h i
  | fork l r hl hr => exact add_le_add hl hr

theorem leafSum_eq_sum {α : Type*} [Fintype α] [DecidableEq α]
    (B : Tree α) (f : α → ℤ) (hB : ∀ i, occurrences i B = 1) :
    leafSum f B = ∑ i, f i := by
  rw [leafSum_eq_sum_occurrences]
  simp only [hB, Nat.cast_one, one_mul]

theorem leaves_quartet {ι : Type*} (i : ι) (q : Fin 3) :
    leaves (quartet i q) = leaves (quartet i 0) := by
  fin_cases q <;> simp [quartet, leaves, ← Multiset.singleton_add, add_comm, add_left_comm, add_assoc]

theorem family_same_leaves {ι : Type*} (B : Tree ι) (σ : ι → Fin 3) :
    leaves (familyTree B σ) = leaves (trueTree B) := by
  induction B with
  | leaf i => exact leaves_quartet i (σ i)
  | fork l r hl hr =>
      simpa only [familyTree, trueTree, graft, leaves] using congrArg₂ (· + ·) hl hr

theorem family_cost_difference {ι κ : Type*} [Fintype κ]
    (B : Tree ι) (D : κ → (ι × Fin 4) → Bool) (σ : ι → Fin 3) :
    score (familyTree B σ) D = score (trueTree B) D +
      leafSum (fun i => votes D i 0 - votes D i (σ i)) B := by
  have hsite : ∀ j,
      (eval (D j) (familyTree B σ)).cost =
        (eval (D j) (trueTree B)).cost +
        leafSum (fun i => vote (fun k => D j (i, k)) 0 -
          vote (fun k => D j (i, k)) (σ i)) B := by
    intro j
    simp only [familyTree, trueTree, eval_graft, eval_quartet]
    have hstate : ∀ i,
        (localMessage (fun k => D j (i, k)) (σ i)).state =
          (localMessage (fun k => D j (i, k)) 0).state :=
      fun i => (quartet_table _ _).1
    rw [cost_shift B _ _ hstate]
    congr 1
    apply leafSum_congr
    intro i
    rw [(quartet_table _ (σ i)).2, (quartet_table _ 0).2]
    ring
  unfold score
  simp_rw [hsite]
  rw [Finset.sum_add_distrib, sum_leafSum]
  congr 1
  apply leafSum_congr
  intro i
  simp only [votes, Finset.sum_sub_distrib]

theorem single_change {ι κ : Type*} [DecidableEq ι] [Fintype κ]
    (B : Tree ι) (D : κ → (ι × Fin 4) → Bool) (i : ι) (q : Fin 3)
    (hi : occurrences i B = 1) :
    score (familyTree B (Function.update (fun _ => 0) i q)) D =
      score (trueTree B) D + votes D i 0 - votes D i q := by
  rw [family_cost_difference]
  have hs : leafSum (fun j => votes D j 0 -
      votes D j (Function.update (fun _ => (0 : Fin 3)) i q j)) B =
      leafSum (fun j => if j = i then votes D i 0 - votes D i q else 0) B := by
    apply leafSum_congr
    intro j
    by_cases h : j = i
    · subst j; simp
    · simp [Function.update_of_ne h, h]
  rw [hs, leafSum_single, hi]
  simp only [Nat.cast_one, one_mul]
  ring

theorem family_optimal_iff {ι κ : Type*} [DecidableEq ι] [Fintype κ]
    (B : Tree ι) (D : κ → (ι × Fin 4) → Bool)
    (hB : ∀ i, occurrences i B = 1) :
    IsFamilyMP B D ↔ ∀ i q, votes D i q ≤ votes D i 0 := by
  constructor
  · intro h i q
    have hc := h (Function.update (fun _ => 0) i q)
    rw [single_change B D i q (hB i)] at hc
    omega
  · intro h σ
    rw [family_cost_difference]
    have hn := leafSum_nonneg B (fun i => votes D i 0 - votes D i (σ i))
      (fun i => sub_nonneg.mpr (h i (σ i)))
    omega

theorem mp_implies_family {ι κ : Type*} [Fintype κ]
    (B : Tree ι) (D : κ → (ι × Fin 4) → Bool)
    (h : IsMP (trueTree B) D) : IsFamilyMP B D := by
  intro σ
  exact h _ (family_same_leaves B σ)

theorem bestChoice_max (v : Fin 3 → ℤ) (q : Fin 3) :
    v q ≤ v (bestChoice (v 0) (v 1) (v 2)) := by
  unfold bestChoice
  split_ifs with h0 h1
  · fin_cases q <;> simp_all
  · fin_cases q <;> simp_all <;> omega
  · fin_cases q <;> simp_all <;> omega

theorem observed_repair_optimal {ι κ : Type*} [Fintype κ]
    (B : Tree ι) (D : κ → (ι × Fin 4) → Bool) (σ : ι → Fin 3) :
    score (familyTree B (observedRepair D)) D ≤ score (familyTree B σ) D := by
  rw [family_cost_difference, family_cost_difference]
  apply add_le_add_right
  apply leafSum_mono
  intro i
  have hm := bestChoice_max (votes D i) (σ i)
  change votes D i 0 - votes D i (bestChoice (votes D i 0) (votes D i 1) (votes D i 2)) ≤ _
  omega

end ScotlandNoise
