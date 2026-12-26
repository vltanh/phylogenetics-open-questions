module

public import HDPermutation.Dynamic

@[expose] public section

noncomputable section

open scoped Classical

namespace HDPermutation

open scoped BigOperators

/- BEGIN CHALLENGE DEFINITIONS -/

/-- Actual ordered lists of distinct labels, formed by disjoint first-label choices. -/
def labelOrders {L : Type*} [DecidableEq L] : ℕ → Finset L → Finset (List L)
  | 0, _ => {[]}
  | n + 1, A => A.biUnion fun a => (labelOrders n (A.erase a)).image (List.cons a)

/-- Value of the terminal statistic on one literal ordered list; forbidden
stratum choices contribute zero. Fuel counts down from the requested length. -/
def orderValue {L C Q : Type*} (typeOf : L → C) (next : Q → C → Q)
    (gate : ℕ → C → Bool) (accept : Q → ℕ) : ℕ → Q → List L → ℕ
  | _, q, [] => accept q
  | n, q, a :: xs => if gate n (typeOf a) then
      orderValue typeOf next gate accept (n - 1) (next q (typeOf a)) xs else 0

def allowedOrder {L C : Type*} (typeOf : L → C)
    (gate : ℕ → C → Bool) : ℕ → List L → Bool
  | _, [] => true
  | n, a :: xs => gate n (typeOf a) && allowedOrder typeOf gate (n - 1) xs

def finishOrder {L C Q : Type*} (typeOf : L → C) (next : Q → C → Q)
    (q : Q) (xs : List L) : Q :=
  xs.foldl (fun q a => next q (typeOf a)) q

/-- The first consumed position has class `schedule (n-1)`, then `schedule (n-2)`.
Thus any fixed left-to-right stratum pattern is represented by reversing it. -/
def scheduleGate {S : Type*} [DecidableEq S] (schedule : ℕ → S)
    (fuel : ℕ) (s : S) : Bool := decide (s = schedule (fuel - 1))

def scheduleMultiplicity {S : Type*} [DecidableEq S] (schedule : ℕ → S)
    (n : ℕ) (s : S) : ℕ :=
  ((Finset.range n).filter (fun i => schedule i = s)).card

/- END CHALLENGE DEFINITIONS -/

@[simp] theorem mem_labelOrders_cons {L : Type*} [DecidableEq L]
    (n : ℕ) (A : Finset L) (a : L) (xs : List L) :
    a :: xs ∈ labelOrders (n + 1) A ↔
      a ∈ A ∧ xs ∈ labelOrders n (A.erase a) := by
  simp [labelOrders]

/-- Membership is characterized independently by list length, distinctness,
and containment in the available input labels. -/
theorem mem_labelOrders_iff {L : Type*} [DecidableEq L]
    (n : ℕ) (A : Finset L) (xs : List L) :
    xs ∈ labelOrders n A ↔
      xs.length = n ∧ xs.Nodup ∧ ∀ a ∈ xs, a ∈ A := by
  induction n generalizing A xs with
  | zero =>
      cases xs <;> simp [labelOrders]
  | succ n ih =>
      cases xs with
      | nil => simp [labelOrders]
      | cons a xs =>
          rw [mem_labelOrders_cons, ih]
          simp only [List.length_cons, Nat.add_right_cancel_iff,
            List.nodup_cons, List.mem_cons, Finset.mem_erase]
          constructor
          · rintro ⟨ha, hlen, hdup, hmem⟩
            refine ⟨hlen, ⟨?_, hdup⟩, ?_⟩
            · intro hx
              exact (hmem a hx).1 rfl
            · intro b hb
              rcases hb with rfl | hb
              · exact ha
              · exact (hmem b hb).2
          · rintro ⟨hlen, ⟨ha, hdup⟩, hmem⟩
            refine ⟨hmem a (Or.inl rfl), hlen, hdup, ?_⟩
            intro b hb
            refine ⟨?_, hmem b (Or.inr hb)⟩
            intro hba
            exact ha (hba ▸ hb)

/-- At full fuel the sample space is exactly all permutations of the input labels. -/
theorem mem_labelOrders_full_iff {L : Type*} [DecidableEq L]
    (A : Finset L) (xs : List L) :
    xs ∈ labelOrders A.card A ↔ xs.Perm A.toList := by
  rw [mem_labelOrders_iff]
  constructor
  · rintro ⟨hlen, hdup, hmem⟩
    have hsub : xs.toFinset ⊆ A := by
      intro a ha
      exact hmem a (List.mem_toFinset.mp ha)
    have heq : xs.toFinset = A :=
      Finset.eq_of_subset_of_card_le hsub (by
        rw [List.toFinset_card_of_nodup hdup, hlen])
    exact List.perm_of_nodup_nodup_toFinset_eq hdup A.nodup_toList (by simpa using heq)
  · intro hperm
    refine ⟨?_, hperm.nodup_iff.mpr A.nodup_toList, ?_⟩
    · simpa using hperm.length_eq
    · intro a ha
      exact Finset.mem_toList.mp (hperm.subset ha)

theorem labelOrders_full_eq_permutations {L : Type*} [DecidableEq L]
    (A : Finset L) :
    labelOrders A.card A = A.toList.permutations.toFinset := by
  ext xs
  simp [mem_labelOrders_full_iff, List.mem_permutations]

theorem orderValue_spec {L C Q : Type*}
    (typeOf : L → C) (next : Q → C → Q) (gate : ℕ → C → Bool)
    (accept : Q → ℕ) (fuel : ℕ) (q : Q) (xs : List L) :
    orderValue typeOf next gate accept fuel q xs =
      if allowedOrder typeOf gate fuel xs then
        accept (finishOrder typeOf next q xs) else 0 := by
  induction xs generalizing fuel q with
  | nil => simp [orderValue, allowedOrder, finishOrder]
  | cons a xs ih =>
      by_cases hg : gate fuel (typeOf a) = true
      · simp [orderValue, allowedOrder, finishOrder, hg, ih]
      · simp [orderValue, allowedOrder, hg]

/-- The recursive labelled count is the sum over actual distinct ordered lists.
No equivalence with a permutation sum is assumed as a hypothesis. -/
theorem labelled_eq_sum_orders {L C Q : Type*} [DecidableEq L]
    (typeOf : L → C) (next : Q → C → Q) (gate : ℕ → C → Bool)
    (accept : Q → ℕ) (fuel : ℕ) (A : Finset L) (q : Q) :
    labelledCount typeOf next gate accept fuel A q =
      ∑ xs ∈ labelOrders fuel A, orderValue typeOf next gate accept fuel q xs := by
  induction fuel generalizing A q with
  | zero => simp [labelledCount, labelOrders, orderValue]
  | succ n ih =>
      have hdisj : Set.PairwiseDisjoint (↑A)
          (fun a => (labelOrders n (A.erase a)).image (List.cons a)) := by
        intro a ha b hb hab
        apply Finset.disjoint_left.mpr
        intro xs hxa hxb
        obtain ⟨as, _, rfl⟩ := Finset.mem_image.mp hxa
        obtain ⟨bs, _, heq⟩ := Finset.mem_image.mp hxb
        exact hab (List.cons.inj heq).1.symm
      rw [labelledCount, labelOrders, Finset.sum_biUnion hdisj]
      apply Finset.sum_congr rfl
      intro a ha
      rw [Finset.sum_image (fun xs _ ys _ h => (List.cons.inj h).2)]
      by_cases hg : gate (n + 1) (typeOf a) = true
      · simpa [orderValue, hg] using ih (A.erase a) (next q (typeOf a))
      · simp [orderValue, hg]

/-- Full exact correspondence with the standard list-permutation sample space
and the literal folded state statistic. -/
theorem grouped_eq_sum_permutations {L C Q : Type*}
    [DecidableEq L] [Fintype C] [DecidableEq C]
    (typeOf : L → C) (next : Q → C → Q) (gate : ℕ → C → Bool)
    (accept : Q → ℕ) (A : Finset L) (q : Q) :
    groupedCount next gate accept A.card (multiplicity typeOf A) q =
      ∑ xs ∈ A.toList.permutations.toFinset,
        if allowedOrder typeOf gate A.card xs then
          accept (finishOrder typeOf next q xs) else 0 := by
  rw [grouped_correct, labelled_eq_sum_orders, labelOrders_full_eq_permutations]
  apply Finset.sum_congr rfl
  intro xs _
  exact orderValue_spec typeOf next gate accept A.card q xs

/-- The terminal column-state fold agrees row by row with the actual word
obtained by reading the supplied ordered column labels. -/
theorem finishOrder_column_apply {L R : Type*}
    (columnOf : L → R → Letter) (q : R → Memory) (xs : List L) (r : R) :
    finishOrder columnOf columnStep q xs r =
      run (q r) (xs.map (fun a => columnOf a r)) := by
  induction xs generalizing q with
  | nil => rfl
  | cons a xs ih =>
      simpa [finishOrder, run, columnStep] using ih (columnStep q (columnOf a))

/-- Literal gapped motif semantics on every actual ordered row. -/
theorem permuted_row_spec {L R : Type*}
    (columnOf : L → R → Letter) (xs : List L) (r : R) :
    finishOrder columnOf columnStep (fun _ => .clear) xs r = .seen ↔
      HasHD (degap (xs.map (fun a => columnOf a r))) := by
  rw [finishOrder_column_apply]
  exact automaton_correct (xs.map (fun a => columnOf a r))

theorem scheduleMultiplicity_succ {S : Type*} [DecidableEq S]
    (schedule : ℕ → S) (n : ℕ) (s : S) :
    scheduleMultiplicity schedule (n + 1) s =
      if s = schedule n then scheduleMultiplicity schedule n s + 1
      else scheduleMultiplicity schedule n s := by
  by_cases hs : s = schedule n
  · subst s
    simp [scheduleMultiplicity, Finset.range_add_one, Finset.filter_insert]
  · have hs' : schedule n ≠ s := Ne.symm hs
    simp [scheduleMultiplicity, Finset.range_add_one, Finset.filter_insert, hs, hs']

theorem decrement_scheduleMultiplicity {S : Type*} [DecidableEq S]
    (schedule : ℕ → S) (n : ℕ) :
    decrement (scheduleMultiplicity schedule (n + 1)) (schedule n) =
      scheduleMultiplicity schedule n := by
  funext s
  by_cases hs : s = schedule n <;>
    simp [decrement, scheduleMultiplicity_succ, hs]

theorem factorial_product_schedule_succ {S : Type*} [Fintype S] [DecidableEq S]
    (schedule : ℕ → S) (n : ℕ) :
    (∏ s, (scheduleMultiplicity schedule (n + 1) s).factorial) =
      (scheduleMultiplicity schedule n (schedule n) + 1) *
        ∏ s, (scheduleMultiplicity schedule n s).factorial := by
  calc
    (∏ s, (scheduleMultiplicity schedule (n + 1) s).factorial) =
        ∏ s, (if s = schedule n then
          scheduleMultiplicity schedule n (schedule n) + 1 else 1) *
            (scheduleMultiplicity schedule n s).factorial := by
      apply Finset.prod_congr rfl
      intro s _
      by_cases hs : s = schedule n
      · subst s
        simp [scheduleMultiplicity_succ, Nat.factorial_succ]
      · simp [scheduleMultiplicity_succ, hs]
    _ = (scheduleMultiplicity schedule n (schedule n) + 1) *
        ∏ s, (scheduleMultiplicity schedule n s).factorial := by
      rw [Finset.prod_mul_distrib, Fintype.prod_ite_eq']

/-- A fixed stratum schedule has the product of stratum factorials as its
labelled denominator, independently of the automaton state transitions. -/
theorem grouped_schedule_total {S Q : Type*} [Fintype S] [DecidableEq S]
    (next : Q → S → Q) (schedule : ℕ → S) (n : ℕ) (q : Q) :
    groupedCount next (scheduleGate schedule) (fun _ => 1) n
      (scheduleMultiplicity schedule n) q =
        ∏ s, (scheduleMultiplicity schedule n s).factorial := by
  induction n generalizing q with
  | zero => simp [groupedCount, scheduleMultiplicity]
  | succ n ih =>
      rw [groupedCount]
      simp only [scheduleGate, Nat.add_sub_cancel, decide_eq_true_eq,
        Fintype.sum_ite_eq']
      rw [decrement_scheduleMultiplicity, ih, scheduleMultiplicity_succ]
      simpa using (factorial_product_schedule_succ schedule n).symm

/-- Terminal count one forgets automaton states, allowing grouping by strata
even when the original column type contains more information. -/
theorem labelled_total_retype {L C S Q : Type*} [DecidableEq L]
    (typeOf : L → C) (classOf : C → S) (next : Q → C → Q)
    (gate : ℕ → S → Bool) (n : ℕ) (A : Finset L) (q : Q) :
    labelledCount typeOf next (fun k c => gate k (classOf c)) (fun _ => 1) n A q =
      labelledCount (fun a => classOf (typeOf a)) (fun (_ : Unit) (_ : S) => ())
        gate (fun _ => 1) n A () := by
  induction n generalizing A q with
  | zero => rfl
  | succ n ih =>
      simp only [labelledCount]
      apply Finset.sum_congr rfl
      intro a ha
      by_cases hg : gate (n + 1) (classOf (typeOf a)) = true
      · simpa [hg] using ih (A.erase a) (next q (typeOf a))
      · simp [hg]

theorem labelled_stratified_total {L C S Q : Type*}
    [DecidableEq L] [Fintype S] [DecidableEq S]
    (typeOf : L → C) (classOf : C → S) (next : Q → C → Q)
    (schedule : ℕ → S) (n : ℕ) (A : Finset L) (q : Q)
    (hcounts : multiplicity (fun a => classOf (typeOf a)) A =
      scheduleMultiplicity schedule n) :
    labelledCount typeOf next
      (fun k c => scheduleGate schedule k (classOf c)) (fun _ => 1) n A q =
        ∏ s, (multiplicity (fun a => classOf (typeOf a)) A s).factorial := by
  rw [labelled_total_retype]
  rw [← grouped_correct (fun a => classOf (typeOf a))
    (fun (_ : Unit) (_ : S) => ()) (scheduleGate schedule) (fun _ => 1) n A ()]
  simpa only [hcounts] using
    grouped_schedule_total (fun (_ : Unit) (_ : S) => ()) schedule n ()

theorem grouped_stratified_total {L C S Q : Type*}
    [DecidableEq L] [Fintype C] [DecidableEq C] [Fintype S] [DecidableEq S]
    (typeOf : L → C) (classOf : C → S) (next : Q → C → Q)
    (schedule : ℕ → S) (A : Finset L) (q : Q)
    (hcounts : multiplicity (fun a => classOf (typeOf a)) A =
      scheduleMultiplicity schedule A.card) :
    groupedCount next (fun k c => scheduleGate schedule k (classOf c)) (fun _ => 1)
      A.card (multiplicity typeOf A) q =
        ∏ s, (multiplicity (fun a => classOf (typeOf a)) A s).factorial := by
  rw [grouped_correct]
  exact labelled_stratified_total typeOf classOf next schedule A.card A q hcounts

/-- The factorial denominator counts precisely the permitted actual list
permutations; duplicate column contents never identify distinct labels. -/
theorem stratified_permutations_card {L C S : Type*}
    [DecidableEq L] [Fintype S] [DecidableEq S]
    (typeOf : L → C) (classOf : C → S) (schedule : ℕ → S) (A : Finset L)
    (hcounts : multiplicity (fun a => classOf (typeOf a)) A =
      scheduleMultiplicity schedule A.card) :
    (A.toList.permutations.toFinset.filter fun xs =>
      allowedOrder typeOf (fun k c => scheduleGate schedule k (classOf c)) A.card xs).card =
        ∏ s, (multiplicity (fun a => classOf (typeOf a)) A s).factorial := by
  have h := labelled_stratified_total typeOf classOf
    (fun (_ : Unit) (_ : C) => ()) schedule A.card A () hcounts
  rw [labelled_eq_sum_orders, labelOrders_full_eq_permutations] at h
  simpa [orderValue_spec] using h

end HDPermutation
