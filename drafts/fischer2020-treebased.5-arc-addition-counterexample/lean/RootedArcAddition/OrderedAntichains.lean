import RootedArcAddition.Defs

/-!
Theorem 2's universal ordered-antichain obstruction, including the actual
reachability formula for insertion of one directed edge. Subdivision is
represented by equality of reachability on the original certificate vertices.
-/

namespace RootedArcAddition

theorem reach_mono {V : Type*} {E F : V → V → Prop}
    (h : ∀ ⦃u v⦄, E u v → F u v) {u v : V} (p : Reach E u v) : Reach F u v := by
  induction p with
  | refl => exact .refl
  | tail p e ih => exact ih.tail (h e)

/-- A walk in the graph with one new arc either uses no new arc or has
an old prefix to its tail and an old suffix from its head. -/
theorem reach_add_arc_iff {V : Type*} (E : V → V → Prop) (s t u v : V) :
    Reach (AddArc E s t) u v ↔ Inserted (Reach E) s t u v := by
  constructor
  · intro p
    induction p with
    | refl => exact Or.inl .refl
    | @tail b c p e ih =>
      rcases e with e | ⟨hb, hc⟩
      · rcases ih with h | ⟨hus, htb⟩
        · exact Or.inl (h.tail e)
        · exact Or.inr ⟨hus, htb.tail e⟩
      · subst b
        subst c
        rcases ih with hus | ⟨hus, _⟩
        · exact Or.inr ⟨hus, .refl⟩
        · exact Or.inr ⟨hus, .refl⟩
  · intro p
    rcases p with h | ⟨hus, htv⟩
    · exact reach_mono (F := AddArc E s t) (fun {_ _} h => Or.inl h) h
    · have hprefix : Reach (AddArc E s t) u s :=
        reach_mono (fun {_ _} h => Or.inl h) hus
      have suffix : Reach (AddArc E s t) t v :=
        reach_mono (fun {_ _} h => Or.inl h) htv
      exact (hprefix.tail (Or.inr ⟨rfl, rfl⟩)).trans suffix

/-- Legality of an insertion forbids a reverse pre-insertion path. -/
theorem no_reverse_of_antisymmetric {V : Type*} (E : V → V → Prop) (s t : V)
    (hne : s ≠ t)
    (hanti : ∀ {u v}, Reach (AddArc E s t) u v →
      Reach (AddArc E s t) v u → u = v) : ¬Reach E t s := by
  intro hts
  have hst : Reach (AddArc E s t) s t :=
    Relation.ReflTransGen.single (Or.inr ⟨rfl, rfl⟩)
  exact hne (hanti hst (reach_mono (F := AddArc E s t) (fun {_ _} h => Or.inl h) hts))

/-- One legal insertion cannot destroy two antichains in strict temporal order. -/
theorem one_insertion_cannot_affect_two_ordered_sets
    {V : Type*} {R : V → V → Prop} {s t : V} {A B : Set V}
    (htrans : ∀ {u v w}, R u v → R v w → R u w)
    (hlegal : ¬R t s) (horder : Ordered R A B)
    (ha : NewComparison R (Inserted R s t) A)
    (hb : NewComparison R (Inserted R s t) B) : False := by
  rcases ha with ⟨ua, hua, va, hva, _, hnotA, hafterA⟩
  rcases hb with ⟨ub, hub, vb, hvb, _, hnotB, hafterB⟩
  have hta : R t va := (hafterA.resolve_left hnotA).2
  have hbs : R ub s := (hafterB.resolve_left hnotB).1
  exact hlegal (htrans (htrans hta (horder hva hub)) hbs)

theorem comparison_of_destroyed {V : Type*} {R R' : V → V → Prop} {A : Set V}
    (hbefore : Antichain R A) (hafter : ¬Antichain R' A) :
    NewComparison R R' A := by
  classical
  simp only [Antichain, not_forall, not_imp, not_not] at hafter
  rcases hafter with ⟨u, huA, v, hvA, hne, huv⟩
  exact ⟨u, huA, v, hvA, hne, hbefore huA hvA hne, huv⟩

/-- A finite set with at most one new member grows in cardinality by at most one. -/
theorem card_le_add_one_of_unique_new {I : Type*} [DecidableEq I]
    (S T : Finset I)
    (hnew : ∀ a ∈ T, a ∉ S → ∀ b ∈ T, b ∉ S → a = b) :
    T.card ≤ S.card + 1 := by
  classical
  by_cases hsub : T ⊆ S
  · exact le_trans (Finset.card_le_card hsub) (Nat.le_add_right _ _)
  · have hex : ∃ a, a ∈ T ∧ a ∉ S := by
      exact Finset.not_subset.mp hsub
    obtain ⟨a, haT, haS⟩ := hex
    have hsub' : T ⊆ insert a S := by
      intro b hb
      by_cases hbS : b ∈ S
      · exact Finset.mem_insert_of_mem hbS
      · have hab := hnew a haT haS b hb hbS
        subst b
        exact Finset.mem_insert_self _ _
    calc
      T.card ≤ (insert a S).card := Finset.card_le_card hsub'
      _ = S.card + 1 := Finset.card_insert_of_notMem haS

/-- Counting the first destroyed antichain gives the number-of-additions bound. -/
theorem event_count_le_steps {I : Type*} [DecidableEq I]
    (events : ℕ → Finset I) (k : ℕ) (hzero : events 0 = ∅)
    (hstep : ∀ i < k, ∀ a ∈ events (i+1), a ∉ events i →
      ∀ b ∈ events (i+1), b ∉ events i → a = b) :
    (events k).card ≤ k := by
  have bound : ∀ j, j ≤ k → (events j).card ≤ j := by
    intro j
    induction j with
    | zero => intro _; simp [hzero]
    | succ j ih =>
      intro hj
      calc
        (events (j+1)).card ≤ (events j).card + 1 :=
          card_le_add_one_of_unique_new _ _ (hstep j (by omega))
        _ ≤ j+1 := Nat.add_le_add_right (ih (by omega)) 1
  exact bound k le_rfl

/- A certificate for a legal step after subdivision. `before` and `after`
are the original-vertex reachability relations. `middle` is reachability
after the subdivision and before the new linking arc. -/
/-- The concrete subdivision-plus-insertion certificate gives the same
one-antichain-per-step conclusion. -/
theorem certified_step_unique_destroyed {V I : Type*} [LinearOrder I]
    (sets : I → Set V) {before after : V → V → Prop}
    (step : CertifiedStep sets before after)
    (ordered : ∀ i j, i < j → Ordered before (sets i) (sets j))
    {i j : I} (hi : Antichain before (sets i)) (hj : Antichain before (sets j))
    (hi' : ¬Antichain after (sets i)) (hj' : ¬Antichain after (sets j)) : i = j := by
  have middleAnti (a : I) (ha : Antichain before (sets a)) :
      Antichain step.middle (sets a) := by
    intro u hu v hv hne hm
    exact ha hu hv hne ((step.subdivision a a hu hv).mp hm)
  have newComp (a : I) (ha : Antichain before (sets a))
      (ha' : ¬Antichain after (sets a)) :
      NewComparison step.middle (Inserted step.middle step.tail step.head) (sets a) := by
    rcases comparison_of_destroyed ha ha' with ⟨u, hu, v, hv, hne, hnot, hyes⟩
    exact ⟨u, hu, v, hv, hne,
      fun hm => hnot ((step.subdivision a a hu hv).mp hm),
      (step.insertion a a hu hv).mp hyes⟩
  have no_lt (a b : I) (hab : a < b)
      (ha : Antichain before (sets a)) (hb : Antichain before (sets b))
      (ha' : ¬Antichain after (sets a)) (hb' : ¬Antichain after (sets b)) : False := by
    have middleOrder : Ordered step.middle (sets a) (sets b) := by
      intro u hu v hv
      exact (step.subdivision a b hu hv).mpr (ordered a b hab hu hv)
    exact @one_insertion_cannot_affect_two_ordered_sets V step.middle step.tail step.head
      (sets a) (sets b) step.trans step.legal middleOrder (newComp a ha ha') (newComp b hb hb')
  rcases lt_trichotomy i j with h | h | h
  · exact False.elim (no_lt i j h hi hj hi' hj')
  · exact h
  · exact False.elim (no_lt j i h hj hi hj' hi')

/-- An antichain in a union of `n` root-to-leaf chains has size at most `n`.
The map sends a vertex to any descendant labelled leaf in a support tree. -/
theorem antichain_card_le_leaf_count {V : Type*} [DecidableEq V]
    {R : V → V → Prop} (A : Finset V) {n : ℕ} (leaf : V → Fin n)
    (hchain : ∀ u ∈ A, ∀ v ∈ A, leaf u = leaf v → R u v ∨ R v u)
    (hanti : Antichain R (A : Set V)) : A.card ≤ n := by
  have hinj : Set.InjOn leaf (A : Set V) := by
    intro u hu v hv heq
    by_contra hne
    rcases hchain u hu v hv heq with huv | hvu
    · exact hanti hu hv hne huv
    · exact hanti hv hu (Ne.symm hne) hvu
  have hle : A.card ≤ (Finset.univ : Finset (Fin n)).card :=
    Finset.card_le_card_of_injOn leaf (fun _ _ => Finset.mem_univ _) hinj
  simpa using hle

/-- Universal ordered-antichain lower bound. Graph-level subdivision and
arc-insertion certificates are kept explicit, so no dynamical assumption is hidden. -/
theorem ordered_antichain_lower_bound
    {V : Type*} [DecidableEq V] {q n k : ℕ}
    (A : Fin q → Finset V) (stage : ℕ → V → V → Prop)
    (hsize : ∀ i, n < (A i).card)
    (hinitial : ∀ i, Antichain (stage 0) (A i : Set V))
    (hordered : ∀ t < k, ∀ i j, i < j →
      Ordered (stage t) (A i : Set V) (A j : Set V))
    (steps : ∀ t < k, CertifiedStep (fun i => (A i : Set V)) (stage t) (stage (t+1)))
    (leaf : V → Fin n)
    (hchain : ∀ i, ∀ u ∈ A i, ∀ v ∈ A i,
      leaf u = leaf v → stage k u v ∨ stage k v u) : q ≤ k := by
  classical
  let events : ℕ → Finset (Fin q) := fun t =>
    Finset.univ.filter (fun i => ¬Antichain (stage t) (A i : Set V))
  have hzero : events 0 = ∅ := by
    ext i
    simp [events, hinitial i]
  have hstep : ∀ t < k, ∀ a ∈ events (t+1), a ∉ events t →
      ∀ b ∈ events (t+1), b ∉ events t → a = b := by
    intro t ht a ha ha0 b hb hb0
    have ha' : ¬Antichain (stage (t+1)) (A a : Set V) := by simpa [events] using ha
    have hb' : ¬Antichain (stage (t+1)) (A b : Set V) := by simpa [events] using hb
    have haBefore : Antichain (stage t) (A a : Set V) := by simpa [events] using ha0
    have hbBefore : Antichain (stage t) (A b : Set V) := by simpa [events] using hb0
    exact certified_step_unique_destroyed (fun i => (A i : Set V))
      (steps t ht) (hordered t ht) haBefore hbBefore ha' hb'
  have hfinal : events k = Finset.univ := by
    ext i
    simp only [events, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    intro hi
    have hle := antichain_card_le_leaf_count (A i) leaf (hchain i) hi
    exact (Nat.not_le_of_lt (hsize i)) hle
  have hcount := event_count_le_steps events k hzero hstep
  simpa [hfinal] using hcount

end RootedArcAddition
