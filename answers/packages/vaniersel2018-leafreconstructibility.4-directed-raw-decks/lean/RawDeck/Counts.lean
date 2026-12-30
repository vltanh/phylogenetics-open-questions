module

public import RawDeck.Defs

open scoped BigOperators

@[expose] public section

namespace RawDeck
variable {x : ℕ}

theorem map_sum (s : Finset ℕ) (f : ℕ → Multiset ℕ) (g : ℕ → ℕ) :
    (∑ v ∈ s, f v).map g = ∑ v ∈ s, (f v).map g := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert, ha, ih]

theorem count_sum (s : Finset ℕ) (f : ℕ → Multiset ℕ) (v : ℕ) :
    (∑ a ∈ s, f a).count v = ∑ a ∈ s, (f a).count v := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert, ha, ih]

theorem count_map_perm (e : Equiv.Perm ℕ) (s : Multiset ℕ) (v : ℕ) :
    (s.map e).count (e v) = s.count v :=
  Multiset.count_map_eq_count' e s e.injective v

theorem count_redirect (s : Multiset ℕ) (p q v : ℕ) (hpq : p ≠ q) (hvp : v ≠ p) :
    (s.map (redirect p q)).count v =
      s.count v + if v = q then s.count p else 0 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
    simp only [Multiset.map_cons, Multiset.count_cons, ih]
    by_cases hap : a = p
    · subst a
      by_cases hvq : v = q <;> simp [redirect, hvq, hvp, Ne.symm hpq]
      omega
    · by_cases hvq : v = q <;> simp [redirect, hap, Ne.symm hap, hvq]
      omega

theorem leaf_count (G : Diagram) (v : ℕ) :
    (leafParents G).count v = (children G v).card := by
  unfold leafParents children
  induction G.labels using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hfiltered : a ∉ s.filter (fun x => G.leafParent x = v) := by simp [ha]
    simp only [Finset.sum_insert ha, Finset.filter_insert, Multiset.count_add,
      Multiset.count_singleton, ih]
    by_cases h : G.leafParent a = v
    · simp [h, Finset.card_insert_of_notMem hfiltered, Nat.add_comm]
    · simp [h, Ne.symm h]

theorem children_le (G : Diagram) (v : ℕ) :
    (children G v).card ≤ outdegree G v := by
  simp only [outdegree, allParents, Multiset.count_add, leaf_count]
  omega

theorem child_mem (G : Diagram) {x v : ℕ} :
    x ∈ children G v ↔ x ∈ G.labels ∧ G.leafParent x = v := by
  simp [children]

theorem three_children (G : Diagram) {a b c v : ℕ}
    (ha : a ∈ G.labels) (hb : b ∈ G.labels) (hc : c ∈ G.labels)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hpa : G.leafParent a = v) (hpb : G.leafParent b = v)
    (hpc : G.leafParent c = v) : 3 ≤ outdegree G v := by
  have hs : ({a,b,c} : Finset ℕ) ⊆ children G v := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl <;> simp [child_mem, *]
  have hh := Finset.card_le_card hs
  have hd := children_le G v
  simp [hab, hac, hbc] at hh
  omega

theorem four_children (G : Diagram) {a b c d v : ℕ}
    (ha : a ∈ G.labels) (hb : b ∈ G.labels)
    (hc : c ∈ G.labels) (hd : d ∈ G.labels)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hpa : G.leafParent a = v) (hpb : G.leafParent b = v)
    (hpc : G.leafParent c = v) (hpd : G.leafParent d = v) :
    4 ≤ outdegree G v := by
  have hs : ({a,b,c,d} : Finset ℕ) ⊆ children G v := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl <;> simp [child_mem, *]
  have hh := Finset.card_le_card hs
  have hbnd := children_le G v
  simp [hab, hac, had, hbc, hbd, hcd] at hh
  omega

theorem predecessor_parents (G : Diagram) {v : ℕ} (h : indegree G v = 1) :
    G.parents v = {predecessor G v} := by
  unfold predecessor
  simp only [indegree] at h
  rw [dite_eq_left h]
  exact Classical.choose_spec (Multiset.card_eq_one.mp h)

theorem predecessor_mem (G : Diagram) (hG : Valid G) {v : ℕ}
    (hv : v ∈ G.vertices) (h : indegree G v = 1) :
    predecessor G v ∈ G.vertices := by
  apply hG.internal_mem v hv
  simp [predecessor_parents G h]

theorem predecessor_ne (G : Diagram) (hG : Valid G) {v : ℕ}
    (hv : v ∈ G.vertices) (h : indegree G v = 1) :
    predecessor G v ≠ v := by
  obtain ⟨height, hh⟩ := hG.acyclic
  have hp : predecessor G v ∈ G.parents v := by simp [predecessor_parents G h]
  have ht := hh v hv _ hp
  intro he
  rw [he] at ht
  exact Nat.lt_irrefl _ ht

theorem allParents_split (G : Diagram) (hx : x ∈ G.labels)
    (hp : G.leafParent x ∈ G.vertices) :
    allParents G = G.parents (G.leafParent x) + {G.leafParent x} + remainder G x := by
  have hc := Finset.sum_erase_add G.vertices G.parents hp
  have hl := Finset.sum_erase_add G.labels (fun y => ({G.leafParent y} : Multiset ℕ)) hx
  unfold allParents coreParents leafParents remainder
  rw [← hc, ← hl]
  ac_rfl

theorem nonsuppress_total (G : Diagram) (hx : x ∈ G.labels)
    (hs : ¬ suppresses G x) :
    allParents G = {G.leafParent x} + allParents (card G x) := by
  have hl := Finset.sum_erase_add G.labels (fun y => ({G.leafParent y} : Multiset ℕ)) hx
  have hc : coreParents (card G x) = coreParents G := by
    unfold coreParents card
    simp only [ite_eq_right hs]
    apply Finset.sum_congr rfl
    intro v hv
    simp [hv]
  have hf : leafParents (card G x) =
      ∑ y ∈ G.labels.erase x, ({G.leafParent y} : Multiset ℕ) := by
    simp [leafParents, card, hs]
  unfold allParents
  rw [hc, hf]
  unfold leafParents
  rw [← hl]
  ac_rfl

theorem suppress_total (G : Diagram) (hs : suppresses G x) :
    allParents (card G x) =
      (remainder G x).map (redirect (G.leafParent x) (predecessor G (G.leafParent x))) := by
  unfold allParents coreParents leafParents card remainder
  simp only [ite_eq_left hs, Multiset.map_add, map_sum, Multiset.map_singleton]
  congr 1
  apply Finset.sum_congr rfl
  intro v hv
  simp [hv]

theorem indegree_card (G : Diagram) {x v : ℕ}
    (hv : v ∈ (card G x).vertices) : indegree (card G x) v = indegree G v := by
  unfold indegree card at *
  split_ifs <;> simp_all

theorem outdegree_nonsuppress (G : Diagram) (hx : x ∈ G.labels)
    (hs : ¬ suppresses G x) (v : ℕ) :
    outdegree (card G x) v + (if G.leafParent x = v then 1 else 0) = outdegree G v := by
  have hh := congrArg (fun s : Multiset ℕ => s.count v) (nonsuppress_total G hx hs)
  simp only [Multiset.count_add, Multiset.count_singleton] at hh
  simpa only [outdegree, eq_comm, Nat.add_comm] using hh.symm

theorem outdegree_suppress (G : Diagram) (hG : Valid G) (hx : x ∈ G.labels)
    (hs : suppresses G x) {v : ℕ} (hvp : v ≠ G.leafParent x) :
    outdegree (card G x) v = outdegree G v := by
  let p := G.leafParent x
  let q := predecessor G p
  have hp : p ∈ G.vertices := hG.parent_mem x hx
  have hpq : p ≠ q := Ne.symm (predecessor_ne G hG hp hs.1)
  have hh : allParents G = {q} + {p} + remainder G x := by
    rw [allParents_split G hx hp, predecessor_parents G hs.1]
  have hc : (remainder G x).count p = 1 := by
    have ht := congrArg (fun s : Multiset ℕ => s.count p) hh
    have ho := hs.2
    change (allParents G).count p = 2 at ho
    simp only [Multiset.count_add, Multiset.count_singleton] at ht
    simp [hpq] at ht
    omega
  unfold outdegree
  rw [suppress_total G hs, count_redirect _ p q v hpq hvp, hc, hh]
  change v ≠ p at hvp
  simp only [Multiset.count_add, Multiset.count_singleton]
  by_cases hvq : v = q
  · simp [hvq, Ne.symm hpq, Nat.add_comm]
  · simp [hvq, hvp]

/-- Raw deletion has no further directed (1,1) vertex to suppress. -/
theorem card_no_unary (G : Diagram) (hG : Valid G) {x v : ℕ}
    (hx : x ∈ G.labels) (hv : v ∈ (card G x).vertices)
    (hi : indegree (card G x) v = 1) : outdegree (card G x) v ≠ 1 := by
  have hiG : indegree G v = 1 := (indegree_card G hv).symm.trans hi
  by_cases hs : suppresses G x
  · have he : v ∈ G.vertices.erase (G.leafParent x) := by simpa [card,hs] using hv
    obtain ⟨hne,hmem⟩ := Finset.mem_erase.mp he
    rw [outdegree_suppress G hG hx hs hne]
    exact hG.no_unary v hmem hiG
  · intro ho
    have hmem : v ∈ G.vertices := by simpa [card,hs] using hv
    have hd := outdegree_nonsuppress G hx hs v
    by_cases hp : G.leafParent x = v
    · have hiP : indegree G (G.leafParent x) = 1 := by simpa [hp] using hiG
      have hoP : outdegree G (G.leafParent x) = 2 := by
        simp only [ite_eq_left hp] at hd
        rw [hp]
        omega
      exact hs ⟨hiP,hoP⟩
    · simp only [ite_eq_right hp,Nat.add_zero] at hd
      exact hG.no_unary v hmem hiG (hd.symm.trans ho)

end RawDeck
