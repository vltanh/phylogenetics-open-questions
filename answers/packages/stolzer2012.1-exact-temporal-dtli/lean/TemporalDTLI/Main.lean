module

public import Mathlib

/-! # Temporal windows and the inherited bound for the Stolzer DTLI model -/

namespace TemporalDTLI

open scoped BigOperators

public noncomputable section

attribute [local instance] Classical.propDecidable

structure Transfer (Species : Type) where
  donorParent : Species
  recipientParent : Species
  donor : Species
  recipient : Species

variable {Species : Type}

abbrev Rank (S : Type) := S → ℕ

@[expose] def lower (ρ : Rank Species) (t : Transfer Species) : ℕ :=
  max (ρ t.donorParent) (ρ t.recipientParent)

@[expose] def upper (ρ : Rank Species) (t : Transfer Species) : ℕ :=
  min (ρ t.donor) (ρ t.recipient)

@[expose] def beforeEndpoints (ρ : Rank Species) (a b : Transfer Species) : Prop :=
  ρ a.donorParent < ρ b.donor ∧ ρ a.donorParent < ρ b.recipient ∧
    ρ a.recipientParent < ρ b.donor ∧ ρ a.recipientParent < ρ b.recipient

/-- Lemma 1, four timing arcs are equivalent to one window inequality. -/
theorem window_edges (ρ : Rank Species) (a b : Transfer Species) :
    beforeEndpoints ρ a b ↔ lower ρ a < upper ρ b := by
  simp only [beforeEndpoints, lower, upper, max_lt_iff, lt_min_iff]
  tauto

@[expose] def Respects (ρ : Rank Species) (rel : Species → Species → Prop) : Prop :=
  ∀ a b, rel a b → ρ a < ρ b

@[expose] def Acyclic (rel : Species → Species → Prop) : Prop :=
  ∀ x, ¬ Relation.TransGen rel x x

/-- The all-species timing graph is acyclic exactly when a ranking exists. -/
theorem acyclic_rank [Fintype Species] (rel : Species → Species → Prop) :
    Acyclic rel ↔ ∃ ρ : Rank Species, Respects ρ rel := by
  classical
  constructor
  · intro no_cycle
    let earlier (x : Species) := Finset.univ.filter (fun y => Relation.TransGen rel y x)
    refine ⟨fun x => (earlier x).card, ?_⟩
    intro x y hxy
    have subset : earlier x ⊆ earlier y := by
      intro a ha
      have reaches := (Finset.mem_filter.mp ha).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, reaches.tail hxy⟩
    have difference : earlier x ≠ earlier y := by
      intro heq
      have hy : x ∈ earlier y := Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, Relation.TransGen.single hxy⟩
      rw [← heq] at hy
      exact no_cycle x (Finset.mem_filter.mp hy).2
    exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨subset, difference⟩)
  · rintro ⟨ρ, hρ⟩ x cycle
    have increasing {a b : Species} (path : Relation.TransGen rel a b) : ρ a < ρ b := by
      induction path with
      | single edge => exact hρ _ _ edge
      | tail _ edge ih => exact ih.trans (hρ _ _ edge)
    exact (lt_irrefl _) (increasing cycle)

/-- Relative ordering of the active species can be extended to the full order. -/
theorem active_rank_extends [Fintype Species] (anc : Species → Species → Prop)
    (ha : Acyclic anc) (active : Finset Species) (ρA : Rank Species)
    (hDistinct : ∀ s ∈ active, ∀ t ∈ active, ρA s = ρA t → s = t)
    (hOrder : ∀ s ∈ active, ∀ t ∈ active,
      Relation.TransGen anc s t → ρA s < ρA t) :
    ∃ ρ : Rank Species, Respects ρ anc ∧
      ∀ s ∈ active, ∀ t ∈ active, (ρ s < ρ t ↔ ρA s < ρA t) := by
  classical
  obtain ⟨base, hbase⟩ := (acyclic_rank anc).mp ha
  let below (x : Species) := active.filter (fun a => a = x ∨ Relation.TransGen anc a x)
  let layer (x : Species) := (below x).sup (fun a => ρA a + 1)
  let width := Finset.univ.sup base + 1
  let rank (x : Species) := layer x * width + base x
  have below_mono {x y : Species} (h : anc x y) : below x ⊆ below y := by
    intro a hm
    obtain ⟨ha, rfl | path⟩ := Finset.mem_filter.mp hm
    · exact Finset.mem_filter.mpr ⟨ha, Or.inr (Relation.TransGen.single h)⟩
    · exact Finset.mem_filter.mpr ⟨ha, Or.inr (path.tail h)⟩
  have layer_active (x : Species) (hx : x ∈ active) : layer x = ρA x + 1 := by
    apply le_antisymm
    · apply Finset.sup_le
      intro a hm
      obtain ⟨ha, rfl | path⟩ := Finset.mem_filter.mp hm
      · exact le_rfl
      · exact Nat.succ_le_succ (hOrder a ha x hx path).le
    · have hx_below : x ∈ below x := Finset.mem_filter.mpr ⟨hx, Or.inl rfl⟩
      exact Finset.le_sup (f := fun a => ρA a + 1) hx_below
  have base_lt_width (x : Species) : base x < width :=
    Nat.lt_succ_of_le (Finset.le_sup (f := base) (Finset.mem_univ x))
  have separate_layers {x y : Species} (hxy : layer x < layer y) : rank x < rank y := by
    calc
      rank x < layer x * width + width := Nat.add_lt_add_left (base_lt_width x) _
      _ = (layer x + 1) * width := by rw [Nat.add_mul, Nat.one_mul]
      _ ≤ layer y * width := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hxy)
      _ ≤ rank y := Nat.le_add_right _ _
  refine ⟨rank, ?_, ?_⟩
  · intro x y hxy
    have hm : layer x ≤ layer y := Finset.sup_mono (below_mono hxy)
    rcases lt_or_eq_of_le hm with lower | same
    · exact separate_layers lower
    · dsimp [rank]
      rw [same]
      exact Nat.add_lt_add_left (hbase x y hxy) _
  · intro x hx y hy
    have forward (s t : Species) (hs : s ∈ active) (ht : t ∈ active)
        (h : ρA s < ρA t) : rank s < rank t := by
      apply separate_layers
      rw [layer_active s hs, layer_active t ht]
      exact Nat.succ_lt_succ h
    refine ⟨?_, forward x y hx hy⟩
    intro h
    rcases lt_trichotomy (ρA x) (ρA y) with right | same | wrong
    · exact right
    · have e := hDistinct x hx y hy same
      subst y
      exact False.elim ((lt_irrefl _) h)
    · exact False.elim ((not_lt_of_ge (forward y x hy hx wrong).le) h)

inductive History (Species : Type) where
  | leaf
  | fork (localCost : ℕ) (transfer : Option (Transfer Species))
      (left right : History Species)

@[expose] def allTransfers : History Species → List (Transfer Species)
  | .leaf => []
  | .fork _ event left right =>
      event.toList ++ allTransfers left ++ allTransfers right

@[expose] def ancestorTransfers : History Species → List (Transfer Species × Transfer Species)
  | .leaf => []
  | .fork _ event left right =>
      (event.toList.flatMap fun t => (allTransfers left ++ allTransfers right).map (t, ·)) ++
      ancestorTransfers left ++ ancestorTransfers right

/-- The use of option gives a sentinel earlier than every species rank. -/
@[expose] def early (bound : Option ℕ) (x : ℕ) : Prop :=
  ∀ b, bound = some b → b < x

@[expose] def pushBound (bound : Option ℕ) (x : ℕ) : Option ℕ :=
  some (max (bound.getD 0) x)

@[expose] def Admissible (ρ : Rank Species) (bound : Option ℕ) : History Species → Prop
  | .leaf => True
  | .fork _ none left right =>
      Admissible ρ bound left ∧ Admissible ρ bound right
  | .fork _ (some t) left right =>
      lower ρ t < upper ρ t ∧ early bound (upper ρ t) ∧
      Admissible ρ (pushBound bound (lower ρ t)) left ∧
      Admissible ρ (pushBound bound (lower ρ t)) right

/-- The inherited maximum summarizes every ancestor-transfer comparison. -/
theorem incoming_bound_equiv (ρ : Rank Species) (bound : Option ℕ) (h : History Species) :
    Admissible ρ bound h ↔
      (∀ t ∈ allTransfers h, lower ρ t < upper ρ t ∧ early bound (upper ρ t)) ∧
      (∀ pair ∈ ancestorTransfers h, lower ρ pair.1 < upper ρ pair.2) := by
  have push_early (b : Option ℕ) (x y : ℕ) :
      early (pushBound b x) y ↔ early b y ∧ x < y := by
    cases b <;> simp [early, pushBound, max_lt_iff]
  induction h generalizing bound with
  | leaf => simp [Admissible, allTransfers, ancestorTransfers]
  | fork cost event left right left_ih right_ih =>
    cases event <;>
      simp only [Admissible, allTransfers, ancestorTransfers, left_ih, right_ih, push_early,
        Option.toList_none, Option.toList_some, List.flatMap_nil, List.flatMap_cons,
        List.nil_append, List.append_nil, List.cons_append, List.forall_mem_cons,
        List.forall_mem_append, List.forall_mem_map, forall_and] <;> tauto

end

end TemporalDTLI
