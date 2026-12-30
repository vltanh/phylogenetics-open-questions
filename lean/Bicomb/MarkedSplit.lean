module

public import Bicomb.MarkedLaw
public import Bicomb.ShapeRestriction

@[expose] public noncomputable section

namespace Bicomb

open scoped Classical

/-- Counts of extensions and clade extensions of each prescribed survivor order. -/
theorem marked_fixed_order_counts {x c : Labels} (hc : 2 ≤ c.card) (hp : c ⊂ x)
    {v : Word} (hv : v ∈ histories (x \ c)) :
    ((histories x).toFinset.filter (fun w => eraseTo w (x \ c) = v)).card =
      (x.card + 1).choose c.card * c.card.factorial ∧
    ((histories x).toFinset.filter (fun w => c ∈ tree w ∧ eraseTo w (x \ c) = v)).card =
      2 * c.card.factorial := by
  have e : ((histories (x \ c)).toFinset.filter (fun w => w = v)).card = 1 := by
    rw [Finset.filter_eq', ite_eq_left (List.mem_toFinset.mpr hv), Finset.card_singleton]
  constructor
  · have hr := uniform_erase_history (x := x) (s := x \ c) Finset.sdiff_subset (fun w => w = v)
    rw [uniformMass_cards (histories_nodup _), uniformMass_cards (histories_nodup _),
      histories_length, histories_length, e, Nat.cast_one,
      div_eq_div_iff (by positivity) (by positivity), one_mul] at hr
    have hk := Finset.card_lt_card hp
    apply Nat.mul_right_cancel (Nat.factorial_pos ((x \ c).card + 1))
    rw [Finset.card_sdiff_of_subset hp.1, ← show x.card + 1 - c.card =
      x.card - c.card + 1 by omega, Nat.choose_mul_factorial_mul_factorial (by omega)]
    rw [Finset.card_sdiff_of_subset hp.1, ← show x.card + 1 - c.card =
      x.card - c.card + 1 by omega] at hr
    exact_mod_cast hr
  · rw [marked_block_count hc hp (· = v), e, mul_one]

theorem marked_given_order {x c : Labels} (hc : 2 ≤ c.card) (hp : c ⊂ x)
    {v : Word} (hv : v ∈ histories (x \ c)) :
    0 < uniformMass (histories x) (fun w => eraseTo w (x \ c) = v) ∧
    uniformMass (histories x) (fun w => c ∈ tree w ∧ eraseTo w (x \ c) = v) /
      uniformMass (histories x) (fun w => eraseTo w (x \ c) = v) =
      2 / ((x.card + 1).choose c.card : ℝ) := by
  rw [uniform_erase_history (x := x) (s := x \ c) Finset.sdiff_subset (· = v), marked_survivor hc hp (· = v)]
  have hpos : 0 < uniformMass (histories (x \ c)) (fun w => w = v) := by
    rw [uniformMass_cards (histories_nodup _), histories_length,
      Finset.filter_eq', ite_eq_left (List.mem_toFinset.mpr hv), Finset.card_singleton]
    positivity
  exact ⟨hpos, mul_div_cancel_right₀ _ hpos.ne'⟩

/-- The inserted clade is a comb in its own order at either end. -/
theorem insertEnd_interior {x c : Labels} {u : List ℕ} {v : Word} (b : Bool)
    (hc : c.Nonempty) (hp : c ⊆ x) (hu : u ∈ orders c) (hv : v ∈ histories (x \ c)) :
    restrictTree (tree (insertEnd b u v)) c = comb u := by
  rw [history_restrict ((insertEnd_history_iff hu hp).mpr hv) hc hp]
  obtain ⟨l, r, rfl, _, _, _, h⟩ := history_arms hv
  have hl : (l.filter fun i => decide (i ∈ c)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro i hi
    have hi' : i ∈ x \ c := h ▸ Finset.mem_union_left _ (List.mem_toFinset.mpr hi)
    simpa using (Finset.mem_sdiff.mp hi').2
  have hr : (r.filter fun i => decide (i ∈ c)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro i hi
    have hi' : i ∈ x \ c := h ▸ Finset.mem_union_right _ (List.mem_toFinset.mpr hi)
    simpa using (Finset.mem_sdiff.mp hi').2
  have hu' : (u.filter fun i => decide (i ∈ c)) = u :=
    List.filter_eq_self.mpr fun _ hi => decide_eq_true ((mem_orders.mp hu).2 ▸ List.mem_toFinset.mpr hi)
  have hne : u ≠ [] := List.length_pos_iff.mp (by rw [order_length hu]; exact Finset.card_pos.mpr hc)
  have he := (Represents.of_comb (mem_orders.mp hu).1 (mem_orders.mp hu).2 hne)
  cases b
  · rw [insertEnd_right, erase_markedWord, List.filter_append, hl, hr, hu', List.append_nil,
      tree_markedWord]
    exact he.swap.2.2.2.2
  · rw [insertEnd_left, erase_markedWord, List.filter_append, hl, hr, hu', List.append_nil,
      tree_markedWord]
    exact he.2.2.2.2

theorem insertEnd_exterior {x c : Labels} {u : List ℕ} {v : Word} (b : Bool)
    (hp : c ⊂ x) (hu : u ∈ orders c) (hv : v ∈ histories (x \ c)) :
    restrictTree (tree (insertEnd b u v)) (x \ c) = tree v := by
  rw [history_restrict ((insertEnd_history_iff hu hp.1).mpr hv) (Finset.sdiff_nonempty.mpr hp.2)
    Finset.sdiff_subset, erase_insertEnd hu hv]

private theorem count_clade_laws {x c : Labels} (hc : 2 ≤ c.card) (hp : c ⊂ x)
    (p q : Hierarchy → Prop) [DecidablePred p] [DecidablePred q] :
    ((histories x).toFinset.filter (fun w => c ∈ tree w ∧ p (restrictTree (tree w) c) ∧
      q (restrictTree (tree w) (x \ c)))).card =
      2 * ((orders c).toFinset.filter (fun u => p (comb u))).card *
      ((histories (x \ c)).toFinset.filter (fun v => q (tree v))).card := by
  have hb : (Finset.univ : Finset Bool).card = 2 := by simp
  have hne : c.Nonempty := Finset.card_pos.mp (by omega)
  rw [← hb, ← Finset.card_product, ← Finset.card_product]
  symm
  apply Finset.card_bij (fun z _ => insertEnd z.1.1 z.1.2 z.2)
  · rintro ⟨⟨b, u⟩, v⟩ h
    simp only [Finset.mem_product, Finset.mem_filter, List.mem_toFinset] at h ⊢
    obtain ⟨⟨_, hu, hu'⟩, hv, hv'⟩ := h
    rw [insertEnd_interior b hne hp.1 hu hv, insertEnd_exterior b hp hu hv]
    exact ⟨(insertEnd_history_iff hu hp.1).mpr hv, insertEnd_clade b hc hu hv, hu', hv'⟩
  · rintro ⟨⟨b, u⟩, v⟩ h ⟨⟨b', u'⟩, v'⟩ h' he
    simp only [Finset.mem_product, Finset.mem_filter, List.mem_toFinset] at h h'
    obtain ⟨rfl, rfl, rfl⟩ := insertEnd_inj (b := b) (b' := b') hne
      h.1.2.1 h.2.1 h'.1.2.1 h'.2.1 he
    rfl
  · intro w hw
    simp only [Finset.mem_filter, List.mem_toFinset] at hw
    obtain ⟨b, u, hu, v, hv, rfl⟩ := clade_has_end hw.1 hc hp hw.2.1
    have hpq := hw.2.2
    rw [insertEnd_interior b hne hp.1 hu hv, insertEnd_exterior b hp hu hv] at hpq
    exact ⟨((b, u), v), by simp [hu, hv, hpq], rfl⟩

/-- Given that a proper nonsingleton group is a clade, its own tree has the comb law
and is independent of the marked law on the complement. -/
theorem marked_clade_laws {x c : Labels} (hc : 2 ≤ c.card) (hp : c ⊂ x)
    (p q : Hierarchy → Prop) [DecidablePred p] [DecidablePred q] :
    mass markedLaw x (fun h => c ∈ h ∧ p (restrictTree h c) ∧ q (restrictTree h (x \ c))) =
      2 / ((x.card + 1).choose c.card : ℝ) * mass combLaw c p * mass markedLaw (x \ c) q := by
  have hne : c.Nonempty := Finset.card_pos.mp (by omega)
  have hs := Finset.sdiff_nonempty.mpr hp.2
  rw [marked_mass (hne.mono hp.1), comb_mass hne, marked_mass hs, uniformMass_cards (histories_nodup _),
    uniformMass_cards (orders_nodup _), uniformMass_cards (histories_nodup _),
    count_clade_laws hc hp, histories_length, orders_length, histories_length, Nat.cast_mul,
    Nat.cast_mul, Nat.cast_ofNat, div_mul_div_comm, div_mul_div_comm]
  have hk := Finset.card_lt_card hp
  rw [← Nat.choose_mul_factorial_mul_factorial (show c.card ≤ x.card + 1 by omega),
    Nat.cast_mul, Nat.cast_mul, Finset.card_sdiff_of_subset hp.1,
    show x.card + 1 - c.card = x.card - c.card + 1 by omega]

theorem marked_clade_trees {x c : Labels} (hc : 2 ≤ c.card) (hp : c ⊂ x) (t u : Hierarchy) :
    mass markedLaw x (fun h => c ∈ h ∧ restrictTree h c = t ∧ restrictTree h (x \ c) = u) =
      2 / ((x.card + 1).choose c.card : ℝ) * combLaw c t * markedLaw (x \ c) u := by
  rw [← comb_probability.mass_at (Finset.card_pos.mp (by omega : 0 < c.card)) t,
      ← marked_probability.mass_at (Finset.sdiff_nonempty.mpr hp.2) u]
  exact marked_clade_laws hc hp (· = t) (· = u)

end Bicomb
