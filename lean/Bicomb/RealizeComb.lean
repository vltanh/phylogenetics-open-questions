module

public import Bicomb.RealizeWeights

@[expose] public noncomputable section

namespace Bicomb
open scoped Classical

variable {a b x : Labels} {t u h : Hierarchy}

/-- Bottom-first orders producing a prescribed comb. -/
def combFibre (x : Labels) (h : Hierarchy) : Finset (List ℕ) :=
  (orders x).toFinset.filter (fun l => comb l = h)

theorem mem_combFibre {l : List ℕ} :
    l ∈ combFibre x h ↔ l ∈ orders x ∧ comb l = h := by
  simp [combFibre]

theorem comb_fibre_card (x : Labels) (h : Hierarchy) :
    ((combFibre x h).card : ℝ) = x.card.factorial * combLaw x h := by
  change _ = _ * uniformMass (orders x) (fun l => comb l = h)
  rw [uniformMass_cards (orders_nodup x), orders_length, mul_div_cancel₀ _ (by positivity)]
  rfl

theorem fork_children_eq {t' u' : Hierarchy}
    (ht : Binary a t) (hu : Binary b u) (ht' : Binary a t') (hu' : Binary b u')
    (hd : Disjoint a b) (he : fork a b t u = fork a b t' u') : t = t' ∧ u = u' := by
  constructor
  · have e := congrArg (fun g => restrictTree g a) he
    simpa only [Shape.restrict_left ht hu hd (Finset.Subset.refl _) (Shape.tips ht),
      Shape.restrict_left ht' hu' hd (Finset.Subset.refl _) (Shape.tips ht'),
      restrict_binary_self ht, restrict_binary_self ht'] using e
  · rw [Shape.fork_comm a b t u, Shape.fork_comm a b t' u'] at he
    have e := congrArg (fun g => restrictTree g b) he
    simpa only [Shape.restrict_left hu ht hd.symm (Finset.Subset.refl _) (Shape.tips hu),
      Shape.restrict_left hu' ht' hd.symm (Finset.Subset.refl _) (Shape.tips hu'),
      restrict_binary_self hu, restrict_binary_self hu'] using e

/-- A singleton child above a nonsingleton comb forces the final label in its order. -/
private theorem comb_tip_fibre {i : ℕ} (ht : Binary a t) (ha : 2 ≤ a.card)
    (hd : Disjoint a {i}) :
    (combFibre a t).card = (combFibre (a ∪ {i}) (fork a {i} t {{i}})).card := by
  have hs : (a ∪ {i}) \ a = {i} := by
    rw [Finset.union_sdiff_left, Finset.sdiff_eq_self_of_disjoint hd.symm]
  have hn {l : List ℕ} (hl : l ∈ orders a) : l ≠ [] :=
    List.length_pos_iff.mp (by rw [order_length hl]; omega)
  apply Finset.card_bij (fun l _ => l ++ [i])
  · intro l hl
    obtain ⟨ho, he⟩ := mem_combFibre.mp hl
    rw [mem_combFibre, append_order_iff ho Finset.subset_union_left, hs, comb_append_leaf (hn ho),
      (mem_orders.mp ho).2, he]
    simp [mem_orders]
  · exact fun _ _ _ _ he => List.append_cancel_right he
  · intro l hl
    obtain ⟨ho, he⟩ := mem_combFibre.mp hl
    have hm : a ∈ comb l := by
      rw [he]
      exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (binary_root ht))
    obtain ⟨v, hv, w, hw, rfl⟩ := comb_has_block ho ha Finset.subset_union_left hm
    rw [hs] at hw
    obtain ⟨j, rfl⟩ := List.length_eq_one_iff.mp (by rw [order_length hw]; simp)
    have hj : j = i := by simpa using (mem_orders.mp hw).2
    subst j
    rw [comb_append_leaf (hn hv), (mem_orders.mp hv).2] at he
    have hv' := binary_order (Shape.tips ht) hv
    exact ⟨v, mem_combFibre.mpr ⟨hv, (fork_children_eq hv' (Binary.leaf i) ht
      (Binary.leaf i) hd he).1⟩, rfl⟩

private theorem comb_tip (ht : Binary a t) (hu : Binary b u) (hd : Disjoint a b)
    (ha : 2 ≤ a.card) (hb : b.card = 1) :
    combLaw (a ∪ b) (fork a b t u) =
      GroupElimination.split GroupElimination.comb a.card b.card * combLaw a t * combLaw b u := by
  obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hb
  have he : u = {{i}} := by
    rw [← restrict_binary_self hu, Shape.restrict_tip hu (Finset.mem_singleton_self i)]
  subst u
  have e := congrArg (Nat.cast : ℕ → ℝ) (comb_tip_fibre ht ha hd)
  rw [comb_fibre_card, comb_fibre_card, Finset.card_union_of_disjoint hd,
    Finset.card_singleton, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one] at e
  rw [leaf_mass comb_probability, mul_one, Finset.card_singleton,
    GroupElimination.comb_split_single ha]
  field_simp
  exact mul_left_cancel₀ (show (a.card.factorial : ℝ) ≠ 0 by positivity) (by
    rw [e]
    ring)

private theorem comb_no_branch (ht : Binary a t) (hu : Binary b u) (hd : Disjoint a b)
    (ha : 2 ≤ a.card) (hb : 2 ≤ b.card) :
    combLaw (a ∪ b) (fork a b t u) = 0 := by
  by_contra hn
  obtain ⟨l, hl, he⟩ := uniformMass_mem (xs := orders (a ∪ b))
    (p := fun l => comb l = fork a b t u) hn
  have hp := positive_size (Binary.node ht hu hd)
  have hr := Represents.of_comb (mem_orders.mp hl).1 (mem_orders.mp hl).2
    (List.length_pos_iff.mp (by rw [order_length hl]; exact hp))
  have hbr : branching (a ∪ b) (comb l) := by
    rw [he]
    refine ⟨a, Finset.mem_insert_of_mem (Finset.mem_union_left _ (binary_root ht)), ?_⟩
    rw [Finset.union_sdiff_left, Finset.sdiff_eq_self_of_disjoint hd.symm]
    exact ⟨Finset.mem_insert_of_mem (Finset.mem_union_right _ (binary_root hu)), ha, hb⟩
  simpa using ((branching_iff hr).mp hbr).2

private theorem comb_two (ht : Binary a t) (hu : Binary b u) (hd : Disjoint a b)
    (ha : a.card = 1) (hb : b.card = 1) :
    combLaw (a ∪ b) (fork a b t u) =
      GroupElimination.split GroupElimination.comb a.card b.card * combLaw a t * combLaw b u := by
  obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp ha
  obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp hb
  have he : t = {{i}} := by
    rw [← restrict_binary_self ht, Shape.restrict_tip ht (Finset.mem_singleton_self i)]
  have hf : u = {{j}} := by
    rw [← restrict_binary_self hu, Shape.restrict_tip hu (Finset.mem_singleton_self j)]
  subst t u
  have hx := Shape.tips (Binary.node ht hu hd)
  rw [Finset.card_singleton, Finset.card_singleton, GroupElimination.comb_single_pair,
    leaf_mass comb_probability, leaf_mass comb_probability, mul_one, mul_one,
    ← comb_probability.mass_at hx]
  refine (comb_probability.mass_congr_binary hx ?_).trans (comb_probability _ hx).2.2
  intro h hh
  have hf := Binary.node ht hu hd
  rw [← restrict_binary_self hh, ← restrict_binary_self hf, Finset.singleton_union]
  rw [Finset.singleton_union] at hh hf
  simp only [Shape.restrict_pair hh (by simp : i ∈ ({i,j} : Labels)) (by simp : j ∈ ({i,j} : Labels)),
    Shape.restrict_pair hf (by simp : i ∈ ({i,j} : Labels)) (by simp : j ∈ ({i,j} : Labels)),
    eq_self]

theorem comb_kernel : Kernel combLaw GroupElimination.comb := by
  intro a b t u ht hu hd
  rcases (show 1 ≤ a.card from positive_size ht).eq_or_lt with ha | ha <;>
    rcases (show 1 ≤ b.card from positive_size hu).eq_or_lt with hb | hb
  · exact comb_two ht hu hd ha.symm hb.symm
  · rw [Finset.union_comm, Shape.fork_comm, comb_tip hu ht hd.symm hb ha.symm,
      GroupElimination.split_flip]
    ring
  · exact comb_tip ht hu hd ha hb.symm
  · rw [GroupElimination.comb_split_zero ha hb, zero_mul, zero_mul]
    exact comb_no_branch ht hu hd ha hb

end Bicomb
