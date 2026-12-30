module

public import Bicomb.RealizeComb

@[expose] public noncomputable section

namespace Bicomb
open scoped Classical

variable {a b x : Labels} {t u h : Hierarchy}

private def firstArm (w : Word) : Labels :=
  ((w.takeWhile Option.isSome).filterMap id).toFinset

private theorem firstArm_markedWord (l r : List ℕ) :
    firstArm (markedWord l r) = l.toFinset := by
  simp [firstArm, markedWord, List.filterMap_map]

private theorem markedWord_inj {l r l' r' : List ℕ}
    (he : markedWord l r = markedWord l' r') : l = l' ∧ r = r' := by
  have hl := congrArg (fun w => (w.takeWhile Option.isSome).filterMap id) he
  have hr := congrArg (fun w =>
    (((w.dropWhile Option.isSome).drop 1).filterMap id).reverse) he
  simpa [markedWord, List.filterMap_map] using And.intro hl hr

private def markedFibre (x : Labels) (h : Hierarchy) :=
  (histories x).toFinset.filter (fun w => tree w = h)

private def firstCount (x : Labels) (h : Hierarchy) (c : Labels) : ℕ :=
  ((markedFibre x h).filter fun w => firstArm w = c).card

/-- Prescribing the labels before the marker leaves a separate order on each side. -/
private theorem firstCount_factor (hd : Disjoint a b)
    (hf : ∀ l ∈ orders a, ∀ r ∈ orders b,
      arms l r = h ↔ comb l = t ∧ comb r = u) :
    firstCount (a ∪ b) h a = (combFibre a t).card * (combFibre b u).card := by
  rw [firstCount, ← Finset.card_product]
  symm
  apply Finset.card_bij (fun z _ => markedWord z.1 z.2)
  · rintro ⟨l, r⟩ hz
    simp only [Finset.mem_product, mem_combFibre] at hz
    obtain ⟨⟨hl, ht⟩, hr, hu⟩ := hz
    obtain ⟨hn, he⟩ := mem_orders.mp hl
    obtain ⟨hm, he'⟩ := mem_orders.mp hr
    rw [Finset.mem_filter, markedFibre, Finset.mem_filter, List.mem_toFinset,
      tree_markedWord, firstArm_markedWord]
    refine ⟨⟨markedWord_mem_histories.mpr ⟨hn, hm, ?_, ?_⟩,
      (hf l hl r hr).mpr ⟨ht, hu⟩⟩, he⟩
    · rwa [he, he']
    · rw [he, he']
  · rintro ⟨l, r⟩ _ ⟨l', r'⟩ _ he
    exact Prod.ext_iff.mpr (markedWord_inj he)
  · intro w hw
    simp only [markedFibre, Finset.mem_filter, List.mem_toFinset] at hw
    obtain ⟨⟨hw, he⟩, hc⟩ := hw
    obtain ⟨l, r, rfl, hn, hm, hdis, hs⟩ := history_arms hw
    rw [firstArm_markedWord] at hc
    have hc' : r.toFinset = b := by
      calc
        r.toFinset = (l.toFinset ∪ r.toFinset) \ l.toFinset := by
          rw [Finset.union_sdiff_left, Finset.sdiff_eq_self_of_disjoint hdis.symm]
        _ = b := by rw [hs, hc, Finset.union_sdiff_left, Finset.sdiff_eq_self_of_disjoint hd.symm]
    have hl := mem_orders.mpr ⟨hn, hc⟩
    have hr := mem_orders.mpr ⟨hm, hc'⟩
    rw [tree_markedWord] at he
    obtain ⟨ht, hu⟩ := (hf l hl r hr).mp he
    exact ⟨(l, r), Finset.mem_product.mpr
      ⟨mem_combFibre.mpr ⟨hl, ht⟩, mem_combFibre.mpr ⟨hr, hu⟩⟩, rfl⟩

private theorem firstCount_fork (ht : Binary a t) (hu : Binary b u) (hd : Disjoint a b) :
    firstCount (a ∪ b) (fork a b t u) a = (combFibre a t).card * (combFibre b u).card := by
  apply firstCount_factor hd
  intro l hl r hr
  rw [arms, (mem_orders.mp hl).2, (mem_orders.mp hr).2]
  constructor
  · exact fork_children_eq (binary_order (Shape.tips ht) hl) (binary_order (Shape.tips hu) hr)
      ht hu hd
  · rintro ⟨rfl, rfl⟩
    rfl

private theorem firstCount_ends (hx : x.Nonempty) (h : Hierarchy) :
    firstCount x h ∅ = (combFibre x h).card ∧ firstCount x h x = (combFibre x h).card := by
  have hempty : (combFibre ∅ (comb [])).card = 1 := by
    simp [combFibre, orders, Finset.filter_singleton]
  have hnil (l : List ℕ) (hl : l ∈ orders ∅) : l = [] :=
    List.eq_nil_of_length_eq_zero (by rw [order_length hl, Finset.card_empty])
  have hrep (l : List ℕ) (hl : l ∈ orders x) : Represents x (comb l) l [] :=
    Represents.of_comb (mem_orders.mp hl).1 (mem_orders.mp hl).2
      (List.length_pos_iff.mp (by rw [order_length hl]; exact Finset.card_pos.mpr hx))
  constructor
  · have he : firstCount (∅ ∪ x) h ∅ = (combFibre ∅ (comb [])).card * (combFibre x h).card := by
      apply firstCount_factor (by simp)
      intro l hl r hr
      rw [hnil l hl, (hrep r hr).swap.2.2.2.2]
      simp
    simpa [hempty] using he
  · have he : firstCount (x ∪ ∅) h x = (combFibre x h).card * (combFibre ∅ (comb [])).card := by
      apply firstCount_factor (by simp)
      intro l hl r hr
      rw [hnil r hr, (hrep l hl).2.2.2.2]
      simp
    simpa [hempty] using he

private theorem firstArm_options (ht : Binary a t) (hu : Binary b u) (hd : Disjoint a b)
    {w : Word} (hw : w ∈ markedFibre (a ∪ b) (fork a b t u)) :
    firstArm w ∈ ({∅, a ∪ b, a, b} : Hierarchy) := by
  obtain ⟨hw, he⟩ := Finset.mem_filter.mp hw
  obtain ⟨l, r, rfl, hn, hm, hd', hs⟩ := history_arms (List.mem_toFinset.mp hw)
  rw [firstArm_markedWord, Finset.mem_insert, Finset.mem_insert]
  by_cases hl : l = []
  · exact Or.inl (by simp [hl])
  by_cases hr : r = []
  · exact Or.inr (Or.inl (by simpa [hr] using hs))
  right
  right
  rw [← complementary_fork ht hu hd, Finset.mem_filter]
  have hc : (a ∪ b) \ l.toFinset = r.toFinset := by
    rw [← hs, Finset.union_sdiff_left, Finset.sdiff_eq_self_of_disjoint hd'.symm]
  rw [hc, ← he, tree_markedWord, arms]
  exact ⟨Finset.mem_insert_of_mem (Finset.mem_union_left _ (binary_root (binary_comb hn hl))),
    Finset.mem_insert_of_mem (Finset.mem_union_right _ (binary_root (binary_comb hm hr)))⟩

/-- An interior marker orders both child combs. An endpoint marker orders
the entire tree as a single comb. Both choices admit two orientations. -/
private theorem marked_fibre_card (ht : Binary a t) (hu : Binary b u) (hd : Disjoint a b) :
    (markedFibre (a ∪ b) (fork a b t u)).card =
      2 * ((combFibre a t).card * (combFibre b u).card +
        (combFibre (a ∪ b) (fork a b t u)).card) := by
  have hx := Shape.tips (Binary.node ht hu hd)
  have ha := Shape.tips ht
  have hb := Shape.tips hu
  have hn : a ≠ b := by
    obtain ⟨i, hi⟩ := ha
    exact fun he => Finset.disjoint_left.mp hd hi (he ▸ hi)
  have h₁ : ∅ ∉ ({a ∪ b, a, b} : Hierarchy) := by
    simp [hx.ne_empty.symm, ha.ne_empty.symm, hb.ne_empty.symm]
  have h₂ : a ∪ b ∉ ({a, b} : Hierarchy) := by
    have hn₁ := positive_size ht
    have hn₂ := positive_size hu
    rw [Finset.mem_insert, Finset.mem_singleton]
    rintro (he | he) <;> have e := congrArg Finset.card he <;>
      rw [Finset.card_union_of_disjoint hd] at e <;> omega
  have he := Finset.sum_card_fiberwise_eq_card_filter (markedFibre (a ∪ b) (fork a b t u))
    ({∅, a ∪ b, a, b} : Hierarchy) firstArm
  rw [Finset.filter_true_of_mem (fun _ hw => firstArm_options ht hu hd hw)] at he
  have hs : firstCount (a ∪ b) (fork a b t u) b = (combFibre b u).card * (combFibre a t).card := by
    rw [Finset.union_comm a b, Shape.fork_comm]
    exact firstCount_fork hu ht hd.symm
  rw [← he, Finset.sum_insert h₁, Finset.sum_insert h₂, Finset.sum_pair hn]
  obtain ⟨hl,hr⟩ := firstCount_ends hx (fork a b t u)
  have hf := firstCount_fork ht hu hd
  unfold firstCount at hl hr hs hf
  rw [hl, hr, hs, hf]
  ring

/-- The split probability for independent comb children under the marked law. -/
def markedSplit (i j : ℕ) : ℝ :=
  2 * ((i.factorial : ℝ) * j.factorial + (i+j).factorial *
    GroupElimination.split GroupElimination.comb i j) / (i+j+1).factorial

theorem marked_hasChildren : HasChildren markedLaw combLaw markedSplit := by
  intro a b t u ht hu hd
  rw [markedLaw, uniformMass_cards (histories_nodup _), histories_length]
  change ((markedFibre (a ∪ b) (fork a b t u)).card : ℝ) / _ = _
  rw [marked_fibre_card ht hu hd, Nat.cast_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
    comb_fibre_card, comb_fibre_card, comb_fibre_card, comb_kernel ht hu hd,
    Finset.card_union_of_disjoint hd, markedSplit]
  ring

theorem marked_children : ∃ v, HasChildren markedLaw combLaw v :=
  ⟨markedSplit, marked_hasChildren⟩

end Bicomb
