module

public import Bicomb.OrderMap

@[expose] public noncomputable section

namespace Bicomb

open scoped Classical BigOperators

section Pushforward

variable {α β : Type} {xs : List α} {ys : List β}

theorem uniformMass_congr {p q : α → Prop} [DecidablePred p] [DecidablePred q]
    (h : ∀ a ∈ xs, p a ↔ q a) : uniformMass xs p = uniformMass xs q := by
  have he : (xs.filter fun a => decide (p a)) = xs.filter fun a => decide (q a) := by
    apply List.filter_congr
    intro a ha
    exact Bool.eq_iff_iff.mpr (by simpa using h a ha)
  rw [uniformMass, uniformMass, eventCount, eventCount, he]

theorem uniformMass_perm {ys : List α} (h : xs.Perm ys) (p : α → Prop) [DecidablePred p] :
    uniformMass xs p = uniformMass ys p := by
  unfold uniformMass eventCount
  rw [h.length_eq, (h.filter _).length_eq]

theorem uniformMass_map_perm {f : α → β} {p : α → Prop} {q : β → Prop}
    [DecidablePred p] [DecidablePred q] (h : (xs.map f).Perm ys)
    (hp : ∀ a ∈ xs, p a ↔ q (f a)) : uniformMass xs p = uniformMass ys q := by
  rw [← uniformMass_perm h q]
  have he := uniformMass_congr (p := p) (q := fun a => q (f a)) hp
  rw [he]
  simp [uniformMass, eventCount, List.filter_map, Function.comp_def]

theorem uniformMass_cards [DecidableEq α] (hn : xs.Nodup) (p : α → Prop) [DecidablePred p] :
    uniformMass xs p = ((xs.toFinset.filter p).card : ℝ) / xs.length := by
  unfold uniformMass eventCount
  rw [← List.toFinset_card_of_nodup (hn.filter _), List.toFinset_filter]
  simp

theorem uniformMass_mem {p : α → Prop} [DecidablePred p] (h : uniformMass xs p ≠ 0) :
    ∃ a ∈ xs, p a := by
  by_contra! hn
  have he : (xs.filter fun a => decide (p a)) = [] := by
    simpa [List.filter_eq_nil_iff] using hn
  exact h (by simp [uniformMass, eventCount, he])

/-- Mass under a pushforward law is the proportion of words in the inverse image. -/
theorem mass_uniform {p : Law} {x : Labels} {f : α → Hierarchy} [DecidableEq α]
    (hs : ∀ h, p x h = uniformMass xs (fun a => f a = h))
    (hn : xs.Nodup) (hb : ∀ a ∈ xs, Binary x (f a))
    (q : Hierarchy → Prop) [DecidablePred q] :
    mass p x q = uniformMass xs (fun a => q (f a)) := by
  have mass_eq : mass p x q = ∑ h ∈ x.powerset.powerset.filter q, p x h := by
    rw [mass, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro h _
    by_cases he : q h <;> simp [he]
  rw [mass_eq, uniformMass_cards hn]
  simp_rw [hs, uniformMass_cards hn]
  rw [← Finset.sum_div, ← Nat.cast_sum, Finset.sum_card_fiberwise_eq_card_filter]
  have he : xs.toFinset.filter (fun a => f a ∈ x.powerset.powerset.filter q) =
      xs.toFinset.filter (fun a => q (f a)) := by
    apply Finset.filter_congr
    intro a ha
    rw [Finset.mem_filter, and_iff_right (binary_clusters (hb a (List.mem_toFinset.mp ha)))]
  rw [he]

theorem probability_uniform {p : Law} {x : Labels} {f : α → Hierarchy} [DecidableEq α]
    (hs : ∀ h, p x h = uniformMass xs (fun a => f a = h))
    (hn : xs.Nodup) (hb : ∀ a ∈ xs, Binary x (f a)) (hl : xs.length ≠ 0) :
    (∀ h, 0 ≤ p x h) ∧ (∀ h, ¬ Binary x h → p x h = 0) ∧
      mass p x (fun _ => True) = 1 := by
  refine ⟨fun h => ?_, fun h hh => ?_, ?_⟩
  · rw [hs, uniformMass]
    positivity
  · rw [hs]
    by_contra hp
    obtain ⟨a, ha, rfl⟩ := uniformMass_mem hp
    exact hh (hb a ha)
  · rw [mass_uniform hs hn hb, uniformMass_cards hn, Finset.filter_true,
      List.toFinset_card_of_nodup hn]
    exact div_self (Nat.cast_ne_zero.mpr hl)

end Pushforward

theorem orders_length (x : Labels) : (orders x).length = x.card.factorial := by
  simp [orders, List.length_permutations]

theorem orders_nodup (x : Labels) : (orders x).Nodup :=
  List.nodup_permutations _ (x.sort_nodup _)

theorem mem_orders {x : Labels} {l : List ℕ} :
    l ∈ orders x ↔ l.Nodup ∧ l.toFinset = x := by
  rw [orders, List.mem_permutations]
  constructor
  · intro h
    refine ⟨h.nodup_iff.mpr (x.sort_nodup _), ?_⟩
    ext a
    rw [List.mem_toFinset, h.mem_iff, Finset.mem_sort]
  · exact fun ⟨hn, he⟩ => List.perm_of_nodup_nodup_toFinset_eq hn (x.sort_nodup _)
      (by rw [he, Finset.sort_toFinset])

theorem order_length {x : Labels} {l : List ℕ} (hl : l ∈ orders x) : l.length = x.card := by
  obtain ⟨hn, rfl⟩ := mem_orders.mp hl
  exact (List.toFinset_card_of_nodup hn).symm

theorem binary_order {x : Labels} {l : List ℕ} (hx : x.Nonempty) (hl : l ∈ orders x) :
    Binary x (comb l) := by
  obtain ⟨hn, rfl⟩ := mem_orders.mp hl
  exact binary_comb hn (by rintro rfl; simp at hx)

theorem marked_mass {x : Labels} (hx : x.Nonempty) (q : Hierarchy → Prop) [DecidablePred q] :
    mass markedLaw x q = uniformMass (histories x) (fun w => q (tree w)) :=
  mass_uniform (f := tree) (fun _ => rfl) (histories_nodup x) (fun _ => binary_history hx) q

theorem comb_mass {x : Labels} (hx : x.Nonempty) (q : Hierarchy → Prop) [DecidablePred q] :
    mass combLaw x q = uniformMass (orders x) (fun l => q (comb l)) :=
  mass_uniform (f := comb) (fun _ => rfl) (orders_nodup x) (fun _ => binary_order hx) q

theorem marked_probability : ProbabilityLaw markedLaw := by
  intro x hx
  exact probability_uniform (f := tree) (fun _ => rfl) (histories_nodup x)
    (fun _ => binary_history hx) (by rw [histories_length]; exact Nat.factorial_ne_zero _)

theorem comb_probability : ProbabilityLaw combLaw := by
  intro x hx
  exact probability_uniform (xs := orders x) (f := comb) (fun _ => rfl) (orders_nodup x)
    (fun _ => binary_order hx) (by rw [orders_length]; exact Nat.factorial_ne_zero _)

theorem marked_support : BicombSupport markedLaw := by
  intro x _ h hh
  exact uniformMass_mem hh

theorem comb_support : BicombSupport combLaw := by
  intro x hx h hh
  obtain ⟨l, hl, rfl⟩ := uniformMass_mem (show uniformMass (orders x) (fun l => comb l = h) ≠ 0 from hh)
  obtain ⟨hn, rfl⟩ := mem_orders.mp hl
  have hb := binary_order hx hl
  refine ⟨markedWord l [], markedWord_mem_histories.mpr (by simp [hn]), ?_⟩
  have hempty : comb [] = ∅ := by simp [comb]
  simp [tree_markedWord, arms, fork, hempty, Finset.insert_eq_of_mem (binary_root hb)]

private theorem relabel_sorted (x : Labels) (σ : Equiv.Perm ℕ) :
    ((x.sort (· ≤ ·)).map σ).Perm ((x.image σ).sort (· ≤ ·)) := by
  apply List.perm_of_nodup_nodup_toFinset_eq ((x.sort_nodup _).map σ.injective)
    (Finset.sort_nodup _ _)
  rw [List.toFinset_map, Finset.sort_toFinset, Finset.sort_toFinset]

theorem orders_map_perm (x : Labels) (σ : Equiv.Perm ℕ) :
    ((orders x).map (List.map σ)).Perm (orders (x.image σ)) := by
  rw [orders, orders, List.map_permutations]
  exact (relabel_sorted x σ).permutations

theorem histories_map_perm (x : Labels) (σ : Equiv.Perm ℕ) :
    ((histories x).map (List.map (Option.map σ))).Perm (histories (x.image σ)) := by
  rw [histories, histories, List.map_permutations]
  apply List.Perm.permutations
  simpa [List.map_map, Function.comp_def] using
    ((relabel_sorted x σ).map some).cons none

theorem marked_exchangeable : Exchangeable markedLaw := by
  intro x _ h σ
  symm
  apply uniformMass_map_perm (histories_map_perm x σ)
  intro w hw
  rw [history_map hw]
  exact (Finset.image_injective (Finset.image_injective σ.injective)).eq_iff.symm

theorem comb_exchangeable : Exchangeable combLaw := by
  intro x _ h σ
  symm
  apply uniformMass_map_perm (orders_map_perm x σ)
  intro l _
  rw [comb_map]
  exact (Finset.image_injective (Finset.image_injective σ.injective)).eq_iff.symm

end Bicomb
