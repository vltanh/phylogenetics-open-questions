module

public import TreeThresholds.Fire

set_option autoImplicit false

@[expose] public section

namespace TreeThresholdsDraft.Proof
open Finset Relation

variable {X : Type*} [DecidableEq X] {i : Input X} {h n : ℕ} {e f : Thresholds X}

lemma round_above (i : Input X) (n t : ℕ) (ht : h ≤ t) (x y : X) :
    Round i h n t x y := by
  cases n with
  | zero => exact Or.inr ht
  | succ n => exact Derive.top ht

variable [Fintype X]

noncomputable def table (i : Input X) (h n : ℕ) : Finset (Fin (h+1) × X × X) := by
  classical
  exact univ.filter fun e => Round i h n e.1.val e.2.1 e.2.2

lemma table_mem {u : Fin (h+1) × X × X} :
    u ∈ table i h n ↔ Round i h n u.1.val u.2.1 u.2.2 := by
  classical
  simp [table]

lemma table_inc (i : Input X) (h n : ℕ) : table i h n ⊆ table i h (n+1) := by
  intro u hu
  exact table_mem.mpr (.keep (table_mem.mp hu))

lemma table_eq (he : table i h n = table i h (n+1)) : Round i h n = Round i h (n+1) := by
  funext t x y
  apply propext
  by_cases ht : h ≤ t
  · exact iff_of_true (round_above i n t ht x y) (round_above i (n+1) t ht x y)
  let u : Fin (h+1) × X × X := (⟨t,by omega⟩,x,y)
  exact (table_mem (i:=i) (n:=n) (u:=u)).symm.trans (by rw [he];exact table_mem (u:=u))

lemma grows (hne : Round i h n ≠ Round i h (n+1)) :
    n+1 ≤ (table i h (n+1)).card := by
  induction n with
  | zero =>
    have := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨table_inc i h 0,mt table_eq hne⟩)
    omega
  | succ n ih =>
    have he : Round i h n ≠ Round i h (n+1) := by
      intro he
      apply hne
      exact congrArg (Derive i h) he
    have := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨table_inc i h (n+1),mt table_eq hne⟩)
    exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih he) this)

/-- `thm:threshold` Complete propagation on the finite domain. -/
theorem final_round (i : Input X) (h : ℕ) :
    ∀ t x y, Derive i h (Saturated i h) t x y → Saturated i h t x y := by
  let n := (h+1) * (Fintype.card X * Fintype.card X)
  have he : Round i h n = Round i h (n+1) := by
    by_contra hn
    have k := (grows hn).trans (card_le_univ _)
    simp only [Fintype.card_prod,Fintype.card_fin] at k
    exact (Nat.not_succ_le_self n) k
  intro t x y k
  change Round i h n t x y
  rw [he]
  exact k

/-- `thm:threshold` Failure is witnessed by a violated negative rule. -/
theorem saturation_decides (i : Input X) (h : ℕ) :
    Safe i (Saturated i h) ↔ ∃ e, ThresholdLaws e h ∧ ThresholdConstraints i e := by
  constructor
  · exact fun hsafe => ⟨_,complete (final_round i h) hsafe⟩
  rintro ⟨f,hf,hc⟩
  exact rounds_safe hf hc _

/-- `thm:threshold` Leastness under pointwise implication. -/
theorem least_threshold_model (i : Input X) (h : Nat)
    (feasible : ∃ e, ThresholdLaws e h ∧ ThresholdConstraints i e) :
    ∃ e, ThresholdLaws e h ∧ ThresholdConstraints i e ∧
      ∀ f, ThresholdLaws f h → ThresholdConstraints i f →
        ∀ t x y, e t x y → f t x y := by
  have k := complete (final_round i h) ((saturation_decides i h).mpr feasible)
  exact ⟨_,k.1,k.2,fun _ hf hc => sound hf hc _⟩

/-- `thm:threshold` Inclusion of thresholds reverses the first-merge order. -/
theorem greatest_bounded_ultrametric (i : Input X) (h : Nat)
    (feasible : ∃ d, Ultrametric d h ∧ SatisfiesDistance i d) :
    ∃ d, Greatest i h d := by
  obtain ⟨e,he,hc,hmin⟩ := least_threshold_model i h
    ((thresholds_equivalent_to_distances i h).mpr feasible)
  obtain ⟨d,hd,rfl⟩ := input_laws he
  exact ⟨d,hd,(constraints_iff hd).mp hc,fun _ hf hh x y =>
    hmin _ (output_laws hf) ((constraints_iff hf).mpr hh) (d x y) x y le_rfl⟩

end TreeThresholdsDraft.Proof
