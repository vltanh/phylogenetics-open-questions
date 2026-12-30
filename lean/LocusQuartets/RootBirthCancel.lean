module

public import LocusQuartets.RootBirthSwitch

@[expose] public noncomputable section

namespace LocusQuartets.Root.Birth

open scoped Classical
open Kingman

variable {i j k l m S : ℕ} {s : Split}

theorem positive (hm : lineages 31 ⊆ lineages m) : 0 < m :=
  (lineages_nonempty _).mp ⟨0,(slots hm).1⟩

theorem invariant (σ : Equiv.Perm ℕ) (hf : permute σ m = m)
    (hm : 0 < m) (f : Tree → ℝ) :
    weighted m (initial m) (f ∘ relabel σ) = weighted m (initial m) f := by
  have h := pairEval_relabel σ f m
  rw [hf,pairEval_initial _ _ hm,pairEval_initial _ _ hm,← weighted_initial,← weighted_initial] at h
  exact (div_left_inj₀ (Nat.cast_ne_zero.mpr (count_pos hm).ne')).mp h

/-- On any invariant set of genealogies admitting a fixed mother swap,
every odd test of the maternal score contrast has sum zero. -/
theorem Switch.cancel (h : Switch i j s) (hm : lineages 31 ⊆ lineages m)
    (P : Tree → Prop) (hp : ∀ t, P t → Free i j t)
    (hi : ∀ t, P (relabel (Equiv.swap i j) t) ↔ P t) (S : ℕ) (agg : Bool)
    (g : ℝ → ℝ) (hg : ∀ x, g (-x) = -g x) :
    weighted m (initial m) (fun t => if P t then g (maternalGap S agg s t) else 0) = 0 := by
  let f := fun t => if P t then g (maternalGap S agg s t) else 0
  have he : weighted m (initial m) (f ∘ relabel (Equiv.swap i j)) = -weighted m (initial m) f := by
    rw [weighted,weighted,← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro t ht
    have ht' := shapes_iff.mp (List.mem_toFinset.mp ht)
    simp only [f, Function.comp_def,hi]
    by_cases ht : P t
    · rw [ite_eq_left ht,ite_eq_left ht,h.negates ht' (hp t ht),hg,mul_neg]
    · rw [ite_eq_right ht,ite_eq_right ht,mul_zero,neg_zero]
  rw [invariant _ (h.fixed_slots hm) (positive hm)] at he
  change weighted m (initial m) f = 0
  linarith

def region (P : Prop) (x : ℝ) := if P then x else 0

/-- Use the first swap whenever possible and the complementary swap
on the remaining admissible trees. -/
theorem cancel_union (h : Switch i j s) (h' : Switch k l s)
    (hi : Equiv.swap k l i = i) (hj : Equiv.swap k l j = j)
    (hm : lineages 31 ⊆ lineages m) (S : ℕ) (agg : Bool)
    (g : ℝ → ℝ) (hg : ∀ x, g (-x) = -g x) :
    weighted m (initial m) (fun t =>
      region (Free i j t ∨ Free k l t) (g (maternalGap S agg s t))) = 0 := by
  have h₁ := h.cancel hm (Free i j) (fun _ hf => hf) (fun t => free_swap t _ _ h.four) S agg g hg
  have h₂ := h'.cancel hm (fun t => ¬Free i j t ∧ Free k l t) (fun _ hf => hf.2)
    (fun t => by
      have hfix := free_relabel (t := t) (i := i) (j := j) (Equiv.swap k l) h'.four
      rw [hi,hj] at hfix
      rw [hfix,free_swap t _ _ h'.four]) S agg g hg
  have he := congrArg₂ (· + ·) h₁ h₂
  rw [add_zero,weighted,weighted,← Finset.sum_add_distrib] at he
  refine Eq.trans ?_ he
  rw [weighted]
  apply Finset.sum_congr rfl
  intro t _
  by_cases h₁ : Free i j t <;> by_cases h₂ : Free k l t <;> simp [region,h₁,h₂]

def admits (s : Split) (t : Tree) : Prop :=
  match s with
  | .xy => False
  | .xz => Free 1 2 t ∨ Free 0 3 t
  | .xw => Free 1 3 t ∨ Free 0 2 t

theorem maternal_odd (hm : lineages 31 ⊆ lineages m) (S : ℕ) (agg : Bool) (s : Split)
    (g : ℝ → ℝ) (hg : ∀ x, g (-x) = -g x) :
    weighted m (initial m) (fun t => if admits s t then g (maternalGap S agg s t) else 0) = 0 := by
  cases s
  · simp [admits,weighted]
  · exact cancel_union .yz .xw (by decide) (by decide) hm S agg g hg
  · exact cancel_union .yw .xz (by decide) (by decide) hm S agg g hg

theorem maternal_cancel (hm : lineages 31 ⊆ lineages m) (S : ℕ) (agg : Bool) (s : Split) :
    weighted m (initial m) (fun t => if admits s t then maternalGap S agg s t else 0) = 0 :=
  maternal_odd hm S agg s id (fun _ => rfl)

end LocusQuartets.Root.Birth
