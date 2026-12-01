module

public import Tuffley.Defs

@[expose] public section

namespace Tuffley

variable {α ι : Type*} {F : ι → Forest α} {R S : Setoid α} {i : ι}

theorem separated_of_le (h : R ≤ S) {x y : α}
    (hs : Separated (F i) S x y) : Separated (F i) R x y := by
  rcases hs with ⟨A, B, hcut, hA, hB⟩
  exact ⟨A, B, hcut, fun _ hx => hA (h hx), fun _ hy => hB (h hy)⟩

theorem le_step (F : ι → Forest α) (R : Setoid α) : R ≤ step F R :=
  fun _ _ h => Relation.EqvGen.rel _ _ (Or.inl h)

theorem forced_step {x y : α} (h : Forced F R x y) : step F R x y :=
  Relation.EqvGen.rel _ _ (Or.inr h)

theorem step_mono (h : R ≤ S) : step F R ≤ step F S := by
  apply Setoid.eqvGen_mono
  intro x y hxy
  rcases hxy with hxy | ⟨i, hcomp, hsep⟩
  · exact Or.inl (h hxy)
  · exact Or.inr ⟨i, hcomp, fun hs => hsep (separated_of_le h hs)⟩

theorem stable_iff : Stable F R ↔ ∀ x y, Forced F R x y → R x y := by
  constructor
  · intro h x y hxy
    exact h (forced_step hxy)
  · intro h
    exact Setoid.eqvGen_le (fun x y hxy => hxy.elim id (h x y))

theorem admissible_stable (h : Admissible F R) : Stable F R := by
  apply stable_iff.mpr
  intro x y hf
  rcases hf with ⟨i, hcomp, hsep⟩
  by_contra hn
  exact hsep ((h i).2 x y hcomp hn)

theorem step_le_of_stable (h : R ≤ S) (hs : Stable F S) : step F R ≤ S :=
  le_trans (step_mono h) hs

theorem stage_le_stable (hs : Stable F S) (n : ℕ) : stage F n ≤ S := by
  induction n with
  | zero => exact bot_le
  | succ n ih => exact step_le_of_stable ih hs

theorem stage_le_admissible (hs : Admissible F S) (n : ℕ) : stage F n ≤ S :=
  stage_le_stable (admissible_stable hs) n

theorem admissible_iff_zero_below :
    Admissible F R ↔ ∀ i, Below (zeroForest R) (F i) := by
  constructor
  · intro h i
    exact ⟨(h i).1, fun _ _ hf => hf.elim, (h i).2⟩
  · intro h i
    exact ⟨(h i).1, (h i).2.2⟩

theorem lower_bound_iff_admissible : HasCommonLowerBound F ↔ ∃ R, Admissible F R := by
  constructor
  · rintro ⟨G, hG⟩
    exact ⟨G.component, fun i => ⟨(hG i).1, (hG i).2.2⟩⟩
  · rintro ⟨R, hR⟩
    exact ⟨zeroForest R, admissible_iff_zero_below.mp hR⟩

theorem stable_admissible_iff (hs : Stable F R) :
    Admissible F R ↔ ∀ i, R ≤ (F i).component := by
  constructor
  · intro h i
    exact (h i).1
  · intro h i
    refine ⟨h i, ?_⟩
    intro x y hc hn
    by_contra hsep
    exact hn ((stable_iff.mp hs) x y ⟨i, hc, hsep⟩)

theorem stage_le_succ (F : ι → Forest α) (n : ℕ) : stage F n ≤ stage F (n+1) :=
  le_step F _

theorem stage_mono (F : ι → Forest α) : Monotone (stage F) :=
  monotone_nat_of_le_succ (stage_le_succ F)

theorem stable_of_stage_eq {n : ℕ} (h : stage F n = stage F (n+1)) :
    Stable F (stage F n) := by
  change stage F (n+1) ≤ stage F n
  rw [h]

theorem stage_eq_of_stable {n : ℕ} (h : Stable F (stage F n)) {m : ℕ} (hm : n ≤ m) :
    stage F m = stage F n :=
  le_antisymm (stage_le_stable h m) (stage_mono F hm)

theorem derived_le_stable (h : Derived F R) (hs : Stable F S) : R ≤ S := by
  induction h with
  | initial => exact bot_le
  | advance h _ hupper ih => exact le_trans hupper (step_le_of_stable ih hs)

end Tuffley
