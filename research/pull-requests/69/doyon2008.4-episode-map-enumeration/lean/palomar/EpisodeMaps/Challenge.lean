import Mathlib

/-!
Canonical definitions for the interval-normalization and oracle-relative
search results. No theorem or optimizer correctness is assumed here.
The published minimum-episode optimizer is an external application.
-/

namespace EpisodeMapsChallenge

section Bounds
variable {D S : Type*} [Preorder D] [CompleteLattice S]

/-- Species order is descendant <= ancestor; gene order uses the same convention. -/
def Feasible (lower upper f : D → S) : Prop :=
  Monotone f ∧ ∀ v, lower v ≤ f v ∧ f v ≤ upper v

/-- Least monotone majorant of the lower endpoints. -/
noncomputable def lowerHull (lower : D → S) (v : D) : S :=
  ⨆ w : {w : D // w ≤ v}, lower w

/-- Greatest monotone minorant of the upper endpoints. -/
noncomputable def upperHull (upper : D → S) (v : D) : S :=
  ⨅ w : {w : D // v ≤ w}, upper w

end Bounds

section Pins
variable {D S : Type*} [DecidableEq D]

def Pins (p : Finset D) (a f : D → S) : Prop := ∀ v ∈ p, f v = a v

def pinned (b a : D → S) (p : Finset D) (v : D) : S :=
  if v ∈ p then a v else b v

end Pins

section Search
variable {A : Type*} [Fintype A] [DecidableEq A]

/-- A prefix with r still-unassigned coordinates has a good completion. -/
def CanComplete (good : List A → Prop) (p : List A) (r : ℕ) : Prop :=
  ∃ s : List A, s.length = r ∧ good (p ++ s)

/-- The interface required from a feasibility oracle; it is an explicit hypothesis. -/
def OracleCorrect (good : List A → Prop) (oracle : List A → ℕ → Bool) : Prop :=
  ∀ p r, oracle p r = true ↔ CanComplete good p r

/-- Set-valued semantics of the prefix search. Sibling disjointness justifies
    the duplicate-free iterator without storing or deduplicating output sets. -/
def search (oracle : List A → ℕ → Bool) : ℕ → List A → Finset (List A)
  | 0, p => if oracle p 0 = true then {p} else ∅
  | r + 1, p => if oracle p (r + 1) = true then
      Finset.univ.biUnion (fun a => search oracle r (p ++ [a])) else ∅

end Search

section Anchors
variable (A : Type*) (n : ℕ)

/-- Independent events: one anchor at every site and n freely placed events. -/
def AnchoredMap := {f : A ⊕ Fin n → A // ∀ a, f (Sum.inl a) = a}

variable {A n}

def anchorMapEquiv : (Fin n → A) ≃ AnchoredMap A n where
  toFun w := ⟨Sum.elim id w, fun _ => rfl⟩
  invFun f := fun i => f.1 (Sum.inr i)
  left_inv _ := rfl
  right_inv f := by
    apply Subtype.ext
    funext x
    cases x with
    | inl a => exact (f.2 a).symm
    | inr i => rfl

/-- Three locations on one species path; the endpoints are occupied anchors. -/
def gapCost (x : Fin 3) : ℕ := ({0, 2, x} : Finset (Fin 3)).card

end Anchors
end EpisodeMapsChallenge

namespace EpisodeMapsChallenge

section Bounds
variable {D S : Type*} [Preorder D] [CompleteLattice S]

/-- Lemma 1(a). Source-reviewed draft; uncompiled. -/
theorem self_le_lowerHull (lower : D → S) (v : D) : lower v ≤ lowerHull lower v := by
  sorry

/-- Lemma 1(a). Source-reviewed draft; uncompiled. -/
theorem upperHull_le_self (upper : D → S) (v : D) : upperHull upper v ≤ upper v := by
  sorry

/-- Lemma 1(b). Source-reviewed draft; uncompiled. -/
theorem lowerHull_monotone (lower : D → S) : Monotone (lowerHull lower) := by
  sorry

/-- Lemma 1(b). Source-reviewed draft; uncompiled. -/
theorem upperHull_monotone (upper : D → S) : Monotone (upperHull upper) := by
  sorry

/-- Lemma 1(c). Source-reviewed draft; uncompiled. -/
theorem lowerHull_le_of_monotone (lower f : D → S) (hf : Monotone f)
    (hl : ∀ v, lower v ≤ f v) (v : D) : lowerHull lower v ≤ f v := by
  sorry

/-- Lemma 1(c). Source-reviewed draft; uncompiled. -/
theorem le_upperHull_of_monotone (upper f : D → S) (hf : Monotone f)
    (hu : ∀ v, f v ≤ upper v) (v : D) : f v ≤ upperHull upper v := by
  sorry

/-- Theorem 2. Source-reviewed draft; uncompiled. -/
theorem feasible_normalize_iff (lower upper f : D → S) :
    Feasible (lowerHull lower) (upperHull upper) f ↔ Feasible lower upper f := by
  sorry

/-- Theorem 3(a). Source-reviewed draft; uncompiled. -/
theorem feasible_iff_pairwise (lower upper : D → S) :
    (∃ f, Feasible lower upper f) ↔ ∀ d a, d ≤ a → lower d ≤ upper a := by
  sorry

/-- Theorem 3(b). Source-reviewed draft; uncompiled. -/
theorem feasible_iff_hulls (lower upper : D → S) :
    (∃ f, Feasible lower upper f) ↔ ∀ v, lowerHull lower v ≤ upperHull upper v := by
  sorry


end Bounds

section Pins
variable {D S : Type*} [Preorder D] [DecidableEq D] [CompleteLattice S]

/-- Lemma 4. Source-reviewed draft; uncompiled. -/
theorem feasible_pinned_iff (lower upper a f : D → S) (p : Finset D)
    (ha : ∀ v ∈ p, lower v ≤ a v ∧ a v ≤ upper v) :
    Feasible (pinned lower a p) (pinned upper a p) f ↔
      Feasible lower upper f ∧ Pins p a f := by
  sorry

/-- Theorem 5. Source-reviewed draft; uncompiled. -/
theorem normalized_pinned_budget_iff (lower upper a f : D → S) (p : Finset D)
    (score : (D → S) → ℕ) (budget : ℕ)
    (ha : ∀ v ∈ p, lower v ≤ a v ∧ a v ≤ upper v) :
    (Feasible (lowerHull (pinned lower a p)) (upperHull (pinned upper a p)) f ∧
      score f ≤ budget) ↔
    (Feasible lower upper f ∧ Pins p a f ∧ score f ≤ budget) := by
  sorry


end Pins

section Search
variable {A : Type*} [Fintype A] [DecidableEq A]

/-- Theorem 6. Source-reviewed draft; uncompiled. -/
theorem mem_search_iff (good : List A → Prop) (oracle : List A → ℕ → Bool)
    (hO : OracleCorrect good oracle) (r : ℕ) (p w : List A) :
    w ∈ search oracle r p ↔
      ∃ s : List A, s.length = r ∧ w = p ++ s ∧ good w := by
  sorry

/-- Corollary 7. Source-reviewed draft; uncompiled. -/
theorem mem_search_root_iff (good : List A → Prop) (oracle : List A → ℕ → Bool)
    (hO : OracleCorrect good oracle) (r : ℕ) (w : List A) :
    w ∈ search oracle r [] ↔ w.length = r ∧ good w := by
  sorry

/-- Theorem 8. Source-reviewed draft; uncompiled. -/
theorem search_branches_disjoint (good : List A → Prop) (oracle : List A → ℕ → Bool)
    (hO : OracleCorrect good oracle) (r : ℕ) (p : List A) (a b : A) (hab : a ≠ b) :
    Disjoint (search oracle r (p ++ [a])) (search oracle r (p ++ [b])) := by
  sorry


end Search

section Examples


/-- Proposition 9(a). Source-reviewed draft; uncompiled. -/
theorem anchored_surjective {A : Type*} {n : ℕ} (f : AnchoredMap A n) :
    Function.Surjective f.1 := by
  sorry

/-- Proposition 9(b). Source-reviewed draft; uncompiled. -/
theorem anchored_map_count {A : Type*} [Fintype A] [DecidableEq A] (n : ℕ) :
    Fintype.card (AnchoredMap A n) = Fintype.card A ^ n := by
  sorry

/-- Proposition 9(c). Source-reviewed draft; uncompiled. -/
theorem anchored_occupied_count {A : Type*} [Fintype A] [DecidableEq A]
    {n : ℕ} (f : AnchoredMap A n) :
    (Finset.univ.image f.1).card = Fintype.card A := by
  sorry

/-- Proposition 10. Source-reviewed draft; uncompiled. -/
theorem optimal_support_gap (x : Fin 3) : gapCost x ≤ 2 ↔ x = 0 ∨ x = 2 := by
  sorry


end Examples
end EpisodeMapsChallenge
