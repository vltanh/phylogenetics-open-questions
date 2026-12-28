import Mathlib

/-!
Canonical definitions for the interval-normalization and oracle-relative
search results. No theorem or optimizer correctness is assumed here.
The published minimum-episode optimizer is an external application.
-/

namespace EpisodeMaps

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

instance [Fintype A] : Fintype (AnchoredMap A n) :=
  Fintype.ofEquiv (Fin n → A) anchorMapEquiv

/-- Three locations on one species path; the endpoints are occupied anchors. -/
def gapCost (x : Fin 3) : ℕ := ({0, 2, x} : Finset (Fin 3)).card

end Anchors
end EpisodeMaps
