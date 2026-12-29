module

public import BiconvexInput.EndpointDefs

@[expose] public section
namespace BiconvexInput

def schedule {m : ℕ} (n : ℕ) (l r : Fin m → ℕ) (s : Finset (Fin m))
    (f : Fin m → ℕ) : Prop :=
  (∀ x ∈ s, (l x ≤ f x ∧ f x ≤ r x) ∨ f x = n) ∧
  (∀ x ∈ s, ∀ y ∈ s, f x < n → f x = f y → x = y) ∧
  (∀ x ∈ s, ∀ j, l x ≤ j → j ≤ r x → j < f x →
    ∃ y ∈ s, f y = j ∧ r y ≤ r x)

def available {m : ℕ} (l r : Fin m → ℕ) (s : Finset (Fin m))
    (f : Fin m → ℕ) (x : Fin m) (j : ℕ) : Prop :=
  l x ≤ j ∧ j ≤ r x ∧ ∀ y ∈ s, f y ≠ j

inductive marked {m : ℕ} (n : ℕ) (l r f : Fin m → ℕ) : ℕ → Prop
  | skip (x : Fin m) (j : ℕ) : f x = n → l x ≤ j → j ≤ r x → marked n l r f j
  | extend (x : Fin m) (j : ℕ) :
      marked n l r f (f x) → l x ≤ j → j < f x → marked n l r f j

def matched {m : ℕ} (n : ℕ) (f : Fin m → ℕ) : Finset (Fin m) :=
  Finset.univ.filter (fun x => f x < n)

noncomputable def rowCover {m : ℕ} (n : ℕ) (l r f : Fin m → ℕ) : Finset (Fin m) := by
  classical
  exact (matched n f).filter (fun x => ¬ marked n l r f (f x))

noncomputable def colCover {m : ℕ} (n : ℕ) (l r f : Fin m → ℕ) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun j => marked n l r f j.val)

end BiconvexInput
